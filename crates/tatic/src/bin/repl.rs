//! An interactive read-eval-print loop for tatic: reads each line with `syntax::parse_in`, evaluates it through the JIT
//! (`jit::JitEngine`, which falls back to the interpreter as it always does), and reports the result and whether it
//! got a kernel-checked equivalence proof.
//!
//! `:let NAME EXPR` defines `NAME` for later lines as a row of a table from names to closed value terms. The
//! expression is evaluated once, where it is defined, and its value is read back into a term (`eval::readback`): an
//! integer as a literal, a function as its `lam` or `rec` with captured values put in. A later line that uses the name
//! gets that term directly, so a line's term holds only the definitions it uses. A definition that fails is refused
//! where it is defined; one that diverges hangs there. A name defined again shadows the earlier row, and earlier
//! definitions keep the value they were defined with.
//!
//! Type `:help` for commands, `:quit` (or Ctrl-D) to exit.

use std::io::{self, BufRead, Write};

use tatic::jit::JitEngine;
use tatic::lang::eval::{self, Env, EvalError};
use tatic::lang::syntax;
use tatic::lang::term::{Hash, Term, TermStore};

/// How many nodes of a function's value text the REPL shows; the rest of a longer value prints as `...`.
const SHOW_NODES: usize = 40;

fn print_help() {
    println!("tatic REPL");
    println!("  <term>            read, JIT-compile (or interpret) and evaluate a term");
    println!("  :let NAME EXPR    define NAME for later lines (not recursive: use `rec` for that)");
    println!("  :env              list current definitions");
    println!("  :help             this message");
    println!("  :quit             exit (or Ctrl-D)");
    println!();
    println!("Forms: (lam (x y) body) | (let (x e1) e2) | (rec f (x) body) | (if c t e) | (f a b)");
    println!("       (add a b), and sub mul div mod lt le eq lt_u shl shr_u or and xor likewise; the grammar is in docs/syntax.md");
}

/// A `:let NAME EXPR` line: `None` for any other line, an error message for a name the reader would not take as a
/// binder or for a missing EXPR, else the name and the expression's text.
fn let_command(line: &str) -> Option<Result<(String, String), String>> {
    let rest = line.strip_prefix(":let")?;
    if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
        return None;
    }
    let rest = rest.trim_start();
    let (name, expr) = rest.split_once(char::is_whitespace).unwrap_or((rest, ""));
    let expr = expr.trim();
    Some(if !syntax::is_name(name) {
        Err(format!("`{name}` cannot name a definition (letters, digits and `_`, not starting with a digit, not a reserved word)"))
    } else if expr.is_empty() {
        Err(format!("`:let {name}` needs an expression"))
    } else {
        Ok((name.to_string(), expr.to_string()))
    })
}

/// Defines `name` as the value of `expr`, read with the definitions so far and evaluated once: the row (the value as a
/// term) and the text as typed are kept only when reading and evaluating both succeed. Returns the answer to print,
/// or the error.
fn define(store: &mut TermStore, defs: &mut Vec<(String, Hash)>, texts: &mut Vec<String>, name: &str, expr: &str) -> Result<String, String> {
    let h = syntax::parse_in(store, expr, defs).map_err(|e| format!("parse error in the expression: {e}"))?;
    let v = eval::eval(store, &Env::Empty, h).map_err(|e| format!("runtime error in the definition: {e:?}"))?;
    let value = eval::readback(store, &v);
    let answer = match store.resolve(value) {
        Term::Lit(n) => format!("defined `{name}` = {n}"),
        _ => format!("defined `{name}` = {}", syntax::print_bounded(store, value, SHOW_NODES)),
    };
    defs.push((name.to_string(), value));
    texts.push(expr.to_string());
    Ok(answer)
}

/// What the line's term `h` is when it is not a plain integer: its value's arity, with the line as typed applied to
/// that many sample arguments, or the error its evaluation ends in. The arity is the value's, not the term's: a call
/// that returns a function has no `lam` of its own.
fn describe(store: &mut TermStore, line: &str, h: Hash) -> String {
    let v = match eval::eval(store, &Env::Empty, h) {
        Ok(v) => v,
        Err(e) => return format!("runtime error: {e:?}"),
    };
    let mut t = eval::readback(store, &v);
    if let Term::Lit(n) = store.resolve(t) {
        return format!("= {n}");
    }
    let shown = syntax::print_bounded(store, t, SHOW_NODES);
    if let Term::Rec(inner) = store.resolve(t) {
        t = *inner;
    }
    let mut arity = 0;
    while let Term::Abs(body) = store.resolve(t) {
        arity += 1;
        t = *body;
    }
    if arity == 0 {
        return format!("a function = {shown}");
    }
    let args: Vec<String> = (1..=arity).map(|i| i.to_string()).collect();
    format!("a function of {arity} argument{} = {shown}, e.g. `({} {})`", if arity == 1 { "" } else { "s" }, line.trim(), args.join(" "))
}

fn main() {
    // `parse_in` and the interpreter recurse once per nesting level: the loop runs on the checking stack
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(repl).unwrap().join().unwrap();
}

fn repl() {
    print_help();
    println!();

    let mut store = TermStore::new();
    let mut jit = JitEngine::new();
    // the table of definitions, and each one's text as typed (for `:env`)
    let mut defs: Vec<(String, Hash)> = Vec::new();
    let mut texts: Vec<String> = Vec::new();

    let stdin = io::stdin();
    loop {
        print!("tatic> ");
        if io::stdout().flush().is_err() {
            break;
        }
        let mut line = String::new();
        match stdin.lock().read_line(&mut line) {
            Ok(0) => {
                println!();
                break; // EOF (Ctrl-D)
            }
            Err(e) => {
                println!("input error: {e}");
                break;
            }
            Ok(_) => {}
        }
        let line = line.trim();
        if line.is_empty() {
            continue;
        }

        match line {
            ":quit" | ":q" => break,
            ":help" | ":h" => {
                print_help();
                continue;
            }
            ":env" => {
                if defs.is_empty() {
                    println!("(no definitions yet)");
                }
                for ((name, _), text) in defs.iter().zip(&texts) {
                    println!(":let {name} {text}");
                }
                continue;
            }
            _ => {}
        }

        if let Some(def) = let_command(line) {
            match def.and_then(|(name, expr)| define(&mut store, &mut defs, &mut texts, &name, &expr)) {
                Ok(answer) | Err(answer) => println!("{answer}"),
            }
            continue;
        }

        let h = match syntax::parse_in(&mut store, line, &defs) {
            Ok(h) => h,
            Err(e) => {
                println!("parse error: {e}");
                continue;
            }
        };

        match jit.apply(&store, h, &[]) {
            Ok(n) => println!(
                "= {n}  (kernel-checked equivalence proof: {})",
                if jit.is_kernel_verified(h, 0) { "yes -- covers every input" } else { "no" }
            ),
            // not a plain integer: most likely a function value, else an error the interpreter names
            Err(EvalError::TypeError) => println!("({})", describe(&mut store, line, h)),
            Err(e) => println!("runtime error: {e:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FACT: &str = "(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))";

    fn pair(n: &str, e: &str) -> (String, String) {
        (n.to_string(), e.to_string())
    }

    #[test]
    fn let_command_takes_a_name_and_an_expression() {
        assert_eq!(let_command(":let x 5"), Some(Ok(pair("x", "5"))));
        assert_eq!(let_command(":let inc (lam (y) (add y 1))"), Some(Ok(pair("inc", "(lam (y) (add y 1))"))));
    }

    #[test]
    fn let_command_rejects_a_bad_name_or_a_missing_expression() {
        for line in [":let add 5", ":let 1x 5", ":let x", ":let"] {
            assert!(matches!(let_command(line), Some(Err(_))), "{line}");
        }
    }

    #[test]
    fn other_lines_are_not_definitions() {
        assert_eq!(let_command("(add 1 2)"), None);
        assert_eq!(let_command(":letx 5"), None);
    }

    /// A session: the store and the table, with `define` and a line's value.
    #[derive(Default)]
    struct Session {
        store: TermStore,
        defs: Vec<(String, Hash)>,
        texts: Vec<String>,
    }

    impl Session {
        fn define(&mut self, name: &str, expr: &str) -> Result<String, String> {
            define(&mut self.store, &mut self.defs, &mut self.texts, name, expr)
        }

        fn read(&mut self, line: &str) -> Hash {
            syntax::parse_in(&mut self.store, line, &self.defs).unwrap_or_else(|e| panic!("{line}: {e}"))
        }

        fn value(&mut self, line: &str) -> i64 {
            let h = self.read(line);
            eval::apply_term(&self.store, h, &[]).unwrap()
        }

        fn describe(&mut self, line: &str) -> String {
            let h = self.read(line);
            describe(&mut self.store, line, h)
        }
    }

    fn ok(s: &str) -> Result<String, String> {
        Ok(s.to_string())
    }

    fn err(s: &str) -> Result<String, String> {
        Err(s.to_string())
    }

    #[test]
    fn a_definition_is_evaluated_once_and_answers_its_value() {
        let mut s = Session::default();
        assert_eq!(s.define("fact", FACT), ok("defined `fact` = (rec v0 (v1) (if (le v1 1) 1 (mul v1 (v0 (sub v1 1)))))"));
        assert_eq!(s.define("big", "(fact 12)"), ok("defined `big` = 479001600"));
        let lit = s.store.lit(479001600);
        assert_eq!(s.defs.last().unwrap().1, lit);
    }

    #[test]
    fn a_failing_definition_is_refused_where_it_is_defined() {
        let mut s = Session::default();
        assert_eq!(s.define("bad", "(mod 1 0)"), err("runtime error in the definition: DivisionError"));
        assert!(s.defs.is_empty() && s.texts.is_empty());
        let seven = s.store.lit(7);
        assert_eq!(s.read("7"), seven);
    }

    #[test]
    fn redefinition_reads_and_keeps_earlier_values() {
        let mut s = Session::default();
        s.define("x", "5").unwrap();
        s.define("y", "(add x 1)").unwrap();
        s.define("x", "(add x 1)").unwrap();
        assert_eq!((s.value("x"), s.value("y")), (6, 6));
        assert_eq!(s.texts, ["5", "(add x 1)", "(add x 1)"]);
    }

    #[test]
    fn a_definition_used_at_two_types_is_proved() {
        let mut s = Session::default();
        s.define("id", "(lam (x) x)").unwrap();
        let h = s.read("((id (lam (y) (add y 1))) (id 5))");
        let mut jit = JitEngine::new();
        assert_eq!(jit.apply(&s.store, h, &[]), Ok(6));
        assert!(jit.is_kernel_verified(h, 0), "a let of `id` is typed at one type and loses this proof");
    }

    #[test]
    fn a_call_returning_a_closure_is_a_function_value() {
        let mut s = Session::default();
        s.define("adder", "(lam (a) (lam (b) (add a b)))").unwrap();
        assert_eq!(s.define("add5", "(adder 5)"), ok("defined `add5` = (lam (v0) (add 5 v0))"));
        assert_eq!(syntax::print(&s.store, s.defs.last().unwrap().1), "(lam (v0) (add 5 v0))");
    }

    #[test]
    fn a_function_over_the_display_budget_is_shown_cut_but_stored_whole() {
        let mut s = Session::default();
        let src = format!("(lam (x) {}x{})", "(add 1 ".repeat(30), ")".repeat(30));
        // SHOW_NODES is 40: the lam, then 19 adds of 2 nodes, then the 20th add's node
        let want = format!("defined `big` = (lam (v0) {}(add ... ...){})", "(add 1 ".repeat(19), ")".repeat(19));
        assert_eq!(s.define("big", &src), Ok(want));
        let whole = syntax::print(&s.store, s.defs.last().unwrap().1);
        assert!(!whole.contains(syntax::CUT) && whole.matches("(add 1 ").count() == 30, "the row is the whole value");
        let want = format!("a function of 1 argument = (lam (v0) {}(add ... ...){}), e.g. `(big 1)`", "(add 1 ".repeat(19), ")".repeat(19));
        assert_eq!(s.describe("big"), want);
    }

    #[test]
    fn definition_errors_have_offsets_in_the_expression() {
        let mut s = Session::default();
        s.define("x", "5").unwrap();
        assert_eq!(s.define("z", "(add x y)"), err("parse error in the expression: unbound variable `y` (at byte 7)"));
        assert_eq!(s.define("z", "(add 1)"), err("parse error in the expression: `add` takes two arguments (at byte 0)"));
        assert_eq!(s.define("z", "1 2"), err("parse error in the expression: text after the end of the term (at byte 2)"));
        assert_eq!((s.defs.len(), s.texts.len()), (1, 1), "a refused definition leaves the table as it was");
    }

    #[test]
    fn describe_gives_the_values_arity() {
        let mut s = Session::default();
        s.define("adder", "(lam (a) (lam (b) (add a b)))").unwrap();
        let rows = [
            ("(lam (x y) (add x y))", "a function of 2 arguments = (lam (v0 v1) (add v0 v1)), e.g. `((lam (x y) (add x y)) 1 2)`"),
            // the term has no `lam`; the value has one
            ("(adder 5)", "a function of 1 argument = (lam (v0) (add 5 v0)), e.g. `((adder 5) 1)`"),
            ("(rec f (n) n)", "a function of 1 argument = (rec v0 (v1) v1), e.g. `((rec f (n) n) 1)`"),
            ("(rec f () f)", "a function = (rec v0 () v0)"),
            ("(add (lam (x) x) 1)", "runtime error: TypeError"),
        ];
        for (line, want) in rows {
            let got = s.describe(line);
            assert_eq!(got, want, "{line}");
            if let Some((_, example)) = got.split_once('`') {
                s.read(example.trim_end_matches('`'));
            }
        }
    }
}
