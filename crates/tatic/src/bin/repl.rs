//! An interactive read-eval-print loop for tatic: reads each line with `syntax::parse`, evaluates it through the JIT
//! (`jit::JitEngine`, which falls back to the interpreter as it always does), and reports the result and whether it
//! got a kernel-checked equivalence proof.
//!
//! `:let NAME EXPR` defines `NAME` for later lines. The reader has no scope that outlives one `parse` call, so every
//! later line is read inside one `(let (NAME EXPR) ..)` per definition so far: terms are small and content-addressed,
//! so a prefix read again costs a little reading and no storage. A name defined twice shadows the earlier one.
//!
//! Type `:help` for commands, `:quit` (or Ctrl-D) to exit.

use std::io::{self, BufRead, Write};

use tatic::jit::JitEngine;
use tatic::lang::eval::EvalError;
use tatic::lang::syntax;
use tatic::lang::term::{Hash, TermStore};

fn print_help() {
    println!("tatic REPL");
    println!("  <term>            read, JIT-compile (or interpret) and evaluate a term");
    println!("  :let NAME EXPR    define NAME for later lines (not recursive: use `rec` for that)");
    println!("  :env              list current definitions");
    println!("  :help             this message");
    println!("  :quit             exit (or Ctrl-D)");
    println!();
    println!("Forms: (lam (x y) body) | (let (x e1) e2) | (rec f (x) body) | (if c t e) | (f a b)");
    println!("       (add a b), and sub mul div mod lt le eq likewise; the grammar is in docs/syntax.md");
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

/// `tail` inside one `(let (NAME EXPR) ..)` per binding, the first outermost (see the module docs).
fn with_bindings(bindings: &[(String, String)], tail: &str) -> String {
    let mut src = String::new();
    for (name, expr) in bindings {
        src.push_str(&format!("(let ({name} {expr}) "));
    }
    src.push_str(tail);
    src.push_str(&")".repeat(bindings.len()));
    src
}

/// The closed term `h` applied to two sample arguments, as text the reader takes, with the names it was typed with.
fn apply_hint(store: &TermStore, h: Hash, names: &syntax::Names) -> String {
    format!("({} 1 2)", syntax::print_named(store, h, names))
}

/// A read error's offset `pos` in `with_bindings(bindings, line)`, as an offset in `line` (the bindings were read
/// before, so the error is in the line; a missing `)` shows at the line's end).
fn typed_pos(bindings: &[(String, String)], line: &str, pos: usize) -> usize {
    let prefix = with_bindings(bindings, "").len() - bindings.len();
    pos.saturating_sub(prefix).min(line.len())
}

fn main() {
    // `parse` and `print` recurse once per nesting level: the loop runs on the checking stack
    std::thread::Builder::new().stack_size(tatic_kernel::CHECK_STACK).spawn(repl).unwrap().join().unwrap();
}

fn repl() {
    print_help();
    println!();

    let mut store = TermStore::new();
    let mut jit = JitEngine::new();
    let mut bindings: Vec<(String, String)> = Vec::new();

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
                if bindings.is_empty() {
                    println!("(no definitions yet)");
                } else {
                    for (name, expr) in &bindings {
                        println!(":let {name} {expr}");
                    }
                }
                continue;
            }
            _ => {}
        }

        if let Some(def) = let_command(line) {
            let (name, expr_src) = match def {
                Ok(def) => def,
                Err(e) => {
                    println!("{e}");
                    continue;
                }
            };
            // The definition must read (inside everything defined so far) before it is kept: a bad one reports its
            // error here and does not poison every later line.
            let probe = with_bindings(&bindings, &expr_src);
            match syntax::parse(&mut store, &probe) {
                Ok(_) => {
                    println!("defined `{name}`");
                    bindings.push((name, expr_src));
                }
                Err(e) => println!("parse error in the expression: {} (at byte {})", e.message, typed_pos(&bindings, &expr_src, e.pos)),
            }
            continue;
        }

        let full_src = with_bindings(&bindings, line);
        let (h, names) = match syntax::parse_named(&mut store, &full_src) {
            Ok(read) => read,
            Err(e) => {
                println!("parse error: {} (at byte {})", e.message, typed_pos(&bindings, line, e.pos));
                continue;
            }
        };

        match jit.apply(&store, h, &[]) {
            Ok(n) => println!(
                "= {n}  (kernel-checked equivalence proof: {})",
                if jit.is_kernel_verified(h) { "yes -- covers every input" } else { "no" }
            ),
            Err(EvalError::TypeError) => {
                // Most likely an unapplied function value (the line reduces to a closure, not an integer): show how
                // to apply it, with its printed form so the arity is visible.
                println!(
                    "(doesn't evaluate to a plain integer -- if this defines a function, apply it to arguments, e.g. `{}`)",
                    apply_hint(&store, h, &names)
                );
            }
            Err(e) => println!("runtime error: {e:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

    #[test]
    fn bindings_nest_as_lets_in_order() {
        let bindings = [pair("x", "5"), pair("y", "(add x 1)")];
        assert_eq!(with_bindings(&bindings, "(mul y 2)"), "(let (x 5) (let (y (add x 1)) (mul y 2)))");
    }

    #[test]
    fn a_name_defined_twice_shadows() {
        let mut store = TermStore::new();
        let h = syntax::parse(&mut store, &with_bindings(&[pair("x", "5"), pair("x", "(add x 1)")], "x")).unwrap();
        assert_eq!(tatic::lang::eval::apply_term(&store, h, &[]).unwrap(), 6);
    }

    #[test]
    fn apply_hint_reads_back_and_keeps_the_typed_names() {
        for src in ["(lam (x y) (add x y))", "(rec f (n) n)", "(if 1 (lam (x) x) (lam (x) x))", "(let (inc (lam (y) (add y 1))) inc)"] {
            let mut store = TermStore::new();
            let (h, names) = syntax::parse_named(&mut store, src).unwrap();
            let hint = apply_hint(&store, h, &names);
            assert_eq!(hint, format!("({src} 1 2)"));
            assert!(syntax::parse(&mut store, &hint).is_ok(), "{hint}");
        }
    }

    #[test]
    fn error_offsets_are_in_the_typed_line() {
        let bindings = [pair("x", "5")];
        let mut store = TermStore::new();
        for (line, want) in [("(add x y)", 7), ("(add 1", 0), ("(add 1 2", 8)] {
            let e = syntax::parse(&mut store, &with_bindings(&bindings, line)).unwrap_err();
            assert_eq!(typed_pos(&bindings, line, e.pos), want, "{line}: {e}");
        }
    }
}
