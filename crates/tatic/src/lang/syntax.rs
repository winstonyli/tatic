//! The source text of `term.rs`'s terms: a prefix spelling of the core forms, read by the exact inverse of its
//! printer. Each form interns straight into the `TermStore` (no separate AST), names resolve to De Bruijn indices
//! through a scope stack (with [`parse_in`], a name no binder has resolves to a row of a table of definitions), and
//! binder names travel beside the term as [`Names`]. The grammar, the reserved words and
//! the round-trip law are in `docs/syntax.md`.

/// A read failure, with the byte offset of the offending token.
#[derive(Debug, Clone)]
pub struct ParseError {
    pub message: String,
    pub pos: usize,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} (at byte {})", self.message, self.pos)
    }
}

impl std::error::Error for ParseError {}

use crate::lang::term::{Hash, PrimOp, Term, TermStore};

/// Binder names kept beside a term, one per binder occurrence in term order (an `App`'s function before its argument,
/// an `Abs`'s binder before its body, a `Rec`'s self name before its body). Hash-consing ignores names, so they cannot
/// live in the term or in a table keyed by hash.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Names(pub Vec<String>);

const KEYWORDS: [&str; 4] = ["lam", "rec", "if", "let"];

fn op_named(s: &str) -> Option<PrimOp> {
    PrimOp::ALL.into_iter().find(|op| op.name() == s)
}

fn is_reserved(s: &str) -> bool {
    KEYWORDS.contains(&s) || op_named(s).is_some()
}

/// `[A-Za-z_][A-Za-z0-9_]*`, reserved or not.
fn is_word(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && !b[0].is_ascii_digit() && b.iter().all(|c| c.is_ascii_alphanumeric() || *c == b'_')
}

/// Whether `s` can name a binder: `[A-Za-z_][A-Za-z0-9_]*` and not a reserved word.
pub fn is_name(s: &str) -> bool {
    is_word(s) && !is_reserved(s)
}

// --- reader ----------------------------------------------------------------------------------------------------------

/// What stands at the cursor once whitespace is skipped. An atom is every byte up to the next delimiter (one of the
/// four whitespace bytes or a parenthesis), so its span starts and ends on a char boundary.
enum Tok<'a> {
    Open,
    Close,
    Atom(&'a str),
    End,
}

struct Reader<'a, 's> {
    store: &'s mut TermStore,
    src: &'a str,
    pos: usize,
    /// Binders in scope, the innermost last (`Var(0)`).
    scope: Vec<&'a str>,
    /// Binder names read so far, in term order.
    names: Vec<String>,
    /// Definitions a name resolves to when no binder in scope has it.
    defs: &'s Defs,
}

fn is_delimiter(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')')
}

impl<'a> Reader<'a, '_> {
    fn err<T>(&self, pos: usize, message: impl Into<String>) -> Result<T, ParseError> {
        Err(ParseError { message: message.into(), pos })
    }

    /// Skips whitespace and returns the token there with its byte offset, without consuming it.
    fn peek(&mut self) -> (Tok<'a>, usize) {
        let src: &'a str = self.src;
        let b = src.as_bytes();
        while self.pos < b.len() && matches!(b[self.pos], b' ' | b'\t' | b'\n' | b'\r') {
            self.pos += 1;
        }
        let at = self.pos;
        let tok = match b.get(at) {
            None => Tok::End,
            Some(b'(') => Tok::Open,
            Some(b')') => Tok::Close,
            Some(_) => {
                let end = (at..b.len()).find(|&i| is_delimiter(b[i])).unwrap_or(b.len());
                Tok::Atom(&src[at..end])
            }
        };
        (tok, at)
    }

    fn next(&mut self) -> (Tok<'a>, usize) {
        let (tok, at) = self.peek();
        self.pos = match tok {
            Tok::End => at,
            Tok::Open | Tok::Close => at + 1,
            Tok::Atom(a) => at + a.len(),
        };
        (tok, at)
    }

    fn open(&mut self) -> Result<(), ParseError> {
        match self.next() {
            (Tok::Open, _) => Ok(()),
            (_, at) => self.err(at, "expected `(`"),
        }
    }

    /// The `)` of the form opened at `open`: a surplus part is an arity error, reported at that opening parenthesis.
    fn close(&mut self, form: &str, open: usize) -> Result<(), ParseError> {
        match self.next() {
            (Tok::Close, _) => Ok(()),
            (Tok::End, at) => self.err(at, format!("expected `)` to close `{form}`, found the end of the text")),
            _ => self.err(open, format!("too many parts in `{form}`")),
        }
    }

    /// A binder's name: pushed on the scope and recorded.
    fn binder(&mut self) -> Result<(), ParseError> {
        match self.next() {
            (Tok::Atom(a), _) if is_name(a) => {
                self.scope.push(a);
                self.names.push(a.to_string());
                Ok(())
            }
            (Tok::Atom(a), at) if is_reserved(a) => self.err(at, format!("reserved word `{a}` cannot name a binder")),
            (_, at) => self.err(at, "expected a binder name"),
        }
    }

    /// `(` NAME* `)`: binds each name and returns how many.
    fn params(&mut self) -> Result<usize, ParseError> {
        self.open()?;
        let mut k = 0;
        while !matches!(self.peek().0, Tok::Close) {
            self.binder()?;
            k += 1;
        }
        self.pos += 1;
        Ok(k)
    }

    fn atom(&mut self, a: &str, at: usize) -> Result<Hash, ParseError> {
        if is_word(a) {
            if is_reserved(a) {
                return self.err(at, format!("reserved word `{a}` is not a term (an operator takes two arguments in parentheses)"));
            }
            if let Some(i) = self.scope.iter().rposition(|s| *s == a) {
                return Ok(self.store.var((self.scope.len() - 1 - i) as u32));
            }
            return match self.defs.iter().rev().find(|(n, _)| n == a) {
                Some((_, h)) => Ok(*h),
                None => self.err(at, format!("unbound variable `{a}`")),
            };
        }
        let digits = a.strip_prefix('-').unwrap_or(a);
        match a.parse::<i64>() {
            Ok(n) if !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()) => Ok(self.store.lit(n)),
            _ => self.err(at, format!("bad atom `{a}`")),
        }
    }

    fn term(&mut self) -> Result<Hash, ParseError> {
        match self.next() {
            (Tok::Atom(a), at) => self.atom(a, at),
            (Tok::Open, at) => self.form(at),
            (Tok::Close, at) => self.err(at, "expected a term, found `)`"),
            (Tok::End, at) => self.err(at, "expected a term, found the end of the text"),
        }
    }

    /// The inside of a parenthesis opened at `at`, through its `)`.
    fn form(&mut self, at: usize) -> Result<Hash, ParseError> {
        let head = match self.peek() {
            (Tok::Close, _) => return self.err(at, "empty form `()`"),
            (Tok::Atom(a), _) => a,
            _ => "",
        };
        match head {
            "lam" => {
                self.next();
                let depth = self.scope.len();
                let k = self.params()?;
                let mut h = self.term()?;
                self.scope.truncate(depth);
                for _ in 0..k {
                    h = self.store.abs(h);
                }
                self.close("lam", at)?;
                Ok(h)
            }
            "rec" => {
                self.next();
                let depth = self.scope.len();
                self.binder()?;
                let k = self.params()?;
                let mut h = self.term()?;
                self.scope.truncate(depth);
                for _ in 0..k {
                    h = self.store.abs(h);
                }
                self.close("rec", at)?;
                Ok(self.store.rec(h))
            }
            "if" => {
                self.next();
                let c = self.term()?;
                let t = self.term()?;
                let e = self.term()?;
                self.close("if", at)?;
                Ok(self.store.if_(c, t, e))
            }
            "let" => {
                self.next();
                let binding = self.peek().1;
                self.open()?;
                // The binder is recorded first but enters the scope only for the body: it is not in scope in its value.
                self.binder()?;
                let name = self.scope.pop().expect("binder pushed it");
                // Term order is the binder, the body, then the value, and the text has the value first: its names are
                // gathered apart and appended after the body's.
                let before = std::mem::take(&mut self.names);
                let v = self.term()?;
                self.close("let binding", binding)?;
                let value_names = std::mem::replace(&mut self.names, before);
                self.scope.push(name);
                let b = self.term()?;
                self.scope.pop();
                self.close("let", at)?;
                self.names.extend(value_names);
                let lam = self.store.abs(b);
                Ok(self.store.app(lam, v))
            }
            _ => match op_named(head) {
                Some(op) => {
                    self.next();
                    let arity = format!("`{head}` takes two arguments");
                    if matches!(self.peek().0, Tok::Close) {
                        return self.err(at, arity);
                    }
                    let a = self.term()?;
                    if matches!(self.peek().0, Tok::Close) {
                        return self.err(at, arity);
                    }
                    let b = self.term()?;
                    self.close(head, at)?;
                    Ok(self.store.prim(op, a, b))
                }
                None => {
                    let mut h = self.term()?;
                    if matches!(self.peek().0, Tok::Close) {
                        return self.err(at, "an application needs an argument");
                    }
                    loop {
                        match self.peek() {
                            (Tok::Close, _) => break,
                            (Tok::End, end) => return self.err(end, "expected `)` to close an application, found the end of the text"),
                            _ => {
                                let arg = self.term()?;
                                h = self.store.app(h, arg);
                            }
                        }
                    }
                    self.pos += 1;
                    Ok(h)
                }
            },
        }
    }
}

/// Reads `src` as a closed term, with its binder names. An error's `pos` is the offending token's byte offset; for
/// a surplus part, an empty form, or a missing operand of an operator or application it is the form's opening parenthesis. Recurses once per nesting level, so the caller supplies the stack.
pub fn parse_named(store: &mut TermStore, src: &str) -> Result<(Hash, Names), ParseError> {
    read(store, src, &[])
}

fn read(store: &mut TermStore, src: &str, defs: &Defs) -> Result<(Hash, Names), ParseError> {
    let mut r = Reader { store, src, pos: 0, scope: Vec::new(), names: Vec::new(), defs };
    let h = r.term()?;
    match r.peek() {
        (Tok::End, _) => Ok((h, Names(r.names))),
        (_, at) => r.err(at, "text after the end of the term"),
    }
}

/// A table of definitions: each name with a closed value term (a literal, a `lam` or a `rec`). A later row shadows an
/// earlier one of the same name.
pub type Defs = [(String, Hash)];

/// Reads `src` as `parse` does, with `defs` in reach: a name no binder in scope has resolves to its row's term, put in
/// directly. The rows' hashes must be closed terms interned in `store`. No `Names` come back: a definition's own
/// binders have no entry, so names would not line up with the term's binders.
pub fn parse_in(store: &mut TermStore, src: &str, defs: &Defs) -> Result<Hash, ParseError> {
    read(store, src, defs).map(|p| p.0)
}

/// Reads `src` as a closed term.
pub fn parse(store: &mut TermStore, src: &str) -> Result<Hash, ParseError> {
    parse_named(store, src).map(|p| p.0)
}

// --- printer ---------------------------------------------------------------------------------------------------------

struct Printer<'s> {
    store: &'s TermStore,
    names: &'s [String],
    /// The next entry of `names` to take.
    cursor: usize,
    /// The printed names of the binders in scope, the innermost last.
    scope: Vec<String>,
    /// How many more nodes may be printed; a node met with none left prints as [`CUT`].
    budget: usize,
}

/// What a node cut by a budget prints as. Not source text (an atom is an integer or a NAME), so cut output never
/// reads back as a term.
pub const CUT: &str = "...";

impl Printer<'_> {
    /// Binds the next binder: its given name when that is a NAME no enclosing binder printed, else the first of
    /// `v{depth}`, `v{depth}_1`, .. that is free in the same sense.
    fn bind(&mut self) {
        let given = self.names.get(self.cursor);
        self.cursor += 1;
        let free = |scope: &[String], n: &str| is_name(n) && !scope.iter().any(|s| s == n);
        let name = match given {
            Some(n) if free(&self.scope, n) => n.clone(),
            _ => {
                let depth = self.scope.len();
                let mut name = format!("v{depth}");
                let mut k = 0;
                while !free(&self.scope, &name) {
                    k += 1;
                    name = format!("v{depth}_{k}");
                }
                name
            }
        };
        self.scope.push(name);
    }

    /// Binds the `Abs` chain at `h`, writes its names separated by spaces, and returns the chain's body.
    fn params(&mut self, mut h: Hash, out: &mut String) -> Hash {
        let store = self.store;
        let mut first = true;
        while let Term::Abs(body) = store.resolve(h) {
            self.bind();
            if !first {
                out.push(' ');
            }
            first = false;
            out.push_str(self.scope.last().expect("just bound"));
            h = *body;
        }
        h
    }

    fn term(&mut self, h: Hash, out: &mut String) {
        let store = self.store;
        // a cut node skips its binders' names, so names after a cut may differ from an uncut print's
        if self.budget == 0 {
            out.push_str(CUT);
            return;
        }
        self.budget -= 1;
        match store.resolve(h) {
            Term::Var(i) => {
                let k = self.scope.len().checked_sub(1 + *i as usize).unwrap_or_else(|| panic!("print: free variable {i}"));
                out.push_str(&self.scope[k]);
            }
            Term::Lit(n) => out.push_str(&n.to_string()),
            Term::Prim(op, a, b) => {
                out.push('(');
                out.push_str(op.name());
                out.push(' ');
                self.term(*a, out);
                out.push(' ');
                self.term(*b, out);
                out.push(')');
            }
            Term::If(c, t, e) => {
                out.push_str("(if ");
                self.term(*c, out);
                out.push(' ');
                self.term(*t, out);
                out.push(' ');
                self.term(*e, out);
                out.push(')');
            }
            Term::Abs(_) => {
                let depth = self.scope.len();
                out.push_str("(lam (");
                let body = self.params(h, out);
                out.push_str(") ");
                self.term(body, out);
                out.push(')');
                self.scope.truncate(depth);
            }
            Term::Rec(inner) => {
                let depth = self.scope.len();
                self.bind();
                out.push_str("(rec ");
                out.push_str(&self.scope[depth]);
                out.push_str(" (");
                let body = self.params(*inner, out);
                out.push_str(") ");
                self.term(body, out);
                out.push(')');
                self.scope.truncate(depth);
            }
            Term::App(f, v) => match store.resolve(*f) {
                // A redex prints as a `let`. Names come in term order (the binder, the body, the value), so the body is
                // printed first and placed after the value: one copy of the body's text per `let`, so a chain of
                // lets nested in bodies costs the square of its depth (chains are short: a REPL session's definitions).
                Term::Abs(b) => {
                    self.bind();
                    let mut body = String::new();
                    self.term(*b, &mut body);
                    let name = self.scope.pop().expect("just bound");
                    out.push_str("(let (");
                    out.push_str(&name);
                    out.push(' ');
                    self.term(*v, out);
                    out.push_str(") ");
                    out.push_str(&body);
                    out.push(')');
                }
                // Any other application flattens its left spine, which stops at a redex.
                _ => {
                    let mut args = vec![*v];
                    let mut head = *f;
                    while let Term::App(g, a) = store.resolve(head) {
                        if matches!(store.resolve(*g), Term::Abs(_)) {
                            break;
                        }
                        args.push(*a);
                        head = *g;
                    }
                    out.push('(');
                    self.term(head, out);
                    for a in args.into_iter().rev() {
                        out.push(' ');
                        self.term(a, out);
                    }
                    out.push(')');
                }
            },
        }
    }
}

/// Prints the closed term `h` with `names`, one per binder in term order (see [`Names`]); a name that is missing,
/// reserved, not a NAME or already in scope is replaced, so the text always reads back to `h`. Panics on a free `Var`.
/// Recurses once per nesting level, so the caller supplies the stack.
pub fn print_named(store: &TermStore, h: Hash, names: &Names) -> String {
    render(store, h, names, usize::MAX)
}

/// Prints the closed term `h` with fallback names, at most `max_nodes` nodes of it (each term node, in print order,
/// costs one); the rest prints as [`CUT`]. A term within the budget prints exactly as [`print`] does. Same stack
/// contract as [`print_named`].
pub fn print_bounded(store: &TermStore, h: Hash, max_nodes: usize) -> String {
    render(store, h, &Names::default(), max_nodes)
}

fn render(store: &TermStore, h: Hash, names: &Names, budget: usize) -> String {
    let mut out = String::new();
    Printer { store, names: &names.0, cursor: 0, scope: Vec::new(), budget }.term(h, &mut out);
    out
}

/// Prints the closed term `h` with fallback names.
pub fn print(store: &TermStore, h: Hash) -> String {
    print_named(store, h, &Names::default())
}

#[cfg(test)]
mod tests;
