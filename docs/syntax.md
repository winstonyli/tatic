# Source text

The source text is a prefix spelling of the core term (`crates/tatic/src/lang/term.rs`): one form per term
constructor, operators named by their machine row, binders named. The reader is the exact inverse of the printer, so
the text carries nothing the term does not. This file is the one home of the grammar, the reserved words and the
round-trip law; `crates/tatic/src/lang/syntax.rs` implements them.

```rust
use tatic::lang::{syntax, term::TermStore};

let mut store = TermStore::new();
let fact = syntax::parse(&mut store, "(rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))")?;
```

## Grammar

```text
text   := ws term ws EOF
term   := atom | "(" ws form ws ")"
atom   := INT | NAME
form   := "lam" ws params ws term                 -- Abs chain, one Abs per param
        | "rec" ws NAME ws params ws term         -- Rec over an Abs chain
        | "if" ws term ws term ws term
        | "let" ws "(" ws NAME ws term ws ")" ws term   -- App(Abs body, value)
        | OP ws term ws term                      -- Prim, always two arguments
        | term (ws term)+                         -- application, left-nested, any head term
params := "(" ws (NAME (ws NAME)*)? ws ")"       -- zero or more; (lam () b) reads as b
NAME   := [A-Za-z_][A-Za-z0-9_]*, not reserved
INT    := "-"? [0-9]+, in i64 range
ws     := (" " | "\t" | "\n" | "\r")*            -- required only between two adjacent atoms
```

- **Delimiters** are the four `ws` bytes and the two parentheses, so `(f(g x))` reads. Every other byte belongs to an
  atom. An atom that is a NAME is a variable; else an atom of an optional `-` and digits is a literal; else it is the
  error "bad atom" (`+5`, `;`, non-ASCII, `-5x`, a literal out of range).
- **Reserved words**: `lam`, `rec`, `if`, `let`, and every operator name (`PrimOp::name`: today `add sub mul div mod lt
  le eq lt_u shl shr_u or and xor`). The reader asks `PrimOp::named`, so a new Word row is an operator with no edit to the reader.
  `lam` is the one spelling of the lambda keyword. A reserved word as a binder or as a bare atom is an error.
- **Arity**: an operator head takes exactly two arguments, and a bare operator is an error; write
  `(lam (y) (add x y))` for a partly applied one. `(x)` and `()` are errors. Negation is `(sub 0 e)`.
- **Table**: `parse_in` reads with a table of definitions: a NAME no binder in scope has resolves to its row's
  term, put in directly. `parse` has no table, so there such a name is an unbound variable.
- **Scope**: `(rec f (p1 .. pk) body)` binds `f`, then `p1 .. pk`, so `pk` is `Var 0` and `f` is `Var k` in `body`.
  `(let (x v) b)` is the term `App(Abs b, v)`: the term language has no separate `let`, and `x` is not in scope in `v`.
  A named recursive function is a `let` of a `rec`:
  `(let (fact (rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))) (fact 10))`.
- **Errors** are `ParseError { message, pos }`, `pos` being the offending token's byte offset; for a surplus part, an
  empty form, or a missing operand of an operator or application it is the form's opening parenthesis.
- **Depth**: `parse` and `print` recurse once per nesting level and have no depth limit, so a caller that builds a long
  chain supplies the stack (a `tatic_kernel::CHECK_STACK` thread).

## Printer

`print` is deterministic: single spaces, no line breaks, one text per term.

- An application of a lambda (a redex) prints as `(let (x v) b)`.
- Any other application flattens its left spine into `(head a1 .. ak)`. The spine stops at a redex, which prints as a
  `let` in head position: `((let (v0 (lam (v0) v0)) (lam (v1) (v0 (v0 v1)))) 5)`.
- A chain of lambdas prints as one `lam`, and a `rec` takes the chain below it as its parameters.
- `print` is defined on closed terms; a free variable panics.

The reader accepts more than the printer emits (`((lam (x) b) v)` for a `let`, nested `lam`s, any whitespace).

## Names

Binder names live beside the term, never in it: hash-consing ignores names, so one node can stand for occurrences named
differently, and a table keyed by hash could not hold them. `Names` holds one name per binder occurrence in term order:
an application's function before its argument, a lambda's binder before its body, a `rec`'s own name before its body.
A `let` is an application of a lambda, so its binder comes first, then the body's names, then the value's, though the
text shows the value first.

`parse_named` returns the names with the term; `parse` drops them. `print_named` prints with them; `print` is
`print_named` with no names. A name that is missing, reserved, not a NAME or already printed for an enclosing binder
is replaced by the first of `v{depth}`, `v{depth}_1`, `v{depth}_2`, .. that is free in the same sense, so no two names
in scope are alike and the printed text always reads back to the same term.

## Round-trip law

`parse(print(h)) == h` for every closed term `h` (the same content hash, which is stronger than the same value). With
names: for any names `n`, `s = print_named(h, n)` reads back to `h` with names that print `s` again. A table of
definitions (`parse_in`, which resolves a name no binder has to its row's term) cannot change this:
`parse_in(print(h), defs) == h` for every table, since printed text is closed and the scope is tried first.

Two checks hold it:

1. `crates/tatic/tests/syntax_fuzz.rs` generates random closed terms over every constructor, with redexes bare and
   applied, and random names including reserved words, repeats and a non-NAME, and asserts both laws, the first
   also under a hostile table.
2. The table tests in `crates/tatic/src/lang/syntax/tests.rs` pin each rejection with its byte offset, the spellings
   the reader accepts but the printer does not emit, the printer's rows, the fallback names and the name order.

## A finding: nested lets capture

Nesting two `let`s where the inner one's value uses the outer one's binding gives a term that is capturing by the time
`compile.rs` peels the inner lambda on its own, though nothing in the source looks like a capturing closure (the test
`higher_order_let_chain_evaluates_like_the_inlined_sample`). Closure conversion compiles it, and the gate
accepts it (`proven.md`; the model provers that once declined it were deleted in the commit `proof: delete the model provers`).

## REPL

`crates/tatic/src/bin/repl.rs` reads each line, runs it through the JIT (falling back to the interpreter as always)
and reports the value and whether it got a kernel-checked proof. `:let NAME EXPR` adds a row to a table from names to
closed value terms: the expression is evaluated once, where it is defined, and its value is read back into a term
(`eval::readback`: an integer as a literal, a function as its `lam` or `rec` with captured values put in). A later
line is read with `parse_in`, which puts a row's term where its name is used, so a line's term holds only the
definitions it uses. For a user: a definition that fails is refused where it is defined; a definition that is a call
runs once; one definition can be used at several types; a name defined again shadows the earlier row, and earlier
definitions keep the value they had. A line that is a function answers with its value's arity, its value's text and an example call; `:let` answers a function's value text too. The text is printed with a budget of 40 nodes (`syntax::print_bounded`), and what is past it prints as `...`, which is not source text, so a cut value cannot be mistaken for a term.
Building the REPL surfaced two `compile.rs` bugs (a crash
on a named recursive function used as a value, and a non-tail self-call that hardcoded `call $f`); see `compile.rs`'s
tests.
