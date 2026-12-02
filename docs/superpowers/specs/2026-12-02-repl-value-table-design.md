---
status: done
---
# REPL definitions as a value table

## Intent

A REPL definition (`:let NAME EXPR`) becomes a row of a table from names to closed value terms, evaluated once where
it is defined. Today every later line is read inside one `(let (NAME EXPR) ..)` per definition
(`crates/tatic/src/bin/repl.rs#with_bindings`), which costs three helpers that exist only to hide that wrapper
(`with_bindings`, `one_term`, `typed_error`), reads every definition again on every line, and gives the session three
defects measured or read below. The why: the REPL is the one place a person meets the JIT's proofs line by line, and
a line's verdict should depend on the line and what it uses, not on everything defined before it.

## Goals, non-goals

- Goals: delete the wrapper and its helpers; a definition is evaluated once; a bad definition is refused where it is
  defined; a line's term holds only the definitions it uses; the reader's round-trip law is unchanged.
- Non-goals: a module system or definitions in source files (the table is the REPL's); printing a term with
  definition names folded back in (two names can share a hash, so it is not an inverse); a step budget for a
  definition that diverges (PARKED.md, "A step budget for the JIT's evaluation of its own sample inputs", is the
  same missing guard).
- Anti-goal: a second reader. The table is one parameter of the existing one.

## Approaches

Decided 2026-12-02 (y1), after the survey and probe recorded in
`docs/superpowers/spikes/2026-12-02-x2-value-table-probe.patch` (runs `2026-12-02-x2-probe`, `2026-12-02-x2-probe-values`).

- y1 **Value table** (picked; no surveyed REPL does it this way): below.
- y2 **Scope parameter**: reader and printer take the names in scope and the REPL builds the `let` chain from
  hashes. Keeps today's semantics exactly, and so keeps the three defects; the printer stops being closed-terms-only.
- y3 **Keep text wrapping**, with the line-shape check moved into `syntax.rs`. Keeps the helpers and the defects.
- Plain inlining of unevaluated definitions (the first form of y1) lost to the value table: a definition that is a
  call would run once per use, and an unused failing definition would never fail.

What the probe found, eleven sessions read as lets, inlined and valued (every form gave the same value where it gave
one, in the interpreter and the JIT):

| Finding | lets | value table |
|---|---|---|
| One definition used at two types (`id` on a function and on 5) | ill-typed, interpreted, no proof | compiled, proved |
| An unused failing definition, line `7` | every later line fails (DivByZero) | refused at its `:let` |
| `big = (fact 12)`, line `(add big big)` | 24 tree nodes | 3 (the value 479001600) |
| Doubling chain of depth 10 (tree / distinct nodes) | 109 / 31 | 10236 / 35 |

Read from the code, not run: a `let`'s value is typed at one type (`crates/tatic/src/verify/typing.rs`); the JIT's
cache is keyed by the root hash (`crates/tatic/src/jit.rs`), so under lets any new definition changes the key of an
otherwise identical line; the JIT's back end walks the tree behind a cap of 16384 tree nodes
(`crates/tatic/src/jit/compile.rs#try_compile`), past which a line is interpreted, so a doubling chain loses the
JIT at about depth 11 under the table where the let form would keep it.

## Design

Searched: removed `with_bindings`, `one_term`, `typed_error`, `apply_hint` and the REPL's use of `Names` and
`print_named` (the hint counts the value's parameters, below); tried and rejected: a table of names to unevaluated terms (above), refusing a
call that returns a closure (a special case: read-back covers every value), memoizing the interpreter by hash (leaves
the cap, the error order and the wrapper), names spliced into `Names` at each use (tree-sized on every read).

### The table

`pub type Defs = [(String, Hash)]`, in `crates/tatic/src/lang/syntax.rs`: each hash a closed value term (a literal, a
`lam` or a `rec`) interned in the store the reader is given. A later row shadows an earlier one of the same name.

### Reader

`pub fn parse_in(store: &mut TermStore, src: &str, defs: &Defs) -> Result<Hash, ParseError>`. A NAME atom resolves
against the scope first (innermost binder), then against `defs` (last row of that name), and is the term's hash put
in directly; else "unbound variable". `parse_named(store, src)` and `parse(store, src)` keep their signatures and read
with an empty table. `parse_in` returns no `Names`: an inlined definition's binders have no entry, so names would not
line up with the term's binders. `Names`, `parse_named` and `print_named` stay (decided 2026-12-02, b1): they are the
text half of the round-trip law, held by the fuzz, though no caller outside tests is left once the REPL stops using them.

The round-trip law is untouched: printed text is closed, every name in it is a binder it printed, and the scope is
tried first, so `parse_in(print(h), defs) == h` for every table. The fuzz gains that assertion with a hostile table
(rows named `v0`, `v1`, `x`).

### Read-back

`pub fn readback(store: &mut TermStore, v: &Value) -> Hash`, in `crates/tatic/src/lang/eval.rs` beside `Value`: an
`Int` is its literal; a `Closure(env, body)` is `Abs` of `body` with each variable past its own binders replaced by
the read-back of the environment's value at that index, and a `Rec(env, inner)` likewise under `Rec` (index 0 of
`inner` is the function itself and stays). Environment values are closed terms once read back, so the replacement
needs no shifting; one memo is threaded through the whole top-level call (environment values keyed by their
`Env::Cons` cell's `Rc` pointer, `close` by (hash, depth, cell)), so a shared captured value is read back once, not
once per use. The result is a closed value term.

Laws, each a test:
1. `readback(eval(r)) == r` for every closed value term `r` (a `lam` or `rec` evaluates to a closure over the empty
   environment, which reads back as itself).
2. For a closed term `t` that evaluates to `v`: `readback(v)` is a literal, a `lam` or a `rec`, it is closed, and it
   behaves as `t` does (the same integer; for a function, the same result on sample arguments).
The second is fuzzed on a generator that terminates by construction (`syntax_fuzz.rs`'s emits `rec` freely, and
`((rec f () f) 1)` overflows the stack, which cannot be caught; use no `rec`, or only the counted shape of
`compile_fuzz.rs`), skipping terms that fail to evaluate, with a floor on how many did evaluate; and on a nested-let
chain of closures, n about 40, under a time bound.

### REPL

State: `defs: Vec<(String, Hash)>` (passed to `parse_in` as `&defs`) and `texts: Vec<String>`, the text as typed, one
per row, for `:env`.

- `:let NAME EXPR`: `parse_in(EXPR, defs)`, then `eval::eval`, then `readback`; the row is pushed only if all three
  succeed. A read error or a runtime error is reported there and nothing is defined. It answers ``defined `NAME` =
  479001600`` for an integer and ``defined `NAME` (a function)`` otherwise.
- A line: `parse_in(line, defs)`, then the JIT as today. Error offsets are offsets in the line, with no adjustment.
- A line the JIT answers with a type error is evaluated by the interpreter and its value read back (decided
  2026-12-02, d1). A function answers ``a function of 2 arguments, e.g. `(LINE 1 2)` ``: the count is the value
  term's leading parameters (the `lam` chain, under a `rec` if there is one), the sample arguments are 1 to that
  count, and LINE is the line as typed, trimmed (it read as one term, so the text reads in the same session). A `rec`
  with no parameters answers `a function` with no example. A line whose evaluation fails reports that error.
- `:env` prints `:let NAME EXPR` per row, as typed.

`:let` is one function outside the loop, `define(store, defs, texts, name, expr) -> Result<String, String>` (the
answer or the error), so its tests need no terminal: refusal of a failing definition, redefinition keeping the
earlier value, a definition used at two types, a call that returns a closure, and an error offset in the typed line. The hint is a second such function,
`describe(store, line, h) -> String` (no table: the term is already read), tested on a `lam`, a call returning a closure (arity of the value, not
of the term), a `rec` and a failing line.

What changes for a user, all intended: the hint gives the arity of the line's value, where it printed the line's
term, and a failing line gets its own error, not the hint; a definition's error appears when it is defined, not on every later line; an
unused definition no longer affects a line's verdict or its cache key; a definition can be used at several types; a
definition that is a call runs once. A definition that diverges hangs at its `:let` (today it hangs every later line).
Redefinition is unchanged: earlier definitions keep the value they were defined with.

## End-state fit

| File | Target | Replaces | Deletes |
|---|---|---|---|
| `crates/tatic/src/lang/syntax.rs` | `Defs`, `parse_in`; the reader's atom rule tries the table after the scope | nothing | nothing |
| `crates/tatic/src/lang/eval.rs` | `readback` | nothing | nothing |
| `crates/tatic/src/bin/repl.rs` | the table, `define`, the module doc | reading each line inside lets | `with_bindings`, `one_term`, `typed_error`, `apply_hint`, their tests |
| `crates/tatic/tests/syntax_fuzz.rs` | the hostile-table assertion; the read-back law | nothing | nothing |
| `docs/syntax.md` ("REPL"), `docs/TOUR.md` (a glossary term **Read-back**, citing `eval.rs#readback`) | the value table | the wrapping paragraph | that paragraph |

The REPL item of `docs/superpowers/specs/2026-12-01-prefix-core-text-design.md` (wrapping lines in lets) is superseded
by this doc; that spec is done and stays as written.

No guard: the drift this removes (a second knowledge of the reader's delimiters, in `one_term`) is deleted, not
bounded, and nothing measurable is left to check.

## Left to the builder

The wording of messages; the sample arguments of law 2; test names.
