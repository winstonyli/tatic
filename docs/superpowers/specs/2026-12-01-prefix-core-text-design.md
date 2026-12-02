---
status: active
---

# Prefix core text (v1)

## Intent and why

In the user's words: "i intend tatic to be less of a source language and more of a reasoning backend". The text a
person or tool writes should be a plain spelling of the term the kernel, the JIT and the miners work on, not a language
with its own precedence and sugar to learn, maintain and keep in step with the term. Today's surface syntax
(`crates/tatic/src/lang/syntax.rs`) is an ML-style infix grammar with seven precedence levels and six operators with no
`PrimOp` behind them (`>`, `>=`, `!=`, `!`, `&&`, `||`), and its printer can only round-trip by hash, never by text. This spec replaces it
with one prefix text whose reader is the exact inverse of its printer.

## Goals and non-goals

Goals: one text for the 7 forms of `crates/tatic/src/lang/term.rs#Term` plus the `let` spelling (e1), ops spelled by
`crates/tatic/src/lang/term.rs#PrimOp::name` (f1); the round-trip law, checked; a one-time migration of every source
string, old parser, printer and tests deleted, no shim (`kind: experiment`).

Non-goals: parked, see PARKED.md "Unordered binders and commutative canonical forms"; decided out (2026-12-01): a
shared term type, op identity as the row's meaning, notation as a mined view. church-bv's `op(a, b)` text
(`crates/church-bv/src/rewrite/rules.rs#parse_term`) and the kernel's formats are untouched.

## Approaches

- v1 **Prefix core text** (picked): s-expressions over the core forms, op heads by row name, named binders. The w2
  spike (`docs/superpowers/spikes/2026-12-01-w2-prefix-reader-spike.patch`) read 31 old strings to the same hash in 171
  lines (it read via an s-expression tree; the specified reader descends tokens directly, so its size is unmeasured);
  text was 1.1-2.3x as long, 3-4x where sugar expanded. Trades brevity for a reader with no precedence and a
  printer that is the reader's inverse: the printer emits one spelling per term, and the text carries nothing the term
  does not, so tools and miners emit and diff it without a grammar of their own.
- v2 **Keep ML infix**: no migration, short readable sources. Keeps `op_symbol`, `op_prec`, the precedence parser and
  six sugars; text round-trips only by hash; every new op needs a symbol and a precedence. Lost on concept count.
- v3 **Notation as a mined view** (novel): s-expressions plus names for subterms the kernel mines, as it mines rules.
  The most literal form of goal 2, but it needs a shared term type first and mining could rename text under existing
  tests. Decided out for now (Non-goals); v1's text is what it would later extend.

## Design

Searched: removed `\`, `.`, `=`, every operator token, keywords `then else in`, comments, the .rs half of the guard, the kept hash-against-old-text test (no old parser left to compare to); tried and
rejected: dropping `let` (e1 decided it), ops as pre-bound names (a head's meaning would depend on scope far away), De
Bruijn text (named-binder decision), canonical-spelling and repeated-name rejection (a lenient reader is safe; the law
needs only `read(print(h)) == h`). No new module: `syntax.rs` is replaced in place and the reader descends tokens
directly, a token being a byte span; `ParseError { message, pos }` is unchanged (`pos` the offending token's byte
offset, `Display` "msg (at byte N)").

### Grammar

```text
text   := ws term ws EOF
term   := atom | "(" ws form ws ")"
atom   := INT | NAME
form   := "lam" ws params ws term                 -- Abs chain, one Abs per param
        | "rec" ws NAME ws params ws term         -- Rec over an Abs chain
        | "if" ws term ws term ws term
        | "let" ws "(" ws NAME ws term ws ")" ws term   -- App(Abs body, value)
        | OP ws term ws term                      -- Prim, always saturated (j1)
        | term (ws term)+                         -- application, left-nested, any head term
params := "(" ws (NAME (ws NAME)*)? ws ")"       -- zero or more; `(lam () b)` reads as b
NAME   := [A-Za-z_][A-Za-z0-9_]*, not reserved
INT    := "-"? [0-9]+, in i64 range
ws     := (" " | "\t" | "\n" | "\r")*            -- required only between two adjacent atoms
```

Delimiters are exactly the four `ws` bytes and the two parentheses (so `(f(g x))` reads); every other byte belongs to an
atom. An atom is classified in three steps: a NAME (not reserved) is a variable; else an atom of `-`? digits is a
literal parsed as `i64`; else the one error "bad atom" (this covers `+5`, `;`, non-ASCII, `-5x`, out of range). `(x)` and
`()` are arity errors on the form. Negation is `(sub 0 e)`. `parse` and `print` recurse per nesting level, spawn nothing and have no depth limit: the caller
supplies the stack (see Migration step 2).

Reserved words (`lam` is the one spelling chosen, recorded in `docs/syntax.md`): `lam`, `rec`, `if`, `let`, and every `PrimOp::name` (today `add sub mul div mod lt le eq`; `div` has
no row yet). The op set is read from `PrimOp::ALL`, so a new op reserves its name with no edit here. A reserved word as
a binder or as a bare atom is an error. An op head with other than two arguments, or a bare op, is an arity error (decided 2026-12-01, j1: f1's
"a partly applied `and x` expands to a lambda" is dropped for the exact inverse; write `(lam (y) (add x y))`).

### Printer

Deterministic, single spaces, no line breaks. Node by node:
- An `App` whose function is an `Abs` prints `(let (x v) b)`, `b` being the Abs's body printed as an ordinary term: a
  `lam` only when that body is itself an `Abs` (`App(Abs(Abs c), v)` prints `(let (v0 v) (lam (v1) c))`). `v` prints with
  the outer name stack, then the binder's name (Names, below) is pushed for `b`, so a `Var` in `v` keeps its name (test rows:
  `(lam (v0) (let (v1 v0) v1))`, `(let (v0 5) v0)`).
- Any other `App` flattens its left spine into `(head a1 .. ak)`, stopping at a redex, which prints as a `let`:
  `((let (v0 g) (lam (v1) (v0 (v0 v1)))) 5)`.
- `Abs` chains merge into one `lam`; `Rec` takes the `Abs` chain below it as parameters.
- `print` is defined on closed terms: a free `Var` panics (the old printer's `#i` is deleted).

### let (e1)

`(let (x v) b)` reads as `App(Abs b, v)`; `x` is not in scope in `v` (non-recursive, as today). Only the printer is canonical.
The named recursive function idiom becomes `(let (fact (rec f (n) (if (le n 1) 1 (mul n (f (sub n 1)))))) (fact 10))`.

### Rec

`(rec f (p1 .. pk) body)` pushes `f`, then `p1..pk`, so `pk` is `Var 0` and `f` is `Var k` in `body`, as today.

### Names (m2, decided 2026-12-01)

Binder names live beside the term, never in it: hash-consing ignores names, so one node can stand for occurrences
named differently, and a table keyed by hash cannot hold them. `pub struct Names(Vec<String>)` holds one name per binder
occurrence in term order: an `App`'s function before its argument, an `Abs`'s binder before its body, a `Rec`'s self
name before its body. `parse_named(store, src) -> Result<(Hash, Names), ParseError>` collects them, each read function
returning its node's names joined in term order; `parse` is `parse_named` without the names, so its callers keep
their signature. `print_named(store, h, &Names)` prints with them; `print` is `print_named` with an empty `Names`, so
this paragraph is the only statement of naming. The printer takes names in term order, so a redex takes its binder's name, then `b`'s, then `v`'s, though its `let` text
prints `v` first. A name that is reserved, already in scope, not a NAME or missing (a `Names`
too short) prints as the first of `v{depth}`, `v{depth}_1`, `v{depth}_2`, .. that is not reserved and not among the
enclosing binders' printed names (outer scope only, never later binders, so the text is deterministic), so no two names
in scope are alike and every `Var` resolves to its own binder. Surplus names are ignored.

### Round-trip law and its check

`read(print(h)) == h` for every closed `h`, and `print` is deterministic; the reader may accept more spellings. With
names, `parse_named` then `print_named` returns `s` for every `s` the printer could emit (no shadowing, canonical
spelling).

Checks (the first is the one small runnable check left behind):
1. `crates/tatic/tests/syntax_fuzz.rs#syntax_round_trips_random_terms` keeps its generator (closed terms only), plus
   arms for a direct `App(Abs b, v)` (`v` generated at `scope`, `b` at `scope+1`) and a redex applied to a further
   argument, and asserts read of print is the same hash; and with random names (NAME plus reserved words, shadowing included), `s = print_named(h, n)`, `(h2, n2) = parse_named(s)`, `h2 == h` and `print_named(h2, &n2) == s` (printed names never collide in scope, so `n2` is the printed names).
2. A table test in `syntax/tests.rs`: rejections (reserved word as name, bad atom, `(add x)`, bare `add`, unbound
   name, trailing input, `+5`, `-`, `--5`, `1_000`, `-5x`, i64::MIN minus one); accepted non-printer spellings (`((lam (x) b) v)`,
   `(f(g x))`, mixed whitespace); the fallback (`["v1"]` with a missing second name, `["a","a","v1"]`, a reserved name at depth 2 with `v2` in scope); hand-computed indices for `(lam (x x) x)` (`Var 0`), `(lam (x) (lam (x) x))`,
   `((let (v0 v) (lam (v1) c)) w)`, and the i64::MIN literal as a bare atom and as an argument (sign read with the digits).

## Migration

Commits: reader swap, corpus migration, `expand_shorthand`, REPL, test rewrite, `docs/TOUR.md` and the `README.md`
`syntax.rs` row land as one commit (fuzz and corpus tests pass; `tour_check`, `size_check`, `test_placement_check`,
`cite_check` and `path_cite_check` pass before it); `docs/syntax.md`, `docs/proven.md`, `docs/types.md`, the PARKED
edits and the guard (with its `CLAUDE.md` line) follow as a second commit. The first adds
`ROADMAP.md` line `- v0.15 **Prefix core text** - <sentence>` in place of "No milestone is open." (provisional number; no bump or tag); the last checks the
PARKED hold line still reads true.
1. **Converter (throwaway, kept as a spike patch).** Built in a throwaway worktree, where the new reader sits as a
   temporary module (`syntax::prefix`) beside the old one; the real commits then replace `syntax.rs` and delete the old
   code. Every hash check in steps 1-3 runs in that worktree, the only place the old parser exists; nothing in the
   repo compares to an old hash afterward. Grep every `.rs` file under `crates/tatic/` that calls `parse`,
   `source(`, `syntax::{`, `expand_shorthand`, or passes a literal to `uncompiled`, `compiled`, `lowered` or
   `parsed` (including `bin/demo.rs`, `benches/proofs.rs`, `golden_wat.rs`). For each
   string: old `parse`, then the new printer (`print_named` with the old binder names, decided 2026-12-01, k1), then new
   `read`; accept on hash equality and equal `Names`, hand-fix what fails. Names exist only in the old parser's scope
   pushes, so the throwaway instrumented old parser returns a name list beside the `Hash`, each read function returning
   its node's names in term order: `a > b` and `a >= b` give `b ++ a`, `a != b`
   gives `a ++ b`, `&&`/`||` give lhs ++ rhs (the one place the reordering is written). A string with a shadowed
   binder is written as hand-converted text with its old names (the reader is lenient), accepted by `parse_named`
   giving the same hash and the converter's `Names`; one with a reserved old binder name (`add`, `lt`, `mod`) is
   renamed by hand to a non-reserved name (hash equality only). Both are listed in the spike patch.
   Other accepted strings are written back as printed, in place; `r"..."` becomes a plain string. `demo.rs`'s `parse("n + 1")` becomes `(add n 1)`. Completeness: grep `crates/tatic` for literals
   still in old syntax (`\x.`, ` then `, `rec f x =`), including consts and tables in other files; run the 12
   `#[ignore]` tests by name; make `jit/flow_probe_tests.rs` panic on a parse failure (it prints `PARSE-FAIL` and
   continues).
2. **Strings the converter cannot see whole**: every `format!`, `join` or `repeat` site that builds source, found by grep
   (`samples.rs`, `jit/compile/tests.rs`, `jit/specialise/tests.rs`, `per_instance.rs`, `closures.rs`, `gate.rs`,
   the `join(" + ")` sites, where the nested `(add ...)` rewrite goes).
   Fragments convert, infix glue becomes prefix (`{a} + {b}` to `(add {a} {b})`), and `+`/`%` chains become nested
   terms built iteratively. `>` and `>=` swap operands to `lt`/`le`; `a != b` is `Sub(1, Eq(a, b))`, `!a` is `Eq(a, 0)`,
   and `&&`/`||` are the `if`-on-`Eq(_, 0)` desugarings of `parse_and`/`parse_or`. Each site is hash-checked in the worktree. The old parser was iterative on `a + b + ..`; the new text nests thousands deep (the `gate.rs` loops near lines 565 and 889), so every migrated site that builds a long chain runs through `big()` (`crates/tatic/src/proof/tests/gate.rs`) or an existing `CHECK_STACK` thread, and the REPL runs its loop on a `CHECK_STACK` thread. A stack overflow at a site on its first run is the check.
3. **`expand_shorthand`** (`crates/tatic/src/testing/test_corpus.rs#expand_shorthand`): `R2` and `R3` are textual
   `str::replace` placeholders the old parser never sees, so no converter can print them back. The two replacement
   texts become converted `(rec ...)` strings, and every user of the placeholders, found by
   `grep -rn 'R2\|R3' crates/tatic` (`jit/over_application_tests.rs`, `jit/specialise/tests.rs`, `jit/tests.rs`,
   `testing/test_corpus.rs`, `verify/spec_check/tests.rs`; church-bv's `classes.rs` hit is unrelated), is converted by
   hand around them, then hash-checked after expansion in the worktree.
4. **REPL** (`crates/tatic/src/bin/repl.rs`): definitions become `:let NAME EXPR`, replacing `parse_top_level_let`; `:let`
   checks NAME with the reader's own NAME rule and reserved set and prints one error;
   `with_bindings` wraps each line in `(let (NAME EXPR) ...)`. The type-error hint prints `({printed} 1 2)`: any
   term is a valid application head, so it reads for a `lam`, `rec`, `if` or `let` head, which fixes the parked "REPL
   hint bug". `:env` and the help text use the new syntax; `top_level_let_is_recognized` and its
   siblings become `:let` tests.
5. **Old tests**: `crates/tatic/src/lang/syntax/tests.rs` is rewritten for the new grammar, keeping the evaluation cases
   (factorial, gcd, let chains, the JIT-integration tests) as converted strings; the precedence, sugar, unary-minus and
   out-of-range-head tests are deleted, and `printing_a_free_variable_does_not_panic` becomes a `#[should_panic]` test.
6. **Docs.** `docs/syntax.md` becomes the one home of the grammar, the reserved words and the round-trip law; the
   module docs of `syntax.rs` link to it. `docs/TOUR.md` (the `lang/` and parser lines, `syntax_fuzz.rs`, data flow step
   1, which says `let` is sugar, and a `Names` glossary term) and `README.md` (the `syntax.rs` row, line 102, and the demo
   paragraph) are rewritten by hand in commit 1. `surface_check.sh` (Guard) gives the
   hit list, reconciled with the two named lines (`docs/types.md` 483, `docs/TOUR.md` 126; rewrite TOUR 126 by hand
   even if the guard misses it); rewrite every hit, and by hand the whole "Round-trip" paragraph of
   `docs/proven.md` (it describes the old precedence printer; cites re-checked). Delete
   PARKED.md's "REPL hint bug" entry and rewrite PARKED.md's old-syntax repros a reader would paste (dated evidence strings stay). End by `cargo build --all-targets`, running `demo`, the bench smoke, and
   `bash scripts/check/size_check.sh`, lowering any listed max that shrank.

## End-state fit

| Location | Replaces | Deletes |
|---|---|---|
| `crates/tatic/src/lang/syntax.rs#parse`, `#print`, `#parse_named`, `#print_named`, `#Names` | precedence parser, lexer, `print_at` | `lex`, `Token`, `parse_expr`..`parse_atom`, `op_symbol`, `op_prec`, six sugars, `let .. in`, unary-minus folding |
| `crates/tatic/src/lang/syntax/tests.rs` | old-grammar tests | precedence, sugar and folding tests |
| `crates/tatic/tests/syntax_fuzz.rs` | hash-only round trip | nothing; plus the reader-side variant |
| `crates/tatic/src/bin/repl.rs` | `let NAME = EXPR` detection | `parse_top_level_let`'s `in` heuristic |
| every old-text source string, `expand_shorthand` | old text | old text |
| `docs/syntax.md`, `docs/TOUR.md`, `README.md`, `docs/proven.md`, `docs/types.md` | old grammar prose | sugar list, `let`-is-sugar claims |

`crates/tatic/src/support/samples.rs#source` and the `parse`/`print` names stay, so call sites change only their
strings and no doc cite of `syntax.rs#parse` breaks. Hash equality, string by string, is the migration's acceptance rule (golden files and caches key on terms; step 1 adds equal `Names`).

## Guard

`scripts/check/surface_check.sh` with `surface_check_check.sh` (repo convention), no allowlist: fails on a backslash
followed by `[a-z_][a-z0-9_ ]*` and `. ` (a lambda with a name list), or on `rec NAME .. =`, in `README.md` and
`docs/*.md` only (grep under `LC_ALL=C`), excluding the records (dated specs, plans, spikes, findings, `docs/runs/`, `docs/tier-cycle/`, `docs/related-work/`;
they stay as written) and `docs/runs.md` (Windows paths). Old-syntax strings in `.rs`
code already fail to parse in the tests, so the guard does not scan `.rs`. After the migration it runs over the repo; a
legitimate prose hit gets a check_check row and a tightened regex, never an allowlist. The docs commit rewrites
the hits; schematic ones (`docs/types.md` 483) are rewritten in new notation.

## Left to the builder
Error-message wording; how the reader gathers `Names` without quadratic joins on deep chains (an accumulator, with
a `let`'s value buffered until its body is read); the `status: active` flip at the first commit. `.rs` comments holding old notation stay as written.
