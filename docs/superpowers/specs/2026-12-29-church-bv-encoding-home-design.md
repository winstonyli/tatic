---
status: done
---

# Where church-bv's proof library lives: in tatic-wasm's `encoding`, or under church-bv's dead-code check

Item AC1 of `docs/superpowers/plans/2026-12-29-cleanup.md`, after its spike. This is the spike's result and the design
a plan can be written from. It is a design, not a plan. Nothing in the repo was changed to produce it.

## Outcome

2026-12-29: done by `docs/superpowers/plans/2026-12-29-church-bv-library-move.md`, which holds the counts and runs.
One departure: `encoding_scaling.rs` folded into `library/tests.rs`, so `tests` is a
plain private `#[cfg(test)] mod tests;` and this spec's lines saying it is `pub(crate)` are superseded.

## What there is today (read and measured 2026-12-29, HEAD 8bc4d8d1; the encoding files have no uncommitted change)

- Run `2026-12-29-ac1-spike`: an unused fn in church-bv fails `cargo check` ("function is never used") under
  `crates/church-bv/src/lib.rs`'s `#![deny(dead_code, unused_imports)]`, even as a plain `pub fn` in a private module
  (re-run on a scratch copy), so a moved item keeps its `pub`. tatic-wasm is a lib, whose `pub` items rustc never
  flags.
- Dependency direction (`crates/church-bv/Cargo.toml`, `crates/tatic-wasm/Cargo.toml`, `crates/tatic/Cargo.toml`):
  church-bv depends on tatic-wasm; tatic depends on tatic-wasm and not on church-bv. A moved item can be used by
  church-bv and by nothing in tatic-wasm or tatic, and a tatic-wasm test cannot use it.
- `crates/tatic-wasm/src/encoding.rs` declares six modules (`cx`, `gates`, `good`, `equality`, `proofs`, `tables`) and
  `pub use`s each whole; `crates/church-bv/src/lib.rs` imports `tatic_wasm::encoding::*` by glob, as do its children by
  `use super::*`. Users are therefore not visible as import lines.

## Who uses each pub item (non-test code)

113 pub items in the six files (`grep -hcE "^pub (const fn|fn|const|type|struct|trait|enum) "
crates/tatic-wasm/src/encoding/{cx,equality,gates,good,proofs,tables}.rs`, summed). Users come from rustc, not a word
grep (short names match everywhere): on a throwaway copy of `crates/`, every `pub` became `pub(crate)` except `holds`
and `low_bits` (the two tatic uses), then names church-bv needs were made `pub` again. Result: 71 stay in tatic-wasm
and 42 church-bv-only items move (re-derived by reading and a reachability script, same split):

- good.rs, 17: all but `holds`, `ck`, `checked`.
- tables.rs, 16: all.
- proofs.rs, 6: `add_zero_proof`, `add_identity_proof`, `comm_lemma`, `add_comm_proof`, `good_gate_bv`,
  `add_assoc_proof`.
- equality.rs, 1: `good_lit`. gates.rs, 2: `binders`, `bits_to_bv`.

Stay: the machine's and rows' items and those both crates use. `holds` and `low_bits` (tatic uses them); `checked`
(used by `crates/church-bv/src/job.rs#Job::ck`) and `ck` (tests of both crates); `law` and `is_ok` (only tatic-wasm
tests; inferred from the name scan); `Cx`, `At`, `Ty`, `tele` (tatic-wasm's public machine API; inferred: `cargo check
-p tatic` failed on `Cx`). No staying item uses a moved item. Size: about 690 lines for the 42 (about 610 in
`library.rs`, about 80 in `library/tests.rs`) and about 215 of `encoding/tests.rs`, against the plan's "about 1,550
lines" by whole files (estimates by line ranges, not a repo command).

## Design

Searched: deleted the move (fix in place with `#[cfg(test)]`: cannot work for the two cross-crate test helpers, and
leaves no standing check); deleted the `pub(crate)` the plan asks for; deleted a facade list (the lint does that job);
deleted the parent module with three files and a new file for the check trio (`holds`, `ck`, `checked` go to `cx.rs`);
deleted the second kind of item (the two proof builders are test-only, so they live in the test file like any such
item).

### Decide (where the library lives)

`PARKED.md`, "The formalised Wasm target machine's remaining obligations over Church bit-vectors", says its proof
library is built (`crates/tatic-wasm/src/encoding/`) and that a consumer decides the next lemma: "the target machine's
statement, or a JIT lowering". Both sit in tatic-wasm (`machine/statement.rs`, `machine/sim.rs`) or tatic (`gate.rs`),
and by the dependency direction neither can import church-bv. Today none of the 42 items is reachable from them (the
entry itself says the gate "has needed none of these so far"). The move does not block the entry; it prices its
trigger: the first consumer that needs `good_bv` or `binders` moves the witness layer (about 190 lines) back down,
mechanically (inferred). The entry's "Why" and "Trigger" get one line each naming this.

- **Move to church-bv** (recommended): the 42 items go to `crates/church-bv/src/library.rs`, those only tests use to
  `library/tests.rs`, under `deny(dead_code)`; the entry's location sentence changes. Deletes the class "church-bv-only
  code in a shared crate" and three of tatic-wasm's six encoding files; adds one church-bv module and no concept (the
  check is the lint already in `lib.rs`). DC1 (2d21854c) removed 470 changed lines from five of these six files by hand
  survey (`git show --stat 2d21854c`), so the drift is real.
    Pro: the items come under the compiler's check for good; tatic-wasm shrinks to what its machine needs.
    Con: the entry's consumer, when it comes, pays a move; if the drift rate is not expected to continue, staying is
    cheaper.
- **Stay in tatic-wasm**: the entry's placement stands; the 5 items rustc finds used by no non-test code (the two proof
  builders, `ck`, `law`, `is_ok`) are fixed in place.
    Pro: nothing moves. Con: no standing check; `#[cfg(test)]` fixes only `law` and `is_ok`, since the builders and
    `ck` are used by church-bv tests and cfg(test) is set per crate.

Rejected: a facade list in tatic-wasm (cannot flag an item church-bv imports and stops using); compiling the files in
church-bv by `#[path = ..] mod` from tatic-wasm's tree (novel, no surveyed project does it, derived from the lint
needing the code in church-bv's crate: the directory lies about the owner); a third crate (a lib's `pub` is never
flagged); a grep guard (needs an allowlist).

## End-state fit

Target locations (church-bv: `crates/church-bv/src/`; tatic-wasm: `crates/tatic-wasm/src/encoding/`):

- Moved items: the 42 listed above, to `library.rs` in `good.rs`'s `// ----` section style, no child modules. This
  includes `good_bool`, which the plan's AC1 text lists as staying: its users are all moved items and tests. Every
  moved item only tests use (`add_zero_proof`, `add_identity_proof`, about 80 lines; users are moved tests and
  `encoding_scaling.rs`, itself `#[cfg(test)]`) goes to `library/tests.rs`, declared `#[cfg(test)] pub(crate) mod
  tests` so `encoding_scaling.rs` reaches it as `library::tests::..`. `lib.rs` gains `mod library;` and one
  `#[allow(unused_imports)] use library::*;`, the file's existing style (named imports were rejected as AC11 of the
  cleanup plan). `bitwise`, `or_bv`, `and_bv`, `xor_bv` move from `proofs.rs` into `gates.rs` (the wasm.rs rows use
  three of them); the check trio goes to `cx.rs`.
- Moved tests: every test in `encoding/tests.rs` that names a moved item (13; include `lt_witness_checks` and the
  ignored `bv_lemma_scaling_good_add`), each with the doc comment directly above it, to `library/tests.rs` (`tests.rs`
  for layout; inline would still be under the 299-line cap). `constants_are_built_once_per_generation` and
  `constants_are_keyed_by_their_build_function` name none, so they stay with their docs.
- Deletes: `good.rs`, `proofs.rs`, `tables.rs`, the moved tests, the `encoding.rs` lines for them, and tatic-wasm's
  `hashbrown` dependency (only `tables.rs` uses it: `grep -rl hashbrown crates/tatic-wasm/src`; church-bv has its own),
  with `crates/tatic-wasm/Cargo.toml` and `Cargo.lock` in the same commit. `library` avoids a second `encoding`
  (church-bv has `encoding_scaling.rs` and the glob of tatic-wasm's `encoding`).
- Reach: the `BODIES` key of `crates/church-bv/src/job/tests.rs#hidden_state_is_classified` moves from `tables.rs` to
  `library.rs` (`CONSTANTS` stays); `docs/TOUR.md` gets its encodings paragraph rewritten, a `library` entry in the
  church-bv paragraph and the guard sentence below; the `PARKED.md` location sentence changes, and its carry-chain
  entry ("One copy of the adder formulas") is true of only half the formulas after the move. `tour_check.sh` and
  `path_cite_check.pl` flag the other stale cites; prose they miss is the plan's grep step. History under
  `docs/superpowers/` and `docs/runs/` is left.
- Guards: the move is guarded by `deny(dead_code)`, already in `crates/church-bv/src/lib.rs`; it puts the moved items
  under it. No check can exist for the reverse direction (a builder added to tatic-wasm's `encoding` for church-bv's
  sake: a lib's `pub` is never flagged, and no grep is precise); `docs/TOUR.md` states the rule (tatic-wasm's
  `encoding` holds what its machine needs, the proof library is church-bv's). No stopgaps, no shim: the old paths
  vanish and callers are fixed once.
