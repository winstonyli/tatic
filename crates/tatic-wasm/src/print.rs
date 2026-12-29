//! WAT text for a function body: each `Ins` prints one fixed line shape at its depth (spec
//! 2026-11-08-v07-straight-line-gate-design.md, section 5), the module's tables (`print_tables`) and the rest of the module's
//! scaffolding (`header_text`, the bump allocator, `FOOTER`): the one text of it, which the lowering emits and the proof gate
//! requires a fragment's `Item::Text` to equal exactly (`gate::header_check`).
use super::*;
use machine::{holds_br, Dispatch, EnvAccess, Entry, Ins, Table};

/// The label of module position `pos`: `$f` for the entry, `$c{pos}` otherwise.
fn label(pos: usize, entry_pos: usize) -> String {
    if pos == entry_pos { "$f".to_string() } else { format!("$c{pos}") }
}

/// Appends the module's tables to `out`: per table `$tK`, `(table $tK N funcref)` with `N` one past its highest member (1
/// when it is empty), then one active `elem` segment per member `P` at offset `P`, so the table holds exactly its members and
/// a `call_indirect` through it traps anywhere else. A member is a combinator, labelled `$c{P}`.
pub fn print_tables(tables: &[Dispatch], out: &mut String) {
    for (k, d) in tables.iter().enumerate() {
        let size = d.members.iter().max().map_or(1, |m| m.saturating_add(1));
        out.push_str(&format!("  (table $t{k} {size} funcref)\n"));
        for p in &d.members {
            out.push_str(&format!("  (elem (table $t{k}) (i32.const {p}) func $c{p})\n"));
        }
    }
}

/// Appends the function `e` at module position `pos` to `out`: its header (the label, one unnamed parameter per frame
/// slot, the result, one `(local i64)` per scratch slot), its body at depth 4, then `  )`. A body that holds a `Br` is wrapped in `loop $top (result i64)` / `end` (the body then at
/// depth 6), which `br $top` names.
pub fn print_func(table: &Table, tables: &[Dispatch], pos: usize, entry_pos: usize, e: &Entry, out: &mut String) {
    out.push_str(&format!("  (func {}", label(pos, entry_pos)));
    // every frame slot is an unnamed parameter (body operands are its index), the environment words first; a `Pointer` record's slot 0 is an `i32`
    (0..e.width).for_each(|i| out.push_str(&format!(" (param {})", if i == 0 && e.env == EnvAccess::Pointer { "i32" } else { "i64" })));
    out.push_str(" (result i64)\n");
    // the scratch slots past the width, one `i64` local each (`Entry::locals`)
    (e.width..e.locals(table)).for_each(|_| out.push_str("    (local i64)\n"));
    if holds_br(&e.code) {
        out.push_str("    loop $top (result i64)\n");
        print_body(table, tables, &e.code, 6, entry_pos, out);
        out.push_str("    end\n");
    } else {
        print_body(table, tables, &e.code, 4, entry_pos, out);
    }
    out.push_str("  )\n");
}

/// Appends `code`'s lines to `out`, each indented `depth` spaces: a row as its `line`, `If` flat (`i64.const 0` / `i64.ne` / `if (result i64)` / `else` / `end`: the popped word is tested nonzero) with
/// its arms at +2, `Br` as `br $top`. A `Call(j)` prints `call`, in every position; `entry_pos` is the position printed `$f`. A
/// `CallIndirect(t)` prints `call_indirect $t{t}` with the inline type use of `tables[t].width` (the environment pointer,
/// then the arguments); `t` must index `tables`.
pub fn print_body(table: &Table, tables: &[Dispatch], code: &[Ins], depth: usize, entry_pos: usize, out: &mut String) {
    let line = |out: &mut String, s: &str| {
        out.extend(std::iter::repeat_n(' ', depth));
        out.push_str(s);
        out.push('\n');
    };
    for ins in code {
        match ins {
            Ins::Row(r) => {
                let (name, operand) = r.parts();
                let row = table.row(name).unwrap_or_else(|| panic!("print_body: no row {name:?}"));
                // a comparison row prints two instructions, one per line
                for l in (row.line)(operand).split('\n') {
                    line(out, l)
                }
            }
            Ins::If(t, e) => {
                // the word it pops is tested nonzero
                line(out, "i64.const 0");
                line(out, "i64.ne");
                line(out, "if (result i64)");
                print_body(table, tables, t, depth + 2, entry_pos, out);
                line(out, "else");
                print_body(table, tables, e, depth + 2, entry_pos, out);
                line(out, "end");
            }
            Ins::Call(j) => line(out, &format!("call {}", label(*j, entry_pos))),
            Ins::CallIndirect(t) => {
                let width = tables.get(*t).unwrap_or_else(|| panic!("print_body: no table {t}")).width;
                let params = " (param i64)".repeat(width.saturating_sub(1));
                line(out, &format!("call_indirect $t{t} (param i32){params} (result i64)"))
            }
            Ins::Br => line(out, "br $top"),
        }
    }
}

#[test]
fn print_body_shapes() {
    let code = [
        Ins::get(0),
        Ins::konst(-1),
        Ins::row("add"),
        Ins::konst(0),
        Ins::konst(1),
        Ins::row("lt"),
        Ins::If(vec![Ins::konst(1)], vec![Ins::konst(2)]),
    ];
    let mut out = String::new();
    print_body(crate::wasm::table(), &[], &code, 4, 1, &mut out);
    let want = "    local.get 0
    i64.const -1
    i64.add
    i64.const 0
    i64.const 1
    i64.lt_s
    i64.extend_i32_u
    i64.const 0
    i64.ne
    if (result i64)
      i64.const 1
    else
      i64.const 2
    end
";
    assert_eq!(out, want);
}

/// A call prints `call` in every position, the last instruction of a body and of the last `If`'s arms included, and labels
/// by module position: the printer has no position rule and never prints `return_call`.
#[test]
fn call_prints_as_call_in_every_position() {
    let t = crate::wasm::table();
    let both = [Ins::konst(1), Ins::konst(2), Ins::row("lt"), Ins::If(vec![Ins::Call(0)], vec![Ins::Call(2), Ins::Call(2)])];
    let mut out = String::new();
    print_body(&t, &[], &both, 0, 2, &mut out);
    assert!(out.contains("else\n  call $f\n  call $f\nend"), "{out}");
    assert!(out.contains("if (result i64)\n  call $c0\n"), "{out}");
    assert!(!out.contains("return_call"), "{out}");
    let mut out = String::new();
    print_body(&t, &[], &[Ins::konst(1), Ins::Call(0)], 0, 2, &mut out);
    assert_eq!(out, "i64.const 1\ncall $c0\n");
    let mut f = String::new();
    let e = Entry { width: 3, env: EnvAccess::Direct, code: vec![Ins::Call(1)] };
    print_func(&t, &[], 1, 2, &e, &mut f);
    assert_eq!(f, "  (func $c1 (param i64) (param i64) (param i64) (result i64)\n    call $c1\n  )\n");
}

/// The header declares one `(local i64)` per slot in `width .. locals()`: the scratch slots the code names, even at depth.
#[test]
fn scratch_slots_print_as_locals() {
    let t = crate::wasm::table();
    let e = Entry { width: 1, env: EnvAccess::Direct, code: vec![Ins::get(0), Ins::set(1), Ins::If(vec![Ins::get(2)], vec![Ins::get(0)])] };
    assert_eq!((e.locals(&t), e.width), (3, 1));
    let mut f = String::new();
    print_func(&t, &[], 0, 1, &e, &mut f);
    assert!(f.starts_with("  (func $c0 (param i64) (result i64)\n    (local i64)\n    (local i64)\n    local.get 0\n"), "{f}");
}

/// A table prints its size and one `elem` segment per member (an empty table, size 1 and none), and a closure call prints
/// `call_indirect $tK` with the inline type use of its table's width.
#[test]
fn a_table_prints_its_segments_and_call_indirect_its_table() {
    let t = crate::wasm::table();
    let tables = [Dispatch { width: 2, members: vec![] }, Dispatch { width: 3, members: vec![0, 2, 5] }];
    let mut out = String::new();
    print_tables(&tables, &mut out);
    let want = "  (table $t0 1 funcref)
  (table $t1 6 funcref)
  (elem (table $t1) (i32.const 0) func $c0)
  (elem (table $t1) (i32.const 2) func $c2)
  (elem (table $t1) (i32.const 5) func $c5)
";
    assert_eq!(out, want);
    let mut out = String::new();
    print_body(&t, &tables, &[Ins::CallIndirect(1)], 2, 0, &mut out);
    assert_eq!(out, "  call_indirect $t1 (param i32) (param i64) (param i64) (result i64)\n");
}

/// A WebAssembly memory page.
pub const PAGE_BYTES: usize = 65536;

/// The module's closing text: the entry's export and the module's close.
pub const FOOTER: &str = "  (export \"f\" (func $f))\n)\n";

/// The module's opening text, before its tables and functions: `(module`, and for a module that allocates (`alloc`) the
/// allocator, the exported `"hp"` global (so `jit.rs` can reset it before every top-level call; resetting inside `$f` would
/// free closures a non-tail self-call still uses, see `CompiledFragment::needs_hp_reset`) and the exported `"memory"` (so
/// tests can watch memory stay bounded). A fragment's text is this and `FOOTER` and nothing else, or the gate rejects it.
pub fn header_text(alloc: bool) -> String {
    let mut w = String::from("(module\n");
    if alloc {
        emit_allocator(&mut w);
        w.push_str("  (export \"hp\" (global $hp))\n");
        w.push_str("  (export \"memory\" (memory 0))\n");
    }
    w
}

/// Emits a bump allocator: one page (64KiB) of linear memory declared with a maximum of 65535 pages, a mutable global `$hp`
/// tracking the next free byte, and an `$alloc` function that hands out `$n` bytes at a time, growing the memory (via
/// `memory.grow`) when fewer than `$n` bytes remain. Never reclaimed: compiled instances are short-lived and per-call (see
/// `jit.rs`). The lowering emits it only when something allocates (a combinator with a non-empty environment).
///
/// The claim, for any `$n` as an unsigned 32-bit number: `$alloc` returns a block wholly inside the memory, disjoint from
/// every earlier block since `$hp` was last reset to 0, or traps. It holds because `$hp <= memory bytes <= 65535 * 65536 <
/// 2^32` always (the maximum is declared, and the grow's result is tested), so the space left, `memory bytes - $hp`, never
/// wraps; the request is compared with it, never added to `$hp` before the test; and a refused grow is `unreachable`. The
/// pointer moves only after the block is secured, so a trap leaves it where it was.
pub fn emit_allocator(w: &mut String) {
    fn line(w: &mut String, indent: usize, s: &str) {
        w.push_str(&" ".repeat(indent));
        w.push_str(s);
        w.push('\n');
    }
    w.push_str("  (memory 1 65535)\n");
    w.push_str("  (global $hp (mut i32) (i32.const 0))\n");
    w.push_str("  (func $alloc (param $n i32) (result i32)\n");
    w.push_str("    (local $base i32)\n");
    w.push_str("    (local $avail i32)\n");
    for l in ["global.get $hp", "local.set $base", "memory.size"] {
        line(w, 4, l);
    }
    line(w, 4, &format!("i32.const {PAGE_BYTES}"));
    // avail = memory bytes - base
    for l in ["i32.mul", "local.get $base", "i32.sub", "local.set $avail", "local.get $n", "local.get $avail", "i32.gt_u", "if"] {
        line(w, 4, l);
    }
    // pages = ((n - avail - 1) >> 16) + 1: the fewest whole pages that cover the shortfall; a grow past the maximum is -1
    for l in ["local.get $n", "local.get $avail", "i32.sub", "i32.const 1", "i32.sub", "i32.const 16", "i32.shr_u", "i32.const 1", "i32.add", "memory.grow", "i32.const -1", "i32.eq", "if", "unreachable", "end"] {
        line(w, 6, l);
    }
    for l in ["end", "local.get $base", "local.get $n", "i32.add", "global.set $hp", "local.get $base"] {
        line(w, 4, l);
    }
    w.push_str("  )\n");
}
