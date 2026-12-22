//! Mutations of an emitted body, for the gate's rejection tests.

use tatic_wasm::machine::Ins;

/// `code` with its first instruction (pre-order, into `If` arms) that `f` maps replaced by `f`'s
/// answer; unchanged when nothing matches.
pub(crate) fn mutate(code: &[Ins], f: &dyn Fn(&Ins) -> Option<Ins>) -> Vec<Ins> {
    fn go(code: &[Ins], f: &dyn Fn(&Ins) -> Option<Ins>, done: &mut bool) -> Vec<Ins> {
        code.iter()
            .map(|ins| {
                if *done {
                    return ins.clone();
                }
                if let Some(r) = f(ins) {
                    *done = true;
                    return r;
                }
                match ins {
                    Ins::If(t, e) => {
                        let t = go(t, f, done);
                        Ins::If(t, go(e, f, done))
                    }
                    other => other.clone(),
                }
            })
            .collect()
    }
    go(code, f, &mut false)
}

/// `frag` with its entry function's record replaced by `f` of it (the printed text is derived from the records, so this
/// is the module the mutated list would print).
pub(crate) fn with_entry(
    mut frag: crate::jit::compile::CompiledFragment,
    f: impl FnOnce(tatic_wasm::machine::Entry) -> tatic_wasm::machine::Entry,
) -> crate::jit::compile::CompiledFragment {
    use crate::jit::compile::Item;
    let pos = frag.entry_pos;
    let mut f = Some(f);
    for item in &mut frag.module {
        if let Item::Func { pos: p, entry, .. } = item {
            if *p == pos {
                *entry = (f.take().expect("one entry record"))(entry.clone());
            }
        }
    }
    assert!(f.is_none(), "the module has no entry record");
    frag
}

/// The instruction ranges of the `arity` words a call at the end of `before` takes, in argument order: each range is the
/// whole sequence that evaluates the argument, scanning back from where the next argument starts. It is the shortest
/// suffix that nets one word (each instruction pops and pushes by its class: `Call(j)` pops `arities[j]` words and pushes
/// one, `CallIndirect(t)` the index and the `tables[t]` words (the environment word and the arguments) and pushes one, a row its
/// class's pops and push), extended back over each zero-push row just before it (`local.set`, `store`) together with the
/// words that feed it: such a row joins the argument that follows it, as the lowering emits it (a closure call's head slot).
pub(crate) fn arg_ranges(before: &[Ins], arity: usize, arities: &Arities, table: &tatic_wasm::machine::Table) -> Vec<std::ops::Range<usize>> {
    let effect = |i: &Ins| -> (i64, i64) {
        match i {
            Ins::Row { name, .. } => {
                let class = table.row(name).expect("a table row").class;
                (class.pops() as i64, i64::from(class.push().is_some()))
            }
            Ins::Call(j) => (arities.calls[*j] as i64, 1),
            Ins::CallIndirect(t) => (arities.tables[*t] as i64 + 1, 1),
            other => panic!("{other:?} inside a call's argument"),
        }
    };
    let mut out = vec![];
    let mut end = before.len();
    for _ in 0..arity {
        let (mut start, mut need) = (end, 1i64);
        loop {
            while need > 0 {
                start -= 1;
                let (pops, pushes) = effect(&before[start]);
                need += pops - pushes;
            }
            // an argument's value may follow rows that push nothing (a `local.set` of the head, a `store`): they belong to it
            // (only a row is looked at: an `If` or `Br` before the argument ends it)
            match start.checked_sub(1).map(|p| &before[p]) {
                Some(row @ Ins::Row { .. }) if effect(row).1 == 0 => {
                    start -= 1;
                    need = effect(row).0;
                }
                _ => break,
            }
        }
        out.push(start..end);
        end = start;
    }
    out.reverse();
    out
}

/// The widths a call's operand count depends on: each module position's width by its record (a position with no record is
/// never `Call`ed: 0), and each table's width.
pub(crate) struct Arities {
    pub calls: Vec<usize>,
    pub tables: Vec<usize>,
}

pub(crate) fn arities(frag: &crate::jit::compile::CompiledFragment) -> Arities {
    Arities { calls: frag.records().iter().map(|r| r.map_or(0, |e| e.width)).collect(), tables: frag.tables.iter().map(|d| d.width).collect() }
}

/// The index of the table of width `w`.
pub(crate) fn table_index(frag: &crate::jit::compile::CompiledFragment, w: usize) -> usize {
    frag.tables.iter().position(|d| d.width == w).unwrap_or_else(|| panic!("no table of width {w} in {:?}", frag.tables))
}

/// How many `Call(pos)` instructions `code` holds, nested ones included.
pub(crate) fn count_call_sites(code: &[Ins], pos: usize) -> usize {
    code.iter()
        .map(|i| match i {
            Ins::Call(p) => usize::from(*p == pos),
            Ins::If(t, e) => count_call_sites(t, pos) + count_call_sites(e, pos),
            _ => 0,
        })
        .sum()
}

/// `code` with its `site`-th `Call(pos)` (pre-order, into `If` arms) edited by `edit`, which is handed the block holding
/// the call, the call's index in it and the ranges of its `arities[pos]` arguments before it, and changes the block in place.
pub(crate) fn edit_call_site(
    code: &[Ins],
    site: usize,
    pos: usize,
    arities: &Arities,
    table: &tatic_wasm::machine::Table,
    edit: &dyn Fn(&mut Vec<Ins>, usize, &[std::ops::Range<usize>]),
) -> Vec<Ins> {
    fn go(
        block: &[Ins],
        seen: &mut usize,
        site: usize,
        pos: usize,
        arities: &Arities,
        table: &tatic_wasm::machine::Table,
        edit: &dyn Fn(&mut Vec<Ins>, usize, &[std::ops::Range<usize>]),
    ) -> Vec<Ins> {
        let mut out = block.to_vec();
        for (i, ins) in block.iter().enumerate() {
            match ins {
                Ins::Call(p) if *p == pos => {
                    if *seen == site {
                        let args = arg_ranges(&block[..i], arities.calls[pos], arities, table);
                        edit(&mut out, i, &args);
                        *seen += 1;
                        return out;
                    }
                    *seen += 1;
                }
                Ins::If(t, e) => {
                    let t = go(t, seen, site, pos, arities, table, edit);
                    out[i] = Ins::If(t, go(e, seen, site, pos, arities, table, edit));
                }
                _ => {}
            }
        }
        out
    }
    go(code, &mut 0, site, pos, arities, table, edit)
}

/// The module with the record at `pos` (and nothing else) replaced by `f` of it.
pub(crate) fn with_record(
    mut frag: crate::jit::compile::CompiledFragment,
    pos: usize,
    f: impl FnOnce(tatic_wasm::machine::Entry) -> tatic_wasm::machine::Entry,
) -> crate::jit::compile::CompiledFragment {
    use crate::jit::compile::Item;
    let mut f = Some(f);
    for item in &mut frag.module {
        if let Item::Func { pos: p, entry, .. } = item {
            if *p == pos {
                *entry = (f.take().expect("one record per position"))(entry.clone());
            }
        }
    }
    assert!(f.is_none(), "no record at position {pos}");
    frag
}

/// The position of the record that holds the term's body: the callee of an entry that only forwards its `width`
/// arguments (`local.get 0 .. local.get (width - 1)` in order, then one `Call(p)`, the applied entry's wrapper
/// `\w1 .. wn. R w1 .. wn`), else the entry's own.
pub(crate) fn body_pos(frag: &crate::jit::compile::CompiledFragment) -> usize {
    let entry = frag.entry();
    match entry.code.split_last() {
        Some((Ins::Call(p), gets)) if !gets.is_empty() && gets.len() == entry.width && gets.iter().zip(0i64..).all(|(i, k)| *i == Ins::get(k)) => *p,
        _ => frag.entry_pos,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One position of width 2 and one table of width 2.
    fn at2() -> Arities {
        Arities { calls: vec![2], tables: vec![2] }
    }

    /// A D6 closure call as the lowering emits it: the head into scratch slot `s` and read back, the environment half, one
    /// argument, the head again as an index, then the dispatch through table 0 (width 2).
    fn closure_call(head: Ins, s: i64) -> Vec<Ins> {
        vec![
            head,
            Ins::set(s),
            Ins::get(s),
            Ins::konst(32),
            Ins::at("shr_u", 0),
            Ins::at("wrap", 0),
            Ins::konst(1),
            Ins::get(s),
            Ins::at("wrap", 0),
            Ins::CallIndirect(0),
        ]
    }

    /// A `Call` argument that is a closure call is one range: the head's `local.set` and the words that feed it join the
    /// argument that follows them, so a mutant that drops or swaps an argument takes the whole sequence.
    #[test]
    fn arg_ranges_takes_a_closure_call_argument_whole() {
        let call = closure_call(Ins::get(0), 5);
        let before = [vec![Ins::konst(7)], call.clone()].concat();
        assert_eq!(arg_ranges(&before, 2, &at2(), tatic_wasm::wasm::table()), vec![0..1, 1..1 + call.len()]);
        // the head fed by more than one instruction, and the closure call first
        let head = [Ins::get(0), Ins::get(1), Ins::at("add", 0)];
        let call = [&head[..], &closure_call(Ins::konst(3), 6)[1..]].concat();
        let before = [call.clone(), vec![Ins::konst(7)]].concat();
        assert_eq!(arg_ranges(&before, 2, &at2(), tatic_wasm::wasm::table()), vec![0..call.len(), call.len()..call.len() + 1]);
    }

    /// A `Call` argument that is a closure record (the lowering's `push_closure_env`: the allocation into a scratch slot, each
    /// capture stored through it, the slot read last) is one range: the `local.set` and the `store`s, which push nothing,
    /// join the argument that follows them with the words that feed them.
    #[test]
    fn arg_ranges_takes_a_record_argument_whole() {
        let record = vec![
            Ins::at("i32.const", 16),
            Ins::at("alloc", 0),
            Ins::at("extend", 0),
            Ins::set(5),
            Ins::get(5),
            Ins::at("wrap", 0),
            Ins::get(0),
            Ins::at("store", 0),
            Ins::get(5),
            Ins::at("wrap", 0),
            Ins::get(1),
            Ins::at("store", 8),
            Ins::get(5),
        ];
        let table = tatic_wasm::wasm::table();
        let before = [vec![Ins::konst(7)], record.clone()].concat();
        assert_eq!(arg_ranges(&before, 2, &at2(), table), vec![0..1, 1..1 + record.len()]);
        let before = [record.clone(), vec![Ins::konst(7)]].concat();
        assert_eq!(arg_ranges(&before, 2, &at2(), table), vec![0..record.len(), record.len()..record.len() + 1]);
    }

    /// An `If` or a `Br` before the arguments ends the look-back instead of reaching `effect` (which panics on them).
    #[test]
    fn arg_ranges_stops_at_an_if_or_a_br_before_the_arguments() {
        let table = tatic_wasm::wasm::table();
        for fence in [Ins::If(vec![Ins::konst(1)], vec![Ins::konst(2)]), Ins::Br] {
            let before = vec![fence, Ins::get(0), Ins::get(1)];
            assert_eq!(arg_ranges(&before, 2, &at2(), table), vec![1..2, 2..3]);
        }
    }

    /// The guard that a plain argument of several instructions is not cut in the middle, nor merged with the next: `a; b;
    /// add` and `c` split `0..3`, `3..4` (the earlier "the stack never again holds fewer words" rule split it wrongly).
    #[test]
    fn arg_ranges_keeps_a_multi_instruction_plain_argument_split() {
        let before = [Ins::get(0), Ins::get(1), Ins::at("add", 0), Ins::get(2)];
        assert_eq!(arg_ranges(&before, 2, &at2(), tatic_wasm::wasm::table()), vec![0..3, 3..4]);
    }
}
