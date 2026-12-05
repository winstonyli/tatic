//! The `Prog` constructors and their meanings: `prod`, `Ctor`, `Machine`, and the interpreter `impl Machine` (`machine.rs` holds the instruction set).
use super::*;

/// `A x B` as a `Sigma`, both at the same depth.
pub fn prod(a: Expr, b: Expr) -> Expr {
    sigma(a, shift(&b, 0, 1))
}
/// `(a, b) : A x B`, given `B`.
pub fn mkpair(b_ty: Expr, a: Expr, b: Expr) -> Expr {
    pair(shift(&b_ty, 0, 1), a, b)
}
/// The abstract memory's five binders `Mem al nx ld st` of the statement's head telescope, as marks at that depth: the
/// sort, the allocator's address and next memory, a load and a store (`statement.rs#head_tys`).
#[derive(Clone, Copy)]
pub struct MemMarks {
    pub mem: At,
    pub al: At,
    pub nx: At,
    pub ld: At,
    pub st: At,
}

impl MemMarks {
    /// The marks of the five binders that start at index `at` of a telescope's variables `x`.
    pub fn of(x: &[At], at: usize) -> MemMarks {
        MemMarks { mem: x[at], al: x[at + 1], nx: x[at + 2], ld: x[at + 3], st: x[at + 4] }
    }
}

/// A `Word` site's guard: the row's domain circuit, the choice `pick` (`choose R cond t e`) and `z`, the statement's
/// no-value answer: `pick (dom args..) <the site> z`.
pub(super) type Guard<'a> = (Expr, &'a dyn Fn(&Cx, Expr, Expr, Expr) -> Expr, Expr);

impl Machine<'_> {
    /// A row applied to the words it popped, in the answer sort `r`: `k` gets what the row pushes (a word, if the class
    /// pushes one) and the memory it leaves (if the class is a memory class). An ordinary class gives `k` the word
    /// `op args..`, guarded when `guard` is given: `pick (dom args..) (k ..) z`. A memory class applies the operator
    /// to the marks `Mem al nx ld st`, the words and the memory `mu`; `Mem11` answers `(word, memory)`, whose parts it
    /// splits, `Mem20` answers the memory. The only place a row's meaning is applied to popped words: the machine's
    /// `bin`, `cmp`, `un` and memory constructors and the source reading's `Prim`, `If` comparator and `Apply` guard all
    /// call it.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn apply_row(
        &self, c: &mut Cx, r: At, class: Class, op: Expr, guard: Option<Guard>, args: &[Expr], mem: Option<(&MemMarks, Expr)>,
        k: &dyn Fn(&mut Cx, Option<Expr>, Option<Expr>) -> Expr,
    ) -> Expr {
        assert_eq!(args.len(), class.pops(), "apply_row: {class:?} pops {} words", class.pops());
        assert_eq!(mem.is_some(), class.is_memory(), "apply_row: {class:?} and the memory");
        let Some((m, mu)) = mem else {
            let kk = k(c, Some(apps(op, args.to_vec())), None);
            return match guard {
                Some((dom, pick, z)) => pick(c, apps(dom, args.to_vec()), kk, z),
                None => kk,
            };
        };
        assert!(guard.is_none(), "apply_row: a memory row has no domain");
        let mut all: Vec<Expr> = [m.mem, m.al, m.nx, m.ld, m.st].iter().map(|a| c.at(*a)).collect();
        all.extend_from_slice(args);
        all.push(mu);
        let res = apps(op, all);
        if class.push().is_none() {
            return k(c, None, Some(res));
        }
        let (pair, mem_ty) = (c.mark(res), c.mark(c.at(m.mem)));
        self.split(c, r, self.v(), mem_ty, pair, |c, y, after| k(c, Some(c.at(y)), Some(c.at(after))))
    }
}
/// Church numerals at Sort2, the fuel of the module fixpoint (`statement.rs`): `Pi C:Sort2. C -> (C -> C) -> C`.
pub fn nat2() -> Expr {
    pi(sort(2), pi(var(0), pi(arrow(var(1), var(1)), var(2))))
}
pub fn nat2_lit(k: usize) -> Expr {
    let body = (0..k).fold(var(1), |b, _| app(var(0), b));
    lam(sort(2), lam(var(0), lam(arrow(var(1), var(1)), body)))
}

/// The machine's constructors, in `Prog`'s binder order: one leaf constructor per row class, then the structural ones.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Ctor {
    Leaf(Class),
    If,
    Call,
    /// `call_indirect`: `Call`'s shape, its operand the callee's width and its index popped from the stack.
    CallIndirect,
    Br,
}

/// The one list the constructor order is read from (`ctor_ty`, `interp`, `seq_step`, the count). Only `Word` takes the
/// row's domain circuit after its operator (`ctor_ty`).
fn ctor_list() -> [Ctor; 11] {
    [
        Ctor::Leaf(Class::Const),
        Ctor::Leaf(Class::Word),
        Ctor::Leaf(Class::Bit),
        Ctor::Leaf(Class::Unary),
        Ctor::Leaf(Class::Mem11),
        Ctor::Leaf(Class::Mem20),
        Ctor::If,
        Ctor::Call,
        Ctor::CallIndirect,
        Ctor::Leaf(Class::Set),
        Ctor::Br,
    ]
}

fn ctor_idx(k: Ctor) -> usize {
    ctor_list().iter().position(|x| *x == k).expect("ctor_list holds every constructor")
}

/// The encoding at word width `n` and frame width `fw`, over `table`'s rows. Every frame is `V^fw x V` (`fw` slots and
/// a terminal word); a callee's is padded with zeros to the module-wide width (`statement::statement` widens it).
#[derive(Clone, Copy)]
pub struct Machine<'t> {
    pub n: usize,
    pub fw: usize,
    pub table: &'t Table,
}

/// What `meaning` is given beside the program and its continuation: the answer type `r`; `ch`, the choice an `If` and a
/// Word guard apply (`Pi R:Sort0. Bv_1 -> R -> R -> R`: the probe `CH` while a statement or proof is built, or
/// `choose_fn` itself); and `calls`, the
/// callee environment `V -> Fr -> Mem -> Ret -> R` (`Ret = V -> Mem -> R`) a `Call(j)` continues into at `j`, which the
/// statement builder fills from the module fixpoint over fuel; and `restart`, `Fr -> Mem -> R`, what a `Br` continues
/// into: the activation's own entry run again at a frame and memory with the activation's own return continuation
/// (`\fr mu. env fr mu k`, filled in `G::bm`). `mem` is the statement's abstract memory `Mem al nx ld st`.
#[derive(Clone, Copy)]
pub struct MeaningEnv<'a> {
    pub r: At,
    pub mem: MemMarks,
    pub ch: At,
    pub calls: At,
    pub restart: At,
    /// The `R`-typed answer a Word guard's else branch takes (the statement's out-of-fuel answer `z`).
    pub z: At,
    /// The tables the program's own `CallIndirect`s name (`machine::named_tables` of its code), as `(t, tables[t])`: the
    /// positions a `CallIndirect(t)` may enter are `tables[t].members`, and an operand naming a table not here answers
    /// `z`, which no instruction of the program applies (spec D1a).
    pub named: &'a [(usize, &'a Dispatch)],
    /// Each position's entry, for a `CallIndirect` arm to enter directly rather than through `calls`: the entry's own
    /// position maps to its `env`, every other to its callee's entry: the list `statement.rs#table` folds its chain from.
    pub direct: &'a [(usize, At)],
}

const F_TY: fn() -> Expr = || arrow(sort(2), sort(2));

impl Machine<'_> {
    pub fn v(&self) -> Expr {
        bv_ty(self.n)
    }
    pub(super) fn word(&self, k: K) -> Expr {
        bv_ty(if k == K::W { self.n } else { 1 })
    }
    /// The stack type `ks` (top first) over the base `base`.
    pub fn sty(&self, c: &Cx, ks: &[K], base: At) -> Expr {
        // the words are closed, so only the base moves: shift it under all `ks.len()` binders once
        let base = shift(&c.at(base), 0, ks.len() as i32);
        ks.iter().rev().fold(base, |acc, k| sigma(self.word(*k), acc))
    }
    /// The abstract memory `Mem`, the statement's head binder `mem` (`MemMarks::mem`); the `alloc`, `load` and `store` rows
    /// read and write it.
    pub fn mem(&self, c: &Cx, mem: At) -> Expr {
        c.at(mem)
    }
    /// A memory row's operator type, closed: `Pi Mem:Sort0. (Mem -> V -> V) -> (Mem -> V -> Mem) -> (Mem -> V -> V -> V)
    /// -> (Mem -> V -> V -> V -> Mem) -> V^p -> Mem -> V x Mem` (just `Mem` when the row pushes nothing, `pushes` false).
    /// In `Sort1`, under `ctor_ty`'s `Pi A:Sort2`.
    pub fn mem_op_ty(&self, p: usize, pushes: bool) -> Expr {
        let v = self.v();
        Cx::default().pi(sort(0), |c, m| {
            let mm = || c.at(m);
            let al = arrow(mm(), arrow(v, v));
            let nx = arrow(mm(), arrow(v, mm()));
            let ld = arrow(mm(), arrow(v, arrow(v, v)));
            let st = arrow(mm(), arrow(v, arrow(v, arrow(v, mm()))));
            // each argument type is built at the depth it sits at: `arrow` shifts its codomain, so build inside out
            let out = if pushes { prod(v, mm()) } else { mm() };
            let body = (0..p).fold(arrow(mm(), out), |acc, _| arrow(v, acc));
            arrow(al, arrow(nx, arrow(ld, arrow(st, body))))
        })
    }
    /// `G A = Fr -> A -> Mem -> R`, the meaning of `F A`.
    pub fn g(&self, c: &Cx, r: At, mem: At, a: Expr) -> Expr {
        arrow(self.fr(), arrow(a, arrow(self.mem(c, mem), c.at(r))))
    }
    /// `V^m x a`.
    pub fn words(&self, m: usize, a: Expr) -> Expr {
        (0..m).fold(a, |acc, _| prod(self.v(), acc))
    }
    /// `Fr = V^fw x V`.
    pub fn fr(&self) -> Expr {
        self.words(self.fw, self.v())
    }
    /// The frame holding `vals` at slots `0..`, zeros up to the width `fw`, and a terminal zero word.
    pub fn frame(&self, vals: &[Expr]) -> Expr {
        assert!(vals.len() <= self.fw, "{} slots over a frame of width {}", vals.len(), self.fw);
        let n = self.n;
        (0..self.fw).rev().fold(lit(n, 0), |acc, i| mkpair(self.words(self.fw - 1 - i, self.v()), vals.get(i).copied().unwrap_or(lit(n, 0)), acc))
    }
    /// A Const-class operand's type, `Fr -> Pi R:Sort0. (V -> R) -> R`: the word is handed to a continuation, so the
    /// interpreter pushes the reduced component, never the redex `op fr` (a stack value that shares no node with the
    /// source's makes every conversion of the two walk both term trees).
    pub fn operand_ty(&self) -> Expr {
        arrow(self.fr(), pi(sort(0), arrow(arrow(self.v(), var(0)), var(0))))
    }
    /// The operand that hands `word fr` to its continuation.
    pub fn handing(&self, c: &mut Cx, word: &dyn Fn(&mut Cx, At) -> Expr) -> Expr {
        c.lam(self.fr(), |c, fr| c.lam(sort(0), |c, r| c.lam(arrow(self.v(), c.at(r)), |c, k| app(c.at(k), word(c, fr)))))
    }
    /// Slot `i` of the frame `fr` (of `k` slots left), by `sigrec`, handed to `cont : V -> res`.
    fn nth(&self, c: &mut Cx, i: usize, k: usize, fr: At, res: At, cont: At) -> Expr {
        assert!(i < k, "local {i} is out of the frame's width");
        let tail = c.mark(self.words(k - 1, self.v()));
        self.split(c, res, self.v(), tail, fr, |c, x, rest| {
            if i == 0 { app(c.at(cont), c.at(x)) } else { self.nth(c, i - 1, k - 1, rest, res, cont) }
        })
    }
    /// A Set-class operand's type, `Fr -> V -> Fr`.
    pub fn setter_ty(&self) -> Expr {
        arrow(self.fr(), arrow(self.v(), self.fr()))
    }
    /// `fr` (of `k` slots left) with slot `i` replaced by `x`, rebuilt as a concrete nested pair.
    fn put(&self, c: &mut Cx, i: usize, k: usize, fr: At, x: At) -> Expr {
        assert!(i < k, "local {i} is out of the frame's width");
        let tail_ty = self.words(k - 1, self.v());
        let res = c.mark(self.words(k, self.v()));
        let tail = c.mark(tail_ty.clone());
        self.split(c, res, self.v(), tail, fr, |c, y, rest| {
            if i == 0 {
                mkpair(tail_ty.clone(), c.at(x), c.at(rest))
            } else {
                let inner = self.put(c, i - 1, k - 1, rest, x);
                mkpair(tail_ty.clone(), c.at(y), inner)
            }
        })
    }
    /// The operand of the `local.set` row: the frame with slot `i` replaced.
    pub fn setter(&self, c: &mut Cx, i: usize) -> Expr {
        c.lam(self.fr(), |c, fr| c.lam(self.v(), |c, x| self.put(c, i, self.fw, fr, x)))
    }
    /// The operand of the `local.get` row: hands slot `i` of the frame to its continuation.
    pub fn getter(&self, c: &mut Cx, i: usize) -> Expr {
        c.lam(self.fr(), |c, fr| {
            c.lam(sort(0), |c, r| c.lam(arrow(self.v(), c.at(r)), |c, k| self.nth(c, i, self.fw, fr, r, k)))
        })
    }
    /// The row `name` of the table; panics on a name the table lacks (`well_formed` rejects those first).
    fn row(&self, name: &str) -> &Row {
        self.table.row(name).unwrap_or_else(|| panic!("no row {name:?}"))
    }
    /// Constructor `k`'s type over the family `f`; a `Word` leaf takes the operator, then the domain `V -> V -> Bv_1`.
    fn ctor_ty(&self, c: &mut Cx, f: At, k: Ctor) -> Expr {
        let (v, v1) = (self.v(), bv_ty(1));
        c.pi(sort(2), |c, a_at| {
            let fa = |e: Expr| app(c.at(f), e);
            let a = c.at(a_at);
            let (va, vva, v1a) = (prod(v, a), prod(v, prod(v, a)), prod(v1, a));
            match k {
                Ctor::Leaf(Class::Const) => arrow(self.operand_ty(), arrow(fa(va), fa(a))),
                Ctor::Leaf(Class::Word) => arrow(arrow(v, arrow(v, v)), arrow(arrow(v, arrow(v, v1)), arrow(fa(va), fa(vva)))),
                Ctor::Leaf(Class::Bit) => arrow(arrow(v, arrow(v, v1)), arrow(fa(v1a), fa(vva))),
                Ctor::Leaf(Class::Unary) => arrow(arrow(v, v), arrow(fa(va), fa(va))),
                // a memory row's operator is closed over the memory (`mem_op_ty`), so these types take no mark
                Ctor::Leaf(Class::Mem11) => arrow(self.mem_op_ty(1, true), arrow(fa(va), fa(va))),
                Ctor::Leaf(Class::Mem20) => arrow(self.mem_op_ty(2, false), arrow(fa(a), fa(vva))),
                Ctor::If => arrow(fa(a), arrow(fa(a), fa(v1a))),
                Ctor::Leaf(Class::Set) => arrow(self.setter_ty(), arrow(fa(a), fa(va))),
                Ctor::Br => arrow(fa(va), fa(a)),
                // `Pi S. (S -> Fr x A) -> V -> F (V, A) -> F S`: the arguments over `A` are `S`, the callee's index
                // a word, the rest of the program continues with the callee's answer pushed
                Ctor::Call => c.pi(sort(2), |c, s| {
                    let (a, sa) = (c.at(a_at), c.at(s));
                    arrow(arrow(sa, prod(self.fr(), a)), arrow(v, arrow(app(c.at(f), prod(v, a)), app(c.at(f), sa))))
                }),
                // `Pi S. (S -> V x (Fr x A)) -> V -> F (V, A) -> F S`: `Call`'s, the unpack also handing back the index
                // word, and the `V` operand the table index (which module table's dispatch chain the meaning enters)
                Ctor::CallIndirect => c.pi(sort(2), |c, s| {
                    let (a, sa) = (c.at(a_at), c.at(s));
                    arrow(arrow(sa, prod(v, prod(self.fr(), a))), arrow(v, arrow(app(c.at(f), prod(v, a)), app(c.at(f), sa))))
                }),
            }
        })
    }
    /// The constructor binders, each wrapped by `wrap` (`lam` or `pi`), then `body` with their variables.
    fn ctors(&self, c: &mut Cx, f: At, wrap: fn(Expr, Expr) -> Expr, body: &mut dyn FnMut(&mut Cx, &[At]) -> Expr) -> Expr {
        let w = *self;
        let tys: Vec<Ty> = ctor_list().into_iter().map(|k| ty!(|c, _x| w.ctor_ty(c, f, k))).collect();
        tele(c, &tys, &mut vec![], &wrap, body)
    }
    /// `Prog S T`, with `S` and `T` built at each use.
    pub fn prog_ty(&self, c: &mut Cx, s: &dyn Fn(&Cx) -> Expr, t: &dyn Fn(&Cx) -> Expr) -> Expr {
        c.pi(F_TY(), |c, f| {
            let nil = app(c.at(f), t(c));
            c.pi(nil, |c, _| self.ctors(c, f, pi, &mut |c, _| app(c.at(f), s(c))))
        })
    }
    /// `Pi S. Prog S (K, S)`: code that pushes one value of kind `k`.
    pub fn code_ty(&self, c: &mut Cx, k: K) -> Expr {
        c.pi(sort(2), |c, s| self.prog_ty(c, &|c| c.at(s), &|c| self.sty(c, &[k], s)))
    }
    /// `code` as a program from `ks` over `base`; `arities[j]` is the number of words module position `j` pops, and
    /// `tables` the module's table list a `CallIndirect` indexes.
    pub fn prog(&self, c: &mut Cx, code: &[Ins], ks: &[K], base: At, arities: &[Option<usize>], tables: &[Dispatch]) -> Expr {
        let out = out_stack(self.table, code, ks.to_vec(), arities, tables);
        c.lam(F_TY(), |c, f| {
            let nil = app(c.at(f), self.sty(c, &out, base));
            c.lam(nil, |c, nil| {
                self.ctors(c, f, lam, &mut |c, ct| {
                    let ct = ct.to_vec();
                    self.seq(c, f, &ct, base, code, ks.to_vec(), arities, tables, &|c, _| c.at(nil))
                })
            })
        })
    }
    #[allow(clippy::too_many_arguments)]
    fn seq(&self, c: &mut Cx, f: At, ct: &[At], base: At, code: &[Ins], st: Vec<K>, ar: &[Option<usize>], tb: &[Dispatch], k: &dyn Fn(&mut Cx, Vec<K>) -> Expr) -> Expr {
        // one frame per instruction through `cont`: run on the kernel's growable stack (a 2 MB thread overflowed at
        // the JIT's tree cap)
        tatic_kernel::grow(|| self.seq_step(c, f, ct, base, code, st, ar, tb, k))
    }
    #[allow(clippy::too_many_arguments)]
    fn seq_step(&self, c: &mut Cx, f: At, ct: &[At], base: At, code: &[Ins], st: Vec<K>, ar: &[Option<usize>], tb: &[Dispatch], k: &dyn Fn(&mut Cx, Vec<K>) -> Expr) -> Expr {
        let Some((ins, rest)) = code.split_first() else { return k(c, st) };
        let cont = |c: &mut Cx, st: Vec<K>| self.seq(c, f, ct, base, rest, st, ar, tb, k);
        let ty = |c: &Cx, ks: &[K]| self.sty(c, ks, base);
        let cons = |c: &Cx, i: usize, args: Vec<Expr>| apps(c.at(ct[i]), args);
        let below = |n: usize| st[n..].to_vec();
        let with = |top: &[K], n: usize| [top, &st[n..]].concat();
        match ins {
            Ins::Row { name, operand } => {
                let row = self.row(name);
                let (pops, i) = (row.class.pops(), ctor_idx(Ctor::Leaf(row.class)));
                let r = cont(c, match row.class.push() {
                    Some(k) => with(&[k], pops),
                    None => below(pops),
                });
                let meaning = (row.meaning)(c, self, *operand);
                let mut args = vec![ty(c, &below(pops)), meaning];
                // a Word row also carries its domain `V -> V -> Bv_1`, built at this site through `constant_n`
                if row.class == Class::Word {
                    args.push(constant_n(row.dom.circuit, self.n));
                }
                args.push(r);
                cons(c, i, args)
            }
            Ins::Br => {
                let r = cont(c, with(&[K::W], 0));
                cons(c, ctor_idx(Ctor::Br), vec![ty(c, &st), r])
            }
            Ins::Call(j) => {
                let m = ar.get(*j).copied().flatten().unwrap_or_else(|| panic!("prog's out_stack rejects Call({j})"));
                let (s_ty, a_ty) = (ty(c, &st), ty(c, &below(m)));
                let unpack = self.unpack(c, m, s_ty.clone(), a_ty.clone());
                let r = cont(c, with(&[K::W], m));
                cons(c, ctor_idx(Ctor::Call), vec![a_ty, s_ty, unpack, lit(self.n, *j as u128), r])
            }
            Ins::CallIndirect(t) => {
                let m = tb.get(*t).unwrap_or_else(|| panic!("prog's out_stack rejects CallIndirect({t})")).width;
                let (s_ty, a_ty) = (ty(c, &st), ty(c, &below(m + 1)));
                let unpack = self.unpack_indirect(c, m, s_ty.clone(), a_ty.clone());
                let r = cont(c, with(&[K::W], m + 1));
                cons(c, ctor_idx(Ctor::CallIndirect), vec![a_ty, s_ty, unpack, lit(self.n, *t as u128), r])
            }
            Ins::If(t, e) => {
                let th = self.seq(c, f, ct, base, t, below(1), ar, tb, &cont);
                let el = self.seq(c, f, ct, base, e, below(1), ar, tb, &cont);
                cons(c, ctor_idx(Ctor::If), vec![ty(c, &below(1)), th, el])
            }
        }
    }
    /// The `Call` operand `unpack : S -> Fr x A` for a callee of `m` parameters: the arguments (the deepest is the first
    /// parameter) go to the callee's slots `0..m`, every other slot is 0, and the stack `A` below them comes back.
    fn unpack(&self, c: &mut Cx, m: usize, s_ty: Expr, a_ty: Expr) -> Expr {
        let (s_at, a_at) = (c.mark(s_ty), c.mark(a_ty));
        c.lam(c.at(s_at), |c, s| {
            let res = c.mark(prod(self.fr(), c.at(a_at)));
            self.split_args(c, res, a_at, m, s, &mut |c, xs, rest| {
                let vals: Vec<Expr> = xs.iter().map(|x| c.at(*x)).collect();
                mkpair(c.at(a_at), self.frame(&vals), c.at(rest))
            })
        })
    }
    /// The `CallIndirect` operand `unpack : S -> V x (Fr x A)` for a callee of width `m`: the index word (on top), then the
    /// callee's `m` words (the environment word deepest, then the arguments) into its slots `0..m`, every other slot 0;
    /// the stack `A` below comes back.
    fn unpack_indirect(&self, c: &mut Cx, m: usize, s_ty: Expr, a_ty: Expr) -> Expr {
        let v = self.v();
        let (s_at, a_at) = (c.mark(s_ty), c.mark(a_ty));
        c.lam(c.at(s_at), |c, s| {
            let fa = c.mark(prod(self.fr(), c.at(a_at)));
            let res = c.mark(prod(v, c.at(fa)));
            // the stack under the index: `V^m x A`
            let under_idx = c.mark(self.words(m, c.at(a_at)));
            self.split(c, res, v, under_idx, s, |c, idx, s1| {
                self.split_args(c, res, a_at, m, s1, &mut |c, xs, rest| {
                    // the marks `xs` are read here, under the binders of the split
                    let vals: Vec<Expr> = xs.iter().map(|x| c.at(*x)).collect();
                    let inner = mkpair(c.at(a_at), self.frame(&vals), c.at(rest));
                    mkpair(prod(self.fr(), c.at(a_at)), c.at(idx), inner)
                })
            })
        })
    }
    /// `sigrec` on a stack `st : V^m x A` into `R`: `body(c, words, below)` with the words in parameter order (the
    /// deepest first).
    fn split_args(&self, c: &mut Cx, r: At, a: At, m: usize, st: At, body: &mut dyn FnMut(&mut Cx, Vec<At>, At) -> Expr) -> Expr {
        if m == 0 {
            return body(c, vec![], st);
        }
        let tail = c.mark(self.words(m - 1, c.at(a)));
        self.split(c, r, self.v(), tail, st, |c, x, s| {
            self.split_args(c, r, a, m - 1, s, &mut |c, mut xs, rest| {
                xs.push(x);
                body(c, xs, rest)
            })
        })
    }
    /// `sigrec` on a stack `st : A x B` into `R`: `body(c, top, below)`.
    pub(super) fn split(&self, c: &mut Cx, r: At, a: Expr, b: At, st: At, body: impl FnOnce(&mut Cx, At, At) -> Expr) -> Expr {
        let a = c.mark(a);
        let motive = {
            let pt = prod(c.at(a), c.at(b));
            c.lam(pt, |c, _| c.at(r))
        };
        let step = c.lam(c.at(a), |c, x| {
            let bt = c.at(b);
            c.lam(bt, |c, s| body(c, x, s))
        });
        sigrec(motive, step, c.at(st))
    }
    /// The constructors' meanings.
    fn interp(&self, c: &mut Cx, me: &MeaningEnv) -> Vec<Expr> {
        let MeaningEnv { r, mem: ms, ch, z, calls, restart, named, direct } = *me;
        let mk = ms.mem;
        let (v, v1) = (self.v(), bv_ty(1));
        let w = *self;
        let fr_ty = self.fr();
        // `\A [ops..] rest fr st mu. body`, with `rest : G (rest_ty A)` and `st : st_ty A`; `extras` are the operand types
        let shape = |c: &mut Cx, extras: &[Expr], rest_ty: &dyn Fn(Expr) -> Expr, st_ty: &dyn Fn(Expr) -> Expr,
                     body: &Body| {
            fn bind(c: &mut Cx, tys: &[Expr], ops: &mut Vec<At>, k: &mut dyn FnMut(&mut Cx, &[At]) -> Expr) -> Expr {
                match tys.split_first() {
                    None => k(c, ops),
                    Some((t, rest)) => c.lam(*t, |c, op| {
                        ops.push(op);
                        bind(c, rest, ops, k)
                    }),
                }
            }
            c.lam(sort(2), |c, a| {
                bind(c, extras, &mut vec![], &mut |c, ops| {
                    let rt = w.g(c, r, mk, rest_ty(c.at(a)));
                    c.lam(rt, |c, rest| {
                        c.lam(fr_ty, |c, fr| {
                            c.lam(st_ty(c.at(a)), |c, st| {
                                let m = w.mem(c, mk);
                                c.lam(m, |c, mu| body(c, a, ops, rest, fr, st, mu))
                            })
                        })
                    })
                })
            })
        };
        // `choose R cond t e`, through the environment's choice
        let pick = |c: &Cx, cond: Expr, t: Expr, e: Expr| apps(c.at(ch), vec![c.at(r), cond, t, e]);
        // a 0-to-1 row pushes its operand's value at the frame
        let konst = shape(c, &[self.operand_ty()], &|a| prod(v, a), &|a| a, &|c, a, ops, rest, fr, st, mu| {
            let kont = c.lam(v, |c, x| app3(c.at(rest), c.at(fr), mkpair(c.at(a), c.at(x), c.at(st)), c.at(mu)));
            app3(c.at(ops[0]), c.at(fr), c.at(r), kont)
        });
        // a 2-to-1 row pops `y` then `x` and pushes `op x y`; a Word row first guards on its domain `dom x y`
        // (else branch `z`, the statement's no-value answer), through `pick`
        let binop = |c: &mut Cx, class: Class, out: Expr, guarded: bool| {
            let mut extras = vec![arrow(v, arrow(v, out))];
            if guarded {
                extras.push(arrow(v, arrow(v, v1)));
            }
            shape(c, &extras, &|a| prod(out, a), &|a| prod(v, prod(v, a)), &|c, a, ops, rest, fr, st, mu| {
                let below = c.mark(prod(v, c.at(a)));
                w.split(c, r, v, below, st, |c, y, rs| {
                    w.split(c, r, v, a, rs, |c, x, s| {
                        let (op, dom, args) = (c.at(ops[0]), guarded.then(|| c.at(ops[1])), [c.at(x), c.at(y)]);
                        let k = |c: &mut Cx, val: Option<Expr>, _: Option<Expr>| {
                            app3(c.at(rest), c.at(fr), mkpair(c.at(a), val.expect("a binary row pushes a word"), c.at(s)), c.at(mu))
                        };
                        let guard: Option<Guard> = dom.map(|d| (d, &pick as &dyn Fn(&Cx, Expr, Expr, Expr) -> Expr, c.at(z)));
                        w.apply_row(c, r, class, op, guard, &args, None, &k)
                    })
                })
            })
        };
        let bin = binop(c, Class::Word, v, true);
        let cmp = binop(c, Class::Bit, v1, false);
        // a 1-to-1 row pops `x` and pushes `op x`, with no domain and no guard
        let un = shape(c, &[arrow(v, v)], &|a| prod(v, a), &|a| prod(v, a), &|c, a, ops, rest, fr, st, mu| {
            w.split(c, r, v, a, st, |c, x, s| {
                let k = |c: &mut Cx, val: Option<Expr>, _: Option<Expr>| {
                    app3(c.at(rest), c.at(fr), mkpair(c.at(a), val.expect("a unary row pushes a word"), c.at(s)), c.at(mu))
                };
                let (op, args) = (c.at(ops[0]), [c.at(x)]);
                w.apply_row(c, r, Class::Unary, op, None, &args, None, &k)
            })
        });
        // a memory row's operator takes the marks, the popped words and the memory (`apply_row`): `Mem11` pops `x` and pushes
        // the word of `(y, mu') = op x mu`; `Mem20` pops `y` then `x`, pushes nothing, and runs `rest` at `mu' = op x y mu`
        let mem11 = shape(c, &[self.mem_op_ty(1, true)], &|a| prod(v, a), &|a| prod(v, a), &|c, a, ops, rest, fr, st, mu| {
            w.split(c, r, v, a, st, |c, x, s| {
                let k = |c: &mut Cx, y: Option<Expr>, after: Option<Expr>| {
                    let (y, after) = (y.expect("Mem11 pushes a word"), after.expect("a memory row leaves a memory"));
                    app3(c.at(rest), c.at(fr), mkpair(c.at(a), y, c.at(s)), after)
                };
                let (op, args, mu) = (c.at(ops[0]), [c.at(x)], c.at(mu));
                w.apply_row(c, r, Class::Mem11, op, None, &args, Some((&ms, mu)), &k)
            })
        });
        let mem20 = shape(c, &[self.mem_op_ty(2, false)], &|a| a, &|a| prod(v, prod(v, a)), &|c, a, ops, rest, fr, st, mu| {
            let below = c.mark(prod(v, c.at(a)));
            w.split(c, r, v, below, st, |c, y, rs| {
                w.split(c, r, v, a, rs, |c, x, s| {
                    let k = |c: &mut Cx, _: Option<Expr>, after: Option<Expr>| {
                        app3(c.at(rest), c.at(fr), c.at(s), after.expect("a memory row leaves a memory"))
                    };
                    let (op, args, mu) = (c.at(ops[0]), [c.at(x), c.at(y)], c.at(mu));
                    w.apply_row(c, r, Class::Mem20, op, None, &args, Some((&ms, mu)), &k)
                })
            })
        });
        let if_ = c.lam(sort(2), |c, a| {
            let ga = w.g(c, r, mk, c.at(a));
            c.lam(ga, |c, th| {
                let ga = w.g(c, r, mk, c.at(a));
                c.lam(ga, |c, el| {
                    c.lam(fr_ty, |c, fr| {
                        c.lam(prod(v1, c.at(a)), |c, st| {
                            let m = w.mem(c, mk);
                            c.lam(m, |c, mu| {
                                w.split(c, r, v1, a, st, |c, b, s| {
                                    let (fr, s, mu) = (c.at(fr), c.at(s), c.at(mu));
                                    let (x, y) = (app3(c.at(th), fr.clone(), s.clone(), mu.clone()), app3(c.at(el), fr, s, mu));
                                    pick(c, c.at(b), x, y)
                                })
                            })
                        })
                    })
                })
            })
        });
        // `\A S unp idx rest fr st mu`: unpack the arguments into the callee's frame, run entry `idx` of the environment
        // there at the memory as it is, and continue with the callee's final memory, the caller's own frame and the
        // callee's answer pushed. With an empty `rest` that continuation is the activation's own, up to the relation.
        let call = c.lam(sort(2), |c, a| {
            c.lam(sort(2), |c, s| {
                let up_ty = arrow(c.at(s), prod(fr_ty, c.at(a)));
                c.lam(up_ty, |c, unp| {
                    c.lam(v, |c, idx| {
                        let rt = w.g(c, r, mk, prod(v, c.at(a)));
                        c.lam(rt, |c, rest| {
                            c.lam(fr_ty, |c, fr| {
                                c.lam(c.at(s), |c, st| {
                                    let m = w.mem(c, mk);
                                    c.lam(m, |c, mu| {
                                        let ua = c.mark(app(c.at(unp), c.at(st)));
                                        w.split(c, r, fr_ty, a, ua, |c, fr2, below| {
                                            let kont = c.lam(v, |c, y| {
                                                let mt = w.mem(c, mk);
                                                c.lam(mt, |c, mu2| app3(c.at(rest), c.at(fr), mkpair(c.at(a), c.at(y), c.at(below)), c.at(mu2)))
                                            });
                                            app(app3(c.at(calls), c.at(idx), c.at(fr2), c.at(mu)), kont)
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        });
        // `\A S unp op rest fr st mu`: `call`'s, but the index is popped (`unp` hands it back with the callee's frame) and
        // tested against each member of the table the operand names: `(op == t1) chain_t1 ((op == t2) chain_t2
        // .. z)` over the tables `named` (the program's own, `machine::named_tables`; the operand is the literal of one of
        // them, so the tests of the others reduce to false and the arm is the arm over the module's every table, spec D1a),
        // `chain_t = (idx == p1) (call p1) ((idx == p2) (call p2) .. z)`. An index outside the table's members answers `z`.
        // The tests are `eq_bit`, the term the `eq` row is built from, used directly:
        // the table need not have an `eq` row. The continuation is bound once, outside every chain.
        let n = self.n;
        let call_indirect = c.lam(sort(2), |c, a| {
            c.lam(sort(2), |c, s| {
                let up_ty = arrow(c.at(s), prod(v, prod(fr_ty, c.at(a))));
                c.lam(up_ty, |c, unp| {
                    c.lam(v, |c, op| {
                        let rt = w.g(c, r, mk, prod(v, c.at(a)));
                        c.lam(rt, |c, rest| {
                            c.lam(fr_ty, |c, fr| {
                                c.lam(c.at(s), |c, st| {
                                    let m = w.mem(c, mk);
                                    c.lam(m, |c, mu| {
                                        let ua = c.mark(app(c.at(unp), c.at(st)));
                                        let fa = c.mark(prod(fr_ty, c.at(a)));
                                        w.split(c, r, v, fa, ua, |c, idx, fa_pair| {
                                            w.split(c, r, fr_ty, a, fa_pair, |c, fr2, below| {
                                                let kont = c.lam(v, |c, y| {
                                                    let mt = w.mem(c, mk);
                                                    c.lam(mt, |c, mu2| app3(c.at(rest), c.at(fr), mkpair(c.at(a), c.at(y), c.at(below)), c.at(mu2)))
                                                });
                                                let mut acc = c.at(z);
                                                for (t, d) in named.iter().rev().filter(|(_, d)| !d.members.is_empty()) {
                                                    let none = c.at(z);
                                                    let chain = dispatch_chain(c, &d.members, none, &mut |c, p, rest_of_chain| {
                                                        let cond = app2(eq_bit(n), c.at(idx), lit(n, p as u128));
                                                        let enter = match direct.iter().find(|(q, _)| *q == p) {
                                                            Some((_, f)) => app(app2(c.at(*f), c.at(fr2), c.at(mu)), kont),
                                                            None => app(app3(c.at(calls), lit(n, p as u128), c.at(fr2), c.at(mu)), kont),
                                                        };
                                                        pick(c, cond, enter, rest_of_chain)
                                                    });
                                                    acc = app3(app2(eq_bv(n), c.at(op), lit(n, *t as u128)), c.at(r), chain, acc);
                                                }
                                                acc
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        });
        // `\A op rest fr st mu`: pop the word, write it to the frame through `op`, run `rest` at the new frame
        let set = shape(c, &[self.setter_ty()], &|a| a, &|a| prod(v, a), &|c, a, ops, rest, fr, st, mu| {
            w.split(c, r, v, a, st, |c, x, s| {
                let fr2 = app2(c.at(ops[0]), c.at(fr), c.at(x));
                app3(c.at(rest), fr2, c.at(s), c.at(mu))
            })
        });
        // `\A rest fr st mu`: the activation's own entry again at the current frame (the stack and the rest are dropped)
        let br = shape(c, &[], &|a| prod(v, a), &|a| a, &|c, _a, _ops, _rest, fr, _st, mu| app2(c.at(restart), c.at(fr), c.at(mu)));
        let built = [
            (Ctor::Leaf(Class::Const), konst),
            (Ctor::Leaf(Class::Word), bin),
            (Ctor::Leaf(Class::Bit), cmp),
            (Ctor::Leaf(Class::Unary), un),
            (Ctor::Leaf(Class::Mem11), mem11),
            (Ctor::Leaf(Class::Mem20), mem20),
            (Ctor::If, if_),
            (Ctor::Call, call),
            (Ctor::CallIndirect, call_indirect),
            (Ctor::Leaf(Class::Set), set),
            (Ctor::Br, br),
        ];
        ctor_list().into_iter().map(|k| built.iter().find(|(b, _)| *b == k).expect("interp builds every constructor").1).collect()
    }
    /// `M p R k`, of type `G S` for `p : Prog S T` and `k : G T`.
    pub fn meaning(&self, c: &mut Cx, p: At, k: At, me: &MeaningEnv) -> Expr {
        let r = me.r;
        let gfam = c.lam(sort(2), |c, a| self.g(c, r, me.mem.mem, c.at(a)));
        let mut args = vec![gfam, c.at(k)];
        args.extend(self.interp(c, me));
        apps(c.at(p), args)
    }
    /// `GoodNat N = Pi P:(Nat2 -> Sort3). P 0 -> (Pi j. P j -> P (S j)) -> P N`: induction over fuel, as a hypothesis.
    pub fn good_nat(&self, c: &mut Cx, fuel: At) -> Expr {
        c.pi(arrow(nat2(), sort(3)), |c, p| {
            let p0 = app(c.at(p), nat2_lit(0));
            c.pi(p0, |c, _| {
                let step = c.pi(nat2(), |c, j| {
                    let succ = c.lam(sort(2), |c, cc| {
                        c.lam(c.at(cc), |c, b| {
                            let ct = arrow(c.at(cc), c.at(cc));
                            c.lam(ct, |c, s| app(c.at(s), apps(c.at(j), vec![c.at(cc), c.at(b), c.at(s)])))
                        })
                    });
                    arrow(app(c.at(p), c.at(j)), app(c.at(p), succ))
                });
                c.pi(step, |c, _| app(c.at(p), c.at(fuel)))
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One leaf constructor per row class (`Const`, `Word`, `Bit`, `Unary`, `Mem11`, `Mem20`, `Set`) and the four
    /// structural ones (`If`, `Call`, `CallIndirect`, `Br`).
    #[test]
    fn ctor_list_has_the_eleven_constructors() {
        assert_eq!(ctor_list().len(), 11);
    }
}
