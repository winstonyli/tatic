//! The one statement (D4; `docs/superpowers/specs/2026-11-10-v08-recursion-once-design.md`), trusted: what it means for
//! the machine's code of a module entry to simulate the entry's source, for every fuel.
//!
//! For fuel `N` with `GoodNat N`, every answer sort `R`, the abstract memory `Mem al nx ld st` (a sort `Mem`, an
//! allocator `al : Mem -> V -> V` with its next memory `nx : Mem -> V -> Mem`, a load `ld : Mem -> V -> V -> V` and a
//! store `st : Mem -> V -> V -> V -> Mem`), out-of-fuel answer `z`, arguments `a_i`, memory `mu`, machine continuation
//! `km` and source continuation `ks`, the LAW of an entry is
//!
//! ```text
//! (Pi a mu. km a mu = ks a mu) -> N H timeout Bm (frame a..) mu km = N Hs ts Bs a.. mu ks
//! ```
//!
//! `Bm = \env fr mu k. M (prog code) fr 0 mu`, the body's answer passed to `k`, is the machine's step; `N H timeout Bm`
//! unrolls it `N` times from `timeout` (`H = Fr -> Mem -> Ret -> R`, `Ret = V -> Mem -> R`). A `Call(j)` continues into
//! the module's table `\i fr mu k. (i == own) (env fr mu k) ((i == c) (N H timeout Bm_c fr mu k) .. z)`: the entry's own
//! position runs the `env` the fixpoint hands it, a callee its own fixpoint over the same fuel, anything else answers
//! `z`. `Bs = \g x.. mu ks. src`,
//! built by the entry's source closure (`SrcFn`, which takes the memory `mu` and a continuation of the answer and the
//! memory after it) over the telescope's variables, is the source's step, unrolled the same way
//! (`Hs = V^m -> Mem -> (V -> Mem -> R) -> R`). Every law, the motive, the step and the hypothesis of the generator's
//! induction (`sim.rs`, untrusted) share ONE telescope `d, a.., mu, km, ks, rel` after the head `.. R z Mem al nx ld
//! st` (`head_tys`). `d` is a numeral binder that lifts the
//! induction motive to Sort3 (the kernel is not cumulative); it is vestigial in the statement. The frame is `Fr`, padded
//! with zeros to the module's width (the widest entry's width, or the widest `CallIndirect` table's). Only the `alloc`, `load` and
//! `store` rows (`Mem11` and `Mem20`) read or write the memory: every other row passes it along, and a return compares the
//! memory too.
//!
//! `statement` builds the proposition and `sim.rs` proves it; both take the same pieces from here, so the generator
//! cannot prove another statement than the one the kernel checks it against.
use super::*;
use std::cell::RefCell;

/// What a source builder is given: the answer sort `r`, the entry's own fixpoint variable `g`, its parameters, the probe
/// `ch` that stands for `choose` (`Ctxt::ch`), the outer fuel, the entry's own module
/// position and the callees' source functions (`S_N^c`, by module position); a closure call's table is the site's own
/// (`Src::Apply`'s class).
pub struct SEnv {
    pub n: usize,
    pub r: At,
    /// The statement's abstract memory `Mem al nx ld st`.
    pub mem: MemMarks,
    /// The `R`-typed answer a Word guard's else branch takes (the statement's out-of-fuel answer `z`).
    pub z: At,
    pub g: At,
    pub params: Vec<At>,
    pub ch: At,
    pub fuel: At,
    pub own: usize,
    pub callees: Vec<(usize, At)>,
}

impl SEnv {
    /// `choose R cond t e`, through the probe.
    pub fn choose(&self, c: &Cx, cond: Expr, t: Expr, e: Expr) -> Expr {
        apps(c.at(self.ch), vec![c.at(self.r), cond, t, e])
    }
    /// The function at module position `pos`: `g` for the entry itself (`pos == own`), else the callee's `S_N^pos`.
    pub fn callee(&self, pos: usize) -> At {
        if pos == self.own {
            self.g
        } else {
            self.callees.iter().find(|(p, _)| *p == pos).unwrap_or_else(|| panic!("no callee at position {pos}")).1
        }
    }
    /// The continuation `\res mu2. k res mu2` handed to a callee, lifted so the rest of the source it holds is not copied
    /// each time the call is moved under more binders.
    fn kont(&self, c: &mut Cx, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
        let kont = c.lam(bv_ty(self.n), |c, res| {
            let mem = c.at(self.mem.mem);
            c.lam(mem, |c, mu2| k(c, c.at(res), c.at(mu2)))
        });
        c.lift(kont)
    }
    /// The function at module position `pos` applied to `args` at the memory `mu`, its answer and final memory passed
    /// to `k`: `g args mu (\res mu2. k res mu2)` for the entry itself (`pos == own`), `S_N^pos args mu (..)` for a callee.
    pub fn call(&self, c: &mut Cx, pos: usize, args: &[At], mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
        let f = self.callee(pos);
        let kont = self.kont(c, k);
        let mut xs: Vec<Expr> = args.iter().map(|a| c.at(*a)).collect();
        xs.push(mu);
        xs.push(kont);
        apps(c.at(f), xs)
    }
    /// A closure call: the function whose table index is the word `idx`, over the members of the site's class `class` (a
    /// `Dispatch` of the width of `args`, the env word among them; no member, so `z`, when it is empty), applied to them at
    /// the memory `mu`, its answer and memory passed to `k`. `(idx == p1)
    /// (call p1) ((idx == p2) (call p2) .. z)`, each `call p` the static call at `p` and each test a `choose` on `eq_bit`, but for the test of the function's own index, which is read as the lowering emits it, a guarded `eq` row and an `if` on its word (the machine's `CallIndirect`
    /// builds the same chain through `dispatch_chain`); an index outside the set answers `z`. `k` is bound once, outside
    /// the chain.
    pub fn call_dyn(&self, c: &mut Cx, idx: Expr, args: &[At], class: &Dispatch, mu: Expr, k: &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr {
        let kont = self.kont(c, k);
        // a class that holds the function itself is read own first, `(idx == own) (call own) (the chain over the class less own)`:
        // the members are distinct, so the order is free, and the lowering guards every such site the same way (`Dispatch::without`)
        let own = class.members.contains(&self.own).then_some(self.own);
        let set: Vec<usize> = own.into_iter().chain(class.without(self.own).members).collect();
        let z = c.at(self.z);
        dispatch_chain(c, &set, z, &mut |c, p, rest| {
            let mut xs: Vec<Expr> = args.iter().map(|a| c.at(*a)).collect();
            xs.push(mu);
            xs.push(kont);
            if own == Some(p) {
                // the lowering's `eq` row (a guarded word site, total) then `if` (the word tested nonzero)
                let (n, lp) = (self.n, lit(self.n, p as u128));
                let dom = app2(constant_n(dom_true, n), idx.clone(), lp.clone());
                let cond = app(constant_n(nonzero, n), app2(constant_n(eq_word, n), idx, lp));
                let inner = self.choose(c, cond, apps(c.at(self.callee(p)), xs), rest);
                return self.choose(c, dom, inner, c.at(self.z));
            }
            let cond = app2(eq_bit(self.n), idx, lit(self.n, p as u128));
            self.choose(c, cond, apps(c.at(self.callee(p)), xs), rest)
        })
    }
}

/// The source in continuation-passing form: given the environment, the memory `mu` it starts at (an `Expr`: after a
/// store or an allocation it is a computed term, not a mark) and the final continuation, which takes the answer and the
/// memory after, its meaning.
pub type SrcFn<'a> = dyn Fn(&mut Cx, &SEnv, Expr, &dyn Fn(&mut Cx, Expr, Expr) -> Expr) -> Expr + 'a;

/// One function of a module: its record and its source closure. Its table index is its position in the module's list.
pub struct ModEntry<'a> {
    pub entry: &'a Entry,
    pub src: &'a SrcFn<'a>,
}

/// The module's records by position, as the shape check, the table list and the cycle check take them.
pub(super) fn records_of<'a>(module: &[Option<ModEntry<'a>>]) -> Vec<Option<&'a Entry>> {
    module.iter().map(|e| e.as_ref().map(|e| e.entry)).collect()
}

/// The module's machine at its frame width: the widest record's locals (its width and scratch slots), or the widest closure call's (a call of any
/// width builds its callee's frame, so that width is a frame width even when no record has that many words).
pub(super) fn widen<'t>(m: &Machine<'t>, module: &[Option<ModEntry>], tables: &[Dispatch]) -> Machine<'t> {
    let mut fw = 0;
    for e in module.iter().flatten() {
        let named = named_tables(&e.entry.code, tables);
        fw = fw.max(e.entry.locals(m.table)).max(named.iter().map(|(_, d)| d.width).max().unwrap_or(0));
    }
    Machine { fw, ..*m }
}

/// The statement's two clauses a mutant may weaken (O3): how the continuation relation hypothesis is stated, and whether
/// the fuel is quantified. Private to the machine module; the one public entry, `statement`, passes `FIXED`.
/// Deliberately not `cfg(test)`: the mutation tests then check the same compiled statement code that ships, rather than
/// a test-only variant of the trusted builder (decided 2026-11-11, f1).
pub(super) struct Clauses {
    /// The relation's body for `r, km, ks, a, mu`: `Id(R, km a mu, ks a mu)` in `FIXED`.
    pub relate: fn(&mut Cx, At, At, At, At, At) -> Expr,
    /// `Pi N (GoodNat N)` in the statement (and the proof); false states it at one fixed fuel numeral.
    pub quantify_fuel: bool,
}

fn relate_fixed(c: &mut Cx, r: At, km: At, ks: At, a: At, mu: At) -> Expr {
    id(c.at(r), app2(c.at(km), c.at(a), c.at(mu)), app2(c.at(ks), c.at(a), c.at(mu)))
}

pub(super) const FIXED: Clauses = Clauses { relate: relate_fixed, quantify_fuel: true };

/// The sizes one entry is generated at: `m` parameters over the machine `w`, and the clauses the telescope is stated with.
#[derive(Clone, Copy)]
pub(super) struct G<'t> {
    pub w: Machine<'t>,
    pub m: usize,
    pub cl: &'t Clauses,
}

impl<'t> G<'t> {
    /// An entry's sizes under the real (unweakened) clauses.
    pub fn fixed(w: Machine<'t>, m: usize) -> Self {
        G { w, m, cl: &FIXED }
    }
    pub fn v(&self) -> Expr {
        self.w.v()
    }
    /// `Ret = V -> Mem -> R`: an answer and the memory it leaves, the machine's and the source's alike.
    pub fn ret_m(&self, c: &Cx, r: At, mem: At) -> Expr {
        arrow(self.v(), arrow(self.w.mem(c, mem), c.at(r)))
    }
    /// `H = Fr -> Mem -> Ret -> R`.
    pub fn hm(&self, c: &Cx, r: At, mem: At) -> Expr {
        let (mt, ret) = (self.w.mem(c, mem), self.ret_m(c, r, mem));
        arrow(self.w.fr(), arrow(mt, arrow(ret, c.at(r))))
    }
    /// `Hs = V^m -> Mem -> Ret -> R`.
    pub fn hs(&self, c: &Cx, r: At, mem: At) -> Expr {
        (0..self.m).fold(arrow(self.w.mem(c, mem), arrow(self.ret_m(c, r, mem), c.at(r))), |acc, _| arrow(self.v(), acc))
    }
    /// `Pi a mu. Id(R, km a mu, ks a mu)`.
    pub fn rel_ty(&self, c: &mut Cx, r: At, mem: At, km: At, ks: At) -> Expr {
        let (w, relate) = (self.w, self.cl.relate);
        c.pi(self.v(), |c, a| {
            let mt = w.mem(c, mem);
            c.pi(mt, |c, mu| relate(c, r, km, ks, a, mu))
        })
    }
    /// The frame holding the parameters `args`, zeros after.
    pub fn frame(&self, args: &[Expr]) -> Expr {
        self.w.frame(args)
    }
    /// `timeout = \fr mu k. z`.
    pub fn tm(&self, c: &mut Cx, r: At, mem: At, z: At) -> Expr {
        let w = self.w;
        c.lam(w.fr(), |c, _| {
            let mt = w.mem(c, mem);
            c.lam(mt, |c, _| {
                let ret = self.ret_m(c, r, mem);
                c.lam(ret, |c, _| c.at(z))
            })
        })
    }
    /// `ts = \x.. mu k. z`.
    pub fn ts(&self, c: &mut Cx, r: At, mem: At, z: At) -> Expr {
        let n = self.w.n;
        let args: Vec<Ty> = (0..self.m).map(|_| ty!(|_c, _x| bv_ty(n))).collect();
        tele(c, &args, &mut vec![], &lam, &mut |c, _| {
            let mt = self.w.mem(c, mem);
            c.lam(mt, |c, _| {
                let rs = self.ret_m(c, r, mem);
                c.lam(rs, |c, _| c.at(z))
            })
        })
    }
    /// `Bm = \env fr mu k. M (prog code) fr 0 mu`, the body's answer passed to `k`; `ch` is the probe, and `table`
    /// builds the module's callee environment from `env` (the entry's own fuel-unrolled step).
    #[allow(clippy::too_many_arguments)]
    pub fn bm(&self, c: &mut Cx, r: At, mem: MemMarks, z: At, ch: At, code: &[Ins], arities: &[Option<usize>], tables: &[Dispatch], table: &dyn Fn(&mut Cx, At) -> (Expr, Vec<(usize, At)>)) -> Expr {
        let (w, n) = (self.w, self.w.n);
        // the arm's tables are the ones this piece's own code names (spec D1a), from the code its program is built from
        let named = named_tables(code, tables);
        let hm = self.hm(c, r, mem.mem);
        c.lam(hm, |c, env| {
            c.lam(w.fr(), |c, fr| {
                let mt = w.mem(c, mem.mem);
                c.lam(mt, |c, mu| {
                    let rm = self.ret_m(c, r, mem.mem);
                    c.lam(rm, |c, k| {
                        let base = c.mark(w.v());
                        let p = w.prog(c, code, 0, base, arities, tables);
                        let p = c.mark(p);
                        let st_ty = prod(w.v(), c.at(base));
                        let kk = c.lam(w.fr(), |c, _| {
                            c.lam(st_ty, |c, st| {
                                let mt = w.mem(c, mem.mem);
                                c.lam(mt, |c, mu2| w.split(c, r, w.v(), base, st, |c, y, _| app2(c.at(k), c.at(y), c.at(mu2))))
                            })
                        });
                        let kk = c.mark(kk);
                        let (tbl, direct) = table(c, env);
                        let tbl = c.mark(tbl);
                        // a `Br` continues into the entry's own previous-fuel step at a frame and memory, with this
                        // activation's `k`: a restart consumes one fuel, as `Call(own)` does
                        let restart = c.lam(w.fr(), |c, fr2| {
                            let mt = w.mem(c, mem.mem);
                            c.lam(mt, |c, mu2| app3(c.at(env), c.at(fr2), c.at(mu2), c.at(k)))
                        });
                        let restart = c.mark(restart);
                        let m = w.meaning(c, p, kk, &MeaningEnv { r, mem, ch, z, calls: tbl, restart, named: &named, direct: &direct });
                        app3(m, c.at(fr), lit(n, 0), c.at(mu))
                    })
                })
            })
        })
    }
    /// `Bs = \g x.. mu ks. src`, `src` built by the entry's source closure at the memory `mu`; `fuel` and `callees` are the
    /// module's.
    #[allow(clippy::too_many_arguments)]
    pub fn bs(&self, c: &mut Cx, r: At, mem: MemMarks, z: At, ch: At, src: &SrcFn, fuel: At, own: usize, callees: &[(usize, At)]) -> Expr {
        let n = self.w.n;
        let hs = self.hs(c, r, mem.mem);
        c.lam(hs, |c, g| {
            let vs: Vec<Ty> = (0..self.m).map(|_| ty!(|_c, _x| bv_ty(n))).collect();
            tele(c, &vs, &mut vec![], &lam, &mut |c, xs| {
                let mt = self.w.mem(c, mem.mem);
                c.lam(mt, |c, mu| {
                    let rs = self.ret_m(c, r, mem.mem);
                    c.lam(rs, |c, ks| {
                        let env = SEnv { n, r, mem, z, g, params: xs.to_vec(), ch, fuel, own, callees: callees.to_vec() };
                        src(c, &env, c.at(mu), &|c, v, after| app2(c.at(ks), v, after))
                    })
                })
            })
        })
    }
    /// The binders of an entry's law (after `N gn R z Mem al nx ld st`) and of the induction's motive, step and
    /// hypothesis: ONE telescope, the dummy numeral that lifts the motive to Sort3, then `d, a_0..a_{m-1}, mu, km, ks, rel`.
    pub fn binders(&self, c: &mut Cx, r: At, mem: At, wrap: &dyn Fn(Expr, Expr) -> Expr, body: &mut dyn FnMut(&mut Cx, &[At]) -> Expr) -> Expr {
        let (g, n, m) = (self, self.w.n, self.m);
        let mut tys: Vec<Ty> = vec![ty!(|_c, _x| nat2())];
        tys.extend((0..m).map(|_| ty!(|_c, _x| bv_ty(n))));
        tys.push(ty!(|c, _x| g.w.mem(c, mem)));
        tys.push(ty!(|c, _x| g.ret_m(c, r, mem)));
        tys.push(ty!(|c, _x| g.ret_m(c, r, mem)));
        tys.push(ty!(|c, x| g.rel_ty(c, r, mem, x[m + 2], x[m + 3])));
        tele(c, &tys, &mut vec![], wrap, body)
    }
}

/// The five binders `Mem al nx ld st` that follow `x[at - 1]` in a telescope: the abstract memory the statement
/// quantifies, in `Sort0`, with an allocator's address and next memory, a load and a store.
pub(super) fn mem_tys<'a>(w: Machine<'a>, at: usize) -> Vec<Ty<'a>> {
    let v = w.v();
    vec![
        ty!(|_c, _x| sort(0)),
        ty!(|c, x| arrow(c.at(x[at]), arrow(v, v))),
        ty!(|c, x| arrow(c.at(x[at]), arrow(v, c.at(x[at])))),
        ty!(|c, x| arrow(c.at(x[at]), arrow(v, arrow(v, v)))),
        ty!(|c, x| arrow(c.at(x[at]), arrow(v, arrow(v, arrow(v, c.at(x[at])))))),
    ]
}

/// The telescope `N gn R z Mem al nx ld st` (the proof adds its callees' laws after it).
pub(super) fn head_tys<'a>(w: Machine<'a>) -> Vec<Ty<'a>> {
    let mut tys: Vec<Ty<'a>> = vec![ty!(|_c, _x| nat2()), ty!(|c, x| w.good_nat(c, x[0])), ty!(|_c, _x| sort(0)), ty!(|c, x| c.at(x[2]))];
    tys.extend(mem_tys(w, 4));
    tys
}

/// `body` built under the probe `CH : ch_ty()`, then `choose_fn` put in for it: how the statement gets the real choice.
/// The proof is built under the same probe and applied to `choose_fn` (`machine/sim.rs#prove`), so both state the
/// same terms (`choose_fn`).
pub(super) fn through_probe(body: impl FnOnce(&mut Cx, At) -> Expr) -> Expr {
    let open = Cx::default().under(ch_ty(), body);
    tatic_kernel::instantiate_all(&open, &[choose_fn()])
}

/// An entry's pieces as marks at the base depth of a statement or proof: its `Bm` and `Bs`, and the fixpoints
/// `N H timeout Bm` and `N Hs ts Bs`, all through the probe.
#[derive(Clone, Copy)]
pub(super) struct Real {
    pub bm: At,
    pub bs: At,
    pub hc: At,
    pub sc: At,
}

/// The module at one context: the probe `ch`, the fuel `N`, the answer sort `r` and `z`, with the pieces of each entry
/// built on demand at the depth this was made, so every mark is valid under all deeper binders.
pub(super) struct Ctxt<'a> {
    pub w: Machine<'a>,
    pub module: &'a [Option<ModEntry<'a>>],
    /// The choice every piece is built through: the probe `CH` (`through_probe`), or a test's `choose_fn`.
    pub ch: At,
    pub fuel: At,
    pub r: At,
    pub z: At,
    /// The statement's abstract memory `Mem al nx ld st`.
    pub mem: MemMarks,
    pub hm: At,
    pub tm: At,
    /// `arities[j]`: the words position `j` pops (`None`: no entry there).
    pub arities: Vec<Option<usize>>,
    /// The module's table list (`machine::Dispatch`), which a `CallIndirect` indexes.
    pub tables: &'a [Dispatch],
    /// The clauses the entries' telescopes are stated with (`FIXED` unless a test weakens them).
    cl: &'a Clauses,
    memo: RefCell<Vec<Option<Real>>>,
    building: RefCell<Vec<usize>>,
}

impl<'a> Ctxt<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(c: &mut Cx, w: Machine<'a>, module: &'a [Option<ModEntry<'a>>], tables: &'a [Dispatch], ch: At, fuel: At, r: At, z: At, mem: MemMarks) -> Self {
        let g0 = G::fixed(w, 0);
        let hm = {
            let e = g0.hm(c, r, mem.mem);
            c.mark(e)
        };
        let tm = {
            let e = g0.tm(c, r, mem.mem, z);
            c.mark(e)
        };
        let arities = module.iter().map(|e| e.as_ref().map(|e| e.entry.width)).collect();
        Ctxt { w, module, ch, fuel, r, z, mem, hm, tm, arities, tables, cl: &FIXED, memo: RefCell::new(vec![None; module.len()]), building: RefCell::new(vec![]) }
    }
    pub fn entry(&self, k: usize) -> &'a ModEntry<'a> {
        self.module.get(k).and_then(|e| e.as_ref()).unwrap_or_else(|| panic!("no module entry at position {k}"))
    }
    pub fn g(&self, k: usize) -> G<'a> {
        G { w: self.w, m: self.entry(k).entry.width, cl: self.cl }
    }
    /// An entry's table: `\i fr mu kont. (i == p1) (f1 fr mu kont) ((i == p2) (f2 fr mu kont) .. z)` over its picks
    /// `(p, f)` in order, the list `machine/prog.rs#MeaningEnv`'s `direct` also gets (`bm_bs`), so the two agree.
    fn table(&self, c: &mut Cx, picks: &[(usize, At)]) -> Expr {
        let (w, r, z, n) = (self.w, self.r, self.z, self.w.n);
        c.lam(w.v(), |c, i| {
            c.lam(w.fr(), |c, fr| {
                let mt = w.mem(c, self.mem.mem);
                c.lam(mt, |c, mu| {
                    let rm = G::fixed(w, 0).ret_m(c, r, self.mem.mem);
                    c.lam(rm, |c, kont| {
                        let pick = |c: &Cx, pos: usize, yes: Expr, no: Expr| app3(app2(eq_bv(n), c.at(i), lit(n, pos as u128)), c.at(r), yes, no);
                        let mut acc = c.at(z);
                        for (pos, f) in picks.iter().rev() {
                            acc = pick(c, *pos, app3(c.at(*f), c.at(fr), c.at(mu), c.at(kont)), acc);
                        }
                        acc
                    })
                })
            })
        })
    }
    /// `Bm_k` and `Bs_k`; the callees' pieces are those of `real`.
    fn bm_bs(&self, c: &mut Cx, k: usize) -> (Expr, Expr) {
        let (e, g) = (self.entry(k), self.g(k));
        let cs: Vec<(usize, Real)> = callees(k, &e.entry.code, self.tables).into_iter().map(|p| (p, self.real(c, p))).collect();
        let bm = g.bm(c, self.r, self.mem, self.z, self.ch, &e.entry.code, &self.arities, self.tables, &|c, env| {
            // the entry's own position first, then its callees': the table's chain and the direct arms read this one list
            let picks: Vec<(usize, At)> = std::iter::once((k, env)).chain(cs.iter().map(|(p, re)| (*p, re.hc))).collect();
            (self.table(c, &picks), picks)
        });
        let scs: Vec<(usize, At)> = cs.iter().map(|(p, re)| (*p, re.sc)).collect();
        let bs = g.bs(c, self.r, self.mem, self.z, self.ch, e.src, self.fuel, k, &scs);
        (bm, bs)
    }
    /// Entry `k`'s pieces, built once: the statement's and the proof's alike.
    pub fn real(&self, c: &mut Cx, k: usize) -> Real {
        let cached = self.memo.borrow()[k];
        if let Some(re) = cached {
            return re;
        }
        assert!(!self.building.borrow().contains(&k), "the module's calls form a cycle through position {k} (call_cycle rules this out before a statement is built)");
        self.building.borrow_mut().push(k);
        let g = self.g(k);
        let (bm, bs) = self.bm_bs(c, k);
        // `bm` is lifted: it grows with the module and every use moves it. `bs` is not: lifted, it becomes a closed
        // prefix the kernel instantiates once per argument list (`docs/tier-cycle/`, "Unary closure calls nested
        // (2026-11-14)").
        let (bm, bs) = (c.mark(c.lift(bm)), c.mark(bs));
        let (hs, ts) = (g.hs(c, self.r, self.mem.mem), g.ts(c, self.r, self.mem.mem, self.z));
        let (hs, ts) = (c.mark(hs), c.mark(ts));
        let hc = c.mark(apps(c.at(self.fuel), vec![c.at(self.hm), c.at(self.tm), c.at(bm)]));
        let sc = c.mark(apps(c.at(self.fuel), vec![c.at(hs), c.at(ts), c.at(bs)]));
        self.building.borrow_mut().pop();
        let re = Real { bm, bs, hc, sc };
        self.memo.borrow_mut()[k] = Some(re);
        re
    }
    /// The law of entry `k`: `Pi d x.. mu km ks rel. Id(R, N H timeout Bm_k (frame x..) mu km, N Hs ts Bs_k x.. mu ks)`.
    pub fn law(&self, c: &mut Cx, k: usize) -> Expr {
        let g = self.g(k);
        let re = self.real(c, k);
        let r = self.r;
        g.binders(c, r, self.mem.mem, &pi, &mut |c, x| {
            let m = g.m;
            let args: Vec<Expr> = x[1..1 + m].iter().map(|a| c.at(*a)).collect();
            let (mu, km, ks) = (x[1 + m], x[2 + m], x[3 + m]);
            let l = app3(c.at(re.hc), g.frame(&args), c.at(mu), c.at(km));
            let rhs = apps(c.at(re.sc), [args, vec![c.at(mu), c.at(ks)]].concat());
            id(c.at(r), l, rhs)
        })
    }
}

/// A position on a cycle of the module's call graph, or `None`: its edges are each record's `callees` (the static
/// `Call` targets and the members of every `CallIndirect`'s table), self-edges excluded as `Ctxt::table`'s `own` branch takes them. `Ctxt::real` asserts there is none, so the gate
/// runs this before building a statement (D7).
pub fn call_cycle(records: &[Option<&Entry>], tables: &[Dispatch]) -> Option<usize> {
    fn visit(k: usize, edges: &[Vec<usize>], state: &mut [u8]) -> Option<usize> {
        state[k] = 1;
        for &j in &edges[k] {
            match state.get(j) {
                Some(1) => return Some(j),
                Some(0) => {
                    if let Some(p) = visit(j, edges, state) {
                        return Some(p);
                    }
                }
                _ => {}
            }
        }
        state[k] = 2;
        None
    }
    let edges: Vec<Vec<usize>> = records.iter().enumerate().map(|(k, r)| r.map_or(vec![], |e| callees(k, &e.code, tables))).collect();
    // 0 unseen, 1 on the path, 2 done
    let mut state = vec![0u8; records.len()];
    (0..records.len()).find_map(|k| if state[k] == 0 { visit(k, &edges, &mut state) } else { None })
}

/// `Pi N (GoodNat N) R z, law_entry`: entry `entry` of the module simulates its source, for every fuel. A single
/// function is a one-entry module, whose frame width is its own arity.
pub fn statement(m: &Machine, module: &[Option<ModEntry>], entry: usize, tables: &[Dispatch]) -> Expr {
    statement_with(m, module, entry, tables, &FIXED)
}

/// `statement` under the clauses `cl` (O3's seam; only `statement` passes anything but a test's weakening).
pub(super) fn statement_with(m: &Machine, module: &[Option<ModEntry>], entry: usize, tables: &[Dispatch], cl: &Clauses) -> Expr {
    through_probe(|c, ch| statement_in(c, ch, m, module, entry, tables, cl))
}

/// `statement_with` built in `c` through the choice `ch`.
pub(super) fn statement_in(c: &mut Cx, ch: At, m: &Machine, module: &[Option<ModEntry>], entry: usize, tables: &[Dispatch], cl: &Clauses) -> Expr {
    let w = widen(m, module, tables);
    if !cl.quantify_fuel {
        // `Pi R z, law_entry` at the fuel numeral 2
        let mut tys = vec![ty!(|_c, _x| sort(0)), ty!(|c, x| c.at(x[0]))];
        tys.extend(mem_tys(w, 2));
        return tele(c, &tys, &mut vec![], &pi, &mut |c, x| {
            let fuel = c.mark(nat2_lit(2));
            Ctxt { cl, ..Ctxt::new(c, w, module, tables, ch, fuel, x[0], x[1], MemMarks::of(x, 2)) }.law(c, entry)
        });
    }
    tele(c, &head_tys(w), &mut vec![], &pi, &mut |c, x| {
        Ctxt { cl, ..Ctxt::new(c, w, module, tables, ch, x[0], x[2], x[3], MemMarks::of(x, 4)) }.law(c, entry)
    })
}
