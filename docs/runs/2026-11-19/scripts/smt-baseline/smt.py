"""Converter: a church-bv law `lhs = rhs` (show syntax) to SMT-LIB2 QF_BV at width W (semantics of OP_INFO in
crates/church-bv/src/rewrite/term.rs). Scratch only, not part of tatic."""

VARS = ["x", "y", "z"]
BIN = {"add": "bvadd", "sub": "bvsub", "and": "bvand", "or": "bvor", "xor": "bvxor"}
SHIFT = {"shl1": "bvshl", "shr1": "bvlshr"}


def parse(s):
    """`0`, `-1`, a variable, or `op(a, b)` -> nested tuples."""
    i = 0

    def go():
        nonlocal i
        start = i
        while i < len(s) and s[i] not in "(), ":
            i += 1
        name = s[start:i]
        if i < len(s) and s[i] == "(":
            i += 1
            a = go()
            assert s[i:i + 2] == ", ", s
            i += 2
            b = go()
            assert s[i] == ")", s
            i += 1
            return (name, a, b)
        return name

    t = go()
    assert i == len(s), "trailing input in " + s
    return t


def to_smt(t, w):
    if isinstance(t, str):
        if t == "0":
            return f"(_ bv0 {w})"
        if t == "-1":
            return f"(bvnot (_ bv0 {w}))"
        assert t in VARS, "unknown leaf " + t
        return t
    op, a, b = t
    if op in BIN:
        return f"({BIN[op]} {to_smt(a, w)} {to_smt(b, w)})"
    if op in SHIFT:
        assert b == "0", "shift's second argument is not 0: " + str(b)
        return f"({SHIFT[op]} {to_smt(a, w)} (_ bv1 {w}))"
    raise ValueError("unsupported op " + op)


def header(w):
    return "(set-logic QF_BV)\n(set-option :produce-models true)\n" + "".join(
        f"(declare-const {v} (_ BitVec {w}))\n" for v in VARS)


def law_script(lhs, rhs, w):
    """unsat = the law holds at width w; sat = counterexample, printed by the get-value."""
    return header(w) + f"(assert (not (= {to_smt(parse(lhs), w)} {to_smt(parse(rhs), w)})))\n(check-sat)\n(get-value (x y z))\n"


def eval_script(lhs, rhs, w, inputs):
    """One push/pop per input tuple: fix x, y, z and ask for both sides' values."""
    L, R = to_smt(parse(lhs), w), to_smt(parse(rhs), w)
    out = [header(w), f"(define-fun lv () (_ BitVec {w}) {L})\n(define-fun rv () (_ BitVec {w}) {R})\n"]
    for vals in inputs:
        out.append("(push 1)\n")
        out += [f"(assert (= {v} (_ bv{n} {w})))\n" for v, n in zip(VARS, vals)]
        out.append("(check-sat)\n(get-value (lv rv))\n(pop 1)\n")
    return "".join(out)


def read_laws(path):
    """The held-out file's laws in order (header line skipped), as (lhs, rhs) strings."""
    lines = [l.strip() for l in open(path, encoding="utf-8").read().splitlines()[1:]]
    return [tuple(l.split(" = ")) for l in lines if " = " in l]
