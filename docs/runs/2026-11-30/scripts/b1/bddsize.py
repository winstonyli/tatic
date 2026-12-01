"""Python reference BDD sizes (reduced from rules_bdd.py; quasi-reduced count computed here) for a rule at width n, interleaved order."""
import sys
import church as ch
RM = ch.RULES
sys.setrecursionlimit(1000000)

def sizes(lhs, rhs, n):
    k = max(RM.nvars(lhs) | RM.nvars(rhs) | {0}) + 1
    m = RM.Mgr(limit=50_000_000, tlimit=600.0)
    cache = {}
    Lr = RM.evalt(m, lhs, n, k, 'il', cache); Rr = RM.evalt(m, rhs, n, k, 'il', cache)
    Lv = n * k
    def qr(roots):
        seen = set(); st = [(r, 0) for r in roots]
        while st:
            u, lv = st.pop()
            if lv >= Lv: continue
            if (u, lv) in seen: continue
            seen.add((u, lv))
            if u >= 2 and m.var[u] == lv:
                st.append((m.lo[u], lv + 1)); st.append((m.hi[u], lv + 1))
            else:
                st.append((u, lv + 1))
        return len(seen)
    return dict(red_l=m.size(Lr), red_r=m.size(Rr), red_both=m.size(Lr + Rr), qr_l=qr(Lr), qr_r=qr(Rr), qr_both=qr(Lr + Rr), eq=(Lr == Rr), apply_calls=len(m.memo), mk_nodes=len(m.var) - 2)
