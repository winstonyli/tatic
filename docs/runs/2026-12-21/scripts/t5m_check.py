"""t5m check: compare measured answers (term 4) with F(d)=2d^2+2d-1 and with the stale-read model
(iterations k>=2^29 read slot 0 = s = d-2^29+1 instead of d: value = F - (d-2^29+1)*(d-s))."""
W = 1 << 29
F = lambda x: 2*x*x + 2*x - 1
def model(d):
    if d < W: return F(d)
    s = d - W + 1
    return F(d) - (d - W + 1) * (d - s)
meas = {536870000: 576458794873739999, 536870912: 576460752840294400, 536870913: 576460754450907141, 600000000: 686107829677969920}
for d, m in meas.items():
    print(d, "measured", m, "F", F(d), "equal F", m == F(d), "model", model(d), "equal model", m == model(d))
