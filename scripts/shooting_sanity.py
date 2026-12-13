#!/usr/bin/env python3
"""Independent double-precision shooting sanity check of the threshold function Phi(c)
and the minimal speed c* (NOT a proof; illustration only, cf. Section 9 of the paper).

Variables (log n, w = -p/n, L = logit m) on the two-dimensional unstable manifold of
P1 = (1, 0, 0) of the desingularised system
    n' = p,  p' = -c p - n (1-n)(1-m),  m' = (kappa/c) m (1-m) n.
Orbits start at distance u0 = 1e-7 from P1 along the linearised unstable manifold with a
prescribed initial logit m; an orbit "overshoots" if n reaches 0 (detected by blow-up of w)
or if, once log n < -80 with m frozen, w exceeds the upper root of the linear Riccati
equation.  Phi(c) = smallest far-field density reached by a non-overshooting orbit, found
by bisection on the initial logit m.  Requires numpy and scipy.
Run:  python3 scripts/shooting_sanity.py      (takes a few minutes)
"""
import math
import sys
from scipy.integrate import solve_ivp

def classify(c, kap, L0, u0=1e-7):
    mu = (-c + math.sqrt(c * c + 4)) / 2
    y0 = [math.log1p(-u0), mu * u0 / (1 - u0), L0]
    def f(t, Y):
        ln, w, L = Y
        n = math.exp(ln); m = 1 / (1 + math.exp(-L))
        return [-w, w * w - c * w + (1 - n) * (1 - m), kap * n / c]
    def blow(t, Y): return Y[1] - 4 * c
    blow.terminal = True; blow.direction = 1
    def tiny(t, Y): return Y[0] + 80
    tiny.terminal = True; tiny.direction = -1
    sol = solve_ivp(f, [0, 1e5], y0, method="DOP853", rtol=1e-11, atol=1e-13, events=[blow, tiny])
    if sol.t_events[0].size:
        return "over", None
    ln, w, L = sol.y[:, -1]
    m = 1 / (1 + math.exp(-L)); g = 1 - m
    if c * c < 4 * g:
        return "over", m
    lp = (c + math.sqrt(c * c - 4 * g)) / 2
    return ("ok", m) if w <= lp else ("over", m)

def Phi(c, kap, a=-60.0, b=200.0, iters=48):
    """Bisection on the initial logit m: a overshoots, b does not."""
    assert classify(c, kap, b)[0] == "ok" and classify(c, kap, a)[0] == "over"
    for _ in range(iters):
        mid = (a + b) / 2
        if classify(c, kap, mid)[0] == "ok": b = mid
        else: a = mid
    return classify(c, kap, b)[1]

if __name__ == "__main__":
    kap = 1.0
    print("kappa = 1: pulled (Phi(c0) - mbar ~ 0) versus pushed (Phi(c0) - mbar > 0)")
    res = {}
    for mb in [52 / 77, 0.70, 0.75, 0.80]:
        c0 = 2 * math.sqrt(1 - mb); d = Phi(c0, kap) - mb; res[mb] = d
        print("  mbar = %.6f  c0 = %.6f  Phi(c0) - mbar = %.3e" % (mb, c0, d))
    mb = 0.9; lo, hi = 2 * math.sqrt(1 - mb), 1.2
    for _ in range(22):
        mid = (lo + hi) / 2
        if Phi(mid, kap) <= mb: hi = mid
        else: lo = mid
    print("kappa = 1, mbar = 0.9: numerical c* ~ %.5f   (paper, Table 4: 0.69250)" % hi)
    vals = {}
    for c in [0.30, 0.36]:
        vals[c] = 1 - Phi(c, kap)
        print("kappa = 1, c = %.2f: 1 - Phi(c) ~ %.3e" % (c, vals[c]))
    print("(paper, Section 9: 1.30e-4 at c = 0.30 and 1.79e-3 at c = 0.36)")
    consistent = (all(res[m] < 1e-6 for m in [52 / 77, 0.70, 0.75]) and res[0.80] > 1e-4
                  and abs(hi - 0.69250) < 5e-5
                  and abs(vals[0.30] - 1.30e-4) < 0.01e-4 and abs(vals[0.36] - 1.79e-3) < 0.01e-3)
    print("CONSISTENT WITH THE PAPER" if consistent else "MISMATCH WITH THE PAPER")
    sys.exit(0 if consistent else 1)
