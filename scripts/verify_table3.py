#!/usr/bin/env python3
"""Exact rational verification of Table 3 (rational certificates for Theorem 1.4(b)).

Paper: "Linear determinacy of the minimal wave speed in a model of tumour invasion
with degenerate, cross-dependent diffusion" (A. Okpechi Calderon).

For each row (kappa, mbar, c1, eta, ell) this script recomputes, in exact rational
arithmetic (fractions.Fraction, no floating point anywhere in the decision), every
intermediate quantity of steps 1-6 in the proof of Theorem 1.4(b), applying the stated
conservative rounding directions, compares each value digit for digit with the printed
table, and checks
    sbar^2 >= Xi,   c1 >= c0 (i.e. c1^2 >= 4r),   delta_lower > pibar_ell.
Elementary facts used (as in the paper):
  (E1) e^x <= U_N(x) = sum_{k<=N} x^k/k! + x^(N+1)/((N+1)! (1 - x/(N+2)))  for 0 <= x < N+2;
  (E2) e^x >= sum_{k<=N} x^k/k!  for x >= 0;
  (E3) pi < 3.141593 (checked here via the classical bound pi < 355/113 < 3.141593).
Exit status 0 iff every check passes.  Run:  python3 scripts/verify_table3.py
"""
from fractions import Fraction as F
from math import factorial
import sys

def floor_to(x, d):
    """Round the rational x DOWN to d decimal places (exact)."""
    q = 10 ** d
    return F((x.numerator * q) // x.denominator, q)

def ceil_to(x, d):
    """Round the rational x UP to d decimal places (exact)."""
    q = 10 ** d
    return F(-((-x.numerator * q) // x.denominator), q)

def U(N, x):
    assert 0 <= x < N + 2
    s = sum(x ** k / factorial(k) for k in range(N + 1))
    return s + x ** (N + 1) / (factorial(N + 1) * (1 - x / (N + 2)))

def T(N, x):
    return sum(x ** k / factorial(k) for k in range(N + 1))

D = F  # decimal strings -> exact rationals
# printed rows: inputs and Table 3 entries
ROWS = [
    dict(kappa="1",   mb="0.99", c1="0.2039", eta="0.5",  ell="6",
         Xi="0.02157521", sbar="0.146886", wbar="0.175393", wl="1.052358", X="0.3491135",
         K="4.880981", V="131.759856", Ebar="0.751367", delta="0.275097", pibar="0.2741558"),
    dict(kappa="10",  mb="0.96", c1="0.4278", eta="0.35", ell="5",
         Xi="0.07901284", sbar="0.281093", wbar="0.3544465", wl="1.7722325", X="0.1699531",
         K="3.922885", V="50.54606", Ebar="0.474815", delta="0.39498", pibar="0.3947843"),
    dict(kappa="100", mb="0.85", c1="0.7891", eta="0.2",  ell="4.5",
         Xi="0.14267881", sbar="0.377729", wbar="0.5834145", wl="2.62536525", X="0.0724133",
         K="3.145857", V="23.239583", Ebar="0.243837", delta="0.487501", pibar="0.487388"),
]

ok = True
def check(cond, msg):
    global ok
    print(("  PASS  " if cond else "  FAIL  ") + msg)
    ok = ok and bool(cond)

PI_UP = F("3.141593")
check(F(355, 113) < PI_UP, "(E3) 355/113 < 3.141593, and pi < 355/113 (classical), so pi < 3.141593")

for row in ROWS:
    kappa, mb, c1, eta, ell = (D(row[k]) for k in ("kappa", "mb", "c1", "eta", "ell"))
    r = 1 - mb
    print(f"\nRow kappa={row['kappa']}, mbar={row['mb']}, c1={row['c1']}, eta={row['eta']}, ell={row['ell']}")
    check(c1 * c1 >= 4 * r, f"c1 >= c0 = 2 sqrt(1-mbar):  c1^2 - 4r = {float(c1*c1 - 4*r):.6g} >= 0")
    Xi = c1 * c1 - 4 * (1 - eta) * r                     # exact
    check(Xi == D(row["Xi"]), f"Xi = c1^2 - 4(1-eta) r = {Xi} (printed {row['Xi']})")
    # step 1: sbar = sqrt(Xi) rounded UP to 6 places; verify by squaring
    sbar = D(row["sbar"])
    check(sbar * sbar >= Xi, f"step 1: sbar^2 = {sbar*sbar} >= Xi")
    check((sbar - F(1, 10**6)) ** 2 < Xi, "step 1: sbar is the 6-place upward rounding of sqrt(Xi)")
    wbar = (c1 + sbar) / 2
    check(wbar == D(row["wbar"]), f"wbar = (c1 + sbar)/2 = {float(wbar)} (printed {row['wbar']})")
    wl = wbar * ell
    check(wl == D(row["wl"]), f"wbar*ell = {float(wl)} (printed {row['wl']})")
    # step 2: X = 1/U_16(wbar*ell) rounded DOWN to 7 places; X <= e^{-wbar ell} <= e^{-w+ ell}
    X = floor_to(1 / U(16, wl), 7)
    check(X == D(row["X"]), f"step 2: X = floor_7(1/U_16(wbar ell)) = {float(X)} (printed {row['X']})")
    # step 3: K_lower = kappa eta X/(c1 wbar) rounded DOWN to 6 places
    K = floor_to(kappa * eta * X / (c1 * wbar), 6)
    check(K == D(row["K"]), f"step 3: K_lower = {float(K)} (printed {row['K']})")
    # step 4: V = sum_{k<=25} K^k/k! rounded DOWN to 6 places; Ebar = mb/(r V) rounded UP to 6
    V = floor_to(T(25, K), 6)
    check(V == D(row["V"]), f"step 4: V = {float(V)} (printed {row['V']})")
    Ebar = ceil_to(mb / (r * V), 6)
    check(Ebar == D(row["Ebar"]), f"step 4: Ebar = {float(Ebar)} (printed {row['Ebar']})")
    # step 5: delta_lower = (1-eta)/(1+Ebar) - c1^2/4 rounded DOWN to 6 places
    dl = floor_to((1 - eta) / (1 + Ebar) - c1 * c1 / 4, 6)
    check(dl == D(row["delta"]), f"step 5: delta_lower = {float(dl)} (printed {row['delta']})")
    # step 6: pibar = 3.141593^2/ell^2 rounded UP to 7 places
    pb = ceil_to(PI_UP ** 2 / ell ** 2, 7)
    check(pb == D(row["pibar"]), f"step 6: pibar_ell = {float(pb)} (printed {row['pibar']})")
    margin = dl - pb
    check(margin > 0, f"margin delta_lower - pibar_ell = {margin} = {float(margin):.4e} > 0")

print("\nALL CHECKS PASSED" if ok else "\nSOME CHECK FAILED")
sys.exit(0 if ok else 1)
