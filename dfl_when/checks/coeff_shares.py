"""Check of Section 3.3 of paper/main.tex: uncertain coefficients, normal data, total risk.

Problem: minimize c'z over 0 <= z <= 3 subject to two uncertain rows (abar_l + P_l u)'z <= b_l, u ~ N(0, Sigma).
Robust row with size s_l: abar_l'z + s_l ||Sigma^{1/2} P_l'z|| <= b_l.  C(s) = optimal value.

Checked on random problems in which both uncertain rows are tight at one size rho = 1.5:
 (1) dC/ds_l = y_l sigma_l(z0)                      (the price of a row is its dual price times its spread at the decision)
 (2) on the curve of equal total risk through one size, dC/ds_1 = g_1 - g_2, so one size is stationary iff q = pi
 (3) the best protection vector on that curve, against the fixed-price formula W KL(q || pi)

Run: python coeff_shares.py [number of random problems, default 80] > coeff_shares.txt
"""
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import sys
import warnings
import numpy as np
import cvxpy as cp
from scipy.stats import norm

warnings.filterwarnings("ignore")
n, d, L, RHO = 4, 3, 2, 1.5


def solve(c, ab, Pm, b, S, s):
    z = cp.Variable(n)
    cons = [ab[l] @ z + s[l] * cp.norm(S @ Pm[l].T @ z) <= b[l] for l in range(L)]
    pr = cp.Problem(cp.Minimize(c @ z), cons + [z >= 0, z <= 3])
    pr.solve(solver=cp.CLARABEL, tol_gap_abs=1e-11, tol_gap_rel=1e-11, tol_feas=1e-11)
    return pr.value, z.value, np.array([float(k.dual_value) for k in cons])


def spreads(Pm, S, z):
    return np.array([np.linalg.norm(S @ Pm[l].T @ z) for l in range(L)])


def main(ntrial):
    rng = np.random.default_rng(3)
    P = 2 * norm.sf(RHO)
    lam = norm.pdf(RHO) / norm.sf(RHO)
    share = np.r_[0.002, 0.005, 0.01, 0.02, np.arange(0.04, 0.97, 0.02), 0.98, 0.99, 0.995, 0.998]   # risk share of row 1
    rows = []
    for trial in range(ntrial):
        c = -rng.uniform(.5, 2, n)
        ab = rng.uniform(.5, 1.5, (L, n))
        Pm = rng.normal(0, .25, (L, n, d))
        b = rng.uniform(3, 5, L)
        A = rng.normal(size=(d, d))
        S = np.linalg.cholesky(A @ A.T / d + np.eye(d) * .3).T
        C0, z0, y = solve(c, ab, Pm, b, S, [RHO, RHO])
        sig = spreads(Pm, S, z0)
        slack = (b - ab @ z0) / sig
        if min(y) < 1e-6 or max(abs(slack - RHO)) > 1e-6:
            continue                                                      # both uncertain rows must be tight
        g = y * sig
        h = 1e-4
        fd = np.array([(solve(c, ab, Pm, b, S, RHO + h * np.eye(L)[l])[0] - solve(c, ab, Pm, b, S, RHO - h * np.eye(L)[l])[0]) / (2 * h)
                       for l in range(L)])
        e = 2e-3
        s2 = lambda s1: norm.isf(P - norm.sf(s1))
        slope = (solve(c, ab, Pm, b, S, [RHO + e, s2(RHO + e)])[0] - solve(c, ab, Pm, b, S, [RHO - e, s2(RHO - e)])[0]) / (2 * e)
        w = g / lam
        q = w / w.sum()
        form = w.sum() * (q * np.log(q / .5)).sum()
        best = (C0, .5, z0)
        for r in share:
            C, z, _ = solve(c, ab, Pm, b, S, [norm.isf(P * r), norm.isf(P * (1 - r))])
            if C is not None and C < best[0]:
                best = (C, r, z)
        prot = C0 - solve(c, ab, Pm, b, S, [0, 0])[0]                     # cost of protection of one size
        rows.append(dict(trial=trial, g=g, err_g=abs(fd - g).max(), err_slope=abs(slope - (g[0] - g[1])), q1=q[0],
                         form=100 * form / prot, best=100 * (C0 - best[0]) / prot, r1=best[1],
                         sig0=sig, sig1=spreads(Pm, S, best[2]), wrong_side=(best[1] - .5) * (q[0] - .5) < -1e-9 and C0 - best[0] > 1e-7))
    print("%d random problems, both uncertain rows tight at one size in %d" % (ntrial, len(rows)))
    print("(1) largest |finite difference of C - y*spread|: %.1e" % max(r["err_g"] for r in rows))
    print("(2) largest |slope on the equal-risk curve - (g_1 - g_2)|: %.1e" % max(r["err_slope"] for r in rows))
    print("(3) gains in % of the cost of protection of one size. r_1 = risk share of row 1 at the best vector on the curve (one size: 0.5)")
    print("trial  q_1   formula  best   r_1    spreads at one size  spreads at the best vector")
    for r in rows:
        print("%4d  %.3f  %6.2f  %6.2f  %.3f   %s        %s%s" % (r["trial"], r["q1"], r["form"], r["best"], r["r1"], np.round(r["sig0"], 2),
                                                               np.round(r["sig1"], 2), "   best lies on the other side of one size" if r["wrong_side"] else ""))
    f = np.array([r["form"] for r in rows])
    bst = np.array([r["best"] for r in rows])
    k = bst > 0.05
    ratio = f[k] / bst[k]
    print("cases with a best gain above 0.05%%: %d. formula / best gain: median %.2f, within a factor 2 in %d, below 1/2 in %d, above 2 in %d"
          % (k.sum(), np.median(ratio), ((ratio >= .5) & (ratio <= 2)).sum(), (ratio < .5).sum(), (ratio > 2).sum()))
    print("best vector on the other side of one size than the shares say: %d" % sum(r["wrong_side"] for r in rows))
    hedge = [r for r in rows if min(r["sig1"] / r["sig0"]) < .2]
    print("best vector makes one row nearly certain (its spread falls below a fifth): %d, with formula / best gain: %s"
          % (len(hedge), np.round([r["form"] / max(r["best"], 1e-9) for r in hedge], 2)))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 80)
