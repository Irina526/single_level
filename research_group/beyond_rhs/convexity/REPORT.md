# REPORT of member `convexity` (25 December 2026, final)

Question owned: where does convexity hold, where does it fail, and what follows for the claims of Section 6
(`sec:beyond`) of `paper/main.tex`.

Nothing outside this folder was edited. No Slurm job was submitted. All runs were on della-stellato, at most 4
single-threaded processes, the 1-minute load was checked first (between 1 and 37, limit 40), no run above 12 minutes.
Every number below names its script (`scripts/`) and its output file (`out/`). Criteria were written in the
docstring of each script before its first run. Section 8 lists the repairs made during the work.

**Notation** (as in the draft). Row `l` has mean `psibar_l(z)`, spread `sigma_l(z)` and slack
`s_l(z) = -psibar_l(z)/sigma_l(z)`. `T` is the tail of the standardized row, `r_l(z) = T(s_l(z))` is the risk of
the row, `R(z) = sum_l r_l(z)` is the total risk. `C(s)` is the value of the robust problem with one size `s_l` for
each row. One size is `s = rho 1`, with total risk `P`. `g_l = y_l sigma_l(z_0)` is the price of row `l`,
`w_l = g_l / lambda_l`, `W = sum_l w_l`, `q = w/W` the price shares, `pi` the risk shares.
For rows `(abar_l + P_l u)'z <= b_l` with `u ~ N(0, Sigma)` write `M_l = Sigma^{1/2} P_l'`, so `sigma_l(z) = |M_l z|`.
Three numbers describe such a row at a decision `z`:
- `s`, the slack;
- `gamma = abar_l'z / sigma_l(z)`, the mean of the left-hand side in units of its spread. Then `b_l/sigma_l(z) = s + gamma`;
- `nu^2 = abar_l'(M_l'M_l)^{-1} abar_l`, the largest possible value of `gamma^2`. `nu = infinity` if `M_l` is not injective.

A **mean-only direction** of row `l` is a direction `k` with `P_l'k = 0` and `abar_l'k != 0`. It moves the mean of the
row and not its spread. A decision variable with a certain coefficient in the row is one. The promise `t` in an
uncertain cost row is one. A row with more decisions than data (`coeff_shares.py`: 4 decisions, 3 data) has one.

**Tags.** VERIFIED (and how) / REFUTED (counterexample) / GAP (which step is open) / NOT CHECKED.
"Gain" is always in percent of the cost of protection `C(rho 1) - C(0)`, as in `coeff_shares.py`.

---------------------------------------------------------------------------------------------------------------

## 0. Verdict

1. **The cost as a function of the sizes (task 1).** With errors on the right-hand side `C(s)` is convex (proof in
   1.1, VERIFIED). With data that multiply the decision `C` is nondecreasing and nothing more. It is not convex, not
   concave, and for two rows not quasi-convex (REFUTED by explicit examples, 1.2). The right variable is the risk
   and not the size. **If the risk of every row is convex in the decision, the cost is convex in the vector of row
   risks `p_l = T(s_l)`**, the surface of equal total risk is a simplex, and every local minimum is global
   (Theorem A, proof in 1.3, VERIFIED numerically: no exception in 5,415 certified problems). Several local minima
   on the surface of equal total risk exist in explicit examples (1.4). In the class of `coeff_shares.py` they occur
   in 77 of 900 problems at rho = 1 (8.6 %), 17 of 1,049 at 1.5, 2 of 1,146 at 2, and in none of 1,233 and 1,322
   at 2.5 and 3 (1.5).

2. **The risk as a function of the decision (task 2).** The risk of one row is quasi-convex below the level 1/2
   (classical). For normal data it is convex at a decision if and only if
   `(s (s + gamma) - 1)^2 >= 1 + nu^2 - gamma^2` (derived in 2.2, VERIFIED against automatic differentiation; the
   same condition is in the literature). Two consequences.
   - **If a row has a mean-only direction, its risk is convex nowhere**, at any level of risk (Proposition N,
     VERIFIED by proof and at 7,000 of 7,000 random points). This covers `coeff_shares.py` and every uncertain cost
     row with a promise. No threshold exists then for the function. The set of decisions with total risk at most `P`
     can be nonconvex at every level `P` (Example S, VERIFIED).
   - **If no row has one, a threshold exists** (Theorem B, VERIFIED, sharp). With `abar_l'z >= gamma_0 sigma_l(z)`
     on the feasible region, the risk of row `l` is convex wherever its slack is at least
     `s* = ( -gamma_0 + sqrt(gamma_0^2 + 4 (1 + sqrt(1 + nu^2 - gamma_0^2))) ) / 2`. The total-risk problem is a
     convex program for `P <= P* = T(max_l s*_l)`. Examples: `s* = sqrt 2`, `P* = 7.9 %` for a coefficient with mean
     zero; `s* = 2.26`, `P* = 1.2 %` for `nu = 4`, `gamma_0 = 0`; `s* = 1.37`, `P* = 8.6 %` for `nu = 4`, `gamma_0 = 2`.
   The literature on "eventual convexity" has thresholds of this kind (2.6, sources read). All of them assume a
   nonsingular covariance of the coefficients and a constant right-hand side, which excludes mean-only directions.
   For the joint violation of rows that share data I found no threshold that I could read at the source (GAP).

3. **When the first-order test is sufficient (task 3).** Proved (Theorem C, 3.1): if the set of decisions with total
   risk at most `P` is convex, then "price shares equal risk shares" implies that one size is optimal. Under the
   condition of Theorem B, Theorem `thm:shares` becomes an equivalence, and the gain of every protection vector is at
   most `W (max_l q_l/pi_l - 1)`. VERIFIED on problems built to pass the test exactly: among the 2,433 certified
   ones, one size was never beaten (largest gain 3e-8 %). Among the 2,982 certified random problems the gain never
   exceeded the bound (largest ratio 0.74). Without the certificate, problems that pass the test exactly are beaten
   in 666 of 968 cases at rho = 1 and still in 10 of 981 at rho = 3 (class of `coeff_shares.py`).
   **Far gains in the class of `coeff_shares.py`:** 67, 12, 1, 0, 0 cases at rho = 1, 1.5, 2, 2.5, 3 among 900 to
   1,322 kept problems per level. By the rule fixed before the run, far gains disappear above rho = 2.5 in this
   sample. This is an empirical statement about one random design and not a theorem. The class has a mean-only
   direction in every row, so no convexity certificate exists. `C` is still nonconvex in the risk share in 22 of
   1,322 problems at rho = 3. Example S passes the test at every rho, is a strict local minimum, and loses 2.0 % of
   the cost of protection at rho = 3 (9.7 % at rho = 1.5).

4. **Audit (task 4).** Theorem `thm:price` needs no convexity, inside a context or across contexts (VERIFIED step by
   step). No formal statement of Section 6 uses Theorem `thm:test` as a sufficient condition (VERIFIED). Thirteen
   places need a repair or a caveat (R1 to R13 in Section 4.2, each with exact wording). The three that matter: (i) the proof of the converse in
   `thm:test`(a) argues on the set without the cap, where a violation probability is in general not convex; a two-line repair
   exists. (ii) "The formula is then an estimate whose error Section `sec:move` bounds" (after `thm:shares`) is not
   justified. (iii) Remark `rem:recipe` advises a partial move for uncertain coefficients, but `thm:drift`(c) needs
   a convex `C`. In Example S a small partial move loses although the full move gains (REFUTED for that use).

5. **The excess (task 5).** With the excess the problem in each context is convex, the test is necessary and
   sufficient, and `thm:price` holds with finitely many contexts (VERIFIED by proof). But one size is then no longer
   the right benchmark when the data multiply the decision. The excess reacts to the scenario of size
   `hazard(rho) > rho`, so **one size fails the test with a single uncertain row and a target in every context**
   (VERIFIED: a gain in 136 of 199 problems, none in the control with data on the right-hand side). Proposition
   `prop:reduction` and the sentence "decision focus therefore needs several uncertain rows, or ..." are false for
   the excess. Recommendation: keep the violation probability, add the excess as a remark, do not switch.

6. **Convexity in the data (task 6).** Rows concave in `u` have one worst-case point, and one size per row survives
   as a safe bound. Rows convex in `u` are a maximum of affine pieces, the set acts through one size for each piece,
   and the risk of the row is a joint violation over its pieces (Section 6, short, by proof only).

**Open (GAP).** A threshold for convexity of the SET `{R(z) <= P}` when a row has a mean-only direction (in
particular an uncertain cost row with a promise next to other uncertain rows). A threshold for the joint violation
of rows that share data. The published version of Xie, Ahmed and Jiang (only the preprint was read). Problems with
more than two rows were tested only in explicit examples.

---------------------------------------------------------------------------------------------------------------

## 1. The cost as a function of the sizes (task 1)

### 1.1 Right-hand side: convex. VERIFIED (proof)
**Statement.** Let `Z` be convex, let the means `psibar_l(z)` be convex in `z` and the spreads constants
`sigma_l > 0`. Then `C(s) = inf{ t : z in Z, psibar_l(z) + sigma_l s_l <= 0 for all l }` is convex and nondecreasing.
**Proof.** The set `E = {(z, s) : z in Z, psibar_l(z) + sigma_l s_l <= 0}` is convex, because each constraint is
convex in `(z, s)` jointly. `C(s)` is the infimum of the linear function `t` over the section of `E` at `s`. The
infimal projection of a convex function is convex (Rockafellar 1970, Theorem 5.3, from memory). If `s <= s'` the
section at `s'` lies inside the section at `s`. QED.
With multiplying data the constraint `psibar_l(z) + s_l sigma_l(z) <= 0` contains the product `s_l sigma_l(z)` and
is not jointly convex. That is the whole difference.

### 1.2 Multiplying data: what holds and what fails
| Property of `C(s)` | Verdict | Evidence |
|---|---|---|
| nondecreasing in each size | VERIFIED (proof) | `sigma_l >= 0`, so the feasible set of `RC(s')` is inside that of `RC(s)` for `s <= s'` |
| convex | REFUTED | `(a+u)z <= b`, maximize `z`: `C(s) = -b/(a + s sigma)`, `C'' < 0` (the example of the draft) |
| concave | REFUTED | covering row `(a+u)z >= b`, minimize `z`: `C(s) = b/(a - s sigma)` for `s < a/sigma`, convex |
| quasi-convex, one row | VERIFIED | monotone in one variable |
| quasi-convex, two rows | REFUTED | `C(s) = -1/(1+s_1) - 1/(1+s_2)`: `C(0,8) = C(8,0) = -1.111`, mid point `C(4,4) = -0.4` |
| convex after the change of variable `tau_l = 1/(a_l + s_l sigma_l)` | VERIFIED for one decision per row only | then `C = -sum_l b_l c_l tau_l` is linear. No analogue when rows share decisions |
| convex in the risks `p_l = T(s_l)` | VERIFIED under a condition | Theorem A below |
| convex if the spreads are constant on `Z` | VERIFIED | this is 1.1 |
| convex if the rows use disjoint decisions | REFUTED | Example M1 below is of this kind. `C` is separable and each term is concave |
| convex under a sign condition (`abar > 0`, `z >= 0`, `b > 0`) | REFUTED | Example M1 again. A sign condition only lowers the threshold of Theorem B |

### 1.3 Theorem A: the cost is convex in the risks when the risks are convex in the decision. VERIFIED (proof; numerical test in 3.3 and 3.4)
**Assumptions.** One context. `Z` closed and convex. Rows `psi_l = d_l(z)'u + e_l(z)` with `d_l, e_l` affine.
Elliptical data with a tail `T` that is continuous and strictly decreasing on `[0, infinity)`, `T(0) = 1/2`.
The risk of a row is `r_l(z) = T(s_l(z))` if `sigma_l(z) > 0`, and `0` or `1` if the row is certain at `z` and holds or
fails. Fix `s_min >= 0` and let `D = {z in Z : psibar_l(z) + s_min sigma_l(z) <= 0 for all l}`, a closed convex set.
**(H)** every `r_l` is convex on `D`.
**Statement.** Let `Ctilde(p) = inf{ t : z in D, r_l(z) <= p_l for all l }`.
(a) `Ctilde` is convex and nonincreasing, and `Ctilde(p) = C(T^{-1}(p_1), ..., T^{-1}(p_L))` for every `p` with
`0 < p_l <= T(s_min)`.
(b) For `P <= T(s_min)`, `P < 1/2`, the problem "minimize `t` over `z in Z` with total risk at most `P`" is a convex
program. Its value is the minimum of the convex function `Ctilde` over the simplex `{p >= 0, sum_l p_l <= P}`.
(c) On the surface of total risk `P`, every local minimum of `C` is global. For two rows the function
`r -> C(T^{-1}(rP), T^{-1}((1-r)P))` of the risk share `r` is convex.
**Proof.** (a) The set `{(z, p) : z in D, r_l(z) - p_l <= 0}` is convex by (H), and `Ctilde` is the infimal
projection of `t`. For `0 < p_l <= T(s_min)` put `s_l = T^{-1}(p_l) >= s_min`. A decision `z in Z` is feasible for
`RC(s)` iff for every `l` either `sigma_l(z) > 0` and `s_l(z) >= s_l`, or the row is certain and holds. That is iff
`r_l(z) <= p_l`, because `T` is strictly decreasing and `p_l < 1/2 < T(s)` for `s < 0`. Such a `z` lies in `D`
because `s_l >= s_min`. (b) If `R(z) <= P` then `r_l(z) <= P <= T(s_min)` for each `l`, so `z in D`. The feasible set is
`{z in D : R(z) <= P}` with `R` convex on `D`. A decision is feasible iff `r(z) <= p` for some `p` in the simplex.
(c) follows from (a) and (b), since `p = (rP, (1-r)P)` is linear in `r`. QED.

For errors on the right-hand side (H) holds on `D` with `s_min = 0` whenever `T` is convex on `[0, infinity)`. So
there `C` is convex in the sizes and in the risks. With multiplying data only the second can be saved, and only
under the conditions of Section 2.

### 1.4 Explicit examples with several local minima. VERIFIED (`scripts/examples.py`, `out/examples.txt`)
All four have normal data and closed-form `C`, so no solver is involved (Example S was also solved with cvxpy).

**Example M1 (two packing rows, equal prices).** Maximize `z_1 + z_2` subject to `(a + u_l) z_l <= 1`, `z_l >= 0`,
`u_l ~ N(0,1)`, `a = 0.5`. Then `C(s) = -1/(a + s_1) - 1/(a + s_2)`. One size `rho = 1`, total risk `P = 0.3173`,
`C = -1.33333`, cost of protection `2.66667`. By symmetry `q = pi = (1/2, 1/2)`, so the test of `thm:shares`(a)
holds. One size is a strict local MAXIMUM on the curve of equal total risk (second derivative in the risk share
`-0.51`). The two local minima are at risk shares `0.093` and `0.907`, sizes `(1.887, 0.560)` and mirrored,
`C = -1.36231`, gain `1.09 %`. The condition of Theorem B for one decision per row is `s (s + a) >= 2`. It fails at
`rho = 1` (value 1.5). Its threshold is `s* = 1.186`, `P* = 11.8 %`. At `P = 10 %` the script finds one local
minimum, at `r = 1/2`, and a convex curve.

**Example M2 (two local minima with different values).** As M1 with objective `z_1 + 0.9 z_2`. Price shares
`(0.526, 0.474)`, formula `W KL(q || pi) = 0.03 %`. Local minima at risk shares `0.134` (gain `0.11 %`) and `0.929`
(gain `2.16 %`). Here the shares point to the better one (more risk on row 1, the row with the
higher price share). A search that starts on the other side of one size stops at the poor one.

**Example M3 (three rows, total risk below 1/2).** Three rows as in M1, `rho = 1.2`, `P = 0.345`. Three local
minima on the simplex of risk shares, one near each `(0.82, 0.09, 0.09)` and its permutations, gain `0.29 %`. (The
grid search of step 1/400 prints 6 points, two neighbouring grid points with equal value per minimum.)

**Example S ("shutdown", one size is a strict local minimum, passes the test, and is not optimal).**
Maximize `sum_{l=1,2} (x_l + y_l / c)` subject to `y_l + u_l x_l <= 0`, `0 <= x_l <= 1`, `y_l <= 0`, `u_l ~ N(0,1)`
independent, with a constant `c > rho`. Activity `x_l` earns 1 and needs the reserve `-y_l`, which costs `1/c` per
unit. The robust row is `y_l + s_l x_l <= 0`. So `C(s) = sum_l min(0, s_l/c - 1)`: run row `l` at full scale if
`s_l < c`, shut it down otherwise. At one size both rows run, the dual prices are `1/c` each (cvxpy: `0.32258` for
`c = 3.1`), the spreads are 1, so `q = pi = (1/2, 1/2)` and the test holds. Near one size `C = (s_1 + s_2)/c - 2`,
and `s_1 + s_2` has a strict minimum at equal sizes on the curve of equal total risk, so one size is a strict local
minimum. Shutting row 1 down (`x_1 = 0`, no risk) and giving all the risk to row 2 is better at every level:

| rho | `P = 2 T(rho)` | `c` | `C` one size | `C` row 1 shut | gain, % of `abs(C)` of one size | gain, % of the cost of protection |
|---|---|---|---|---|---|---|
| 1.5 | 0.1336 | 1.6 | -0.12500 | -0.30658 | 145 | 9.68 |
| 2.0 | 0.0455 | 2.1 | -0.09524 | -0.19517 | 105 | 5.25 |
| 2.5 | 0.0124 | 2.6 | -0.07692 | -0.13696 | 78 | 3.12 |
| 3.0 | 0.0027 | 3.1 | -0.06452 | -0.10252 | 59 | 1.96 |
| 3.5 | 0.00047 | 3.6 | -0.05556 | -0.08035 | 45 | 1.28 |
| 4.0 | 0.00006 | 4.1 | -0.04878 | -0.06517 | 34 | 0.84 |

The feasible set of the total-risk problem is nonconvex at EVERY level `P < 1/2`. The decisions
`A = (x, y) = ((1, 0), (-s_P, 0))` and `B = ((0, 1), (0, -s_P))` with `s_P = T^{-1}(P)` both have total risk `P`. Their
mid point has slack `s_P` on both rows, total risk `2P` (checked for `P` from 0.3 to 1e-6). The certain row is not
needed for this: with `x = (1, delta)`, `y = (-s', -8 delta)` and its mirror image all spreads are positive, and the
mid point has total risk `1.70 P` to `1.83 P` for `delta = 0.01` and `1.97 P` to `1.98 P` for `delta = 0.001`, at every `P` tested (for `delta = 0.1` the mid point is feasible)
(`scripts/shutdown_open.py`, `out/shutdown_open.txt`). Both rows have a mean-only direction, `y_l`.

### 1.5 How common are several local minima in the class of `coeff_shares.py`
See the table in 3.2, columns MULTI and NONCONVEX. In short: 8.6 %, 1.6 %, 0.17 %, 0 %, 0 % of the kept problems
have two local minima at rho = 1, 1.5, 2, 2.5, 3. The curve is nonconvex in the risk share in 68 %, 26 %, 8.0 %,
3.4 %, 1.7 %. VERIFIED (`scripts/rerun_rho.py`, `out/rerun_n4d3_rho*.txt`).

---------------------------------------------------------------------------------------------------------------

## 2. The risk as a function of the decision and the feasible set (task 2)

### 2.1 One row. VERIFIED (proof, classical)
For elliptical data and `P < 1/2` the set `{z : T(s_l(z)) <= P} = {z : psibar_l(z) + T^{-1}(P) sigma_l(z) <= 0}` is
convex, because `T^{-1}(P) > 0` and `sigma_l` is convex. So the risk of one row is quasi-convex below 1/2. This is
the result of Kataoka and of van de Panne and Popp (1963), cited from Henrion and Strugarek (read) and not read
themselves. It is what Proposition `prop:one` uses. Quasi-convex functions do not add up to a quasi-convex function,
so nothing follows for the total risk.

### 2.2 The Hessian of the risk of a row and the exact condition. VERIFIED
**Proposition H (normal data).** Let `r(z) = T(s(z))` with `s(z) = (b - abar'z)/|Mz|`, `sigma = |Mz| > 0`, `s > 0`.
With `n = Mz/sigma` and `g = abar + s M'n` (the gradient of the row at its critical scenario),
`Hess r(z) = phi(s) / (s sigma^2) * [ (s^2 - 2) g g' + g abar' + abar g' + s^2 M'(I - n n')M ]`.
If `M` is injective, the Hessian is positive semidefinite if and only if
`(s (s + gamma) - 1)^2 >= 1 + nu^2 - gamma^2`.
**Proof sketch.** Differentiate twice. With `m = M'n` and `abar = g - s m` the bracket equals
`(s g - m)(s g - m)' - (1 + s^2) m m' + s^2 M'M = M'[ s^2 I - (1 + s^2) n n' + h h' ]M` with
`h = M (M'M)^{-1} (s g - m)`. Both `n` and `h` lie in the range of `M`. On their span the matrix is
`[[alpha^2 - 1, alpha delta], [alpha delta, s^2 + delta^2]]` with `alpha = h'n = s (s + gamma) - 1` and
`delta^2 = |h|^2 - alpha^2 = s^2 (nu^2 - gamma^2)`. It is positive semidefinite iff `s^2 (alpha^2 - 1) >= delta^2`. QED.
**General elliptical law** with density `f` of the standardized row and `eta(s) = -f'(s)/f(s)`:
`Hess r = f(s)/sigma^2 * [ eta g g' - g k' - k g' + s sigma Hess(sigma) ]`, `k = grad sigma`, and for injective `M` the
condition is `s c (eta(s) c - 2) >= nu^2 - gamma^2` with `c = s + gamma`.
**Checks** (`scripts/hessian_check.py`, `out/hessian_check.txt`; `scripts/hessian_elliptical.py`,
`out/hessian_elliptical.txt`):
- formula against automatic differentiation in double precision, 400 random rows: largest relative error 6.1e-15;
- the condition against the smallest eigenvalue, 20,000 random points (11,637 positive semidefinite): 0 disagreements;
- Student-t data with 5 degrees of freedom: formula against 40-digit numerical differentiation, largest relative
  error 4.3e-15; condition at 20,000 points (12,505 positive semidefinite): 0 disagreements.
The condition for normal data is Theorem 1 of Minoux and Zorgati (2016) as quoted in equation (E44) of Zhang and
Lisser (2025, read) with `theta = s^2`. I did not read Minoux and Zorgati.

### 2.3 Proposition N: a mean-only direction destroys convexity everywhere. VERIFIED
**Statement.** Let row `l` have a mean-only direction `k`. Then at every decision `z` with `sigma_l(z) > 0` and
`0 < r_l(z) < 1` the Hessian of `r_l` has a negative eigenvalue. So `r_l` is convex on no open set, at any level of
risk, for any elliptical law with a positive density.
**Proof.** Restrict `r_l` to the plane `z + e z + y k`. There the spread is `x = (1 + e) sigma` and the mean of the
row is an affine function of `(e, y)` that depends on `y`. So the restriction is, after an invertible affine change
of variables, the function `(x, Y) -> F(Y / x)` with `F` the distribution function. Its Hessian has determinant
`-f(Y/x)^2 / x^4 < 0` (checked symbolically for the normal law, `out/hessian_check.txt` line (H4)). QED.
**Check.** 4 decisions and 3 data as in `coeff_shares.py`: negative eigenvalue at 5,000 of 5,000 random points
with slacks 0.2 to 4, and at 2,000 of 2,000 points with `abar > 0`, `z > 0` and slacks 4 to 8.
**Consequences.** (i) In the class of `coeff_shares.py` no row risk is convex anywhere. (ii) The promise `t` is a
mean-only direction of an uncertain cost row `f(z, u) - t <= 0`. So the risk of the promise row is never convex in
`(z, t)`. In the form without `t`: the lowest promise at risk `p_0` is `fbar(z) + T^{-1}(p_0) sigma_0(z)`, and the
product `T^{-1}(p_0) sigma_0(z)` of two convex functions is not jointly convex. (iii) The set `{R <= P}` can still be
convex. It is for one row (2.1). It is not in Example S at any level.

### 2.4 Theorem B: the threshold for normal data. VERIFIED (proof from Proposition H; numerical check; sharp)
**Statement.** Let the data be normal, `b_l > 0`, and `M_l` injective for every row (no mean-only direction, which
needs at least as many data as decisions in the row). Let `D_P = {z in Z : abar_l'z + T^{-1}(P) sigma_l(z) <= b_l
for all l}`, the convex set that contains every decision with total risk at most `P`.
(a) If `abar_l'z >= gamma_0 sigma_l(z)` on `D_P` with a number `0 <= gamma_0 <= nu_l`, then `r_l` is convex on
`D_P` whenever `T^{-1}(P) >= s*_l = ( -gamma_0 + sqrt(gamma_0^2 + 4 (1 + sqrt(1 + nu_l^2 - gamma_0^2))) ) / 2`.
(b) Without a sign condition the same holds with `s*_l = ( nu_l + sqrt(nu_l^2 + 8) ) / 2`.
(c) For one decision per row (`z_l >= 0`, mean `a_l > 0`, standard deviation `sigma` of the coefficient) the
condition is `s (s + a_l/sigma) >= 2`.
(d) Hence for `P <= P* = T(max_l s*_l)` hypothesis (H) of Theorem A holds with `s_min = T^{-1}(P)`. The total-risk
problem is a convex program, and `C` is convex in the row risks.
For `Z` inside the nonnegative orthant and `abar_l > 0` one can take `gamma_0 = min_i abar_li / |M_l e_i|`.
**Proof.** The left side of the condition of Proposition H increases in `gamma` once `s (s + gamma) >= 1`, and the
right side decreases in `gamma` for `gamma >= 0`. So the worst case in (a) is `gamma = gamma_0`, where the condition
reads `s^2 + gamma_0 s - 1 >= sqrt(1 + nu^2 - gamma_0^2)`. In (b) the difference of the two sides is a convex
quadratic in `gamma` on `[-nu, nu]` whose minimum lies at `gamma <= -nu` when `s (s - nu) >= 2`, and at `gamma = -nu`
the condition is `s (s - nu) >= 2`. A positive semidefinite Hessian on the convex set `D_P` gives convexity. At a
point with `sigma_l(z) = 0` (only `z = 0` here) the risk is 0, its minimum, and the function is continuous. QED.
**Checks** (`out/hessian_check.txt` line (H5)): (a) no negative eigenvalue at 71,637 random points above the
threshold. At `0.999 s*` with `gamma = gamma_0` the Hessian is indefinite in 4,000 of 4,000 rows, so (a) is sharp.
(b) no negative eigenvalue at 80,000 points.

Thresholds `s*` and levels `P* = T(s*)` for one row (normal data):

| `nu` | `gamma_0 = 0` | `gamma_0 = nu/2` | `gamma_0 = nu` (one decision) | no sign condition |
|---|---|---|---|---|
| 0 | 1.414 (7.9 %) | 1.414 (7.9 %) | 1.414 (7.9 %) | 1.414 (7.9 %) |
| 1 | 1.554 (6.0 %) | 1.294 (9.8 %) | 1.000 (15.9 %) | 2.000 (2.3 %) |
| 2 | 1.799 (3.6 %) | 1.303 (9.6 %) | 0.732 (23.2 %) | 2.732 (0.32 %) |
| 4 | 2.263 (1.2 %) | 1.368 (8.6 %) | 0.449 (32.7 %) | 4.449 (4e-6) |
| 8 | 3.010 (0.13 %) | 1.464 (7.2 %) | 0.243 (40.4 %) | 8.243 |
| 16 | 4.127 (2e-5) | 1.558 (6.0 %) | 0.124 (45.1 %) | 16.124 |

Reading. A precise coefficient (large `nu`) is bad without a sign condition and harmless with a strong one. The
threshold applies to the slack of each row, so the level of total risk must be below `P*` (then every row has a risk
below `P*`). Theorem B is a condition on the functions. The set can be convex beyond it (2.6, last item).
Other tails: the condition of 2.2 holds with `eta(s)` in place of `s`. For Student-t data with 5 degrees of freedom
and one decision with mean zero the threshold is `s^2 >= 1.5` (`out/hessian_elliptical.txt`). A table for other
laws was NOT CHECKED.

### 2.5 The feasible set of the total-risk problem
- Convex for `P <= P*` under Theorem B. VERIFIED (proof).
- Nonconvex at every level in Example S. VERIFIED (1.4).
- With a mean-only direction in some row, and in particular with an uncertain cost row and a promise next to other
  uncertain rows: no result. The function route is closed by Proposition N. A sketch shows where convexity of the
  set can fail: two feasible decisions, one with a large spread and a small size on the cost row, one with a small
  spread and a large size, have a mid point whose required promise can exceed the average
  of the two promises by up to `(k_a - k_b)(sigma_b - sigma_a)/4` (sizes `k`, spreads `sigma`). I did not turn this into an explicit example with
  an uncertain cost. GAP.
- Numerically in the class of `coeff_shares.py`, where every row has a mean-only direction, the curve of `C` in the
  risk share is convex in 98.3 % of the problems at rho = 3 (3.2). So the set is "mostly" well behaved at high
  rho, without a proof.

### 2.6 Literature on eventual convexity (searched with generic terms; what was read is marked)
1. **Xie, Ahmed and Jiang, "Optimized Bonferroni approximations of distributionally robust joint chance
   constraints"**, preprint dated 23 May 2018 (READ; the published version, Math. Program. 191 (2022) 79-112, was
   NOT read). Their set `Z_B` is exactly the feasible set of the total-risk problem: the decisions for which some
   split of the level over the rows makes every single-row chance constraint hold. Read there: Lemma 1 (the problem
   is convex in the decision for a fixed split and in the split for a fixed decision); Theorem 4 (optimizing over
   `Z_B` is strongly NP-hard in general, moment ambiguity sets); Theorem 5 (known first two moments, uncertain
   coefficients with a constant right-hand side: `Z_B` is convex if `eps <= 1/(1 + (2 sqrt(eta) + sqrt(4 eta + 3))^2)`,
   `eta = max_i mu_i' Sigma_i^{-1} mu_i`, which is `nu^2` in my notation); Theorem 6 (uncertain right-hand side,
   `eps <= 0.75`); Theorem 8 (NP-hard with known marginals and an uncertain right-hand side); Theorem 9 (normal
   coefficients, constant right-hand side: convex if `eps <= 1/2 - 1/2 erf(sqrt(eta) + sqrt(eta + 0.75))`);
   Theorem 10 (normal right-hand side: convex if `eps <= 0.5`). They quote Nemirovski and Shapiro (Remark 2.1) that
   the tractability of this optimized split is an open question (secondary, not read).
   **A discrepancy in Theorem 9, to be checked by a person before it is cited.** The printed proof rests on the
   convexity of `x^2/(1 + x^2)`-type terms, which needs a slack of at least `sqrt 3` for `eta = 0`, that is
   `eps <= T(sqrt 3) = 4.2 %`. The printed constant at `eta = 0` is `1/2 - 1/2 erf(sqrt 0.75) = 11.0 %`, which
   allows a slack of `1.22`. The two differ by the factor `sqrt 2` between `erf` and the normal distribution
   function. The exact threshold for convexity of the row risk at `eta = 0` is `sqrt 2` (Theorem B), `eps <= 7.9 %`.
   The CONCLUSION of their theorem is still true in the two-row example with mean zero: the set
   `{T(1/|x_1|) + T(1/|x_2|) <= eps}` is locally convex at every boundary point up to `eps = 15.7 % = 2 T(sqrt 2)`
   (`out/examples.txt`, last block). So I claim only that the printed constant does not follow from the printed
   argument. GAP: the published version may differ.
2. **Henrion and Strugarek, "Convexity of chance constraints with independent random variables"**, WIAS Preprint
   1195 (2007) (READ; the journal version Comput. Optim. Appl. 41 (2008) 263-276 was not read). Definition 2.2
   (`r`-decreasing densities), Theorem 3.2, and Theorem 5.3: for independent rows `xi_i ~ N(mu_i, Sigma_i)` with
   positive definite `Sigma_i` the set `{x : P(Xi x <= a) >= p}` is convex for
   `p > Phi(max{sqrt 3, u*})`, `u* = max_i 4 lambda_max(Sigma_i) lambda_min(Sigma_i)^{-3/2} |mu_i|`. This is the
   JOINT violation with independent rows. They state that convexity in the general case remains an open question.
3. **Laguel, van Ackooij, Malick and Ramalho, arXiv:2102.04052** (READ): Theorems 10 and 11, convexity of level
   sets of probability functions for elliptical laws above a threshold; for a normal law in dimension `m` their
   threshold is `p* = Phi(sqrt(m + 3))`. They note that `x'xi <= b` with normal `xi` is convex only for `p >= 1/2`.
4. **Zhang and Lisser, arXiv:2503.24153** (READ): Theorem 6, Corollary 1 and equation (E44). For one row with a
   zero right-hand side the best threshold is `F(sqrt(mu' Sigma^{-1} mu))`, which is `s >= nu` and agrees with
   Proposition H at `b = 0`. For a negative right-hand side they find no threshold.
5. NOT READ, known to me only through the papers above or from memory: Minoux and Zorgati (2016), van Ackooij and
   Malick (2019, eventual convexity with copulas), van Ackooij (2015), Kataoka (1963), van de Panne and Popp (1963),
   Prekopa (log-concave measures: with errors on the right-hand side and a log-concave density the feasible set of
   the JOINT violation is convex at every level; from memory).
6. What I did not find in any source read: a threshold when the covariance of the coefficients of a row is singular
   (mean-only directions), and the remark that function-level thresholds are not necessary for the set (item 1).

### 2.7 Joint violation
- Right-hand side, log-concave density: feasible set convex at every level (Prekopa, from memory). The function
  `V_x` itself is not convex. NOT CHECKED here.
- Coefficients, independent normal rows: Henrion and Strugarek, Theorem 5.3 (read).
- Rows that share data (the case of the paper): GAP. The total risk is the union bound, so a decision with total
  risk at most `P` has joint violation at most `P`, and Theorems A to C apply to the total-risk problem only.

---------------------------------------------------------------------------------------------------------------

## 3. When is the first-order test sufficient (task 3)

### 3.1 Theorem C. VERIFIED (proof; numerical test in 3.3 and 3.4)
Setting of Theorem `thm:shares`: one context, elliptical data, total risk, `theta = 0`, `z_0` the decision of one
size with dual prices `y_l`, `sigma_l(z_0) > 0`, `T` differentiable at the slacks.
**(a) Sufficiency.** Let the set `F_P = {z in Z : R(z) <= P}` be convex. If the test~(`eq:test`) holds with some
`kappa >= 0`, in particular if `q = pi`, then `z_0` has the lowest promise among all decisions with total risk at
most `P`, and no protection vector with `R(s) <= P` beats one size.
**(b) A bound.** Let (H) of Theorem A hold with `s_min = T^{-1}(P)` (for instance by Theorem B). Then for every
dual solution of the one-size problem and every protection vector `s >= 0` with `R(s) <= P`,
`C(rho 1) - C(s) <= W (max_l q_l / pi_l - 1)`.
**(c) Equivalence.** Under (H), the regularity of `thm:test`(b) and the independence condition of `thm:shares`(b),
one size is optimal if and only if `q = pi`.
**Proof.** (a) Let `z in F_P`. The segment from `z_0` to `z` lies in `F_P`, so `R` does not exceed `P = R(z_0)` on
it and `grad R(z_0)'(z - z_0) <= 0`. Also `n'(z - z_0) <= 0` for every normal `n` of `Z` at `z_0`. The test gives
`-grad t = kappa grad R(z_0) + n`, so `grad t'(z - z_0) >= 0`, and `t` is linear. (b) By `thm:shares`,
`grad r_l(z_0) = (lambda_l p_l / sigma_l(z_0)) grad psi_l(z_0, u_l^crit)`, so the optimality conditions of the robust
problem are those of the convex program of Theorem A(b) with multipliers `mu_l = w_l / p_l`. For `z` feasible at the
risks `p'`: `t(z) - t(z_0) >= -sum_l mu_l grad r_l(z_0)'(z - z_0) >= -sum_l mu_l (r_l(z) - p_l) >= -sum_l mu_l (p'_l - p_l)`,
by convexity of `r_l`. So the gain is at most `sum_l (w_l/p_l)(p'_l - p_l)`, and its maximum over the simplex
`sum_l p'_l <= P` is `P max_l (w_l/p_l) - W`. (c) "If" is (a) with Theorem A(b). "Only if" is `thm:shares`(b). QED.

What (b) does and does not exclude. A gain when the test passes is excluded. The bound goes to zero linearly in
`q - pi`, while the formula `W KL(q || pi)` goes to zero quadratically. So (b) does not bound the gain by a multiple
of the formula. Under (H) a half move in the RISK SHARES keeps at least half of the gain of the full move, because
`Ctilde` is convex on the simplex. This is the form of `thm:drift`(c) that survives.

### 3.2 The class of `coeff_shares.py` at five sizes. VERIFIED (`scripts/rerun_rho.py`, `out/rerun_n4d3_rho{1,1.5,2,2.5,3}.txt` and `.csv`)
Class: 4 decisions, 3 normal data, 2 rows, box `0 <= z <= 3`, seed 3, same draw order as `coeff_shares.py`. 2,000
problems drawn per size, kept if both rows are tight at one size. The first 80 draws at rho = 1.5 reproduce the
paragraph "A numerical check" of the draft exactly: 44 kept, 42 with a gain above 0.05 %, formula within a factor
two in 25, too small in 14, too large in 3, trial 11 with `q = (0.48, 0.52)`, formula 0.02 %, best 5.44 %, spread
0.70 to 0.02 (`out/smoke80_n4d3_rho1.5.txt`).

**How the best vector was sought.** Two rows, so the surface of equal total risk is a curve in the risk share `r`
of row 1, `s = (T^{-1}(rP), T^{-1}((1-r)P))`. Grid: 199 uniform points from 0.005 to 0.995 and 161 points on a logit
scale from 1e-6 to 1 - 1e-6, plus the two limits "row certain" (`M_l z = 0`, all risk on the other row), then a
bounded one-dimensional polish between the neighbours of the best grid point. Each point is a second-order cone
program solved with Clarabel directly (against cvxpy: largest difference 7.5e-7 in values and dual prices on 16
problems, `out/validate_solver.txt`). What remains: a basin narrower than the grid step (0.005 in the middle) can
be missed. Using less than the full risk never helps because `C` is nondecreasing.

**Criteria, fixed in the docstring before the first run.** FAR: best gain at least 1.0 % and formula at most a
tenth of the best gain. NEARFAR: `|q_1 - 1/2| <= 0.05` and best gain at least 1 %. MULTI: at least two local minima
on the curve with a prominence of at least 0.01 % of the cost of protection. NONCONVEX: some second difference on
the uniform grid below `-1e-6` times the cost of protection. Verdict "far gains disappear above rho*": FAR = 0 at
every tested size from rho* on, each with at least 100 kept problems.

| rho | `P` | kept | best gain: median / 90 % / max | formula within factor 2, of the gains above 0.05 % | FAR | NEARFAR | MULTI | NONCONVEX | a spread falls below 1/5 |
|---|---|---|---|---|---|---|---|---|---|
| 1.0 | 0.3173 | 900 | 8.01 / 27.58 / 75.48 | 388 of 867 | 67 | 30 of 105 | 77 | 611 | 34 |
| 1.5 | 0.1336 | 1,049 | 3.36 / 12.38 / 53.93 | 582 of 965 | 12 | 6 of 159 | 17 | 269 | 13 |
| 2.0 | 0.0455 | 1,146 | 1.38 / 6.12 / 28.14 | 892 of 1,039 | 1 | 0 of 143 | 2 | 92 | 5 |
| 2.5 | 0.0124 | 1,233 | 0.77 / 3.51 / 16.77 | 1,005 of 1,054 | 0 | 0 of 177 | 0 | 42 | 3 |
| 3.0 | 0.0027 | 1,322 | 0.51 / 2.38 / 12.03 | 1,067 of 1,095 | 0 | 0 of 168 | 0 | 22 | 1 |

Formula too small by more than a factor two: 368, 302, 91, 12, 4. Too large by more than that: 111, 81, 56, 37, 24.
Solver: 343,384 to 502,553 solves per size, 59 to 82 of them retried at a looser tolerance, none failed.

**Verdict by the fixed rule: far gains disappear above rho* = 2.5 in this sample.** With 0 of 1,233 and 0 of 1,322
the rate is below about 0.25 % at each of these sizes with 95 % confidence. The far cases at rho = 1.5 are trials
11, 21, 46, 297, 734, 1051, 1232, 1396, 1536, 1614, 1872, 1984; at rho = 2 it is trial 638 (formula 0.02 %, best
1.79 %, second spread 0.04 to 0.23). Trial 11 of the draft stops being a far case at rho = 2 because its price
shares move away from one half (`q_1 = 0.26`, formula 1.18 %, best 3.43 %).
**My own prediction was wrong** and is recorded: I expected far gains at every size in this class because hedging
directions exist at every size. REFUTED by the table. What persists is weaker: nonconvexity in 1.7 % of the
problems at rho = 3, and the constructed cases of 3.3.
Quality of the formula: it improves with rho (within a factor two in 45 %, 60 %, 86 %, 95 %, 97 % of the
noticeable gains).

### 3.3 Problems built to pass the test exactly. VERIFIED (`scripts/construct_qpi.py`, `out/qpi_n4d{3,4,6,8}.txt` and `.csv`)
Construction: draw the rows as in the class, draw `z_0` uniformly in `[0.5, 2.5]^n`, set `b_l` so that both rows are
tight at `z_0` with slack rho, set `y_l = 1/sigma_l(z_0)` and choose the cost so that `z_0` satisfies the optimality
conditions of the one-size problem. Then `q = pi = (1/2, 1/2)` exactly. 1,000 problems per class, seed 5, kept if the
solver returns `z_0`. BEATEN: best gain at least 0.05 %. CERTIFIED: `T^{-1}(P) >= max_l s*_l` with `s*` from Theorem
B(a). Prediction fixed before the run: among certified problems BEATEN = 0, NONCONVEX = 0, MULTI = 0.

| data `d` | rho | kept | BEATEN | gain at least 1 % | largest gain | one size a strict local maximum | NONCONVEX | certified | BEATEN among certified | largest gain among certified |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 1.0 | 968 | 666 | 554 | 36.8 | 614 | 827 | 0 | - | - |
| 3 | 1.5 | 976 | 320 | 158 | 8.83 | 310 | 443 | 0 | - | - |
| 3 | 2.0 | 977 | 90 | 25 | 4.74 | 87 | 149 | 0 | - | - |
| 3 | 2.5 | 985 | 29 | 8 | 1.84 | 33 | 74 | 0 | - | - |
| 3 | 3.0 | 981 | 10 | 1 | 1.11 | 14 | 38 | 0 | - | - |
| 4 | 1.0 | 920 | 450 | 338 | 23.4 | 405 | 646 | 0 | - | - |
| 4 | 1.5 | 927 | 105 | 35 | 6.45 | 102 | 199 | 0 | - | - |
| 4 | 2.0 | 917 | 11 | 0 | 0.63 | 13 | 42 | 0 | - | - |
| 4 | 2.5 | 914 | 2 | 0 | 0.16 | 2 | 10 | 23 | 0 | 4e-9 |
| 4 | 3.0 | 924 | 0 | 0 | 0.000 | 0 | 3 | 127 | 0 | 3e-8 |
| 6 | 1.0 | 863 | 189 | 105 | 12.6 | 163 | 390 | 0 | - | - |
| 6 | 1.5 | 844 | 10 | 3 | 2.50 | 11 | 46 | 0 | - | - |
| 6 | 2.0 | 857 | 0 | 0 | 0.000 | 0 | 11 | 13 | 0 | 3e-9 |
| 6 | 2.5 | 851 | 0 | 0 | 0.000 | 0 | 2 | 263 | 0 | 8e-9 |
| 6 | 3.0 | 867 | 0 | 0 | 0.000 | 0 | 0 | 592 | 0 | 1e-8 |
| 8 | 1.0 | 864 | 69 | 29 | 14.4 | 53 | 217 | 0 | - | - |
| 8 | 1.5 | 860 | 2 | 0 | 0.40 | 2 | 5 | 0 | - | - |
| 8 | 2.0 | 866 | 0 | 0 | 0.000 | 0 | 1 | 78 | 0 | 3e-9 |
| 8 | 2.5 | 856 | 0 | 0 | 0.000 | 0 | 0 | 572 | 0 | 6e-9 |
| 8 | 3.0 | 838 | 0 | 0 | 0.000 | 0 | 0 | 765 | 0 | 9e-9 |

Result. **The prediction holds: 2,433 certified problems, none beaten, none nonconvex, none with two minima.**
Without the certificate "the test passes" does not mean "optimal": with 3 data (a mean-only direction in every
row) one size is beaten in 69 %, 33 %, 9.2 %, 2.9 %, 1.0 % of the problems at rho = 1 to 3, and it is a strict
local MAXIMUM on the curve in about as many. These are far gains by construction (formula zero). At rho = 3 one of
981 still gains more than 1 % (1.11 %). The thresholds `s*` have quartiles 3.34 / 4.6 / 7.3 for 4 data,
2.16 / 2.52 / 2.95 for 6 and 1.87 / 2.08 / 2.35 for 8. More data per decision means a lower threshold.
Solver note: in the run with 4 data 13 of 1,792,719 solves failed at every tolerance and were scored `+infinity`.
Such a point cannot create a gain. It can create a spurious local minimum, so the counts MULTI of that run are not
reported; the certified problems show none.

### 3.4 Random problems with at least as many data as decisions. VERIFIED (`scripts/natural_cert.py`, `out/natural_n4d{4,6,8}.txt` and `.csv`)
Same class as 3.2 with 4, 6 or 8 data, so that Theorem B applies. 2,000 draws per class. Predictions fixed before
the run for certified problems: NONCONVEX = 0, MULTI = 0, FAR = 0, and best gain at most the bound of Theorem C(b).

| data `d` | rho | kept | FAR | MULTI | NONCONVEX | gain: median / max | certified | exceptions among certified | largest gain / bound among certified | gain above the bound, not certified |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 1.0 | 882 | 42 | 33 | 515 | 6.62 / 65.1 | 0 | - | - | 62 |
| 4 | 1.5 | 1,034 | 0 | 2 | 156 | 2.49 / 29.6 | 0 | - | - | 10 |
| 4 | 2.0 | 1,146 | 0 | 1 | 36 | 1.28 / 24.4 | 3 | 0 | 0.20 | 1 |
| 4 | 2.5 | 1,228 | 0 | 1 | 9 | 0.75 / 14.8 | 38 | 0 | 0.56 | 1 |
| 4 | 3.0 | 1,288 | 0 | 0 | 4 | 0.47 / 7.31 | 151 | 0 | 0.66 | 0 |
| 6 | 1.0 | 869 | 17 | 9 | 369 | 4.36 / 49.1 | 0 | - | - | 26 |
| 6 | 1.5 | 968 | 0 | 0 | 40 | 1.85 / 21.5 | 0 | - | - | 3 |
| 6 | 2.0 | 1,073 | 0 | 0 | 6 | 1.05 / 13.2 | 23 | 0 | 0.45 | 0 |
| 6 | 2.5 | 1,136 | 0 | 0 | 2 | 0.60 / 6.94 | 328 | 0 | 0.74 | 0 |
| 6 | 3.0 | 1,174 | 0 | 0 | 0 | 0.40 / 4.00 | 757 | 0 | 0.71 | 0 |
| 8 | 1.0 | 821 | 9 | 5 | 267 | 3.15 / 37.8 | 0 | - | - | 12 |
| 8 | 1.5 | 899 | 0 | 0 | 17 | 1.36 / 17.0 | 0 | - | - | 0 |
| 8 | 2.0 | 952 | 0 | 0 | 1 | 0.73 / 8.61 | 69 | 0 | 0.63 | 0 |
| 8 | 2.5 | 1,005 | 0 | 0 | 0 | 0.47 / 5.28 | 654 | 0 | 0.68 | 0 |
| 8 | 3.0 | 1,038 | 0 | 0 | 0 | 0.33 / 6.44 | 959 | 0 | 0.63 | 0 |

Result. **All predictions hold in the 2,982 certified problems** (no nonconvex curve, no second minimum, no far
gain, no gain above the bound; the gain reaches up to 74 % of the bound, so the bound is not loose by much).
Outside the certificate the bound fails (62 cases at rho = 1 with 4 data), as it must without convexity.
A by-product for the paper: **without mean-only directions no far gain was seen at any size from 1.5 on** (0 of
12,941 kept problems, against 12 of 1,049 and 1 of 1,146 with 3 data at rho = 1.5 and 2). Far gains need a
direction that lowers a spread cheaply, and those are far more common when a row has more decisions than data.
Solver note: 3 of 2,113,478 solves failed with 4 data, none in the other two runs.

### 3.5 Answers to the three questions of the task
- "Below the threshold one size is optimal exactly when price shares equal risk shares": VERIFIED (Theorem C(c),
  proof and 2,433 constructed problems), where a threshold exists (Theorem B).
- "Below the threshold far gains cannot occur": a gain with a passed test cannot occur, and the gain is at most
  `W (max_l q_l/pi_l - 1)` (VERIFIED). No certified random problem had a far gain by the numerical criterion (0 of
  2,982). A bound in terms of the formula itself is not proved. GAP.
- "Do the far gains of trial 11 disappear above some rho": in the sample, yes, from rho = 2.5 on (3.2). As a
  theorem, no: the class has no threshold, constructed problems that pass the test are still beaten at rho = 3
  (3.3), and Example S is beaten at every rho (1.4).

---------------------------------------------------------------------------------------------------------------

## 4. Audit of Section 6 and its appendices (task 4). The draft was not edited.

### 4.1 Checked and found correct
| Place | What was checked | Verdict |
|---|---|---|
| `thm:price` and Appendix `app:price`, Steps 1 to 4 | uses no convexity of `h_x`, `V_x`, `Z(x)`. The convexity of `varphi` comes from the theorem of Lyapunov (no atoms), the pointwise minimizer from a measurable selection, Step 4 from Assumption `ass:rules`(iv) | VERIFIED (read line by line) |
| Section opening (line 334), "One size is optimal exactly when one price of risk fits all contexts" | this is `thm:price` with GLOBAL minimizers of `h_x + kappa V_x`, not a first-order statement | VERIFIED |
| `thm:test`(a), first sentence (necessity) | first-order condition of a global minimizer, no convexity | VERIFIED |
| `thm:test`(b) and its proof | Motzkin alternative with a constraint qualification, necessity only | VERIFIED |
| `thm:test`(c) | an identity | VERIFIED |
| `prop:reduction` and its proof | no convexity. Needs `sigma_l(z) > 0` on all of `Z` (see R8) | VERIFIED |
| `thm:shares`(a) | claims only that the test holds, not that one size is optimal | VERIFIED |
| `thm:shares`(b) | uses `thm:test`(b) in the necessary direction only | VERIFIED |
| `prop:theil` | an explicit better rule, no optimality claim for it except "for exponential tails no other change of the promises gains more", which is a one-dimensional convex problem in each context | VERIFIED |
| `prop:avg` | exact through `prop:one`, no first-order step | VERIFIED |
| Newsvendor numbers in `sec:examples` | the inner minimum is taken on a grid of orders (global), as `thm:price` requires (`lro_newsvendor.py`, header read) | VERIFIED (by reading the script, not rerun) |
| "Three limits" paragraph | already says that the best rule for portfolio and inventory is a local optimum | VERIFIED |

So Theorem `thm:test` is never used as a sufficient condition in a formal statement. The problems are in the
connecting text and in one proof step.

### 4.2 Repairs, by label, with exact wording
**R1. Proof of `thm:test`(a), converse (Appendix `app:test`).** Text: "In the convex case (test) makes `z_0(x)` a
global minimizer of `h_x + kappa V_x` over the set without the cap, hence over `Z(x)`." GAP: this needs convexity on
the larger set without the cap. A violation probability is convex at best where the slacks are large (Theorem B),
and it is the cap that selects this part of the set. As written the converse covers little more than the excess.
*Repair (replace the sentence):* "In the convex case every regular normal of the set without the cap at `z_0(x)` is a
normal of the smaller convex set `Z(x)`. So (test) is the optimality condition of the convex function
`h_x + kappa V_x` on the convex set `Z(x)`, and `z_0(x)` is a global minimizer over `Z(x)`."
*And in the statement of `thm:test`(a):* replace "if `h_x + kappa V_x` and `Z(x)` are convex" by "if `Z(x)` is convex
and `h_x + kappa V_x` is convex on `Z(x)`".

**R2. After `thm:test` (line 440).** Text: "A passed test proves that one size is optimal only in the convex case."
Correct but empty unless the reader knows when that case occurs.
*Add:* "The convex case is the excess with rows convex in `z`. It is the total risk with errors on the right-hand
side, a convex tail and a cap of at most `1/2`. With normal coefficients it is the total risk below the threshold of
Theorem B, and never if a row has a direction that changes its mean and not its spread, such as the promise in an
uncertain cost row. Example S passes the test at every level of risk and is not optimal."

**R3. After `thm:test` (line 440).** Text: "A failed test proves a gain, by parts (a) and (b)."
*Replace by:* "A failed test proves a gain under the conditions of parts (a) and (b): if no single `kappa >= 0`
satisfies (test) in almost every context, or under a target in every context if no `kappa_x >= 0` satisfies it in a
set of contexts of positive probability where the regularity condition of (b) holds, one size is not optimal."

**R4. After `thm:price` (line 405).** Text: "equality returns if `h_x`, `V_x` and `Z(x)` are convex."
*Add:* "This holds for the excess. For a violation probability it holds only in the cases listed after
Theorem `thm:test`."

**R5. Paragraph "Rows that are tight without uncertainty" (line 444).** Text: "A passed test says nothing about
rules that make such a row uncertain."
*Add:* "Nor does it say anything about rules that make an uncertain row certain. In Example S the best rule does
exactly this."

**R6. After `def:pv` (line 360).** Text: "Section `sec:shares0` shows that for elliptical data they are also enough."
*Replace by:* "... that for elliptical data and the total risk they are also enough."

**R7. After `prop:reduction`.** Text: "the search for the best set is the choice of one size for each row, exactly as
it is for errors on the right-hand side."
*Add:* "One difference remains. For errors on the right-hand side `C` is convex in the sizes. Here it is not, and it
is convex in the risks of the rows only under the condition of Theorem B. The search over sizes can have several
local minima (Examples M1 to M3)."

**R8. `prop:reduction`, hypothesis `sigma_l(z) > 0` for all `z in Z`.** The best decision can make a row certain
(Example S; one kept problem each at rho = 1.5, 2, 2.5 in 3.2), which the hypothesis excludes. Minor.
*Repair:* allow sizes `s_l in [0, infinity]`, where `s_l = infinity` imposes `d_l(z) = 0` and `e_l(z) <= 0`, in line
with the convention for `s_l(z)` in Definition `def:pv`. The proof is unchanged.

**R9. After `thm:shares` (line 486).** Text: "The formula is then an estimate whose error Section `sec:move` bounds
and Section `sec:examples` measures in three examples." NOT justified: Proposition `prop:move` bounds the error when
prices move at a bounded rate along the whole path, which fails when a row can be made nearly certain.
*Replace by:* "The formula is then a first-order estimate. If `C` is concave, as in this example, the formula is a
lower bound on the saving for log-concave tails. If `C` is convex in the risks of the rows (Theorem A), the saving
is at most `W (max_l q_l/pi_l - 1)`. In general neither holds, and Section `sec:examples` measures the error in
three examples."
(The lower bound: for concave `C`, `C(s) <= C(s_0) + g'(s - s_0)`, so the saving is at least the saving of the
linearization, which is at least `W KL(q || pi)` by `thm:cost`(c). Example M2: formula 0.03 %, best 2.16 %.)
The same sentence assumes that `C` is differentiable at one size with gradient `g`. This holds when the dual
solution is unique. Minor GAP, worth one clause.

**R10. Paragraph "A numerical check" (line 488).** Text: "one size is a stationary point of `C` on the curve of
equal total risk exactly when the two prices agree." True, but a stationary point need not be a minimum.
*Add:* "A stationary point need not be a minimum. In 976 problems of this class built so that the two prices agree,
one size was a strict local maximum on the curve in 310 and was beaten in 320 (rho = 1.5)."
*And replace the last sentence by the larger sample:* "Among 2,000 draws, gains of at least 1 % that the formula
understates tenfold occur in 12 of 1,049 kept problems at rho = 1.5, in 1 of 1,146 at rho = 2 and in none of 1,233
and 1,322 at rho = 2.5 and 3. They need a direction that lowers a spread cheaply. With at least as many data as
decisions in each row none occurred from rho = 1.5 on in 12,941 problems."

**R11. `sec:conseq`, first paragraph (line 491).** Text: "Decision focus therefore needs several uncertain rows, or a
target on average over contexts, or a weight on the average cost." True for a violation probability. False for the
excess (Section 5).
*Replace "Decision focus therefore needs" by:* "When the risk is a violation probability, decision focus therefore
needs".

**R12. `sec:examples`, portfolio (line 539).** Text: "The test of Theorem `thm:shares` fails clearly, and the best
rule found accordingly lets the promise fail more often". The example uses the joint violation and clipped
log-normal returns (`lro_portfolio.py`), outside the hypotheses of `thm:shares` (elliptical data, total risk).
*Replace by:* "The price shares and the shares of the single-row risks differ clearly. The data are not elliptical
and the risk is the joint violation, so this is an indication and not the test of Theorem `thm:shares`. The best
rule found lets the promise fail more often ..."
Same paragraph, inventory: "The formula thus tells the inventory apart from the other two examples" rests on a
first-order formula and a local search. *Replace "thus tells" by "in these examples tells".*

**R13. Remark `rem:recipe` (line 248) and the text after `thm:drift`.** Text: "With uncertain coefficients the same
steps apply ... When data are few, Sections `sec:drift` and `sec:data` advise a partial move." `thm:drift`(c) assumes
a convex `C`. With coefficients `C` can be concave, and the guarantee fails. REFUTED for that use
(`scripts/drift_c_check.py`, `out/drift_c_check.txt`, criterion: `gain(a) < a gain(1) - 1e-9`). Example S, rho = 3,
`c = 3.1`, direction "more size on row 1" with the common shift that restores the total risk: the full move gains
1.96 % of the cost of protection, the moves by 1 %, 2 % and 5 % of the way LOSE (the last one 0.28 %). Example M1:
the half move toward the best vector gains 0.515 %, less than half of the 1.087 % of the full move.
*Add to `rem:recipe`:* "With uncertain coefficients the guarantee for a partial move (Theorem `thm:drift`(c)) holds
only where `C` is convex in the risks of the rows (Theorem A), and then for a partial move in the risk shares.
Otherwise a partial move can lose although the full move gains."

### 4.3 Places where convexity is used correctly
`thm:cost` and Section `sec:cost` are stated for errors on the right-hand side, where 1.1 gives convexity. The text
after `thm:drift` states correctly when the set of protection vectors is convex. The sentence in Section
`sec:shares0` "For constant spreads the linearization is a global lower bound on the cost" is 1.1.

---------------------------------------------------------------------------------------------------------------

## 5. The excess (task 5)

**What is true.**
- The excess `E_x(z) = E[(max_l psi_l(z, u) - alpha)^+]` is convex in `z` when the rows are (expectation of a convex
  function). VERIFIED (proof; and 0 of 37,810 random feasible pairs had an infeasible mid point).
- So the problem in each context is convex, the test of `thm:test` is necessary and sufficient under a constraint
  qualification, and with an average target over finitely many contexts the joint problem is convex and one price
  of risk exists without the theorem of Lyapunov. VERIFIED (standard convex duality, proof only).
- One normal row: `E(z) = sigma(z) Lf(s(z))` with `Lf(k) = phi(k) - k T(k)`. Its gradient is
  `T(s) [grad psibar + hazard(s) grad sigma]`, the gradient of the row at the scenario of size `hazard(s) =
  phi(s)/T(s)`, the mean of the data given a violation. The robust problem of size rho prices the row at the scenario
  of size rho. Since `hazard(rho) > rho` for every rho, the fourth term of `thm:test`(c) is never zero when the
  spread depends on the decision. **One size fails the test with one uncertain row and a target in every context.**
  VERIFIED (proof) and numerically (`scripts/excess_check.py`, `out/excess_check.txt`, criterion fixed before the
  run): 199 problems with one uncertain row (class of 3.2 with one row, rho = 1.5, `hazard = 1.94`); the best decision
  at the same excess gains at least 0.05 % in 136, median 0.19 %, quartiles 0.02 / 0.62, largest 6.89 %. Control
  with the same problems and the data on the right-hand side: largest gain 8e-13 %. The best decision was found by a
  one-dimensional search over the size of second-order cone programs, which is global up to the grid of 80 sizes.
- The decisions with excess at most `eps` are the union over sizes `k` of `{size k and a cap eps/Lf(k) on the
  spread}`. So a protection vector is not enough, and `prop:reduction` fails for the excess. VERIFIED (proof).
- A fixed set does exist, in a larger space: `E[psi^+] = sup{ E[w psi] : 0 <= w(u) <= 1 }`, so `E <= eps` is the robust
  constraint `d(z)'v + e(z) m <= eps` over the fixed convex set of pairs `(m, v) = (E w, E[w u])`. It does not depend
  on the problem, it is not an ellipsoid, and the right-hand side is `eps` and not zero. VERIFIED (two-line proof);
  that this set is known as the lift zonoid of the law is from memory.

**What a switch would cost the paper.**
1. `prop:one` and the first consequence in `sec:conseq` ("one row, target in every context: one size is exact") are
   lost when the data multiply the decision. The headline "decision focus needs several rows, or an average target,
   or a weight on the average cost" becomes false.
2. `prop:reduction`, the price and risk shares, and the formula `W KL(q || pi)` are statements about sizes. With the
   excess a size is not a sufficient description of a set.
3. Calibration on held-out data counts violations, not excesses. The link to the practice of Section 2 is lost.
4. Gained: every "optimal" claim becomes checkable by a first-order test, no threshold is needed, and Example S
   and far gains disappear.
**Recommendation.** Keep the violation probability as the risk of the paper. Add one remark: "With the excess the
problem is convex and the test of Theorem `thm:test` is sufficient, but one size then fails the test already for a
single row whose data multiply the decision, because the excess reacts to the scenario of size `hazard(rho) > rho`."
This also sharpens the fourth source of `thm:test`(c).
NOT CHECKED: the excess with several rows, and the conditional value at risk as a constraint per row (for one normal
row the constraint "conditional value at risk at level `eps` at most zero" is the robust row of size
`hazard(T^{-1}(eps))`, so there one size per row is exact again; proof in one line, no numerical check).

---------------------------------------------------------------------------------------------------------------

## 6. Convexity in the data (task 6, brief, by proof only, independent of member `nonlinear_theory`)

- **Rows concave in `u`.** The violation region `{u : psi_l(z, u) > 0}` is convex. It has one closest point to the
  mean in the norm of `Sigma^{-1}`, the worst-case point, at distance `s_l(z)`. A half-space through that point
  contains the region, so for elliptical data the risk of the row is at most `T(s_l(z))`. One size per row survives
  as a SAFE bound: the robust row with the ellipsoid of size `s_l` implies a risk of at most `T(s_l)`. The risk is no
  longer equal to `T(s_l(z))`, so `prop:reduction` becomes an inclusion and the shares become bounds. The robust
  constraint is a concave maximization over the ellipsoid, hence tractable.
- **Rows convex in `u`.** A convex function is the supremum of its affine minorants,
  `psi_l(z, u) = sup_j [d_lj(z)'u + e_lj(z)]`. The row holds on a set iff every piece holds on it. So the set acts
  through one size for each piece, which is the "one row per piece" treatment, with finitely many pieces for a
  maximum of affine functions and infinitely many otherwise. The risk of the row is the joint violation of its
  pieces. It lies between the largest risk of a piece and the sum, so the total risk over pieces is again a safe
  bound and everything of Sections 1 to 3 applies to the pieces as rows. The pieces share the decision and often
  have mean-only directions, so Theorem B will rarely certify them.
- For both cases the convexity questions of this report are about `z`, not `u`. Convexity in `u` decides only whether
  a row is one row or many.

---------------------------------------------------------------------------------------------------------------

## 7. Statements that could go into the paper (wording in the style of the draft)

**Proposition (Convex cost for constant spreads).** Statement and proof of 1.1.

**Theorem A (Convex in the risks).** "Let the data be elliptical and let the risk `T(s_l(z))` of every row be convex
on the set `D` of decisions whose slacks are at least `T^{-1}(P)`. Then the best promise at row risks
`p = (p_1, ..., p_L)`, `C(T^{-1}(p_1), ..., T^{-1}(p_L))`, is a convex function of `p` on `{0 < p_l <= P}`. The
total-risk problem at level `P` is a convex program, and every protection vector that is a local minimum of `C` on
the surface `R(s) = P` is a global one." Proof in 1.3.

**Proposition N (No convexity with a mean-only direction).** "If some direction changes the mean of a row and not
its spread, the risk of the row is convex on no open set. This holds for every row with a certain coefficient and
for an uncertain cost row with its promise." Proof in 2.3.

**Theorem B (A threshold for normal coefficients).** Statement of 2.4 (a), (b), (d) with the table.

**Theorem C (When the comparison of shares decides).** "Let the conditions of Theorem A hold. Then one size is
optimal if `q = pi`, and under the conditions of Theorem `thm:shares`(b) only if `q = pi`. For every protection
vector `s >= 0` with `R(s) <= P`, `C(rho 1) - C(s) <= W (max_l q_l/pi_l - 1)`." Proof in 3.1.

**Example S (A passed test without optimality).** The problem of 1.4 with the table. One sentence for the text:
"Two activities each earn one and need a reserve against a normal loss. One size runs both, passes the test and is a
strict local minimum. Shutting one activity down and giving its risk to the other is better at every level of risk,
by `2.0 %` of the cost of protection at a total risk of `0.27 %`."

**Remark (The excess).** The sentence of Section 5.

**Sentence on far gains.** The replacement text of R10.

---------------------------------------------------------------------------------------------------------------

## 8. Repairs during the work (nothing was loosened after a result was seen)

1. `hessian_check.py`, first version: the comparison used central finite differences with step 1e-4 and reported
   "FAILED" at 2.5e-2. This was rounding error of the finite differences. I replaced them by automatic
   differentiation in double precision and kept the criterion 1e-5. Result 6.1e-15.
2. Same script, check (H5): a division by `phi(s)` underflowed and the script stopped. I now test the bracket of
   Proposition H without the positive factor. The tolerance `-1e-9 max(1, s^4)` was set in that same edit, before
   the check had produced a result.
3. `lib.py`, local-minimum counter: the first version gave a finite prominence to a basin that reaches the end of
   the grid. Fixed before any production run.
4. **Solver failures.** In the first full run a Clarabel solve that did not converge was scored `+infinity`, which
   created spurious local minima (seen because certified problems showed second minima with negative gains). I
   added a ladder of three tolerances with retries and a counter, accepted only the statuses "Solved" and
   "AlmostSolved", and reran everything. The outputs of the first run are kept in `out/v1_solver_failures/`. FAR
   counts and gains are identical in both runs (67, 12, 1, 0, 0). The MULTI counts changed (21 to 17 at rho = 1.5,
   3 to 2 at rho = 2, 2 to 0 at rho = 3). Criteria unchanged. Remaining failures: 13 and 3 solves in two runs (3.3, 3.4).
5. `REPORT.md` of 17:50 contained verdict numbers written before the reruns had finished. All numbers in this
   version are from the output files named.
6. A refuted prediction of mine is recorded in 3.2.

## 9. Files
Scripts (`/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/beyond_rhs/convexity/scripts/`):
`lib.py` (generator with the draw order of `coeff_shares.py`, direct Clarabel solver, grids, global search,
thresholds), `validate_solver.py`, `rerun_rho.py`, `construct_qpi.py`, `natural_cert.py`, `examples.py`,
`hessian_check.py`, `hessian_elliptical.py`, `excess_check.py`, `drift_c_check.py`, `shutdown_open.py`.
Outputs (`.../convexity/out/`): `validate_solver.txt`, `smoke80_n4d3_rho1.5.txt`, `rerun_n4d3_rho*.txt/.csv`,
`qpi_n4d*.txt/.csv`, `natural_n4d*.txt/.csv`, `examples.txt`, `hessian_check.txt`, `hessian_elliptical.txt`,
`excess_check.txt`, `drift_c_check.txt`, `shutdown_open.txt`, `queue.txt` (the commands of the final batch),
`log_*.log`, `v1_solver_failures/` (first run, superseded).
Python: `/home/iywang/.conda/envs/lropt_rev/bin/python`, one thread per process, no GPU. No Slurm job. No file
outside this folder was written. Downloaded papers were stored outside the project in the session scratch folder
and read as text.
