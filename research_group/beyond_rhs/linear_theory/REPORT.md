# linear_theory: report (25 December 2026)

*Written by an AI agent. No person and no machine has checked the proofs. Every earlier AI round in this project
contained errors, so treat "VERIFIED (proof)" below as "proof written out, not yet refereed".*

Folder: `/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/beyond_rhs/linear_theory`.
Scripts are in `code/`, outputs in `out/`. Nothing outside this folder was changed. No Slurm job was submitted. All
runs were on della-stellato, at most 3 processes at a time, single-threaded, the longest about 4 minutes.

Status: complete for all four tasks of the brief. Last pass 25 December, 21:00: every number in this report was
compared again with the output files, and six statements were corrected (listed at the end of Section 7).

Tags: VERIFIED (how) / REFUTED (counterexample) / GAP (which step) / NOT CHECKED.

---------------------------------------------------------------------------------------------------------------------

## 0. Verdict

| # | Question | Verdict |
|---|---|---|
| 1a | Proposition `prop:reduction` | **Correct as stated.** But its hypothesis "positive spreads on all of Z" is false in the paper's own problem class (z = 0 lies in Z, and in 9 of 44 problems a nonzero decision in the box makes a row certain), and without it the statement is false (counterexample 2.1). Repair: allow the size +infinity. Also: unequal sizes are one ellipsoid per row, in general not one common set. |
| 1b | Theorem `thm:shares`, identity and (a) | **Correct.** Two hypotheses are missing: T(s_l(z0)) > 0 and T'(s_l(z0)) < 0. |
| 1c | Theorem `thm:shares` (b), first claim | **Correct, but empty in a common case.** At a vertex-type solution with a slack row the independence condition cannot hold, and for normal data q = pi is impossible there. One size can then pass the test, and be optimal up to a grid search, with q far from pi (example: q = (0.83, 0, 0.17), pi = (0.36, 0.28, 0.36). In 32 of 34 constructed problems with a difference above 0.10 nothing better was found). Repair: effective risk weights (Proposition S). |
| 1d | Theorem `thm:shares` (b), last claim | **Correct.** It is a local, first-order statement in the decision, so the non-convexity of C(s) does not touch it. The hypothesis "assumptions of Proposition prop:reduction" is not needed and should go (it excludes the problem class). The constraint qualification of Theorem `thm:test`(b) follows from the independence condition when Z is a polyhedron. "Not optimal" must read "among decisions with at most the total risk of z0". |
| 1e | Converse (q = pi implies optimal) | **False, even locally.** Not claimed by the theorem, but the text should say it. One size can pass the test and be a strict local maximum of the cost on the surface of equal total risk (closed form, Example A, rho < sqrt 2). |
| 2 | "Almost every cost" for uncertain coefficients | **PROVED** (Theorem G) for almost every c with all other data fixed, at every one-size decision that has two tight uncertain rows with independent gradients modulo the tight certain normals ("transversal pair"). This condition holds at all such decisions for almost every b (Sard). Without it the statement is **false** (Example G2: an open set of costs). Proof by a count of dimensions, half a page. With an uncertain cost row, one tight uncertain constraint is enough. |
| 3 | Spread channel | **Explained.** Exact identity: gain(z) = sum_l y_l psi_l(z, u_l^wc) + n'(z - z0). Protecting row l by more costs y_l times the spread at the NEW decision, not at z0. Closed-form example with two variables: q = pi exactly, formula 0, true gain 6.6 % of the cost of protection, one size is a strict local maximum. In 5 of 322 random problems with q = pi one size is a strict local minimum and is still beaten by a far vector (by up to 6.3 %). The effect is not special to the total risk. |
| 4 | Joint violation | **Statement given** (Theorem J): weights become conditional boundary densities, and a new term appears, the gradient of the correlations between rows. **"Sizes per row are enough" is false** (two-variable counterexample, loss 3.7 % against the best decision), and true when the correlations between rows do not depend on the decision. |

Deviations from pre-set criteria, stated plainly (details in Section 7): one tolerance failed (1e-6, the solver's own
dual accuracy is 1e-5), one checker bug gave three false alarms in the first run, and three of eight pre-set parameter
sets of Example B were outside the regime of the claim.

---------------------------------------------------------------------------------------------------------------------

## 1. Setting and symbols

Decision z in a polyhedron Z = {z : H_j'z <= h_j}. Data u ~ N(ubar, Sigma), Sigma nonsingular (elliptical where said).
Rows psi_l(z, u) = d_l(z)'u + e_l(z), d_l and e_l affine in z. Leading class: psi_l = (abar_l + P_l u)'z - b_l, cost c'z.

- Mean of a row psibar_l(z) = d_l(z)'ubar + e_l(z). Spread sigma_l(z) = |Sigma^{1/2} d_l(z)|. Slack
  s_l(z) = -psibar_l(z)/sigma_l(z).
- T = tail of a standardized row (normal: T = 1 - Phi, written Phibar; density phi).
- Robust problem RC(s): minimize the cost (or the promise t) over Z subject to psibar_l(z) + s_l sigma_l(z) <= 0.
  Value C(s). One size: s = rho 1, decision z0, dual prices y_l >= 0 of the rows and n in N(z0), the normal cone of Z.
- Robust gradient of row l at z0: G_l = grad psibar_l(z0) + rho grad sigma_l(z0) = grad_z psi_l(z0, u_l^wc), with the
  worst-case scenario u_l^wc = ubar + rho Sigma d_l(z0)/sigma_l(z0).
- Price g_l = y_l sigma_l(z0), risk p_l = T(s_l(z0)), hazard lambda_l = -T'(s_l(z0))/p_l, w_l = g_l/lambda_l,
  W = sum w_l, P = sum p_l, price share q = w/W, risk share pi = p/P. omega_l = lambda_l p_l / sigma_l(z0) is the
  density of row l at its limit.
- Total risk of a decision: Rk(z) = sum_l T(s_l(z)). Its gradient is v(z) = sum_l omega_l G_l^crit, where G_l^crit is the
  gradient of row l at the scenario ubar + s_l(z) Sigma d_l(z)/sigma_l(z).
- The first-order test at z0 for a price of risk kappa: -grad h(z0) - kappa v(z0) in N(z0), with h the goal (c'z or t).
- E(z) = span{H_j : j tight at z} (this is the linear span of N(z)). "Modulo E" means after projecting on the
  orthogonal complement of E.

---------------------------------------------------------------------------------------------------------------------

## 2. Task 1. Referee of Proposition `prop:reduction` and Theorem `thm:shares`

### 2.1 Proposition `prop:reduction`, line by line

| Line of the proof | Verdict |
|---|---|
| "Let z have total risk at most P. Then T(s_l(z)) <= P < 1/2, so s_l(z) > 0 by the symmetry of the law." | VERIFIED (by hand). Needs T(0) = 1/2, true because the first entry of a spherical vector with a density is symmetric and has no atom. P < 1/2 is used only here, to get s >= 0. |
| "The vector s = s(z) has R(s) <= P, and z satisfies (rc) with equality." | VERIFIED. Uses sigma_l(z) > 0 to define s_l(z). |
| "Conversely, if z satisfies (rc) then s_l(z) >= s_l, and R(s(z)) <= R(s) <= P." | VERIFIED. Uses sigma_l(z) > 0 again (division). |
| "Consequently inf{...} = inf{...}" | VERIFIED. Both feasible sets are the same union. The infimum need not be attained. |
| Row 0 | VERIFIED. Row 0 is psi_0 = f(z', u) - t. The promise enters e_0 only, so sigma_0 does not depend on t and s_0(z) = (t - fbar(z'))/sigma_0(z'). The statement covers it, provided sigma_0(z') > 0 on Z. |

**Finding R1 (the hypothesis fails in the leading class). VERIFIED.** In the class of `coeff_shares.py`, Z = [0,3]^4
and sigma_l(z) = |S P_l'z|. This is zero at z = 0, which lies in Z in every problem. It is also zero on the kernel of
P_l' (a line through 0, since P_l' is 3 x 4), and this line meets the box away from 0 when its direction has entries
of one sign: in 9 of the 44 problems a nonzero decision in the box makes a row certain (`out/extra_counts.txt`). So
"sigma_l(z) > 0 for all z in Z" is false there, and the proposition does not apply to the check that the draft reports
right below it. The same holds for an uncertain cost row (sigma_0 = 0 at z' = 0). Some of the largest gains of
`coeff_shares.txt` sit next to such decisions (trials 11, 13, 33), not all of them (trial 21).

**Finding R2 (the hypothesis cannot simply be dropped). REFUTED without it** (`out/headline_example.txt`, last block).
One variable z in [0,1], cost -z, level P = 0.10, rho_1 = Phibar^{-1}(P) = 1.2816, standard normal data.
Row 1: (1 - z) u_1 - 1 <= 0 (spread |1 - z|, certain at z = 1). Row 2: u_2 - (rho_1 + z - 1) <= 0 (spread 1).
At z = 1 the total risk is 0 + T(rho_1) = P exactly. For z < 1 it is above P (smallest value on a grid 0.1000018).
So the left infimum is -1. For every finite s with R(s) <= P we have T(s_2) < P, so s_2 > rho_1, and row 2 asks
z >= 1 + s_2 - rho_1 > 1. Every RC(s) is infeasible and the right infimum is +infinity.

**Smallest repair.** Allow the size +infinity ("row l is made certain": d_l(z) = 0 and e_l(z) <= 0), T(+infinity) = 0.
Proof of the repaired statement (VERIFIED by hand): if z has total risk <= P, a row with sigma_l(z) = 0 fails with
probability 0 or 1, so it holds, d_l(z) = 0 because Sigma is nonsingular, and we set s_l = +infinity. The other rows
get s_l = s_l(z) > 0. Then R(s) is the total risk of z. Conversely, if z is feasible for RC(s), a row with
sigma_l(z) = 0 holds and has risk 0 <= T(s_l), and a row with sigma_l(z) > 0 has a finite s_l <= s_l(z). Exact
wording in Section 6.

**Finding R3 (one ellipsoid per row is not one set). VERIFIED (two-line argument).** A protection vector with unequal
sizes protects row l by its own ellipsoid U_{s_l}. If two rows contain the same data, this is in general not the
robust counterpart of one common set U: if d_l(z) = a d_k(z') for some decisions z, z' and a number a > 0, then
sup_U d_l(z)'u = a sup_U d_k(z')'u forces s_l = s_k. Simplest case: rows u z_1 <= 1 and u z_2 <= 1 with one uncertain
number u. So the sentence "the search for the best set is the choice of one size for each row" should say "one
ellipsoid for each row". This matters for max-of-affine constraints, whose pieces share the data.

**Finding R4 (max-of-affine). VERIFIED by the example of Section 5.3.** The proposition counts every piece as a row.
If the risk of a constraint max_k psi_k <= 0 is counted once, it is a joint violation over its pieces, and sizes per
piece are not enough (loss 3.7 % in Example J3, which is one constraint with two pieces).

### 2.2 Theorem `thm:shares`, line by line

| Line | Verdict |
|---|---|
| grad s_l(z0) = -(grad psibar_l + s_l grad sigma_l)/sigma_l | VERIFIED (by hand, and finite differences: largest gap between the formula for v and central differences 6.1e-10 over 343 problems, `out/shares_check.txt`). |
| grad sigma_l = Jacobian' Sigma d_l / sigma_l, so grad psibar_l + s_l grad sigma_l = grad_z psi_l(z0, u_l^crit) | VERIFIED. Needs sigma_l(z0) > 0 (stated). |
| gradient of the risk of row l is (lambda_l p_l / sigma_l) grad_z psi_l(z0, u_l^crit) | VERIFIED. Needs T differentiable at s_l(z0) (stated). **Hidden: lambda_l is defined only if p_l = T(s_l(z0)) > 0, and w_l = g_l/lambda_l only if T'(s_l(z0)) < 0.** For data with bounded support a slack row can have p_l = 0. For normal data it happened in floating point (one problem of design (iii), slack above 38, lambda = 0/0, fixed by computing the hazard in logs). |
| "On a tight row the two points coincide" | VERIFIED. |
| (kktrobust) reads -grad t = n + sum y_l grad psi_l(z0, u_l^crit) | VERIFIED. Uses y_l = 0 on rows with slack. Hidden: dual prices must exist (the draft says "suppose"), and "grad t is a unit vector" is wrong wording when the cost is certain and row 0 is dropped (then it is c). |
| y_l - kappa omega_l = (lambda_l/sigma_l)(w_l - kappa p_l), identity (sharesid) | VERIFIED. Numerically the identity error equals the solver's own stationarity residual (up to 1.1e-5) to within 1.7e-9 (`out/shares_check.txt`, diagnostic line). |
| (a) q = pi gives the test with kappa = W/P | VERIFIED. Note for normal data q = pi forces every row to be tight, because a slack row has p_l > 0 and w_l = 0. |
| (b) "the sum lies in N_x - n and so in the span of N_x. Then all its coefficients vanish" | VERIFIED. The independence condition also makes the dual prices unique (two dual solutions differ by a combination of the row gradients that lies in span N_x). |
| (b) last claim, use of Theorem `thm:test`(b) | VERIFIED, see 2.3. |
| (b) last claim, use of Proposition `prop:reduction` | VERIFIED, but only the local part is needed, see 2.3. |
| Row 0 | VERIFIED. The t-entry of (kktrobust) gives y_0 = 1 when the promise is free and enters no other row, so g_0 = sigma_0(z0), the spread of the cost at the decision (`out/row0_check.txt`: largest abs(y_0 - 1) = 1.5e-10 in 118 problems, identity holds, a better decision was found in 118 of 118 problems with q != pi). The combination in the independence condition automatically has coefficient 0 on row 0. If the cost is certain at z0 (sigma_0(z0) = 0, as in the inventory example) the theorem does not apply to row 0 and the row must be kept certain, as the draft's paragraph on tight certain rows says. |
| theta = 0 | A restriction of scope, not an error. With theta > 0 the identity has the extra term -theta grad E f and q = pi no longer gives the test. |

### 2.3 The last claim of (b), and the non-convexity of C

Claim: independence, q != pi, plus assumptions, imply that one size is not optimal and some protection vector with at
most the same total risk gives a strictly lower promise.

**Verdict: correct. VERIFIED (proof below, and numerically: a decision with lower cost and lower total risk was found
in 44 of 44, 137 of 137 and 118 of 118 problems that satisfy the hypotheses, `out/shares_check.txt`,
`out/row0_check.txt`).**

Why convexity is not needed. The argument runs in the space of decisions and uses only that a first-order condition is
NECESSARY at a local minimum. It never uses C(s). Step by step, for a polyhedron Z:

1. Let P0 be the total risk of z0 and suppose the test fails for every kappa >= 0, that is
   -grad h is not in kappa v + N(z0) for any kappa >= 0. The set {kappa v + nu : kappa >= 0, nu in N(z0)} is a
   finitely generated cone. By Farkas there is w with v'w <= 0, H_j'w <= 0 for the tight j, and grad h'w < 0.
2. Qualification. Under the independence condition -v is not in N(z0): otherwise -sum_l omega_l G_l^crit would be a
   nontrivial combination (all omega_l > 0) in span N(z0). By Farkas again there is wbar with v'wbar < 0 and
   H_j'wbar <= 0 for the tight j.
3. w_e = w + e wbar has v'w_e < 0, H_j'w_e <= 0 and, for small e > 0, grad h'w_e < 0. The points z0 + tau w_e are in Z
   for small tau > 0 (affine constraints), have a lower goal and a strictly lower total risk (first order).
4. Let z' be such a point and s' = s(z'). By continuity sigma_l(z') > 0 and s' is close to s(z0) >= rho 1, so
   s' >= 0 if rho > 0. z' is feasible for RC(s'), so C(s') <= h(z') < h(z0) = C(rho 1), and every decision that is
   feasible for RC(s') has total risk at most R(s') = Rk(z') < P0 (repaired Proposition `prop:reduction`).

So the claim holds with these corrections to its hypotheses:
- "the assumptions of Theorem `thm:test`(b)" (a Mangasarian-Fromovitz direction) need not be assumed for a polyhedron
  Z: step 2 derives the qualification from the independence condition. (For a general Z given by smooth constraints one
  needs the Mangasarian-Fromovitz condition of Z itself.)
- "the assumptions of Proposition `prop:reduction`" (positive spreads on all of Z, P < 1/2) are not needed. Only
  sigma_l(z0) > 0 is used, plus rho > 0 if the sizes are to be nonnegative. As written, the hypothesis excludes the
  problem class of the draft's own check.
- "The decision of one size is not optimal" means: not a local minimizer of the goal among decisions with total risk
  at most that of z0. It says nothing about a joint-violation target. The portfolio paragraph of Section
  `sec:examples` applies this test to a problem calibrated on the joint violation. For that target the weights are
  different and a further term appears (Section 5).
- The gain it proves is local: the better vector is as close to s(z0) as one likes. It gives no size for the gain.

What the non-convexity does break is the other direction, which the theorem does not claim: q = pi does not make one
size optimal, not even locally (Section 4.4).

### 2.4 Finding S: slack rows at a vertex-type solution

**The reading "one size passes the test if and only if q = pi" is REFUTED** when the independence condition fails,
and it always fails when the tight rows and the tight certain normals already span the space (a vertex-type solution)
and one more row has slack. For normal data such a slack row has risk, so q != pi always, and part (a) never applies
either. The theorem is then silent, while the text around it ("the test is again a comparison of price shares and risk
shares", "it passes the test only if y_l sigma_l(z0) is the same number for all tight rows") reads as if it were not.

**Proposition S (effective risk weights). VERIFIED (proof, and `out/shares_slack.txt`).** Let K be the set of tight
rows. Suppose the vectors G_m, m in K, are linearly independent modulo E(z0), and each row l outside K has
G_l^crit = sum_{m in K} beta_lm G_m + nu_l with nu_l in E(z0) (automatic at a vertex-type solution). Then the test
holds with kappa only if

    y_m = kappa ( omega_m + sum_{l not in K} omega_l beta_lm )      for all m in K,

and then it holds if and only if n - kappa sum_{l not in K} omega_l nu_l is in N(z0). In shares: q must equal the
"effective" risk share pi~, with pi~_m proportional to (omega_m + sum_l omega_l beta_lm) sigma_m/lambda_m on K.

Proof. By (sharesid), -grad h - kappa v - n = sum_{m in K} (y_m - kappa omega_m - kappa sum_l omega_l beta_lm) G_m
- kappa sum_l omega_l nu_l. If the test holds, the first sum lies in span N(z0), so its coefficients vanish. []

Numbers (`code/shares_slack.py`, n = 2 decisions, 3 uncertain rows, two tight, one slack, cost replaced by
c* = -v(z0)): 99 problems. In all of them z0 is the one-size decision again, q = pi~ to 1.5e-6, the linear program
finds no first-order improving direction, and the independence condition of (b) fails. In 91 of 99 a grid search over
the whole box (step 0.001, refined to 1e-6) finds no decision with at most the same total risk that is better than z0
by more than 1e-7. Not all of these are informative: in 42 of the 99 problems the slack row carries almost no risk and
q differs from pi by less than 0.01 in every entry (my expectation, written in the script, that the difference would
always be large was wrong). Counting only visible differences (`code/slack_count.py`, `out/slack_count.txt`, a count
on the saved output): the largest entry of |q - pi| exceeds 0.01 in 57 problems, and one size is not beaten on the
grid in 52 of them. It exceeds 0.10 in 34 problems, and one size is not beaten in 32 of them. So one size is optimal
(up to the grid) with q clearly different from pi. Clearest case, trial 226: q = (0.830, 0, 0.170),
pi = (0.362, 0.277, 0.362), pi~ = (0.830, 0, 0.170), nothing better on the grid. In 8 of the 99 problems a better
decision exists, in 6 of them within 0.05 of z0 and in 2 only far away (trial 0: gain 0.036), although the
first-order test passes. This is the non-convexity again.

### 2.5 List of repairs for Task 1 (exact wording in Section 6)

1. `prop:reduction`: allow the size +infinity. Say "one ellipsoid for each row".
2. (eq:shares0)/`thm:shares`: add T(s_l(z0)) > 0 and T'(s_l(z0)) < 0.
3. `thm:shares`(b): replace the last sentence (drop the two borrowed sets of assumptions, say "local" and "total risk").
4. `thm:shares`: add part (c) = Proposition S, and change the two sentences of the text quoted in 2.4.
5. Text after the theorem: say that q = pi is stationarity only, with the example of Section 4.3.

---------------------------------------------------------------------------------------------------------------------

## 3. Task 2. Genericity

### 3.1 Statement

Class: minimize c'z over the polyhedron Z subject to (abar_l + P_l u)'z <= b_l, l = 1..L, L >= 2, u normal, fixed size
rho >= 0. Robust rows g_l(z) = abar_l'z + rho sigma_l(z) - b_l, sigma_l(z) = |M_l z| with M_l = Sigma^{1/2} P_l'.
O = {z : sigma_l(z) > 0 for all l}. On O every g_l is infinitely differentiable, with gradient G_l(z).

**Transversal pair at z:** two uncertain rows l != k with g_l(z) = g_k(z) = 0 such that no nontrivial combination of
G_l(z), G_k(z) lies in E(z). (Checkable from the one-size solution: rank of [G_l, G_k, tight H_j] = rank of the
tight H_j plus 2. For constant spreads and a vertex solution it follows from the rank condition of Theorem
`thm:never`(a).)

**Theorem G. VERIFIED (proof below, not refereed).** Let Rk be any risk function that is differentiable on O with a
locally Lipschitz gradient v (the total risk of normal data is infinitely differentiable on O).

(a) *Almost every cost, other data fixed.* Let B be the set of costs c for which some z in Z and O has a transversal
pair and passes the first-order test, that is -c - kappa v(z) in N(z) for some real kappa. Then B has Lebesgue measure
zero. It is contained in a countable union of compact sets of measure zero, so its complement is also dense.
Consequence: for every c outside B, if the one-size decision z0 has positive spreads and a transversal pair, the test
fails at z0, and q != pi for every choice of dual prices (by `thm:shares`(a)).

(b) *Almost every right-hand side makes every pair transversal.* Fix all data except b. For almost every b in R^L,
every pair of uncertain rows that is tight at some z in O is transversal there. So for almost every b and almost every
c, every one-size decision with positive spreads at which two uncertain rows are tight fails the test.

(c) *From a failed test to a better set.* If the test fails at z0 for every kappa >= 0 and -v(z0) is not in N(z0),
every neighborhood of z0 contains z' in Z with c'z' < c'z0 and Rk(z') < Rk(z0). For the total risk, the protection
vector s(z') then strictly beats one size at equal total risk in the sense of Definition `def:beaten`. The condition
-v(z0) not in N(z0) holds if some z_S in Z has s_l(z_S) > s_l(z0) >= 0 for all l. It holds for every z0 in the class
when 0 is in Z and b > 0 (take z_S = tau z0, tau < 1).

(d) *Calibrated size.* Let eps be a target. The set of costs for which some z in Z and O has Rk(z) = eps, two rows
with equal slacks s_l(z) = s_k(z) (both tight at the size rho = s_l(z)), grad(s_l - s_k)(z) and v(z) linearly
independent modulo E(z), and passes the test, has measure zero. Here Rk must be continuously differentiable with a
locally Lipschitz gradient. For the total risk and exactly two uncertain rows, the independence condition is the
transversality of (a). NOT COVERED: a calibrated decision whose risk is strictly below eps (possible where the
one-size decision jumps as the size grows). There the calibrated size depends on the cost in a way this count does not
control.

(e) *Uncertain cost.* Let the cost be (cbar + P_0 u)'z with promise t, and let the total risk include the cost row.
For almost every cbar, every one-size decision with positive spreads at which ONE uncertain constraint l is tight with
G_l(z0) not in E(z0) fails the test, and is then strictly beaten (the qualification always holds: raising t lowers
the risk).

(f) *Joint violation.* (a), (b) and the first sentence of (c) hold for the joint violation V of normal data at
decisions where the correlation matrix of the rows is nonsingular (there V is infinitely differentiable). The
qualification -grad V(z0) not in N(z0) holds when 0 is in Z and b > 0: along the ray tau z0 the correlations do not
change and the slacks grow as tau falls, so grad V(z0)'z0 = sum_l omega_l^J b_l > 0. The general sufficient condition
of (c) with a point z_S was not shown for V. "Beaten" is then by the set U* of Section `sec:gensetting`, not by a
protection vector (Section 5).

### 3.2 Proof of (a), step by step

Fix a set J of certain constraints and two rows l != k. Let E_J = span{H_j : j in J}, r = dim E_J,
A_J = {z : H_j'z = h_j for j in J} (an affine space of dimension n - r if it is not empty), and Pi the orthogonal
projector on the orthogonal complement of E_J.

*Step 1.* D = D(J, l, k) = {z in A_J and O : g_l(z) = g_k(z) = 0, Pi G_l(z) and Pi G_k(z) linearly independent} is an
embedded submanifold of R^n of dimension n - r - 2 (empty if n - r < 2). Reason: A_J and O is open in A_J. The map
F = (g_l, g_k) from it to R^2 is smooth. Its derivative at z, restricted to the directions of A_J, is
w -> (Pi G_l(z)'w, Pi G_k(z)'w). It is onto exactly where the two projected gradients are independent, which is an
open condition. On that open set the zero set of F is a submanifold of codimension 2 (regular level set theorem).
"Pi G_l, Pi G_k independent" is the same as "no nontrivial combination of G_l, G_k lies in E_J".

*Step 2.* Psi(z, kappa, nu) = -kappa v(z) - nu maps the manifold D x R x E_J, of dimension (n - r - 2) + 1 + r = n - 1,
into R^n and is locally Lipschitz. The image of a locally Lipschitz map from a second-countable manifold of dimension
n - 1 into R^n has measure zero. (In a chart W in R^{n-1}, extend the map to W x R by ignoring the last coordinate. A
locally Lipschitz map between open sets of R^n sends the null set W x {0} to a null set. Countably many charts cover
the manifold.) The image of each compact piece is compact, which gives the "countable union of compact null sets".

*Step 3.* Let c be in B with witness z, pair (l, k) and kappa. Put J = J(z), the set of all certain constraints tight
at z. Then z is in A_J, E(z) = E_J, the pair is transversal, so z is in D(J, l, k). The test gives
nu = -c - kappa v(z) in N(z) = cone{H_j : j in J}, a subset of E_J. So c = Psi(z, kappa, nu). Hence B is contained in
the union of the images Psi(D(J,l,k) x R x E_J) over the finitely many (J, l, k). []

Remarks on the proof. It does not use that z solves the robust problem, only that z lies in the set where two robust
rows are tight. It does not use duality or the finiteness of vertices, which is why it survives the curved feasible
set that blocked the earlier attempt ("the solution of a cone program moves with the cost"). The count is: the
decisions with two tight rows on a face form a set of dimension (dimension of the face) - 2, and at each of them the
costs that pass the test form a cone of dimension 1 + r only, while the costs that make the decision one-size optimal
form a cone of dimension 2 + r or more.

*Proof of (b).* Fix (J, l, k) and let beta(z) = (abar_l'z + rho sigma_l(z), abar_k'z + rho sigma_k(z)) on A_J and O. It
is smooth and does not depend on b. Rows l, k are tight at z iff beta(z) = (b_l, b_k), and the pair fails to be
transversal iff z is a critical point of beta on A_J. By Sard's theorem the critical values have measure zero in R^2.
So the b with (b_l, b_k) critical form a null set in R^L, and there are finitely many (J, l, k). []

*Proof of (c).* Steps 1, 3, 4 of Section 2.3, with the qualification assumed. For the sufficient condition: the
function gamma_l(z) = psibar_l(z) + s_l(z0) sigma_l(z) is convex (s_l(z0) >= 0), zero at z0, has gradient G_l^crit at
z0, and is negative at z_S. So G_l^crit'(z_S - z0) < 0 for every l, hence v'(z_S - z0) < 0, and H_j'(z_S - z0) <= 0 on
the tight j. For z_S = tau z0: s_l(tau z0) = (b_l/tau - abar_l'z0)/sigma_l(z0) > s_l(z0) iff b_l > 0. []

*Proof of (d).* As (a), with D replaced by {z in A_J and O : s_l(z) - s_k(z) = 0, Rk(z) - eps = 0, projected gradients
independent}, again of dimension n - r - 2. For the total risk with two rows, v = -phi(rho)(grad s_l + grad s_k) and
grad s_l = -G_l/sigma_l at a tight row, so the two conditions agree. []

*Proof of (e).* In the variables (z, t) the t-entry of the test fixes kappa = sigma_0(z0)/phi(rho). The z-entries read
cbar = -rho grad sigma_0(z0) - (sigma_0(z0)/phi(rho)) v_c(z0) - nu with nu in E(z0), where v_c is the gradient of the
total risk of the constraint rows, which does not depend on cbar. The decisions with one tight uncertain row on a face
form a manifold of dimension n - r - 1, and nu adds r, total n - 1. []

**GAP / not done:** (d) has no analog of (b) written out (it would use the parametric transversality theorem in the
parameters (b_l, eps)). (f) for more rows than data dimensions (singular correlation matrix) is NOT CHECKED: there the
joint violation is differentiable by Lemma `lem:gradV`, but I did not show that its gradient is locally Lipschitz.

### 3.3 Numerical checks (`code/generic.py`, `code/extra_counts.py`)

- Hypotheses hold in the random classes (`out/extra_counts.txt`): a transversal pair exists, the qualification of (c)
  holds, and the first-order test fails (an improving direction exists) in 44 of 44 (n=4, L=2), 199 of 199 (n=4, L=3)
  and 100 of 100 (n=2, L=3) one-size decisions with two tight uncertain rows. In the last design the independence
  condition of `thm:shares`(b) holds in 0 of 100. Theorem G covers these, `thm:shares`(b) does not.
- The exceptional costs form a thin surface (`out/generic.txt`, G1). For each of the 44 problems of `coeff_shares.py`
  I built the exceptional cost c* = -(omega_1 G_1 + omega_2 G_2) - n. With it the one-size decision is z0 again
  (largest change 2.4e-6) and q_1 = 1/2 (largest error 4.4e-7). Moving c* by eps = 1e-3 in 40 random directions keeps
  both rows tight in all 1760 cases and gives abs(q_1 - 1/2)/eps with median 1.0 and 5 % quantile 0.09. q_1 - 1/2
  changes sign between +eps and -eps in 1759 of 1760 cases. So through c* passes a surface on which q = pi, and off
  it q != pi, as the theorem says.

### 3.4 The boundary of the statement

**Without transversality "almost every cost" is false. VERIFIED (`out/generic.txt`, G2).**
Example G2: maximize k_1 z_1 + k_2 z_2 over [0,1]^2 with rows (1 + u_1) z_1 <= 1 and (1 + u_2) z_2 <= 1 + rho tau,
u_l ~ N(0, tau^2) independent. For every k > 0 the one-size decision is z0 = (1/(1 + rho tau), 1). Both uncertain rows
and the certain constraint z_2 <= 1 are tight. The pair is not transversal: G_2 is a multiple of the certain normal.
For k_2/k_1 >= 1/(1 + rho tau) the test passes (with the dual price of row 2 chosen so that q = pi), and one size is
optimal. Grid search (tau = 0.5, rho = 1.5, threshold 0.571): no better decision for k_2/k_1 in {0.8, 1, 2, 5}, a
better one for 0.2 and 0.5. This is the analog of Example `ex:box`. It needs the tuned right-hand side 1 + rho tau,
in line with (b).

Families in which q = pi holds:
1. *Symmetry, on a null set of costs.* Example A of Section 4.3 (rows (1+u_1)z_1 + z_2 <= b and z_1 + (1+u_2)z_2 <= b)
   has q = pi for every rho and tau when the cost is (1, 1), and q_1 - q_2 proportional to k_1 - k_2 for the cost
   (k_1, k_2). The same holds for the separable problem with rows (1 + u_l) z_l <= 1. A symmetry that maps the rows
   onto each other fixes only a subspace of costs, so symmetry alone can never give more than a null set. This is the
   analog of Example `ex:sym`.
2. *Non-transversal coincidences, on an open set of costs.* Example G2, duplicate rows, rows that coincide on a face
   of Z. Null in b by (b).
3. *Every cost, joint violation only.* If all rows are driven by one uncertain number with positive loadings
   (comonotone rows), the joint violation is T(min_l s_l(z)) and one size is exactly optimal for every cost. The
   correlation matrix is singular there, so (f) does not apply. Under the total risk the same problem is covered by
   Theorem G and one size is beaten for almost every cost.

**What blocks a stronger statement.** "Almost every cost for all data with no condition" is false by G2. What blocks
it is a set of two-tight decisions that is too large (dimension above n - r - 2), or equivalently a normal cone of
the robust feasible set that is too thin there. Two further limits. (i) Decisions at which a tight row has zero
spread (a row tight without uncertainty) are excluded. An open set of costs can lead to such a decision, because the
robust row has a kink there, and the total risk jumps. VERIFIED by hand on the smallest case: maximize z_1 + k z_2
subject to z_1 + u z_2 <= 1, u standard normal. The robust row is z_1 + rho |z_2| <= 1, and for every |k| < rho the
one-size decision is (1, 0), where the spread |z_2| is zero and the risk is 0, against T(rho) at every other point of
the robust boundary. (ii) Z must be a polyhedron and the variables continuous.

---------------------------------------------------------------------------------------------------------------------

## 4. Task 3. The spread channel

### 4.1 The exact gain (ii)

**Proposition I. VERIFIED (three-line proof; numerically to 7.4e-7 on 44 problems x 55 vectors,
`out/gain_identity.txt`).** Let the rows be affine in z and linear in u, let z0 solve RC(rho 1) with dual prices y and
n in N(z0), and let sigma_l(z0) > 0 on the rows with y_l > 0. For every decision z,

    gain(z) = h(z0) - h(z) = sum_l y_l psi_l(z, u_l^wc) + n'(z - z0).                                   (I)

Proof. The function z -> h(z) + sum_l y_l psi_l(z, u_l^wc) + n'z is affine, and its gradient is zero by (kktrobust).
At z0 the rows with y_l > 0 have psi_l(z0, u_l^wc) = 0. []

In words: a decision gains over one size only by violating some priced row at the worst-case scenario of the one-size
decision, and it gains exactly the priced amount of that violation, minus what the certain constraints take.

If sigma_l(z) > 0, then psi_l(z, u_l^wc) = sigma_l(z) [rho kappa_l(z) - s_l(z)], where kappa_l(z) in [-1, 1] is the
correlation between row l at z and row l at z0. With the spread ratio m_l(z) = sigma_l(z)/sigma_l(z0):

    gain(z) = sum_l g_l m_l(z) [rho kappa_l(z) - s_l(z)] + n'(z - z0)
            =   A      = sum_l g_l (rho - s_l(z))                    sizes change, spreads and prices fixed
              + B      = sum_l g_l (m_l(z) - 1)(rho - s_l(z))        spreads move
              - D_rot  = rho sum_l g_l m_l(z) (1 - kappa_l(z))  >= 0  the rows turn (prices move)
              - D_Z    = -n'(z - z0)  >= 0 for z in Z               certain constraints.

- A is the quantity of Section 4 of the draft. For exponential tails A = W[KL(q||pi) - KL(q||r)], r the risk shares
  of z (Lemma `lem:saving`). For log-concave tails A is at least that. With constant spreads, B = D_rot = 0 and the
  gain is A - D_Z, which is the draft's inequality (eq:subgrad).
- **Corollary 1 (the right inequality). VERIFIED.** For every z in Z: gain(z) <= sum_l g_l m_l(z)(rho - s_l(z)).
  The price of protecting row l is g_l m_l(z) = y_l sigma_l(z): the dual price times the spread at the NEW decision.
  This replaces (eq:subgrad), which is false here.
- **Corollary 2 (when q = pi all of the gain is the spread term). VERIFIED.** Let all rows be tight at z0, q = pi, and
  T convex on [0, infinity) (normal data). Then A <= 0 for every z with total risk at most P and slacks >= 0, so
  gain(z) <= B(z). Proof: all g_l equal g. Convexity gives T(s_l) >= T(rho) + T'(rho)(s_l - rho). Summing,
  P >= P + T'(rho) sum_l (s_l - rho), so sum_l (s_l - rho) >= 0 and A = -g sum_l (s_l - rho) <= 0. []
- **Why the KL formula fails.** In the fixed-spread model, taking the risk of row l to zero costs
  g_l (s_l - rho) -> infinity (W q_l log(q_l/r_l) in the formula). In truth it costs y_l sigma_l(z)(s_l - rho kappa_l),
  which stays bounded if the decision shrinks the spread as fast as the size grows. In the limit of a row made
  certain it is -y_l psibar_l(z): the dual price times the mean slack that the hedged decision leaves in the row. The
  risk freed in this way is then spent on the other rows.

Numbers for `coeff_shares.txt` (same problems, same grid, % of the cost of protection, `out/gain_identity.txt`):

| trial | q_1 | formula W KL | gain | A | B | D_rot | D_Z | slacks of the best vector | spread ratios |
|---|---|---|---|---|---|---|---|---|---|
| 11 | 0.480 | 0.02 | 5.44 | -28.66 | +38.41 | 4.31 | 0.00 | (3.21, 1.11) | (0.02, 1.14) |
| 21 | 0.597 | 0.16 | 10.56 | -5.74 | +21.04 | 4.74 | 0.00 | (1.12, 2.91) | (5.86, 0.72) |
| 46 | 0.561 | 0.15 | 1.86 | -2.86 | +8.78 | 4.07 | 0.00 | (1.21, 2.03) | (1.81, 0.61) |
| 0 | 0.740 | 3.02 | 0.63 | +0.91 | +0.13 | 0.04 | 0.36 | (1.46, 1.54) | (1.07, 0.95) |

In trial 11 the move is a large loss at fixed spreads (A = -28.7) and the spread term pays for it (B = +38.4). At the
best vector of the grid A <= 0 in 6 of 44 problems, and B is more than half of the gain in 24 of the 42 problems with
a gain above 0.05 %. The split into A and B is one of several possible ones. The invariant content is (I).

### 4.2 Closed-form example with two variables (i): a hedge, q = pi exactly, far gain

**Example B. VERIFIED (closed form against the solver to 5e-13 on 200 random cases, grid search over decisions,
`out/spread_examples.txt`, `out/headline_example.txt`).**

    maximize (1 + gam) z_1 + (1 - gam) z_2  over z >= 0
    row 1:  (1 + u_1) z_1 + (1 - u_1) z_2 <= 2,      u_1 ~ N(0, tau_1^2)
    row 2:  z_1 + z_2 + u_2 <= b_2,                  u_2 ~ N(0, tau_2^2), independent of u_1.

With x = z_1 + z_2 and y = z_1 - z_2: the profit is x + gam y, row 1 is x + u_1 y <= 2 with spread tau_1 |y|, row 2 is
x + u_2 <= b_2 with constant spread. The same uncertain number raises the use of resource 1 by the first activity and
lowers it by the second, so z_1 = z_2 hedges row 1 completely. Put a = gam/tau_1 and d_0 = 2 - b_2.

Where both rows are tight and z > 0 (that is a < s_1, 0 < d_0 + tau_2 s_2 and (d_0 + tau_2 s_2)/(s_1 tau_1) <=
2 - d_0 - tau_2 s_2), the robust decision is x = b_2 - tau_2 s_2, y = (2 - x)/(s_1 tau_1), and

    C(s) = -2 + (d_0 + tau_2 s_2)(1 - a/s_1).

Prices: g_1 = (d_0 + tau_2 s_2) a / s_1^2 (it falls like 1/s_1^2: the more row 1 is protected, the smaller its spread
and the cheaper further protection), g_2 = tau_2 (1 - a/s_1). Take tau_2 = 1.

- One size passes the first-order test (q = pi) iff a = rho^2/(d_0 + 2 rho).
- Second derivative of the cost along the curve of equal total risk at one size: 2(rho - 1/rho - a).
  One size is a strict local MAXIMUM iff a > rho - 1/rho.
- The hedged vector (s_1 = infinity, s_2 = rho_1 with T(rho_1) = 2 T(rho)) beats one size iff a > rho_1.
- For normal data rho_1 > rho - 1/rho for all rho in [0.68, 8] (smallest margin times rho: 0.31, the limit is
  1 - log 2). So in this family, whenever the hedge beats one size, one size is a strict local maximum.

Headline numbers (rho = 1.5, total risk 0.1336, tau_1 = 0.3, tau_2 = 1, b_2 = 3, so a = 1.125, gam = 0.3375):

| | sizes | decision z | spread of row 1 | profit |
|---|---|---|---|---|
| one size | (1.5, 1.5) | (1.3056, 0.1944) | 0.333 | 1.87500 |
| best vector on the curve | (2.942, 1.117) | (1.0078, 0.8751) | 0.040 | 1.92770 |
| hedged end | (infinity, 1.109) | z_1 = z_2 = 0.9453 | 0 | 1.89053 |

One-size dual prices (0.75, 0.25), spreads (1/3, 1), prices g = (0.25, 0.25): q = pi = (1/2, 1/2) to 1e-9, formula
W KL = 0. Gain of the best vector 0.0527 = 6.6 % of the cost of protection (0.800) = A + B with A = -0.2647 and
B = +0.3174 (rows do not turn, no certain constraint is tight). Second difference along the curve -0.583: one size is
a strict local maximum. A grid search over all decisions with total risk <= 0.1336 gives the best profit 1.927695,
against 1.927702 on the curve, so the best vector on the curve is the best decision up to the grid. Profile of the profit against the risk share of row 1: 0.5: 1.8750, 0.3: 1.8860, 0.1: 1.9145, 0.02: 1.9273,
0.01: 1.9277, 0.001: 1.9239, 1e-6: 1.9145. The best vector is far but finite, as in trial 11 (risk share 0.005).

### 4.3 Second closed-form example: symmetry does not protect one size

**Example A. VERIFIED (closed form against the solver to 3e-13, `out/spread_examples.txt`).**

    maximize z_1 + z_2 over z >= 0,  rows (1 + u_1) z_1 + z_2 <= b  and  z_1 + (1 + u_2) z_2 <= b,  u_l ~ N(0, tau^2).

C(s) = -b h/(tau + h) with h = 1/s_1 + 1/s_2. By symmetry q = pi for every rho. The second derivative of the cost
along the curve of equal total risk at one size is 2 g (rho^2 - 2)/rho. So one size is a strict local MAXIMUM for
rho < sqrt 2 (total risk above 15.7 %) and a strict local minimum for rho > sqrt 2. Best vector on the curve
(b = tau = 1): rho = 1.0: s = (2.65, 0.49), gain 12.6 % of the cost of protection. rho = 1.2816: s = (1.96, 0.94),
gain 0.76 %. rho = 1.5 and 2: one size is best. With errors on the right-hand side a symmetric problem has a symmetric
best vector, because C is convex. Here the best vector breaks the symmetry.

### 4.4 Second-order condition, and what it does not give (iii)

**Proposition L (second-order test). VERIFIED (standard second-order conditions; matches the closed forms of Examples
A and B and the finite differences in `out/spread_examples.txt`).** Let all rows be tight at z0, q = pi with common
price g, C twice continuously differentiable near rho 1 with Hessian H, and T twice differentiable at rho. Put
eta = -T''(rho)/T'(rho) (normal data: eta = rho). If d'Hd + eta g |d|^2 > 0 for all d != 0 with sum_l d_l = 0, one size
is a strict local minimum of the cost among protection vectors (and among decisions near z0) with total risk at most
P. If d'Hd + eta g |d|^2 < 0 for one such d, it is not a local minimum: nearby vectors with the same total risk are
strictly better, although the first-order test passes.
With errors on the right-hand side H is positive semidefinite, so the first case always holds. With multiplying data
H can be negative: in Example A, d'Hd = -4 g/rho for d = (1, -1).

**Is one size at least a local minimum when it passes the first-order test? No. Can it be a strict local minimum and
still lose far away? Yes.** (`code/local_min_search.py`, `out/local_min_search_seed3.txt`, `..._seed4.txt`.)
Class of `coeff_shares.py`, 600 random problems, cost replaced by the exceptional cost c* so that q = pi exactly, 322
kept. Classes fixed before the run (second difference along the curve divided by g above +0.02 / below -0.02; beaten =
gain above 0.05 % of the cost of protection on a grid of 207 risk shares):

| one size on the curve of equal total risk | not beaten | beaten |
|---|---|---|
| strict local minimum | 288 | **5** |
| strict local maximum | 3 | 26 |

The five: gains 6.33 %, 1.21 %, 0.59 %, 0.37 %, 0.09 %. Seed 3, trial 13: second difference/g = +0.74, the gain is
negative at the risk shares 0.36, 0.42 and 0.48 of row 1 (-0.22 % at 0.36) and at all shares above 0.5, it is +0.01 %
at 0.30, and it rises to +6.33 % at 0.002, where the spread of row 1 goes from 0.135 to 0.000. So neither the first-order nor the second-order test at the one-size
solution sees this gain. (The best gain is at the edge of the grid. It is a lower limit for the best gain.)

**Sufficient conditions for a gain although q = pi.**
1. *Near:* Proposition L, second case.
2. *Far, the hedge test.* **Proposition H. VERIFIED (by Proposition `prop:reduction` with the size +infinity).**
   Suppose row l can be made certain: Z_l = {z in Z : d_l(z) = 0, e_l(z) <= 0} is not empty. Let the other rows have
   sizes s_k with sum_{k != l} T(s_k) < P, and let C_l^h be the value of the convex problem that minimizes the goal over
   Z_l subject to psibar_k + s_k sigma_k <= 0 for k != l. If C_l^h < C(rho 1), one size is beaten at total risk P by the
   vector with these sizes and any large finite s_l. Cost of the test: one convex problem per row, the same size as
   the one-size problem. By (I), the gain of a hedged decision z_h in one-size prices is
   y_l psibar_l(z_h) + sum_{k != l} y_k sigma_k(z_h)[rho kappa_k(z_h) - s_k(z_h)] + n'(z_h - z0): what the hedge costs
   (the first term is <= 0), plus what the freed risk is worth at the new spreads.
   In Example B the test reads a > rho_1.
   On the 44 problems of `coeff_shares.py` (`out/extra_counts.txt`): a nonzero hedged decision exists in the box in 9
   problems and beats one size in 3 (trials 11, 13, 33, by 2.3 %, 26.7 %, 5.7 % of the cost of protection). In trial
   11 the best vector on the grid gains 5.4 %, more than the exact hedge: the optimum makes the row nearly, not
   completely, certain, as in Example B. So the test is sufficient and not sharp.

### 4.5 Total risk or also joint violation (iv)

**The effect is not special to the total risk. VERIFIED on Example B** (`out/spread_examples.txt`,
`out/headline_example.txt`). Identity (I) does not contain the risk measure at all. The measure only decides which
decisions are admissible. In Example B the rows are independent, so the joint violation is
1 - (1 - T(s_1))(1 - T(s_2)). Giving the far decisions the joint violation of the one-size decision (0.1292 in the
headline case), a grid search over all decisions gains 0.0406 = 5.1 % of the cost of protection, against 6.6 % under
the total risk. In the other parameter sets with a gain: 4.15 % against 5.05 %, 1.01 % against 1.60 %, 1.11 % against
1.32 %, 10.87 % against 14.55 %.

Two qualifications. The gain is smaller under the joint violation because the union bound is not tight for one size
but is tight once a row is certain. And positive dependence weakens it: for comonotone rows one size is exactly optimal
under the joint violation (Section 3.4, family 3), so no hedge gains anything, while under the total risk it does.
Under the joint violation there is in addition a channel that the total risk does not have, the correlation between
rows (Section 5).

### 4.6 What Theorem `thm:shares` can and cannot claim (v)

It can claim:
1. The identity (sharesid), and that q = pi makes one size a first-order stationary point among decisions with at most
   its total risk.
2. If the first-order test fails (in particular if q != pi under the independence condition, or q != pi~ in the
   setting of Proposition S), a protection vector arbitrarily close to s(z0) has a lower promise at a lower total risk.
   By Theorem G this is the case for almost every cost once two uncertain rows are tight.
3. The direction of the first improvement: toward more risk on the rows whose price share exceeds their risk share.

It cannot claim:
1. That one size is optimal, or locally optimal, when q = pi. It can be a strict local maximum (Examples A, B, 29 of
   322 random problems).
2. That one size is globally optimal when it passes the first- and second-order tests (5 of 322 random problems).
3. Any size of the gain. W KL(q||pi) is not an upper limit (headline example: formula 0, gain 6.6 %. Trial 11: 0.02
   against 5.44) and not a lower limit (trial 0: 3.02 against 0.63, prices move). The valid upper limit is Corollary 1,
   with the spread ratios of the new decision, which are not known at z0.
4. Anything about decisions that make a row certain, or about a one-size decision at which a row is tight without
   uncertainty.
5. Anything about a joint-violation target (Section 5).

---------------------------------------------------------------------------------------------------------------------

## 5. Task 4. Joint violation

### 5.1 The statement

Let V(z) = P(some row fails). Let theta_l = P(all other rows hold | row l is at its limit) at z0. So p_l lambda_l
theta_l / sigma_l(z0) is the density of row l at zero times the conditional probability that the others hold, the
weight omega_l^J of Lemma `lem:gradV`.

**Theorem J. VERIFIED (proof from Lemma `lem:gradV` and Plackett's identity; finite differences: largest error 2.6e-9
for 2 rows at 40 points and 2.8e-10 for 3 rows at 6 points, `out/joint.txt`).**
Normal data, rows as in (eq:rows), sigma_l(z0) > 0 for all rows.

(i) *General form.* Under the conditions of Lemma `lem:gradV` (pairwise different limit hyperplanes),

    grad V(z0) = sum_l omega_l^J [ grad_z psi_l(z0, u_l^crit) + Jac_l' Delta_l ],
    omega_l^J = lambda_l p_l theta_l / sigma_l(z0),
    Delta_l = E[u | row l at its limit, the others hold] - E[u | row l at its limit],

where u_l^crit = ubar + s_l(z0) Sigma d_l(z0)/sigma_l(z0) is the critical scenario of the total risk, Jac_l is the
Jacobian of d_l, and d_l(z0)'Delta_l = 0. For two rows with correlation r and t_l = (s_k - r s_l)/sqrt(1 - r^2):
theta_l = Phi(t_l) and Delta_l = -[Sigma d_k/sigma_k - r Sigma d_l/sigma_l] phi(t_l)/(Phi(t_l) sqrt(1 - r^2)).

(ii) *Form with correlations.* If the correlation matrix R(z0) of the rows is nonsingular, V = 1 - Phi(s(z); R(z)) and

    grad V(z0) = sum_l (varpi_l/sigma_l(z0)) grad_z psi_l(z0, u_l^crit) - sum_{l<k} phi_lk grad R_lk(z0),

with varpi_l = lambda_l p_l theta_l (the derivative of the joint distribution function in s_l, the "conditional
boundary density") and phi_lk >= 0 the joint density of rows l, k at their limits times the probability that the
remaining rows hold given both. So c_J := sum_l omega_l^J Jac_l' Delta_l = -sum_{l<k} phi_lk grad R_lk(z0). A decision
that raises the correlation between two rows lowers the joint violation at unchanged slacks.

(iii) *The test.* For the one-size decision with dual prices (y, n) and every kappa,

    -grad h - kappa grad V(z0) = n + sum_l (lambda_l/sigma_l(z0)) (w_l - kappa p_l theta_l) grad_z psi_l(z0, u_l^crit)
                                   - kappa c_J .

 (a) If c_J = 0 and q = pi^J, where pi^J_l = p_l theta_l / sum_k p_k theta_k, the test passes with
     kappa = W / sum_k p_k theta_k. c_J = 0 holds when the correlations between rows do not depend on the decision.
 (b) If the vectors grad_z psi_l(z0, u_l^crit), all l, together with c_J are linearly independent modulo span N(z0), and
     some row has a positive dual price, the test fails for every kappa, whatever the shares (the coefficient of c_J is
     kappa, and kappa = 0 would force all w_l = 0).
     So at a decision with fewer tight constraints than variables, one size generically fails the joint test even when
     its prices are proportional to the boundary risks.
 (c) If the tight rows and tight certain normals span the space (vertex type), write c_J and the gradients of the
     slack rows in that basis. The test then holds only if y_m = kappa times an effective weight, as in Proposition S,
     with the coefficient of c_J on row m added.

In the language of Theorem `thm:test`(c): for the total risk and elliptical data the fourth source ("the set looks at
the wrong scenarios") vanishes on tight rows. For the joint violation it does not. It equals -kappa c_J, the gradient
of the correlations.

Conditions: normal data (for (ii) and for theta_l, Delta_l in closed form), sigma_l(z0) > 0, pairwise different limit
hyperplanes for (i), nonsingular R(z0) for (ii) (so at most as many rows as data dimensions). NOT CHECKED: the
equality of (i) and (ii) beyond two rows (the formula (ii) itself was checked by finite differences for three rows),
and elliptical data other than normal.

### 5.2 When sizes per row are enough

**Proposition J2. VERIFIED (same proof as `prop:reduction`).** Let the data be elliptical with positive spreads on Z,
and suppose the correlation matrix R(z) of the rows is the same for all z in Z. Let G(s) be the joint distribution
function of the standardized rows. Then a decision has joint violation at most eps < 1/2 if and only if it is feasible
for RC(s) for some s >= 0 with 1 - G(s) <= eps. (The law of the standardized rows depends on z only through R(z), by
spherical symmetry, and G is nondecreasing.) This covers errors on the right-hand side (Section `sec:never`) and
normal data in independent blocks, one block per row.

### 5.3 In general they are not

**"A size for each row is enough" is REFUTED for the joint violation (`out/joint.txt`, J3).**
Example J3. Decisions x, y >= 0, data u ~ N(0, I_2), target eps = 0.10:

    maximize x + gam y   s.t.   row 1: u_1 x <= 1,    row 2: u_1 (x - y) + u_2 y <= 1.

(The two rows can be read as one max-of-affine constraint.) The spread of row 2 is sqrt((x-y)^2 + y^2). It falls in y
for y < x/2, while the correlation with row 1 falls from 1. At y = 0 the rows coincide and V = T(1/x).

- Robust decisions. For every protection vector (s_1, s_2) the robust decision has y >= m x with
  m = (1 + gam)/(2 + gam) > 1/2. Proof: the robust problem maximizes x + gam y over {x <= 1/s_1} and the ellipse
  (x-y)^2 + y^2 <= 1/s_2^2. On the ellipse the objective rises along the upper arc up to the ray y = m x, so the
  maximizer is on or beyond that ray. Numerically: smallest y - m x over 400 random vectors and gam is -8.7e-8.
- The best decision has y < x/2 for small gam (grid search, step 1/3000 then refined to 2e-6):

| gam | best decision (x, y) | profit | best decision that some protection vector returns | profit | loss | calibrated one size, profit |
|---|---|---|---|---|---|---|
| 0.02 | (0.7803, 0) | 0.7803 | (0.7439, 0.3756) | 0.7514 | 3.71 % | rho = 1.6325, 0.6248 |
| 0.05 | (0.7767, 0.0829) | 0.7809 | (0.7427, 0.3804) | 0.7618 | 2.45 % | 0.6432 |
| 0.10 | (0.7662, 0.2300) | 0.7892 | (0.7409, 0.3882) | 0.7797 | 1.20 % | 0.6738 |
| 0.20 | (0.7475, 0.3587) | 0.8193 | (0.7373, 0.4021) | 0.8177 | 0.19 % | 0.7351 |

- The robust problem of the slack vector of the best decision returns another decision, with a higher profit and a
  joint violation above the target (gam = 0.02: (0.7803, 0.7803), V = 0.190. gam = 0.10: V = 0.126).

So for gam = 0.02 one size reaches 80 % of the best profit, the best protection vector 96 %, and the rest needs a set
that is not one ellipsoid per row. The set U* of Section `sec:gensetting` does it (here the half-space
{u_1 <= 1/x*}, which forces y = 0).

Mechanism in the terms of 5.1: at the best decision the correlation term c_J is not in the cone of the two row
gradients, so the best decision is not a stationary point of any RC(s).

---------------------------------------------------------------------------------------------------------------------

## 6. Proposed wording for the draft, by label (the draft was not edited)

Macros as in `main.tex`. The prose avoids colons and semicolons, as the draft does.

**`prop:reduction` (replace statement and proof).**

    \begin{proposition}[Protection vectors are enough]\label{prop:reduction}
    Let the data be elliptical and let the risk be the total risk with a level $P<1/2$ in one context. Allow the size
    $s_l=+\infty$, which asks that the decision makes row $l$ certain, that is $d_l(z)=0$ and $e_l(z)\le0$, and put
    $T(+\infty)=0$. A decision $z\in Z$ has total risk at most $P$ if and only if it is feasible for $\RC(s)$ for some
    protection vector $s\in[0,+\infty]^{L+1}$ with $R(s)\le P$. Consequently
    \[
    \inf\bigl\{t\mid z\in Z,\ \text{total risk of }z\le P\bigr\}=\inf\bigl\{C(s)\mid s\in[0,+\infty]^{L+1},\ R(s)\le P\bigr\}.
    \]
    If $\sigma_l(z)>0$ for all $z\in Z$ and all $l$, finite sizes suffice.
    \end{proposition}
    \begin{proof}
    Let $z$ have total risk at most $P$. A row with $\sigma_l(z)=0$ fails with probability zero or one, so it holds,
    and $d_l(z)=0$ because $\Sigma$ is nonsingular. Give it the size $+\infty$. A row with $\sigma_l(z)>0$ has
    $T(s_l(z))\le P<1/2$, so $s_l(z)>0$ by the symmetry of the law. Give it the size $s_l(z)$. Then $R(s)$ is the total
    risk of $z$, and $z$ is feasible for $\RC(s)$. Conversely let $z$ be feasible for $\RC(s)$. A row with
    $\sigma_l(z)=0$ holds and has risk zero. A row with $\sigma_l(z)>0$ has a finite size and $s_l(z)\ge s_l$, so its
    risk is at most $T(s_l)$. The total risk of $z$ is therefore at most $R(s)\le P$.
    \end{proof}

**Text after `prop:reduction` (replace the paragraph "So for elliptical data ... still is.").**

    So for elliptical data and the total risk, the search for the best decision is the choice of one size for each
    row, as it is for errors on the right-hand side. Three remarks limit this statement. The size $+\infty$ is needed.
    In the problems of the numerical check below, $z=0$ and the kernel of $P_l^\top$ make rows certain, and some of
    the largest gains are found next to such decisions. A protection vector with unequal sizes gives each row its own ellipsoid.
    When two rows contain the same data, as the pieces of a maximum do, this is in general not the robust counterpart of
    one common set. And for the joint violation one size for each row is enough if the correlations between the rows do
    not depend on the decision, as for errors on the right-hand side, but not in general
    (Example~\ref{ex:jointcounter}). The set $U^\star$ of Section~\ref{sec:gensetting} still is.

**(eq:shares0), sentence after it (add).**

    We assume $p_l>0$ and $T'(s_l(z_0))<0$ for all rows, so that the hazards are positive and finite. If the promise
    is free and enters no other row, the dual price of row $0$ is one, and its price is $g_0=\sigma_0(z_0)$, the
    spread of the cost at the decision.

**`thm:shares` (replace the first sentence, part (b), and add part (c)).**

    Let the data be elliptical, let the risk be the total risk, let $\theta=0$, and let $\sigma_l(z_0)>0$ for all $l$.
    Let the tail $T$ be differentiable at the slacks $s_l(z_0)$, with $T(s_l(z_0))>0$ and $T'(s_l(z_0))<0$. Then ...
    (unchanged up to part (a)) ...
    \item Suppose that no nontrivial linear combination of the vectors $\nabla_z\psi_l(z_0,u_l^{\mathrm{crit}})$,
    $l=0,\dots,L$, lies in the linear span of $N_x$. Then the dual prices are unique, and the test~\eqref{eq:test}
    holds for some $\kappa$ only if $q=\pi$. If in addition $Z(x)$ is a polyhedron and $q\ne\pi$, then $z_0$ is not a
    local minimizer of the promise among the decisions whose total risk is at most that of $z_0$. Every neighborhood
    of $z_0$ contains a decision $z'\in Z(x)$ with a strictly lower promise and a strictly lower total risk, and its
    slack vector $s(z')$ is a protection vector with $C(s(z'))<C(\rho\ones)$ whose robust decisions all have a total
    risk below that of $z_0$.
    \item Let $\mathcal K$ be the set of tight rows. Suppose that the vectors
    $\nabla_z\psi_m(z_0,u_m^{\mathrm{wc}})$, $m\in\mathcal K$, are linearly independent modulo the span of $N_x$, and
    that every row $l\notin\mathcal K$ has
    $\nabla_z\psi_l(z_0,u_l^{\mathrm{crit}})=\sum_{m\in\mathcal K}\beta_{lm}\nabla_z\psi_m(z_0,u_m^{\mathrm{wc}})+\nu_l$
    with $\nu_l$ in the span of $N_x$, as is the case when the tight rows and the tight certain constraints determine
    $z_0$. Then the test holds with $\kappa$ only if
    $y_m=\kappa\bigl(\omega_m+\sum_{l\notin\mathcal K}\omega_l\beta_{lm}\bigr)$ for all $m\in\mathcal K$.

    Proof of (b), last claim (replace "For the last claim ... with the claim."). Let $v=\nabla V_x(z_0)$ and let $H_j$
    be the normals of the certain constraints that are tight at $z_0$. If the test fails for every $\kappa\ge0$, the
    lemma of Farkas gives a direction $w$ with $\nabla t^\top w<0$, $v^\top w\le0$ and $H_j^\top w\le0$ for all these
    $j$. The independence condition excludes $-v\in N_x$, so the same lemma gives $\bar w$ with $v^\top\bar w<0$ and
    $H_j^\top\bar w\le0$. For small $e>0$ the direction $w+e\bar w$ lowers the promise and the total risk to first
    order and stays in $Z(x)$. A small step along it gives $z'$. It is feasible for $\RC(s(z'))$, and by
    Proposition~\ref{prop:reduction} every decision that is feasible for this problem has total risk at most that of
    $z'$.
    Proof of (c). By~\eqref{eq:sharesid} the left side of the test minus $n$ equals
    $\sum_{m\in\mathcal K}\bigl(y_m-\kappa\omega_m-\kappa\sum_{l\notin\mathcal K}\omega_l\beta_{lm}\bigr)
    \nabla_z\psi_m(z_0,u_m^{\mathrm{wc}})-\kappa\sum_{l\notin\mathcal K}\omega_l\nu_l$. If the test holds, the first
    sum lies in the span of $N_x$, and its coefficients vanish.

**Paragraph after `thm:shares` ("So the rule that ..."). Replace its last four sentences by**

    Under the independence condition of part (b) it passes the test only if $y_l\,\sigma_l(z_0)$ is the same number
    for all rows, and all rows must then be tight, since a row with slack carries risk and no price. When rows with
    slack remain and the tight constraints determine the decision, part (c) takes the place of this comparison. For
    normal data and a polyhedron $Z$, Theorem~\ref{thm:generic} shows that passing the test is an exception in the
    strongest sense, as Section~\ref{sec:never} shows for constant spreads. Passing the test is not the same as being
    optimal. Example~\ref{ex:hedge} has $q=\pi$ and a protection vector that gains $6.6\%$ of the cost of protection.

**New theorem, after that paragraph.**

    \begin{theorem}[One size almost never passes the test]\label{thm:generic}
    Consider the problem that minimizes $c^\top z$ over a polyhedron $Z=\{z\mid H_j^\top z\le h_j\}$ subject to the rows
    $(\bar a_l+P_lu)^\top z\le b_l$, $l=1,\dots,L$, with normal data, the total risk, and a fixed size $\rho\ge0$. Let
    $g_l(z)=\bar a_l^\top z+\rho\,\sigma_l(z)-b_l$, and let $E(z)$ be the span of the normals $H_j$ of the certain
    constraints that are tight at $z$. Two uncertain rows $l\ne k$ form a \emph{transversal pair} at $z$ if
    $g_l(z)=g_k(z)=0$ and no nontrivial linear combination of $\nabla g_l(z)$ and $\nabla g_k(z)$ lies in $E(z)$.
    \begin{enumerate}[label=(\alph*)]
    \item Fix all data except the cost. For almost every $c\in\R^n$, no decision $z\in Z$ with positive spreads and a
    transversal pair satisfies~\eqref{eq:test} for any $\kappa$. In particular, if the decision $z_0$ of one size has
    positive spreads and a transversal pair, then $q\ne\pi$.
    \item Fix all data except $b$ and $c$. For almost every $b\in\R^L$, two uncertain rows that are tight at a decision
    with positive spreads always form a transversal pair there.
    \item If the test fails at $z_0$ and $-\nabla V(z_0)\notin N(z_0)$, every neighborhood of $z_0$ contains a decision
    with a lower cost and a lower total risk, and its slack vector strictly beats one size at the total risk of $z_0$.
    The second condition holds if $0\in Z$ and $b>0$.
    \end{enumerate}
    Without a transversal pair the statement is false (Example G2 of the notes).
    \end{theorem}

  Proof for the appendix: Section 3.2 of this report, Steps 1 to 3 and the proofs of (b), (c).

**New proposition and example, replacing the paragraph "How much one size loses ..." from "With spreads that depend on
the decision" on.**

    \begin{proposition}[The exact gain]\label{prop:gain}
    Let the rows be affine in $z$ and linear in $u$, let $z_0$ solve $\RC(\rho\ones)$ with dual prices $y_l$ and
    $n\in N_x$ as in~\eqref{eq:kktrobust}, and let $\sigma_l(z_0)>0$ on the rows with $y_l>0$. For every decision $z$
    with promise $t$,
    \[
    t_0-t=\sum_ly_l\,\psi_l(z,u_l^{\mathrm{wc}})+n^\top(z-z_0),\qquad
    \psi_l(z,u_l^{\mathrm{wc}})=\sigma_l(z)\bigl[\rho\,\kappa_l(z)-s_l(z)\bigr]\ \text{ if }\sigma_l(z)>0,
    \]
    where $\kappa_l(z)$ is the correlation between row $l$ at $z$ and at $z_0$. Consequently, for $z\in Z(x)$,
    $t_0-t\le\sum_lg_l\,m_l(z)\,(\rho-s_l(z))$ with the spread ratios $m_l(z)=\sigma_l(z)/\sigma_l(z_0)$.
    \end{proposition}
    \begin{proof}
    The function $z\mapsto t+\sum_ly_l\psi_l(z,u_l^{\mathrm{wc}})+n^\top z$ is affine and has gradient zero
    by~\eqref{eq:kktrobust}. At $z_0$ the rows with $y_l>0$ are tight at $u_l^{\mathrm{wc}}$. The inequality uses
    $\kappa_l\le1$ and $n^\top(z-z_0)\le0$.
    \end{proof}

    With constant spreads $m_l=\kappa_l=1$ and this is the inequality~\eqref{eq:subgrad}. With spreads that depend on
    the decision the price of protecting row $l$ is its dual price times the spread at the new decision. A decision
    that shrinks the spread of a row can protect this row at almost no cost, and in the limit of a row made certain the
    cost is $-y_l\bar\psi_l(z)$, a finite number. The formula $W\,\KL(q\,\|\,\pi)$ prices the same move at infinity.
    The gain splits into $\sum_lg_l(\rho-s_l)$, the term of Section~\ref{sec:cost}, plus
    $\sum_lg_l(m_l-1)(\rho-s_l)$, the part due to spreads that move, minus $\rho\sum_lg_lm_l(1-\kappa_l)\ge0$ and
    $-n^\top(z-z_0)\ge0$, the parts due to prices that move. If $q=\pi$, all rows are tight and $T$ is convex on the
    nonnegative sizes, the first term is at most zero for every decision with at most the same total risk, so every
    gain comes from spreads that move.

    \begin{example}[A hedge]\label{ex:hedge}
    Maximize $(1+\gamma)z_1+(1-\gamma)z_2$ over $z\ge0$ subject to $(1+u_1)z_1+(1-u_1)z_2\le2$ and $z_1+z_2+u_2\le3$,
    with independent normal $u_1$ and $u_2$ of standard deviations $0.3$ and $1$, and $\gamma=0.3375$. The spread of
    the first row is $0.3\,|z_1-z_2|$. Where both rows are tight, $C(s)=-2+(s_2-1)(1-1.125/s_1)$. At the size
    $\rho=1.5$ the decision is $(1.306,0.194)$ with profit $1.875$, the prices of both rows are $0.25$, and price
    shares equal risk shares. The formula of Section~\ref{sec:cost} gives zero. The protection vector $(2.94,1.12)$
    has the same total risk and the profit $1.928$. Its decision $(1.008,0.875)$ lowers the spread of the first row
    from $0.33$ to $0.04$. The gain is $6.6\%$ of the cost of protection. At fixed spreads the move would lose
    $0.265$, and the moving spread adds $0.317$. One size is here a strict local maximum of the cost on the curve of
    equal total risk. Under the joint violation of the one-size decision the best decision still gains $5.1\%$.
    \end{example}

**Paragraph "A numerical check." Replace the last four sentences ("In the extreme case ... multiply the decision.")
by**

    In the extreme case the price shares at one size are $(0.48,0.52)$ and the formula gives $0.02\%$ of the cost of
    protection, while the best protection vector gains $5.4\%$. Its decision lowers the spread of the first row from
    $0.70$ to $0.02$. In the terms of Proposition~\ref{prop:gain} the move loses $28.7\%$ at fixed spreads, the moving
    spreads add $38.4\%$, and the turning of the rows takes $4.3\%$. To see how far a passed test can mislead, we
    replaced the cost of each problem by one for which price shares equal risk shares exactly. In $322$ such problems
    one size was a strict local maximum of the cost on the curve of equal total risk in $29$, and a strict local
    minimum in $293$. Of the latter, five were still beaten by a vector far from one size, by up to $6.3\%$. So with
    multiplying data the comparison of shares is a test for a first improvement and not a certificate.

**New statement for the joint violation (short form of Theorem J and Example J3), after the hedge example.**

    \begin{proposition}[Joint violation]\label{prop:joint}
    Let the data be normal, let $\sigma_l(z_0)>0$ for all rows, and let the correlation matrix $R(z)$ of the rows be
    nonsingular at $z_0$. Let $\vartheta_l$ be the probability that all other rows hold given that row $l$ is at its
    limit, and let $\phi_{lk}\ge0$ be the joint density of rows $l$ and $k$ at their limits times the probability that
    the remaining rows hold given both. Then the joint violation $V$ has the gradient
    \[
    \nabla V(z_0)=\sum_l\frac{\lambda_lp_l\vartheta_l}{\sigma_l(z_0)}\,\nabla_z\psi_l(z_0,u_l^{\mathrm{crit}})
    -\sum_{l<k}\phi_{lk}\,\nabla R_{lk}(z_0),
    \]
    with $u_l^{\mathrm{crit}}$ as in Theorem~\ref{thm:shares}. So the identity~\eqref{eq:sharesid} holds with
    $p_l\vartheta_l$ in place of $p_l$ and the additional term $\kappa\sum_{l<k}\phi_{lk}\nabla R_{lk}(z_0)$ on its
    right side. If the correlations do not depend on the decision, one size passes the test when the price shares
    equal the shares of $p_l\vartheta_l$, and a decision has joint violation at most $\varepsilon<1/2$ if and only if it
    is feasible for $\RC(s)$ with a protection vector whose joint violation $1-G(s)$ is at most $\varepsilon$.
    \end{proposition}

    \begin{example}[One size for each row is not enough]\label{ex:jointcounter}
    Maximize $x+0.02\,y$ over $x,y\ge0$ subject to $u_1x\le1$ and $u_1(x-y)+u_2y\le1$ with independent standard normal
    data and a joint violation of at most $10\%$. The best decision is $(0.780,0)$, at which the rows coincide, with
    profit $0.780$. The robust decision of every protection vector has $y\ge0.505\,x$, because a larger $y$ lowers
    the spread of the second row, and the best of them reaches $0.751$. The calibrated size reaches $0.625$.
    \end{example}

**Internal notes, paragraph "What is not proved for uncertain coefficients." Replace "First, a statement for almost
every cost. ... and no proof exists." by**

    First, a statement for almost every cost exists now as Theorem~\ref{thm:generic} (proof by a count of dimensions,
    written by an AI on December 25, not refereed). It is a statement about the first-order test at a fixed size, for
    normal data, a polyhedron $Z$ and decisions with positive spreads. It does not cover decisions at which a tight
    row has no uncertainty. Second, the loss formula. It is neither an upper nor a lower limit when the data multiply
    the decision (Proposition~\ref{prop:gain}, Example~\ref{ex:hedge}), and passing the test does not make one size
    locally optimal.

---------------------------------------------------------------------------------------------------------------------

## 7. Evidence: scripts, outputs, criteria

All criteria were written at the top of each script before the first run. Python: lropt_rev, cvxpy with Clarabel.

| Script (in `code/`) | Output (in `out/`) | What | Result |
|---|---|---|---|
| `shares_check.py` | `shares_check.txt` | identity (sharesid), independence condition, improving direction, 3 designs | see below |
| `shares_slack.py` | `shares_slack.txt` | Proposition S, 99 problems, grid search | D1, D2, D4 PASS |
| `slack_count.py` | `slack_count.txt` | count on `shares_slack.txt`: visible difference of q and pi, beaten or not | counts |
| `row0_check.py` | `row0_check.txt` | cost row: y_0 = 1, identity, improving direction, 118 problems | PASS |
| `generic.py` | `generic.txt` | Theorem G: thin exceptional set (G1), boundary example (G2) | PASS |
| `extra_counts.py` | `extra_counts.txt` | transversality, qualification, hedge test | counts |
| `gain_identity.py` | `gain_identity.txt` | Proposition I and the split, 44 problems x 55 vectors | PASS (7.4e-7 < 1e-6) |
| `spread_examples.py` | `spread_examples.txt` | Examples A and B against solver and grids | A1, A2, B1, B2', B3 PASS, B2 FAIL |
| `headline_example.py` | `headline_example.txt` | Example B at rho = 1.5, edge case of `prop:reduction` | agreement 1.5e-13 |
| `local_min_search.py` | `local_min_search_seed3.txt`, `..._seed4.txt` | q = pi exactly: local minimum or maximum, beaten or not | table of 4.4 |
| `joint.py` | `joint.txt` | Theorem J by finite differences, Example J3 | PASS |
| `lib.py` | | shared helpers (problem class of `coeff_shares.py`, same random draws) | |

Deviations, stated plainly:

1. **`shares_check.py`, criterion C1 (identity error <= 1e-6): FAILED in two designs** (3.4e-6 and 1.1e-5). Cause: the
   identity is evaluated with the solver's dual prices, and the solver's own stationarity residual is of that size
   (Clarabel at tolerance 1e-11 returns duals good to about 1e-5 in a few problems). A diagnostic added after the
   first run shows identity error minus solver residual <= 1.7e-9 in all 343 problems. The gradient formula itself
   passes at 6.1e-10. I did not change the criterion. It stays FAIL in the output.
2. **`shares_check.py`, criterion C2, first run:** "better decision not found" in 1 of 44 and 2 of 137 problems. Cause:
   a bug in my checker. The solver's z0 had entries like -2e-12, and my box test with tolerance 1e-12 rejected the step
   for that reason alone (cost and risk had both fallen in all three). Fix: z0 is clipped to the box before the test.
   After the fix 44 of 44 and 137 of 137. The first output was overwritten. The numbers of the first run are the ones
   given here.
3. **`spread_examples.py`, criterion B2: FAILED for 3 of 8 pre-set parameter sets.** Cause: in these sets the one-size
   decision has z_2 = 0, so the rows are not both tight and the closed form does not apply. I had not checked the
   regime condition when I chose the sets. The claim was then restated with the regime condition as a precondition,
   and three new sets inside the regime were added as B2' (PASS). The failed sets remain in the output.
4. One problem of design (iii) had a slack row with risk 0 in floating point (hazard 0/0). Fixed by computing the
   hazard in logs. It is the numerical face of the missing hypothesis p_l > 0.
5. **`shares_slack.py`, item D3:** the script says the difference between q and pi "must be far from 0". It is not in
   42 of 99 problems (the slack row has almost no risk there). D3 was a reported number, not a pass criterion, but a
   first draft of this report counted all 91 unbeaten problems as "optimal with q != pi". The count now uses only
   problems with a visible difference (`slack_count.py`, thresholds 0.01, 0.05, 0.10 fixed before counting).

Corrections made in the last pass (21:00), after comparing the report with the output files. (1) Largest finite
difference gap 6.1e-10 and largest identity-minus-residual 1.7e-9 (the draft of this report gave the values of one
design only). (2) Proposition S: counts restricted to problems with a visible difference of q and pi (item 5 above).
(3) Finding R1: the kernel of P_l' meets the box away from 0 in 9 of 44 problems, not in all, and the large gains are
next to such decisions in trials 11, 13, 33 but not in trial 21. (4) Theorem G(d): the sentence on calibrated decisions
with risk below the target was wrong as a claim and is now listed as not covered. (5) Theorem G(f): the qualification
for the joint violation is shown only for 0 in Z and b > 0. (6) Theorem J(iii)(b) needs a row with a positive price.

How "best" was sought. Curves of equal total risk: grids of 55, 207 or 287 risk shares, or a bounded scalar search on
the closed form. Two-variable problems: grid over all decisions (1500 to 3000 points per axis) with one or two
refinements down to 1e-5 or 1e-6. These are global up to the grid. For the four-variable class the best vector on the
curve is a lower limit for the best gain, and no upper limit was computed.

---------------------------------------------------------------------------------------------------------------------

## 8. Open, and not checked

- No proof here was checked by a person or in Lean. The ones to referee first: Theorem G Step 1 (the manifold) and
  Step 2 (measure zero), the proof of (b) by Sard, and Theorem J (ii).
- Theorem G(d) (calibrated size): proof given, but no "almost every b" companion, no numerical test, and calibrated
  decisions with risk strictly below the target are not covered. Theorem G(e) (uncertain cost): proof given, supported
  by `out/row0_check.txt` (test fails in 118 of 118), no test of the exceptional set. Theorem G(f) for a singular
  correlation matrix: NOT CHECKED.
- Example G2: that the first-order test passes for an open set of costs is proved in closed form. That one size is
  then optimal was checked by a grid search at four costs only.
- Proposition S: "one size is optimal" in the unbeaten problems rests on a grid search (step 0.001, refined to 1e-6),
  not on a proof.
- Theorem G needs positive spreads at the decision. One-size decisions at which a tight row has no uncertainty occur
  for an open set of costs and are outside every statement of this report.
- No global loss formula. Corollary 1 is an upper limit that needs the new decision. A two-sided statement in terms of
  one-size quantities only does not exist in general (Example B has the same one-size data as a problem with a
  constant spread in row 1 and no gain).
- Whether "strict local minimum and beaten far away" can occur in the two-variable family of Example B: not found, and
  for the hedged end it is excluded for normal data (Section 4.2). In the four-variable class it occurs (5 of 322).
- Non-normal elliptical data: the proofs of Sections 2 to 4 allow it where stated, no numerical check was run.
  Section 5 is for normal data.
- Contexts and the average target, integer variables, theta > 0, rows nonlinear in u: not treated.
- Citations (Sard, Plackett 1954, the regular level set theorem) are from memory and must be checked.
