# nonlinear_theory: rows that are not linear in the data

Member `nonlinear_theory`, 25 December 2026. Subject: Section 6 (`sec:beyond`) of `paper/main.tex`, for rows
psi_l(z,u) that are NOT linear in the uncertain data u. The draft was not edited. All files of this member are in this
folder: `scripts/` (code), `out/` (outputs). No Slurm job was submitted. All runs were local, at most 4 processes,
one thread each, load checked with `uptime` before each launch (26 to 40).

**No person has checked the proofs below. They were written by an AI. Tags say how far each claim was tested.**

Tags: VERIFIED (how) / REFUTED (counterexample with numbers) / GAP (which step) / NOT CHECKED.

---

## 0. Verdict

1. **One uncertain row already gains: YES.** VERIFIED (proof of the test, three explicit examples, quadrature and
   Monte Carlo). With one row linear in u and elliptical data, the violation of a decision is a function of one
   number, the *safe radius* (how large a centered ellipsoid fits inside the set of harmless data). The robust
   problem of one size constrains the same number. So the two feasible regions are equal. For a nonlinear row the
   violation depends on the whole boundary of the safe set, not only on its nearest point, and the two regions
   differ. First-order test (Theorem N1): one size passes only if the gradient of the row **at the worst-case point
   of the ellipsoid** is parallel to the **average gradient over the boundary of the safe set**, weighted by the
   density there. Smallest example (Example A, one scalar datum, row (u - c)^2 <= R^2): one size loses 4.72 %.
   Smooth example with a connected boundary (Example C, row v1 + (q/2) v2^2 <= b): one size loses 3.12 %.
2. **What reduces to the linear case.** VERIFIED by proof: (i) an increasing function of a linear row, (ii) a row
   that sees the data through one scalar statistic that the decision does not change, (iii) radial rows around the
   center. In (ii) one calibrated ellipsoid of ANY shape is optimal for every cost, although it is not a sublevel set
   of the statistic and in general covers far less than 1 - eps of the data (60 % to 88 % in four of the five
   examples). Exception, REFUTED with numbers: if the statistic at the center is above its (1 - eps)-quantile (a
   concave statistic with its top at the center), one size is stuck at violation 0. Do not reduce (two decisions with the same safe radius and different violation, numbers in 2.4):
   quadratic in u, products, a maximum of affine pieces as one row, norm rows.
3. **What replaces "one size per row".** The claim about U* in the draft is correct for any rows, with no
   convexity and no uniqueness: VERIFIED (proof). What a set does at a decision is a nonnegative measure on the
   points where it touches the boundary of the safe set (Theorem N4). One size puts this measure on the worst-case
   points. The best decision needs the density-weighted measure on the whole boundary, or any measure with the same
   integral of the gradient. Consequences:
   - Rows concave in u: every convex set acts like one halfspace, and in general NO convex set reaches the optimum.
     REFUTED that it does: best convex set 1.000 against optimum 0.764 in a one-dimensional example.
   - One row quadratic in u, Q(z*) positive definite: the set U* IS an ellipsoid, so an ellipsoid with free center
     and shape reaches the optimum exactly. VERIFIED (semidefinite program returns z* to 1e-12). Its shape is the
     shape of the row at the best decision, not the shape of the data.
   - Q(z*) not positive definite: an ellipsoid can carry only a multiplier of rank at most d + 1 - p (p = number of
     nonpositive eigenvalues of Q(z*)). Proved, and checked on four semidefinite programs. It fails to reach the
     optimum in the concave example above. It can still succeed when a multiplier of low rank is enough: in
     Example C (Q singular, U* a region bounded by a parabola) a CENTERED ellipse with semi-axes (1.796, 2.771)
     returns the best decision exactly, where the calibrated ball (radius 2.066) loses 3.12 %. VERIFIED. The gain
     is there a gain of shape: the best ellipse is longer in the direction in which the row is curved, although the
     data are spherical.
   - Maximum of K affine pieces: U* is a polyhedron with K faces. For K = 2 an ellipsoid with free center and shape
     reaches the optimum (explicit construction, VERIFIED numerically). For K >= 3 the critical scenarios must satisfy
     a cyclic condition that fails in general.
4. **Small nonlinearity** psi = d(z)'u + e(z) + (eta/2) u'Q(z)u: the gap is of order **eta squared**, with
   coefficient (1/8) g^2 |grad chi|^2 in the metric of the reduced Hessian, where g is the price of one more unit of
   size and chi(z) = [trace Q - n'Qn]/sigma is the total curvature of the boundary ALONG the boundary at the
   worst-case point. The curvature in the worst-case direction cancels. The gap is exactly 0 if the decision sits
   at a vertex, and of order eta if the problem with eta = 0 leaves the decision undetermined. Formal derivation,
   limits checked numerically. The first run MISSED its own tolerances in three places (convergence is of first
   order in eta, the tolerances assumed faster). A follow-up with smaller eta, written after seeing this and labeled
   as such, met 4 of its 5 criteria. The one miss is the gap coefficient of one case at the smallest eta, where the
   gap is 4e-9 and the quadrature limits the accuracy. Details in 5.2.
5. **What survives in Section 6 of the draft:** table in Section 6 of this report. thm:price and thm:test(a),(b) hold unchanged. The gradient
   formula (eq:gradV) holds with the critical scenario replaced by the boundary average of the gradient.
   prop:one, prop:reduction and thm:shares FAIL for nonlinear rows (counterexamples with numbers). prop:theil
   survives in a changed form (inverse hazards of the cost in place of spreads), prop:avg loses its "smaller size".
6. **Tractability:** concave in u (conjugate duality) and one quadratic row over one ellipsoid (S-lemma) are
   computable. General rows convex in u are not. Section 7 of this report.

A side remark that the literature member should check: the one-size problem with a nonlinear row is what structural
reliability calls the first-order reliability method. The safe radius is the Hasofer-Lind reliability index, the
worst-case point is the "design point", and the correction by the curvature of the boundary is the second-order
method of Breitung. So the fact that the first-order index is not the failure probability is classical there. I did
not find the question of this paper (what a learned set gains over the calibrated ellipsoid) in that language, but I
did not search. The engineering literature on design under a reliability target also solves "minimize cost subject
to the row holding on the sphere of radius beta" (inverse first-order method), which is the robust problem of one
size with a fixed, not calibrated, radius. All of this paragraph is from memory.

---

## 1. Setting and notation

One context, suppressed. Decision z in Z (closed), cost h(z) (the promise t if the cost is a row). Data
u = ubar + Sigma^{1/2} v. Statements for "normal data" take v standard normal. All examples are written in the
whitened variable v, so the one-size set U_rho is the centered ball of radius rho.

- Safe set of a decision: S(z) = {u : psi(z,u) <= 0}. Failure set K(z) = its complement. Violation V(z) = P(u in K(z)).
- Safe radius: r(z) = sup{rho >= 0 : U_rho inside S(z)}, and r(z) = -infinity if the center ubar fails. If S(z) is
  closed, z is feasible for the robust problem of size rho if and only if rho <= r(z).
- Worst-case set: W = argmax of psi(z0, .) over U_rho. Boundary: M = {u : psi(z0,u) = 0}.
- One size: z0 = z0(rho) solves min h over {z in Z : r(z) >= rho}, and rho is the smallest size with V(z0(rho)) <= eps.
- Best decision: z* solves min h over {z in Z : V(z) <= eps} (chance-constrained problem).
- N is the normal cone of Z at the decision in question.

For a row linear in u and elliptical data, V(z) = T(r(z)) with T the tail of the standardized row (Proposition
prop:one). Everything below is about what happens when V is not a function of r.

---

## 2. Question 1. One uncertain row already gains

### 2.1 The gradient of the violation (Lemma N0)

**Lemma N0 (gradient of the violation, one nonlinear row).** Let u in R^d have a density phi. Let O be an open set
of decisions, z0 in O, psi continuous on O x R^d, M = {u : psi(z0,u) = 0}. Assume
- (a) M is compact. There is a bounded open set G containing M such that psi is continuously differentiable on
  O x G and grad_u psi(z0,u) != 0 for every u in M.
- (b) phi is bounded on G and continuous at almost every point of M (surface measure).
- (c) Away from the boundary nothing changes to first order: the probability that u lies outside G and the row
  changes its status between z0 and z is o(|z - z0|). (This holds if |psi(z0,u)| is bounded away from 0 outside G
  and psi(z,.) tends to psi(z0,.) uniformly outside G.)

Then V(z) = P(psi(z,u) > 0) is differentiable at z0 and

    grad V(z0) = int_M grad_z psi(z0,u) * phi(u) / |grad_u psi(z0,u)| dS(u) = omega * abar,

where omega = int_M phi/|grad_u psi| dS is the density of the random variable psi(z0,u) at 0, and
abar = E[ grad_z psi(z0,u) | psi(z0,u) = 0 ] is the average of the gradient under the "boundary law", the
probability measure on M with density proportional to phi/|grad_u psi|.

*Proof.* Step 1, charts. For m in M pick a coordinate i with d psi/d u_i (z0,m) != 0. By the inverse function
theorem Phi(u) = (u without u_i, psi(z0,u)) is a C1 diffeomorphism of a neighborhood B_m inside G onto an open set,
with Jacobian |d psi/d u_i| >= c_m > 0 on B_m. Finitely many B_1..B_J cover the compact M. Take continuous
chi_j >= 0 with compact support in B_j and sum_j chi_j = 1 on an open G'' containing M.
Step 2, away from M. On the compact set closure(G) minus G'' the function psi(z0,.) has no zero, so
|psi(z0,.)| >= gamma > 0 there. psi is uniformly continuous on (a compact neighborhood of z0) x closure(G), so for z
near z0 the row does not change its status there. With (c),
V(z) - V(z0) = sum_j I_j + o(|z - z0|), I_j = int chi_j(u) [1{psi(z,u) > 0} - 1{psi(z0,u) > 0}] phi(u) du.
Step 3, one chart. Write z = z0 + delta, tau = |delta|, Delta(u) = psi(z0 + delta, u) - psi(z0,u). On the support
of chi_j, |Delta| <= K tau, and Delta/tau - grad_z psi(z0,u)'delta/tau -> 0 uniformly. In the coordinates
(w, y) = Phi_j(u), du = dw dy/|d psi/d u_i|, and the bracket is 1{y + Delta > 0} - 1{y > 0}, which vanishes for
|y| > K tau. Substituting y = tau r,
I_j/tau = int dw int_{-K}^{K} dr (chi_j phi/|d psi/d u_i|)(u_tau) [1{r + Delta(u_tau)/tau > 0} - 1{r > 0}],
with u_tau = Phi_j^{-1}(w, tau r).
Step 4, limit. Let delta/tau -> dbar along a sequence. Then u_tau -> u_w = Phi_j^{-1}(w,0) in M,
Delta(u_tau)/tau -> a(u_w)'dbar with a = grad_z psi(z0,.), and phi(u_tau) -> phi(u_w) for almost every w by (b).
The integrand is bounded on a bounded set of (w,r). By dominated convergence and
int [1{r > -A} - 1{r > 0}] dr = A, the limit is int dw chi_j phi a'dbar/|d psi/d u_i| at u_w. On M the map
w -> u_w is a graph with surface element dS = dw |grad_u psi|/|d psi/d u_i|. So the limit is
int_M chi_j a'dbar phi/|grad_u psi| dS. Summing over j gives a limit that is linear in dbar, and every sequence has
such a subsequence. So V is differentiable with the stated gradient. []

Status.
- Compact boundary: **proof above, not checked by a person.** The proof is the proof of Lemma lem:gradV of the draft
  with the hyperplane replaced by local charts.
- Unbounded boundary (parabola, product, wedge): the same local argument applies on every ball. What is missing is a
  tail condition that makes the contributions from far away uniformly small. **GAP: not written.** For normal data
  and rows convex in u, van Ackooij and Henrion (2014) give such a growth condition (from memory).
- Several rows, joint violation: grad V = sum over rows of the integral over the part of the boundary of row l on
  which the other rows hold, if the pairwise intersections of the boundaries have surface measure zero. **GAP: not
  written**, same steps 3 and 4 as in Lemma lem:gradV of the draft.
- **VERIFIED numerically** (`scripts/q1_gradient.py`, `out/q1_gradient.txt`): formula against a Richardson
  central difference of V, criterion 1e-6 relative fixed in advance. Seven rows in R^2 with normal data: ellipse with
  center and shape depending on z (error 1.3e-11), parabola (unbounded boundary, 1.1e-11), product (two branches,
  6.3e-12), concave row whose failure set is a disk away from the center (1.3e-11), a two-position loss with a squared
  term (9.0e-12), a norm row (2.6e-11), a maximum of three affine pieces as one row (5.6e-10). All pass.
- **Condition (a) is needed. VERIFIED** in the same output: for psi = v1 v2 - c at c = 0 the boundary is two
  crossing lines and grad_u psi = 0 at the center. The difference quotient of V is -1.82, -2.55, -3.29, -4.02 for
  steps 1e-2 .. 1e-5: no derivative (the density of a product of two normals has a logarithmic pole at 0). This is
  the nonlinear relative of "rows that are tight without uncertainty" in the draft.

Source of the formula. It is a known type of result on derivatives of probability functions.
- S. Uryasev, "Derivatives of probability functions and integrals over sets given by inequalities", J. Comput.
  Appl. Math. 56 (1994) 197-223, and "Derivatives of probability functions and some applications", Ann. Oper. Res.
  56 (1995) 287-311. The bibliographic records were confirmed by a web search on 25 December. **The statements
  themselves are from memory: I did not open the papers.** From memory the first paper gives the gradient as a sum
  of a surface integral (the form above) and a volume integral, for sets given by several inequalities.
- W. van Ackooij, R. Henrion, "Gradient formulae for nonlinear probabilistic constraints with Gaussian and
  Gaussian-like distributions", SIAM J. Optim. 24 (2014). Existence and title confirmed by web search, volume and
  pages (24(4), 1864-1889) **from memory**. From memory: normal data, row convex in the data, the mean strictly safe,
  the gradient as an integral over the unit sphere (the radial form of the formula above), with a growth condition
  when the safe set is unbounded.
- For a cost row the formula says grad VaR = E[grad_z f | f = VaR], the known sensitivity of a quantile (Hong 2009,
  Oper. Res. 57; Gourieroux, Laurent, Scaillet 2000, J. Empirical Finance 7). **From memory, not checked.**

### 2.2 The first-order test for one nonlinear row (Theorem N1)

**Theorem N1.** One context, one row psi, target eps in this context, cost h differentiable at z0. Let z0 be the
decision of the calibrated size rho. Assume
- (A1) V is differentiable at z0 with grad V(z0) = omega * abar as in Lemma N0, omega > 0.
- (A2) Robust stationarity: there are y >= 0, a probability measure mu on the worst-case set W and n in N with
  -grad h(z0) = y * awc + n, awc = int grad_z psi(z0,u) mu(du).
  (If the worst-case point is unique, mu is the point mass there and awc = grad_z psi(z0, u_wc). (A2) is the
  first-order condition of the robust problem by Danskin's theorem under a constraint qualification.)

Then:
- (a) For every kappa,  -grad h(z0) - kappa grad V(z0) = n + (y - kappa omega) awc + kappa omega (awc - abar).
- (b) If z0 is a best decision (minimizes h over Z with V <= eps) and the conditions of Theorem thm:test(b) hold,
  then some kappa >= 0 has  n + y awc - kappa omega abar in N.
- (c) So if no kappa >= 0 satisfies (b), in particular if y > 0, N is a linear subspace, and awc and abar are
  linearly independent modulo N, then one size is not optimal: some decision has violation at most eps and a
  strictly lower cost, and its set U* strictly beats the calibrated size.
- (d) If the row is linear in u and the data are elliptical, abar = awc, and the last term of (a) is zero.

*Proof.* (a) Insert (A1) and (A2). (b) is Theorem thm:test(b) for this h and V. (c) is the contrapositive of (b),
and the set comes from the U* construction (Section 4.1). (d) grad_z psi(z0,u) is affine in u, M is a hyperplane
{d'u + e = 0}, and for elliptical data E[u | d'u = -e] = ubar + s Sigma d/sigma with s the slack, which is the
worst-case point when the row is tight. []

Reading. With no certain constraint active (N = {0}) and a priced row, one size passes the test if and only if
**abar is a positive multiple of awc**: the average of the row's gradient over all data at which the row is exactly
at its limit must point the same way as the gradient at the single nearest such point. For a cost row
f(z,u) - t <= 0 this reads E[grad_z f | f = t] = grad_z f at the worst-case point: the gradient of the quantile
against the gradient of the worst case over the ball.

In measure form: one size prices the row by the measure y*mu on the worst-case points. The risk reacts through the
measure kappa*omega*nu spread over the whole boundary (nu = boundary law). The test asks that the two measures give
grad_z psi(z0,.) the same integral, modulo N. For several rows linear in u this is "price shares equal risk shares"
of Theorem thm:shares. For one nonlinear row it is a condition already.

Status: (a), (d) algebra, **VERIFIED** numerically in Examples A, B, C below (the residual of the test equals the
slope of the best cost at the one-size decision, by finite differences, to 6 digits). (b), (c) rest on Theorem
thm:test(b) of the draft, which I did not re-referee. (A2) is an assumption, as in the draft.

Degenerate cases tried.
- Worst-case point not unique: Example A (two worst-case points with different gradients, mu = ((1-beta)/2,
  (1+beta)/2) is determined by the cost) and Example C1 (two symmetric worst-case points with the same gradient).
  The theorem covers both through mu.
- Boundary with several components: Example A (two points), the product row and the concave row in
  `q1_gradient.txt`. The formula sums over all components.
- Zero gradient of the row in u on the boundary: V need not be differentiable (2.1). The test does not apply.
- awc = 0 or y = 0: the row is not priced, kappa = 0 passes the test, as for linear rows.

### 2.3 Exact criterion (Proposition N2)

**Proposition N2.** One row, one context, target in the context. Suppose that on Z the violation is a
nonincreasing function of the safe radius, V(z) = F(r(z)) whenever r(z) >= 0, and V(z) > eps whenever the center
fails. Let rho_eps = inf{rho >= 0 : F(rho) <= eps} and suppose F(rho_eps) <= eps. Then
{z in Z : V(z) <= eps} = {z in Z : r(z) >= rho_eps}. The set of size rho_eps has the feasible region of the
chance-constrained problem, for every cost and every Z, and no set of any shape gives a lower cost.
*Proof.* V(z) <= eps iff r(z) >= 0 and F(r(z)) <= eps iff r(z) >= rho_eps. []  **VERIFIED (proof, three lines).**

Converse in the small: if two decisions have r(z1) >= r(z2) >= 0 and V(z1) > V(z2), then with Z = {z1, z2}, a
target between the two violations and h(z1) < h(z2), every size returns z1 or nothing, and no size meets the
target, while z2 does. So "V is a function of r" is exactly what one size needs. The local form is Theorem N1.

Why a linear row passes: its safe set is a halfspace, and under an elliptical law the probability of a halfspace
depends only on its distance from the center, which is r. Why a nonlinear row fails: its safe set has a shape, and
the decision changes the shape.

### 2.4 Explicit examples (all numbers from `scripts/q1_examples.py`, `out/q1_examples.txt`)

Criterion fixed in advance: "one size fails" iff the best cost is lower by more than 1e-6 AND the test of Theorem
N1 fails by more than 1e-6. The best decision is a global optimum in each example: one free decision next to the
level or the promise, exhaustive grid plus local refinement. Violations of all decisions below were recounted by
Monte Carlo (4e6 draws, `scripts/q_mc_check.py`, `out/q_mc_check.txt`, all within 2.5 standard errors).

**Example A (smallest).** One scalar datum u ~ N(0,1). Decision (c, R). One row (u - c)^2 <= R^2. It is quadratic in
u, it is also the norm row |u - c| <= R, and it is the maximum of the two affine pieces u - c - R and -u + c - R taken
as one row. Cost R - beta c, beta = 0.5, eps = 0.10.
- One size: the robust row is R >= rho + |c|, so c = 0 and R = rho for every beta in (-1,1). Calibration
  2 T(rho) = 0.10 gives rho = 1.644854, cost 1.644854. The worst case is attained at both ends.
- Best: c = 0.318196, R = 1.726312, safe interval [-1.408, 2.045], violation 0.100000, cost 1.567214.
- **Gain 0.077639 = 4.72 %.**
- Test: grad V(z0) = (0, -0.206271), -grad h = (0.5, -1). Residual (0.5, 0) for the best kappa: fails for every
  beta != 0.
- Honest reading: this is the two-row case of Sections 3 and 4 in disguise (two right-hand sides u <= c + R and
  -u <= R - c). It is "one row" only because the two pieces were written as one.

**Example C (smooth connected boundary, nothing piecewise).** v ~ N(0, I_2). Decision (b, q), q >= 0. One row
v1 + (q/2) v2^2 <= b. Quadratic and convex in the data, affine in the decision. eps = 0.05.
The worst case over the ball is rho if q rho <= 1 and 1/(2q) + q rho^2/2 otherwise.
- C1, cost b - gamma q with gamma = 0.75. One size in closed form: q0 = (rho^2 - 2 gamma)^{-1/2},
  cost sqrt(rho^2 - 2 gamma), worst-case points (sqrt(rho^2 - 2 gamma), +-sqrt(2 gamma)). Calibrated:
  rho = 2.065538, q0 = 0.601227, b0 = 2.114185, **cost 1.663264**, violation 0.050000.
  Best: q* = 0.260735, b* = 1.806884, **cost 1.611333**, violation 0.050000. **Gain 0.051932 = 3.12 %.**
  Test: grad_z psi = (-1, v2^2/2). At the worst-case points v2^2 = 2 gamma = 1.5. On the boundary the average of
  v2^2 is 2.081334. So awc = (-1, 0.75), abar = (-1, 1.040667), residual 0.290667, equal to the slope of the best
  cost at q0 by finite difference (0.290667).
  The calibrated ball covers 88.2 % of the data, not 95 %.
- C2, cost b + (k/2)(q - 0.3)^2 with k = 4. The worst-case point (rho, 0) is unique. One size: q0 = 0.3,
  b0 = rho = 1.837084, cost 1.837084 (note T(rho) = 0.0331, not 0.05). Best: q* = 0.142164, b* = 1.724974,
  cost 1.774798. **Gain 0.062286 = 3.39 %.** awc = (-1, 0), abar = (-1, 0.788102).
- First run with gamma = 0.5 and k = 1 (`out/q1_examples_run1_gamma05_k1.txt`): the best decision sat at the corner
  q = 0 (gains 8.16 % and 8.01 %). For gamma = 0.5 the point q = 0 is exactly stationary, which I had not seen in
  advance. I changed the two parameters to get interior optima. Both outputs are kept.

**Example B (a loss with a squared term).** v ~ N(0, I_2), weight w in [0,1], promise t,
loss = -(1-w)(0.3 + v1) - w(0.6 + v2 - 0.4 v2^2), one row loss - t <= 0, minimize t, eps = 0.05.
One size: rho = 1.750523, w0 = 0.307113, t0 = 1.038119. Best: w* = 0.342423, t* = 1.033888.
**Gain 0.004231 = 0.41 %** of the promise. awc = (0, -1), abar = (-0.236225, -1): the test fails by 0.236, and
d VaR/dw at w0 is -0.236225 by finite difference. The gain is small because it is of second order in the residual.

**Same safe radius, different violation** (normal data, safe radius 1.64485 in every line; a linear row with this
radius has violation 0.05000 whatever its direction):

| row | decision | violation |
|---|---|---|
| quadratic v1 + (q/2) v2^2 <= b | b = 1.6449, q = 0 / q = 0.4 | 0.05000 / 0.08261 |
| product v1 (1 + th v2) <= b | b = 1.6449, th = 0 / b = 1.8072, th = 0.3 | 0.05000 / 0.04297 |
| max of two affine pieces, wedge | half angle 0 / pi/4 / pi/2 | 0.05000 / 0.09750 / 0.10000 |
| norm row \|(v1, a v2)\| <= b | a = 0 / 0.5 / 1 | 0.10000 / 0.12211 / 0.25852 |

So in none of these four structures is the violation a function of the size that protects the decision. VERIFIED.

---

## 3. Question 2. Which structures reduce to the linear case

### 3.1 (i) An increasing function of a linear row. Reduces. VERIFIED (proof).

**Claim.** Let psi(z,u) = phi(d(z)'u + e(z), z) with phi(., z) nondecreasing and left-continuous for every z. Let
c(z) = sup{w : phi(w,z) <= 0}, in [-infinity, +infinity]. Then psi(z,u) <= 0 iff d(z)'u + e(z) <= c(z), for every u.
So for every set U and every law of u the row is the linear row d(z)'u + e(z) - c(z) <= 0. With elliptical data,
sigma(z) > 0 on Z and a tail T that is continuous and strictly decreasing at t_eps, Proposition prop:one applies:
the size t_eps has the feasible region of the chance constraint.
*Proof.* A nondecreasing left-continuous function has the sublevel set (-infinity, c(z)]. The rest is prop:one,
whose proof allows any dependence of the mean and the spread on z. []
Exact conditions: phi monotone in its first argument for EVERY z (not only near the optimum), sublevel set closed,
sigma(z) > 0. The function c(z) is in general not affine, so the robust problem may lose convexity, but the equality
of the two feasible regions does not need convexity. Fails without monotonicity: phi(w) = w^2 - R^2 is Example A.

### 3.2 (ii) One scalar statistic that the decision does not change. Reduces, with one condition.

**Claim.** Let psi(z,u) = G(z, r(u)) with r continuous and real-valued, and G(z,.) nondecreasing and
left-continuous. Put c(z) = sup{r : G(z,r) <= 0}, so the row is r(u) <= c(z). Let q be the (1-eps)-quantile of r(u),
that is the smallest c with P(r(u) > c) <= eps. Then
- for every set U the robust row is c(z) >= sup_U r. A set matters only through one number.
- the chance constraint is c(z) >= q.
- Let U_rho be ANY increasing family of compact connected sets that grows continuously from a point u_c and exhausts
  the space (ellipsoids of any shape and center). m(rho) = max of r over U_rho is continuous, nondecreasing, starts
  at r(u_c) and tends to sup r. So if **r(u_c) <= q** (and q < sup r), some size has m(rho) = q, the calibrated
  size has the feasible region of the chance constraint, and one calibrated size is optimal for every cost, every
  Z and **every law of the data**, elliptical or not.
- If **r(u_c) > q**, every size, including 0, demands c(z) >= r(u_c) > q. One size is strictly more conservative
  than the target allows and is strictly beaten whenever the cost prefers a lower c(z).

So the answer to "is one calibrated ELLIPSOID still optimal?" is **yes**, although the right set is the sublevel set
{r <= q}. The calibrated ellipsoid is not that set. It lies inside it, touches its boundary, and has the same
supremum of r. It covers at most as much of the data as {r <= q} does, in general far less than 1 - eps.
Calibration by violation, not by coverage, is what makes it right.

VERIFIED: proof above (three lines), and `scripts/q2_scalar_stat.py`, `out/q2_scalar_stat.txt`: on the empirical
law of 2e6 normal draws (the claim holds for every law, so the check is exact on it), a random decision problem on
2001 decisions, for the statistics v1 v2, v1 + 0.5 v2^2, |v|, max(v1,v2), v1 - 0.5 v2^2: the calibrated ball and
the chance constraint return the same decision index in all five. The ball covers 79.7 %, 87.6 %, 95.0 %, 77.0 %,
60.5 % of the data. REFUTED case, same output: r = -|v|^2 (top at the center, r(center) = 0 > q = -0.102): one size
is stuck at violation 0.00000 with cost 0.15224 against 0.10045.
(First run, `out/q2_scalar_stat_run1_rho_grid.txt`: my search for the calibrated size used a grid of step 0.005 in
rho and overshot, so the decision index differed by 1 to 3 in four cases. The criterion was kept, the search was
made exact by going through the thresholds at which the robust decision can change.)

### 3.3 (iii) Radial structure

- psi = G(z, ||Sigma^{-1/2}(u - ubar)||) with G nondecreasing in the radius: case (ii) with r(center) = 0. Reduces
  for every law. The ellipsoid IS the sublevel set, and the calibrated size is the (1-eps)-quantile of the
  Mahalanobis radius. This is the only case in which calibrating by coverage and by violation agree. VERIFIED
  (special case of 3.2, and the "radius" line of `q2_scalar_stat.txt`: coverage 0.9501).
- The same with another fixed center or shape, G(z, ||A(u - a)||): still case (ii), reduces if the center of the
  ellipsoid is not beyond the quantile.
- "Avoid the center" rows, G nonincreasing in the radius: case (ii) for the statistic -radius, whose top is at the
  center. Does not reduce. One size is stuck (3.2).
- Radial rows whose center or shape moves with the decision, ||A(z)(u - a(z))|| <= c(z): do NOT reduce. Example A
  is the one-dimensional case, the norm line of the table in 2.4 the two-dimensional one.

General form of (i) to (iii) for elliptical data: one size is optimal whenever the safe sets are rotations (in
whitened coordinates) of the members of one nested family, S(z) = ubar + Sigma^{1/2} O(z) K_{c(z)} with O(z)
orthogonal. Then V depends on c(z) only, and so does r. Halfspaces are the case K_c = {v1 <= c}. **Proof sketch
only (rotation invariance), not written out: GAP.**

### 3.4 Structures that do not reduce

Quadratic in u, products of uncertain factors, a maximum of affine pieces as one row, norm rows of data-dependent
vectors: see the table in 2.4 (same safe radius, different violation), Theorem N1 and the examples. In each of
them the decision changes the shape of the safe set, not only one level.

### 3.5 Maximum of affine pieces: "one row" against "one row per piece"

Let psi = max_k [d_k(z)'u + e_k(z)].
- **Robust side: identical.** For every set U, sup_U max_k = max_k sup_U. One common set gives the same robust
  problem in both treatments. VERIFIED (trivial).
- **Risk: the violation of the one row is the JOINT violation of the pieces.** So with one size calibrated on the
  joint violation the two treatments are the same problem, and nothing is lost or gained.
- **Gained by one row per piece.** (1) Lemma lem:gradV of the draft is exactly the gradient formula of the one row
  (sum over faces, VERIFIED: "maxaffine" in `q1_gradient.txt` and (c1) in `out/q3b_pieces.txt`, first-order
  condition -8.4e-9). The kinks of the maximum do not matter. (2) The worst-case set of the one row is not unique
  in general (one point per tight piece), and the per-piece dual prices y_k are exactly the measure mu of Theorem N1.
  So the test for the one row IS the comparison of the draft. (3) Each piece is a second-order cone row.
- **Lost by one row per piece under the TOTAL risk** (prop:reduction, thm:shares): the pieces share the data, their
  failures overlap, and the union bound charges the overlap twice. Wedge max(n1'v, n2'v) <= b, minimize b, eps = 0.05
  (`out/q3_sets.txt`, part 3): level 1.64485 (joint) against 1.95996 (total risk) when the pieces are nearly
  parallel, **19.2 % more**; 10.1 % at half angle pi/16, 4.5 % at pi/8, 0.3 % at pi/4, 0 when the pieces are
  opposite (failures disjoint). Sizes per piece cannot repair this.
  Second example with decision-dependent pieces (`scripts/q3b_pieces.py`, `out/q3b_pieces.txt`): promise 0.884078
  for one size calibrated on the joint violation, 0.914535 for the BEST sizes per piece under the total risk,
  0.879015 for the best decision. **So the draft's treatment (sizes per piece, total risk) is here 3.4 % worse than
  plain one size on the joint violation, while the true gain over one size is 0.57 %.** REFUTED as a general
  improvement. It is an improvement only where the failures of the pieces overlap little.
- Also lost: a sum of m maxima needs one row per combination (K^m rows), as the brief says.

---

## 4. Question 3. What replaces "one size per row"

### 4.1 The claim about U* in the draft. VERIFIED (proof), for arbitrary rows.

Claim of the draft: for any rule z*, the set U* = {u : psi_l(z*,u) <= 0 for all l} is left with probability V(z*),
every decision that is robust for U* fails only outside U*, and z* is robust, so the robust promise is at most t*.
Check: nothing in this argument uses linearity, convexity, continuity or uniqueness. Precisely:
- (1) P(u outside U*) = V(z*) by definition.
- (2) If z is robust for U*, its failure set is inside the complement of U*, so V(z) <= V(z*).
- (3) z* is robust for U*, so the infimum of the robust problem is at most t*.
- (4) **Other solutions are harmless.** If z* is a best decision, every solution z' of the robust problem with U*
  has V(z') <= eps by (2) and t' <= t* by (3), hence t' = t*: every solution is a best decision. No uniqueness and
  no convexity in z are needed. This also meets Definition def:beaten, which asks that every solution meet the
  target.
- (5) Attainment: if z* is a best decision the minimum is attained (by z*). If z* is any rule, the robust infimum
  need not be attained, but z* itself is a robust decision with promise t*.
- (6) Limits, as the draft says: with a weight on the average cost, or the excess form of the risk, ties matter and
  the statement is only an upper limit.
- (7) New for nonlinear rows: U* need not be convex, bounded or connected (rows concave in u: U* is the complement
  of a convex set). Then the robust problem with U* is not a tractable problem, and "the best set" is not in the
  family of sets that one trains. This is why 4.2 to 4.5 matter.

### 4.2 What a set does at a decision (Theorem N4)

**Theorem N4 (contact measure).** One context. Rows psi_l continuous, grad_z psi_l continuous near z*. Let U be a
compact subset of the safe set S(z*). Contact set C(U) = {(l,u) : u in U, psi_l(z*,u) = 0}.
- (a) Necessary. If z* solves the robust problem for U and a constraint qualification holds (some direction in the
  tangent cone of Z strictly decreases every row at every contact point), there is a finite nonnegative measure m
  on C(U), supported on at most n points (n = dimension of z), with
  -grad h(z*) - int grad_z psi_l(z*,u) m(dl,du) in N.
- (b) Sufficient. If h, Z and every psi_l(.,u) are convex and such a measure exists, then z* solves the robust
  problem for U, and for every set between the support of m and S(z*).
- (c) Which solution. A solution z' of the robust problem for U has h(z') <= h(z*). Unless U = S(z*), its violation
  can exceed V(z*).

*Proof.* (b) For z robust for U and a contact point, convexity gives
0 >= psi_l(z,u) >= psi_l(z*,u) + grad_z psi_l(z*,u)'(z - z*) = grad_z psi_l(z*,u)'(z - z*). Integrating against m and
using n'(z - z*) <= 0 for n in N gives grad h(z*)'(z - z*) >= 0, so h(z) >= h(z*). (a) is the first-order condition
of semi-infinite programming with Caratheodory's theorem for cones. **(a): by citation from memory (Hettich and
Kortanek 1993, SIAM Review 35), not proved here: GAP.** (c) is example (2b) below. []

Consequences.
- **The best set.** If z* is a best decision and passes the test of Theorem thm:test with the gradient of Lemma N0,
  then m = kappa times the density-weighted surface measure on the boundary of U* is a contact measure for U*.
- **Finitely many scenarios are enough (convex case).** By Caratheodory at most n points of the boundary of U*,
  with weights, give the same integral. The finite set of these points has z* as a robust solution. This is the
  smallest family in the sense of parameters, at most n points in R^d.
- **But ties can break the target.** VERIFIED, `out/q3_sets.txt` (2b): one row convex and quadratic in the data
  (Section 4.4), best decision w* = 0.424377, t* = 1.246440. One scenario on the boundary of U* with d psi/dw = 0
  satisfies (b). The robust problem then has the promise t* for EVERY weight in [0.05, 0.95]. The tied solutions
  have violation 0.0888 (w = 0.05) and 0.1018 (w = 0.95) against the target 0.05. Two scenarios with d psi/dw of
  opposite sign give a linear program that returns (w*, t*) uniquely (2c, to 1e-6).
- **One scenario per row is enough exactly when** the boundary average abar_l equals (up to a positive factor and
  N) the gradient at one boundary point. For a row linear in u this point is the critical scenario u_l^crit of the
  draft, because grad_z psi_l is affine in u and the face is convex. This is the content of "one size per row": a
  size is the position of that one point. For nonlinear rows the average of grad_z psi over the boundary is in
  general not the gradient at any single point.
- **What one size does.** It is the special contact measure that sits on the worst-case points of the centered
  ellipsoid. Theorem N1 is the comparison of this measure with the boundary measure.

So "one size per row" is replaced by **"one nonnegative measure per row on the boundary of the safe set of the best
decision"**. A family of sets reaches the optimum if its members can touch that boundary at points that carry such
a measure. The always-sufficient family is {S(theta) : theta in Z}, the safe sets of the decisions themselves
(n parameters, it contains U*, every robust solution meets the target, no convexity needed).

### 4.3 (a) Rows concave in u

Here the failure set K(z) = {psi(z,.) > 0} is convex and the safe set is its complement.
- **Among convex sets, halfspaces are enough. VERIFIED (proof).** Let U be convex with robust solution z_U. U and the
  open convex set K(z_U) are disjoint, so a hyperplane separates them: U lies in a closed halfspace H inside
  S(z_U). Every decision robust for H is robust for U, and z_U is robust for H. So H has the same optimal value, and
  each of its solutions is a solution for U. A convex set can therefore do nothing that a halfspace cannot.
- **A halfspace acts like one scenario.** It touches the closure of K(z*) along one face, one point if K(z*) is
  strictly convex. Its contact measure sits there. So the shape of a convex set is irrelevant for a concave row.
  Only the touching point, hence the position of the set, matters.
- **In general no convex set reaches the optimum. REFUTED that it does** (`scripts/q3_sets.py`, `out/q3_sets.txt`,
  part 1). One datum u ~ N(0,1), decision (alpha, beta), row -(u - alpha)(u - beta) <= 0 (the datum must not fall
  into the gap (alpha, beta); concave quadratic in u), cost (alpha+1)^2/2 + (beta-1)^2/2, eps = 0.10.
  Best decision: beta = -alpha = 0.125661, **cost 0.764468** (grid of step 0.005 and closed form). Best convex set
  (all intervals [lo, hi] on a grid of step 0.01 in [-4,4], all of whose robust solutions meet the target):
  **cost 1.000000**. One size: 1.000000 at rho = 0.4145. Criterion (difference above 0.1) met: 0.2355.
  The set that works is U* = (-inf, -0.1257] u [0.1257, inf), which is not convex: both ends of the gap carry
  multiplier, and a convex set can touch only one of them.
- What reaches the optimum: U*, or at most n scenarios on the boundary of K(z*), or at most n halfspaces (a
  polyhedral outer approximation of the failure set, the union of the halfspaces being the uncertainty set). Each
  halfspace gives one robust row that is computable by conjugate duality (Section 6).
- For the special case in which one scenario suffices, a convex set with a free center reaches the optimum and the
  centered ellipsoid still fails, because it touches at the nearest point and not at the needed one.

### 4.4 (b) Rows convex in u, one quadratic row

Write psi(z,u) = [u;1]'A(z)[u;1] with A(z) = [[Q(z)/2, d(z)/2],[d(z)'/2, e(z)]].

**Proposition N5 (one quadratic row and ellipsoids).** Let z* be a best decision with 0 < V(z*) < 1.
- (a) **Q(z*) positive definite: yes, exactly.** U* = {u : psi(z*,u) <= 0} is an ellipsoid with center
  -Q(z*)^{-1} d(z*) and shape Q(z*)^{-1}. The family of ellipsoids with free center and shape contains it, and by
  4.1 every robust solution for it is a best decision. Its shape is that of the ROW at the best decision. It is not
  the shape of the data, and it contains exactly 1 - eps of the data.
- (b) **Q(z*) positive semidefinite and singular: in the limit.** U* is convex and unbounded. The ellipsoids
  E_delta = {u : psi(z*,u) + delta |u - u_c|^2 <= 0} (u_c strictly safe) lie in U* and increase to its interior as
  delta falls to 0. Their robust solutions cost at most h(z*) and violate at most P(u outside E_delta), which tends
  to eps. So the optimum is reached up to an arbitrarily small excess of the target. It can be reached exactly when
  a multiplier of low rank exists.
- (c) **Rank bound.** Let Q, d, e be affine in z, let E = {[u;1]'B[u;1] <= 0} be an ellipsoid with interior, let
  z0 be a solution of its robust problem at which the row can fail (V(z0) > 0), and let the semidefinite program
  below have a strictly feasible point (Slater). Then the first-order
  condition holds with a positive semidefinite multiplier matrix MM (the second moments of the multipliers on the
  worst-case points) of **rank at most d + 1 - p**, where p is the number of nonpositive eigenvalues of Q(z0).
  For Q(z0) negative definite (row concave in u) the rank is at most 1: one scenario, in line with 4.3.
- (d) **Q(z*) with a nonpositive eigenvalue: in general no.** The best decision's own multiplier, the boundary
  measure, has a moment matrix of full rank d + 1. An ellipsoid reaches the optimum only if the first-order
  condition can also be met by a multiplier of rank at most d + 1 - p on its contact points. The concave example of
  4.3 (d = 1, p = 1, two decisions) is a case where this is impossible: rank 1 against the needed rank 2.

*Proof.* (a) Completing the square. (b) E_delta is an ellipsoid because Q(z*) + 2 delta I is positive definite, it is
inside U* because the added term is nonnegative, and every u with psi(z*,u) < 0 is in E_delta for small delta. Then
4.1, steps (2) and (3), applied to E_delta. (c) By the S-lemma the robust row is: there is lam >= 0 with
lam B - A(z) positive semidefinite. This is a semidefinite program in (z, lam). Under Slater its optimality
conditions give MM positive semidefinite with MM (lam B - A(z0)) = 0 and -d h/d z_i - n_i = <dA/dz_i, MM>.
lam = 0 would make psi(z0,.) <= 0 everywhere. So lam > 0. Let W = lam B - A(z0), positive semidefinite. Its upper
left block is lam P - Q(z0)/2 with P positive definite. If x is in the span of the eigenvectors of Q(z0) with
nonpositive eigenvalues and W_uu x = 0, then lam x'Px = x'Q(z0)x/2 <= 0, so x = 0. Hence rank W >= rank W_uu >= p,
and the range of MM lies in the kernel of W, of dimension at most d + 1 - p. (d) from (c) and 4.3. []

Status.
- (a) **VERIFIED**: `out/q3_sets.txt` part 2. Row sum_i z_i(-m_i - v_i + (g_i/2) v_i^2) - t, z = (1-w, w),
  g = (0.3, 0.8), eps = 0.05. Best decision w* = 0.424377, t* = 1.246440 (grid of 181 weights and refinement).
  The quadratic part of U* has eigenvalues (0.0863, 0.1698), axes ratio 1.40 while the data are spherical, and
  P(v in U*) = 0.950000. The robust problem with U*, solved as a semidefinite program by the S-lemma (Clarabel),
  returns w and t with errors 2.6e-13 and 1.4e-12. One size (same program with the ball, rho = 1.791723):
  t0 = 1.248549, a loss of 0.17 %. Cross-check of the S-lemma program against a scan of the circle: 2.3e-12.
- (b) The limit construction E_delta: proof only, **NOT CHECKED** numerically. Exactness with a low-rank
  multiplier: **VERIFIED** in Example C1 (`scripts/q3d_parabola_ellipse.py`, `out/q3d_parabola_ellipse.txt`). At
  the best decision (q* = 0.260735, b* = 1.806884) the boundary average of v2^2 is 1.500000 = 2 gamma. Every ellipse
  (v1 - c1)^2/a1^2 + v2^2/a2^2 <= 1 that is tangent to the parabola at v2 = +-sqrt(1.5) lies inside U*
  (a1^2 = q*^2 a2^2 (a2^2 - 1.5), c1 = 1.611333 - a1^2/(q* a2^2), any a2 > 1.2247). For a2 = 1.5, 2, 3 the robust
  problem (S-lemma) returns b = 1.806884, q = 0.260735, the best decision, to 1e-5. For a2 = 2.77128 the center is
  the origin: **a centered ellipse with semi-axes (1.79627, 2.77128) is exact**, against the calibrated ball of
  radius 2.065538 with cost 1.663264 (best 1.611333). (This fourth value of a2 was added after the first run of
  the script.)
- (c) proof, and **VERIFIED** on four semidefinite programs (`scripts/q3c_rank.py`, `out/q3c_rank.txt`): Example C1
  (p = 1, rank 2, and the program reproduces the closed form of 2.4 to 1e-6), a product row over a ball and over a
  general ellipse (p = 1, rank 2 both), a concave row (p = 2, rank 1).
- (d) the concave example is 4.3. **GAP: I have no explicit counterexample with an INDEFINITE Q** (a product row) in
  which no ellipsoid reaches the optimum. In R^2 an ellipse inside the region between the two branches of a
  hyperbola can touch each branch once, so it carries two scenarios, and whether these suffice depends on how many
  directions of the decision the row can tell apart. Counting parameters suggests that two scenarios suffice when
  few coefficients depend on the decision and fail when five or more independent coefficients do. Not proved, not
  tested.
- General rows convex in u (not quadratic): U* is a convex body of the shape of the row. An ellipsoid is in the
  family {S(theta)} only for quadratic rows. NOT CHECKED beyond this remark and the max-of-affine case below.

### 4.5 (c) Maximum of K affine pieces (`scripts/q3b_pieces.py`, `out/q3b_pieces.txt`)

- U* is a polyhedron with one face per piece. K halfspaces, or the K critical scenarios u_k^crit (the mean of the
  data on face k of U*), are enough in the convex case (Theorem N4(b) with the weights of Lemma lem:gradV).
- **An ellipsoid with free center and shape touches each face at one point.** It reproduces z* if it touches face
  k at u_k^crit for every priced piece. Write s_j(u) for the slack of piece j at u, and g_k for the slack of piece k
  at the center c of the ellipsoid {c + P^{1/2} xi, |xi| <= 1}. Touching face k at u_k means P d_k = g_k (u_k - c).
  A symmetric P with these values exists iff g_k s_j(u_k) = g_j s_k(u_j) for all pairs, and it must be positive
  definite on the span of the d_k.
- **K = 2: such an ellipsoid always exists** (d >= 2, the two normals independent, s_1(u_2) > 0, s_2(u_1) > 0).
  Take the center with slacks g = tau (gamma, 1), gamma = s_1(u_2)/s_2(u_1), any tau > s_2(u_1)/2, and
  P = Y M^{-1} Y' plus any multiple of the projector on the complement of the span of d_1, d_2, with
  Y = [g_1(u_1 - c), g_2(u_2 - c)], M = [d_1, d_2]'Y. M is symmetric by the choice of gamma, and its determinant is
  b(2a - b) with a = tau^2 gamma, b = tau s_1(u_2) > 0, positive iff tau > s_2(u_1)/2. **VERIFIED**: proof above
  and numerics. Two pieces whose coefficients are affine in w, best decision w* = 0.406878, t* = 0.879015. For
  tau = 0.6, 1, 2, 5 times s_2(u_1) the matrix P is symmetric positive definite, the ellipse touches both faces at
  the critical scenarios (error below 5e-16), and the robust second-order cone program returns
  w = 0.406878, t = 0.879015, with dual prices (0.4081, 0.5919) equal to the risk weights of the two pieces. The
  four ellipses have different centers and sizes. One size (centered ball) gives 0.884078, a loss of 0.57 %.
- **K >= 3: a cyclic condition.** For three faces the pair conditions force
  s_1(u_2) s_2(u_3) s_3(u_1) = s_2(u_1) s_3(u_2) s_1(u_3). It does not involve the ellipsoid. For a triangle and normal
  data the two sides are 13.8167 and 14.3549 at the three critical scenarios (same output). So **no ellipsoid
  touches the three faces at the three critical scenarios.** An ellipsoid can then reproduce z* only with other
  contact points that happen to give the same weighted gradient. **GAP: no full characterization for K >= 3**, and no
  explicit decision problem with three pieces in which every ellipsoid loses.

### 4.6 Summary for Question 3

| rows | U* | smallest exact family | ellipsoid with free center and shape |
|---|---|---|---|
| linear in u | polyhedron | one scenario (or size) per row | exact for <= 2 priced rows, cyclic condition from 3 |
| one quadratic row, Q(z*) > 0 | ellipsoid | U* itself | **exact** (it is U*) |
| one quadratic row, Q(z*) >= 0 singular | convex, unbounded | U*, or <= n scenarios | in the limit; exact if a low-rank multiplier exists (Example C1: exact, even with the true center) |
| concave in u | complement of a convex set | <= n halfspaces or scenarios | acts as ONE scenario; in general **not exact** |
| quadratic, indefinite (products) | not convex | U*, or <= n scenarios | multiplier of rank <= d+1-p; open |
| max of K affine pieces | polyhedron, K faces | K halfspaces or scenarios | exact for K = 2, cyclic condition for K >= 3 |

"Exact" for scenario sets means that z* is a robust solution (convex case). Ties can break the target (4.2).

---

## 5. Question 4. Small nonlinearity

Row psi_eta(z,v) = d(z)'v + e(z) + (eta/2) v'Q(z)v in whitened coordinates, v standard normal, one context, target
in the context. sigma = |d|, n = d/sigma, slack s = -e/sigma, Q_nn = n'Qn, and

    chi(z) = [ trace Q(z) - n(z)'Q(z)n(z) ] / sigma(z).

eta*chi is the sum of the principal curvatures of the boundary of the safe set at the worst-case point (the trace of
its second fundamental form), counted positive when the safe set is locally convex.

### 5.1 Expansion (derivation)

- Safe radius: e + r sigma + (eta/2) r^2 Q_nn = 0 at first order, so r(z) = s - (eta/(2 sigma)) s^2 Q_nn + O(eta^2).
- Violation: V = P(w > s - (eta/(2 sigma)) v'Qv) with w = n'v, so
  V(z) = T(s) + phi(s) (eta/(2 sigma)) E[v'Qv | w = s] + O(eta^2), and E[v'Qv | w = s] = s^2 Q_nn + trace Q - Q_nn. Hence

      V(z) = T( r(z) - (eta/2) chi(z) ) + O(eta^2).

  **The curvature in the worst-case direction, Q_nn, enters the ball and the probability in the same way and
  cancels. Only the curvature along the boundary, chi, separates them.** In the language of reliability this is the
  first-order form of Breitung's correction. (For an elliptical law replace chi by c_2(r) chi, with c_2(r) the
  conditional variance of a coordinate orthogonal to the row given that the row variable equals r. Not checked.)
- So the chance constraint is r(z) >= t_eps + (eta/2) chi(z), and one size is r(z) >= rho. Calibration gives
  rho = t_eps + (eta/2) chi(z0) + O(eta^2). The two constraint functions differ by (eta/2)(chi(z) - chi(z0)), which
  **vanishes at z0**. Its gradient there is (eta/2) grad chi(z0).

**Theorem N6 (formal).** Let the problem with eta = 0 (a linear row, size t_eps) have a unique solution zbar with
d(zbar) != 0, independent active gradients, strict complementarity, and a Lagrangian Hessian H that is positive
definite on the tangent space T of the active constraints (the row and the active certain constraints). Let g > 0
be the price of one more unit of size (the dual price of the row times its spread, the g_l of the draft). Then

    gap(eta) = cost of the calibrated size - best cost = (eta^2 / 8) * g^2 * grad_T chi(zbar)' H_T^{-1} grad_T chi(zbar) + O(eta^3),

where grad_T is the gradient projected on T and H_T the Hessian restricted to T.
- (i) The gap is of order **eta squared**. It vanishes at this order iff chi does not change along T at zbar.
- (ii) **Vertex.** If T = {0} (as many active constraints as decisions), the gap is exactly 0 for small eta: both
  problems put the decision on the same curve of active certain constraints, and calibration puts both on the same
  level set V = eps.
- (iii) **Flat.** If the problem with eta = 0 has a set F of solutions, one size selects on F the minimizer of the
  curvature in the worst-case direction kn(z) = t_eps^2 Q_nn/sigma, the best decision selects the minimizer of
  kn + chi, and gap(eta) = eta (g/2) [ (kn + chi)(z1) - min_F (kn + chi) ] + o(eta), of order **eta**.

*Derivation.* In radius units the two problems are min h subject to r(z) + eta p_i(z) >= const with
p_2 - p_1 = -(1/2)(chi(z) - chi(z0)). Differentiating the two optimality systems in eta gives
H dz + (multiplier terms) + g grad(p_1 - p_2) = 0 on T, so z_one - z_best = -(eta g/2) H_T^{-1} grad_T chi + O(eta^2).
The one-size decision is feasible for the chance constraint with equality, so the gap is
(1/2)(z_one - z_best)'H(z_one - z_best) + o(eta^2). (iii) is the first-order sensitivity of the optimal value on a
solution set. **Status: formal expansion. GAP: the uniform bound on the O(eta^2) remainder of V and of its first two
derivatives in z is not proved.**

What it depends on. Not on the curvature of the ellipsoid at leading order. The ellipsoid's curvature 1/rho enters
at the next order, through the ratio rho * (curvature of the boundary): the exact asymptotic factor is
Breitung's product over the principal curvatures of (1 - rho kappa_i)^{-1/2} (from memory), and the expansion
breaks down when the boundary is as curved as the ball (rho kappa_i = 1), which is where the worst-case point stops
being unique. Numbers for Example C (b = 1.645, kappa = q): exact ratio V/T(b) = 1.187, 1.444, 1.765 for q = 0.15,
0.30, 0.45; first order 1.155, 1.309, 1.464; Breitung 1.152, 1.405, 1.962 (`out/q1_examples.txt`).

### 5.2 Numerical check (`scripts/q4_expansion.py`, `out/q4_expansion.txt`; follow-up `scripts/q4b_small_eta.py`, `out/q4b_small_eta.txt`)

Two positions with loadings S, d(w) = -S'(1-w, w), e(w) = -m'(1-w, w), promise t, eps = 0.05, v in R^2. Exact
violation by one-dimensional quadrature, both problems solved by nested root finding to about 1e-12.
Case (a): Q fixed. Case (b): Q(w) = (1-w) Q1 + w Q2. Here T is one-dimensional and the formula reads
COEF = sigma(w0)^2 chi'(w0)^2 / (8 F0''(w0)), F0 = e + t_eps sigma.

**The first run did not meet the criterion that I had fixed.** Criterion: gap/(COEF eta^2) within 5 % of 1 at
eta = 0.025 and 0.0125, (rho - t_eps)/eta within 2 % of chi/2 at eta = 0.0125, flat case within 2 %.
Result: case (a) gap ratio 1.044 and 1.022 (met), size shift off by 2.7 % (**not met**); case (b) gap ratio 1.449
and 1.215 (**not met**); flat case off by 2.8 % (**not met**); vertex case gap below 1e-15 (met). In all sequences
the error halves when eta is halved, so the limits looked right and my tolerances at eta = 0.0125 were too tight
for a first-order convergence. I did not change the criterion of that run.

Follow-up, written after seeing the first output, with its own criterion fixed before it ran (Richardson
extrapolation of the last two values within 1 % of the prediction, and the error shrinking by a factor between 1.6
and 2.4 at each of the last three halvings), eta from 0.0125 down to 0.00039:

| quantity | values for eta = 0.0125 .. 0.00039 (prediction = 1) | extrapolated | met |
|---|---|---|---|
| (a) gap/(COEF eta^2), COEF = 2.562e-2 | 1.0225, 1.0114, 1.0057, 1.0029, 1.0014, 1.0004 | 0.9993 | **no**: last error ratio 3.8 |
| (a) (rho - t_eps)/(eta chi/2) | 0.9729, 0.9862, 0.9931, 0.9965, 0.9983, 0.9991 | 1.0000 | yes |
| (b) gap/(COEF eta^2), COEF = 4.284e-3 | 1.2150, 1.1050, 1.0519, 1.0258, 1.0125, 1.0065 | 1.0005 | yes |
| (b) (rho - t_eps)/(eta chi/2) | 0.9963, 0.9981, 0.9991, 0.9995, 0.9998, 0.9999 | 1.0000 | yes |
| flat: gap/(eta LIMIT), LIMIT = 0.134933 | 1.0276, 1.0137, 1.0068, 1.0034, 1.0017, 1.0009 | 1.0000 | yes |

The one miss: in case (a) at eta = 0.00039 the gap is 3.9e-9 and the promises are accurate to about 1e-12, so the
ratio is accurate to about 3e-4, which is the size of the remaining deviation. **Tag: Theorem N6 (i), the size
shift, (ii) and (iii) VERIFIED numerically in the limit in these cases, with the two misses above stated.** The
check is post-hoc in the sense that the range of eta was extended after the first output.

Flat case of the script: row v1 + (eta/2)(w^2 v1^2 + (w-1)^2 v2^2) <= t. One size sees only w^2 and picks w = 0.
The best decision minimizes t_eps^2 w^2 + (w-1)^2, w = 1/(1 + t_eps^2) = 0.270. Predicted gap/eta = 1/(2(1 + t_eps^2)).

---

## 6. Question 5. What survives of Section 6 for nonlinear rows

| Statement | For rows nonlinear in u | Why / what changes / counterexample |
|---|---|---|
| U* construction (Section 6.1) | **holds unchanged** | 4.1. No linearity used. U* may be nonconvex and unbounded. |
| thm:price (one price of risk) | **holds unchanged** | The proof uses only h_x, V_x and Assumption ass:rules. V_x(z) = P(max_l psi_l > 0) is lower semicontinuous in z whenever the rows are continuous in z (Fatou). NOT re-refereed here. |
| thm:test (a), (b) | **hold unchanged** | They are stated for generic differentiable h_x and V_x. |
| eq:gradV | **holds with a change** | Replace grad_z psi_l(z0, u_l^crit) by the boundary average abar_l = E[grad_z psi_l(z0,u) given row l at its limit and the others hold], weight omega_l = density of row l at its limit times the probability that the others hold. Lemma N0. A single critical scenario exists only if grad_z psi_l is affine in u. If the row is linear in features g(u) (monomials for a quadratic row), abar_l is the gradient at the conditional mean of the features, which is not a scenario. |
| eq:kktrobust | **holds with a change** | The worst-case point need not be unique. Replace it by a probability measure on the worst-case set (Theorem N1 (A2)). |
| thm:test (c), four sources | **identity holds with these two changes** | The fourth source, "the set looks at the wrong scenarios", is present with ONE row and elliptical data. For linear rows, elliptical data and the total risk it vanishes. This is the new source of this report. |
| prop:one (one row: one size optimal) | **FAILS** | Examples A (4.72 %), C1 (3.12 %), C2 (3.39 %), B (0.41 %). Holds for the structures of Section 3. |
| prop:reduction (protection vectors are enough) | **FAILS, both directions** | `out/q5_survives.txt` (5a). "If": the row v1 + 0.2 v2^2 <= 1.6449 is feasible for the size 1.6449 with T = 0.05, but its risk is 0.08261. "Only if": a concave row whose failure set is a disk of radius 0.1 around (0.5, 0) has risk 0.00440, but safe radius 0.4 with T(0.4) = 0.3446. The risk of a nonlinear row is not a function of its size. |
| thm:shares, formula for omega_l, u_l^crit | **FAILS** | It uses that the standardized row has a fixed law. |
| thm:shares (a): q = pi implies the test | **FAILS** | With one row q = pi = 1 trivially, and the test fails in Examples A, B, C. |
| thm:shares (b) | **no analogue** | The right comparison is Theorem N1: price measure on the worst-case points against risk measure on the boundary. For small eta the sizes survive with the correction r_l - (eta/2) chi_l (Section 5). |
| prop:theil (one uncertain cost, average target) | **hypothesis fails, statement survives with a change** | A cost nonlinear in u is not mean plus spread times a fixed error. But the proof only moves the promise at fixed decisions, and in the promise the row is of right-hand-side type. Changed statement in 7.6. New feature: at one size the contexts already have unequal violations. `out/q5_survives.txt` (5c): two contexts, costs v1 and v1 + 0.25 v2^2, one size rho = 1.844331 gives violations 0.032567 and 0.067433. Bound 0.013595 <= gain of the constructed promises 0.016182 <= best reallocation 0.016756 (0.9 % of the promise). Criterion met. |
| prop:avg (the average cost counts) | **FAILS as stated, the message survives** | The lowest promise of a decision is the (1-eps)-quantile of its cost, not mean + rho * spread. The best decision minimizes quantile + theta * mean. It is not the decision of the size rho/(1+theta): Example B with theta = 1 (`out/q5_survives.txt` (5d)): goal 0.768830 for one size, 0.813413 for the recipe of prop:avg, 0.767406 for the best decision. |
| Lemma lem:gradV | **is the max-of-affine case** | It is the gradient of ONE row that is a maximum of affine pieces (3.5). For smooth nonlinear rows use Lemma N0. |

---

## 7. Question 6. Tractability (brief; citations from memory unless marked)

A paper result is useful only where the robust problem over the ellipsoid can be solved.

- **Concave in u: computable.** sup over U of psi(z,.) = min over w of [support function of U at w minus the
  concave conjugate of psi(z,.) at w] (Fenchel duality). Over the ellipsoid the support function is
  ubar'w + rho |Sigma^{1/2} w|. The result is jointly convex in (z, w) if psi is convex in z. Ben-Tal, den Hertog,
  Vial, "Deriving robust counterparts of nonlinear uncertain inequalities", Math. Program. 149 (2015) 265-299
  (record confirmed by web search, content from memory). Examples: minimum of affine pieces, logarithm, concave
  quadratic.
- **One quadratic row over one ellipsoid: computable for ANY Q, also indefinite.** S-lemma: psi(z,u) <= 0 on the
  ellipsoid iff lam B - A(z) is positive semidefinite for some lam >= 0. A semidefinite program if Q, d, e are affine
  in z. Polik and Terlaky, "A survey of the S-lemma", SIAM Review 49 (2007) 371-418 (record confirmed, content from
  memory); Ben-Tal and Nemirovski 1998, "Robust convex optimization" (from memory). Used and cross-checked here
  (`q3_sets.py` part 2, `q3c_rank.py`). This covers products of two uncertain factors and norm rows with the 2-norm
  (by a Schur complement). It fails for an intersection of two ellipsoids and for products of three factors.
- **Maximum of affine pieces: computable**, one second-order cone row per piece. A sum of m maxima needs K^m rows.
  1-norm rows ||A u||_1 have 2^m pieces, and their worst case over an ellipsoid is hard in general.
- **General convex in u: not computable in general.** The worst case maximizes a convex function over a convex
  set. Already a convex quadratic over a box, or the 1-norm over an ellipsoid, is NP-hard (from memory).
- Consequence for the paper: the new source of gain (Theorem N1) can be exhibited and computed for (1) one quadratic
  row or a product, by semidefinite programming, (2) concave rows, (3) maxima of few pieces. These are the cases
  in which the experiments of the numeric member can have a known best answer.

---

## 8. Proposed statements for the paper (do not edit the draft; wording follows the rules of the paper: US spelling, no colons or semicolons in prose)

Proposed place: a new subsection "Rows That Are Not Linear in the Data" after `sec:conseq`.

### 8.1 Changes to existing sentences

- Section 6.4, first paragraph, sentence "Decision focus therefore needs several uncertain rows, or a target on
  average over contexts, or a weight on the average cost."
  New: "Decision focus therefore needs several uncertain rows, or a target on average over contexts, or a weight
  on the average cost, or a row that is not linear in the data."
- After Theorem thm:test, sentence "The fourth exists only when the data multiply the decision."
  Add: "For rows that are linear in the data, elliptical data and the total risk it vanishes
  (Theorem~\ref{thm:shares}). For a row that is not linear in the data it is present with a single row, because
  the ellipsoid prices the row at its nearest failure point while the risk reacts to the whole boundary of the
  failures."
- Section 6.1, sentence "A constraint that is a maximum of pieces, each linear in the data, is covered as well,
  with one row for each piece."
  Add: "For the joint violation nothing is lost, since the worst case of a maximum is the maximum of the worst
  cases and the violation of the constraint is the joint violation of its pieces. Under the total risk the pieces
  share the data and their failures overlap, so the total risk overstates the violation. In a constraint with two
  pieces this costs up to $19\%$ of the size at a target of $5\%$."
- Proposition prop:reduction and Theorem thm:shares: add "Let the rows be linear in the data" to the hypotheses if
  the setting of the section is widened. They are false otherwise (Section 6 of this report).

### 8.2 Lemma (gradient of the violation, one nonlinear row)

"\begin{lemma}\label{lem:gradNL} Let $u$ have a density $\phi$, let $\psi$ be continuous, and let
$M=\{u\mid\psi(z_0,u)=0\}$ be compact. Let $\psi$ be continuously differentiable near $\{z_0\}\times M$ with
$\nabla_u\psi(z_0,u)\ne0$ on $M$, let $\phi$ be bounded near $M$ and continuous at almost every point of $M$, and
let $|\psi(z_0,\cdot)|$ be bounded away from zero and $\psi(z,\cdot)\to\psi(z_0,\cdot)$ uniformly outside a
neighborhood of $M$. Then $V(z)=\Prob(\psi(z,u)>0)$ is differentiable at $z_0$ and
\[\nabla V(z_0)=\int_M\nabla_z\psi(z_0,u)\,\frac{\phi(u)}{\|\nabla_u\psi(z_0,u)\|}\,dS(u)=\omega\,\bar a,\]
where $\omega$ is the density of $\psi(z_0,u)$ at zero and $\bar a$ is the mean of $\nabla_z\psi(z_0,u)$ given
that the row is at its limit.\end{lemma}"
Cite Uryasev (1994, 1995) and van Ackooij and Henrion (2014) for the general case after checking the sources.

### 8.3 Theorem (one nonlinear row)

"\begin{theorem}[One row that is not linear in the data]\label{thm:oneNL} Let there be one uncertain row and a
target in every context. Let $z_0$ be the decision of the calibrated size, let the violation have the gradient
$\omega\,\bar a$ of Lemma~\ref{lem:gradNL} at $z_0$ with $\omega>0$, and let the robust problem have a dual price
$y\ge0$ and a probability measure $\mu$ on its worst-case points with
$-\nabla h_x(z_0)=y\,a^{\mathrm{wc}}+n$, where $a^{\mathrm{wc}}=\int\nabla_z\psi(z_0,u)\,\mu(du)$ and $n\in N_x$.
Then for every $\kappa$
\[-\nabla h_x(z_0)-\kappa\nabla V_x(z_0)=n+(y-\kappa\omega)\,a^{\mathrm{wc}}+\kappa\omega\,(a^{\mathrm{wc}}-\bar a).\]
If the row is linear in the data and the data are elliptical, then $\bar a=a^{\mathrm{wc}}$. If $y>0$, $N_x$ is a
linear subspace, and $a^{\mathrm{wc}}$ and $\bar a$ are linearly independent modulo $N_x$, then under the
assumptions of Theorem~\ref{thm:test}(b) the calibrated size is not optimal.\end{theorem}"

Suggested text after it: "The set of one size prices the row at the points of the ellipsoid where the row is
largest. The risk reacts to all data at which the row is exactly at its limit, in proportion to their density. For
a row that is linear in elliptical data the two agree. Otherwise the decision changes the shape of the set of
harmless data and not only its distance from the center, and a single uncertain row is enough for a gain."

### 8.4 Proposition (when one size is still optimal)

"\begin{proposition}\label{prop:reduceNL} Let there be one uncertain row and a target in every context, with any
cost and any set $Z$. One calibrated size has the feasible region of the chance-constrained problem in each of the
following cases.
(a) $\psi(z,u)=\varphi(d(z)^\top u+e(z),z)$ with $\varphi$ nondecreasing and left-continuous in its first argument,
elliptical data and $\sigma(z)>0$.
(b) $\psi(z,u)=G(z,r(u))$ with a continuous statistic $r$ that does not depend on the decision and $G$ nondecreasing
and left-continuous in $r$, for any law of the data, provided that $r$ at the center of the ellipsoid is at most
the $(1-\varepsilon)$-quantile of $r(u)$.
In case (b) the ellipsoid may have any shape. If the proviso fails, every size is more conservative than the
target requires.\end{proposition}"

Suggested text: "In case (b) the best set is a sublevel set of the statistic. The calibrated ellipsoid is not this
set and covers less than $1-\varepsilon$ of the data, but it has the same largest value of the statistic, which is
all that the decision sees."

### 8.5 Proposition (what a set must contain) and the quadratic row

"\begin{proposition}\label{prop:contactNL} Let $h_x$, $Z(x)$ and the rows be convex in $z$, let $z^\star$ be a
decision and $U$ a compact subset of $U^\star$. If there is a nonnegative measure $m$ on the points of $U$ at which
a row of $z^\star$ is at its limit with $-\nabla h_x(z^\star)-\int\nabla_z\psi_l(z^\star,u)\,m(dl,du)\in N_x$, then
$z^\star$ is a robust decision for $U$.\end{proposition}"

"\begin{proposition}[One quadratic row]\label{prop:quadNL} Let $\psi(z,u)=\tfrac12u^\top Q(z)u+d(z)^\top u+e(z)$ and
let $z^\star$ be a best decision. If $Q(z^\star)$ is positive definite, $U^\star$ is the ellipsoid with center
$-Q(z^\star)^{-1}d(z^\star)$ and shape $Q(z^\star)^{-1}$, and every robust decision for it is a best decision. If
$Q$, $d$ and $e$ are affine in $z$ and $Q(z_0)$ has $p$ nonpositive eigenvalues at the robust decision $z_0$ of an
ellipsoid, the dual prices of that ellipsoid form a moment matrix of rank at most $d+1-p$. In particular every
ellipsoid acts on a row that is concave in the data like a single scenario.\end{proposition}"

Suggested text: "For a quadratic row that is convex in the data the best ellipsoid therefore has the shape of the
row at the best decision and not the shape of the data. For a row that is concave in the data no convex set
reaches the best decision in general."

### 8.6 Changed form of Proposition prop:theil

"Let the cost be the only uncertain row, let $T_x$ be the tail of the cost $f(z_0(x),u,x)$ at the one-size decision,
let $p(x)=T_x(t_0(x))$ be its violation at the one-size promise $t_0(x)$, and let $-\log T_x$ be convex and
differentiable at $t_0(x)$ with derivative $\lambda(x)>0$. Let $w(x)=1/\lambda(x)$, $W=\E\,w$, $q=w/W$ and
$\pi=p/\varepsilon$. If $\varepsilon\,q(x)\le\bar v$, some rule that meets the target on average has an average
promise below that of one size by at least $W\,\E[q\log(q/\pi)]$."
Proof: promise $t(x)$ with $T_x(t(x))=\varepsilon q(x)$, and convexity of $-\log T_x$ gives
$t_0-t\ge\lambda^{-1}\log(\varepsilon q/p)$. For a cost $\bar f+\sigma\xi$ this is prop:theil, since then
$\lambda(x)$ is the hazard of $\xi$ divided by $\sigma_0(x)$ and $\pi=1$. VERIFIED in one example (5c).

### 8.7 Proposition (small nonlinearity), only if the formal status is acceptable

"Let $\psi=d(z)^\top v+e(z)+\tfrac\eta2v^\top Q(z)v$ with normal data in standardized form, and let
$\chi(z)=(\operatorname{tr}Q(z)-n(z)^\top Q(z)n(z))/\sigma(z)$ with $n=d/\sigma$. Then the violation of a decision with
safe radius $r$ is $T(r-\tfrac\eta2\chi(z))$ up to terms of order $\eta^2$, the calibrated size is
$t_\varepsilon+\tfrac\eta2\chi(z_0)$, and if the problem with $\eta=0$ has a unique solution that satisfies the
second-order sufficient condition, the loss of one size is
$\tfrac{\eta^2}{8}\,g^2\,\nabla_T\chi^\top H_T^{-1}\nabla_T\chi$ up to terms of order $\eta^3$." State it as a
formal expansion checked numerically unless the remainder is proved.

---

## 9. Citations: what was checked

| Source | Used for | Status |
|---|---|---|
| Uryasev 1994, J. Comput. Appl. Math. 56, 197-223 | gradient of a probability function, surface integral | record confirmed by web search (IIASA repository lists journal, volume, pages). **Statement from memory.** |
| Uryasev 1995, Ann. Oper. Res. 56, 287-311 | same | record confirmed (Springer). Statement from memory. |
| van Ackooij, Henrion 2014, SIAM J. Optim. | gradient for rows convex in normal data | title and journal confirmed, **volume and pages from memory**, statement from memory. |
| Breitung 1984, J. Eng. Mech. 110(3), 357-366 | curvature correction of the failure probability | record confirmed. Formula from memory (the search snippets were garbled). |
| Hasofer, Lind 1974, J. Eng. Mech. Div. 100(1), 111-121 | safe radius = reliability index | record confirmed. Content from memory. |
| Ben-Tal, den Hertog, Vial 2015, Math. Program. 149, 265-299 | robust counterpart of rows concave in u | record and abstract confirmed. Details from memory. |
| Polik, Terlaky 2007, SIAM Review 49(3), 371-418 | S-lemma | record confirmed. Statement from memory (standard). |
| Hettich, Kortanek 1993, SIAM Review 35 | first-order condition of semi-infinite programs (Theorem N4(a)) | **from memory, not searched.** |
| Hong 2009, Oper. Res. 57; Gourieroux, Laurent, Scaillet 2000 | gradient of a quantile | **from memory, not searched.** |
| Ben-Tal, Nemirovski 1998, Math. Oper. Res. 23 | robust quadratic rows over ellipsoids | **from memory, not searched.** |
| Danskin's theorem, Clarke 1983 | gradient of a worst case | from memory (standard). |

Web searches used generic titles and author names of published papers only. Nothing of this project was sent.

---

## 10. Scripts and outputs

| Script | Output | What |
|---|---|---|
| `scripts/nl_lib.py` | | exact violation and boundary integrals for rows that are quadratic in v1 for fixed v2 |
| `scripts/q1_gradient.py` | `out/q1_gradient.txt` | Lemma N0 on seven rows, and the singular row. ALL CHECKS PASS |
| `scripts/q1_examples.py` | `out/q1_examples.txt`, first run `out/q1_examples_run1_gamma05_k1.txt` | Examples A, C1, C2, B, table "same radius" |
| `scripts/q_mc_check.py` | `out/q_mc_check.txt` | Monte Carlo recount of 14 violations, all within 4 standard errors |
| `scripts/q2_scalar_stat.py` | `out/q2_scalar_stat.txt`, first run `out/q2_scalar_stat_run1_rho_grid.txt` | case (ii), six statistics. ALL CRITERIA MET (second run) |
| `scripts/q3_sets.py` | `out/q3_sets.txt` | concave counterexample, quadratic row and U* by the S-lemma, scenario sets, wedge. ALL CRITERIA MET |
| `scripts/q3b_pieces.py` | `out/q3b_pieces.txt` | two pieces: one size, sizes per piece, best, ellipses through the critical scenarios, three faces. ALL CRITERIA MET |
| `scripts/q3c_rank.py` | `out/q3c_rank.txt` | rank bound of Proposition N5(c). ALL CRITERIA MET |
| `scripts/q3d_parabola_ellipse.py` | `out/q3d_parabola_ellipse.txt` | Example C1: ellipses with free center and shape that return the best decision. ALL CRITERIA MET |
| `scripts/q4_expansion.py` | `out/q4_expansion.txt` | Theorem N6. SOME CRITERION NOT MET (see 5.2) |
| `scripts/q4b_small_eta.py` | `out/q4b_small_eta.txt` | follow-up with smaller eta. One of five criteria not met (numerical accuracy, see 5.2) |
| `scripts/q5_survives.py` | `out/q5_survives.txt` | prop:reduction, prop:theil changed, prop:avg. Criterion met |

The `.err` files hold only QUADPACK warnings about slow convergence at integrable end-point singularities.
`q1_gradient.py` was run twice (before and after a change of the normal-distribution routines in `nl_lib.py` for
speed). The output on disk is from the second run and equals the first to the digits shown.

Environment: `/home/iywang/.conda/envs/lropt_rev/bin/python`, cvxpy 1.6.5 with Clarabel, numpy 2.2.5, scipy 1.15.2.

---

## 11. What is open, and what I did not do

- **Lemma N0 for unbounded boundaries and for several rows**: local argument given, tail condition and
  intersections not written (GAP). Numerically fine in three unbounded examples and one three-piece example.
- **Theorem N4(a)** (necessity of a contact measure): cited from memory, not proved here (GAP).
- **Theorem N6**: formal expansion, remainder not bounded (GAP). Checked in two smooth cases, one vertex case and one
  flat case, all with normal data in R^2 and one free decision. Not checked: elliptical non-normal data, more
  decisions, several rows.
- **Indefinite quadratic rows (products)**: the rank bound is proved, but I have no explicit example in which every
  ellipsoid misses the optimum, and no proof that two scenarios always suffice in R^2 (GAP).
- **Maximum of three or more pieces**: only the necessary cyclic condition (GAP).
- **"Almost every cost" for one nonlinear row**: not attempted. Theorem N1 says that one size fails unless two
  vectors are parallel. In Example C1 the residual is nonzero at both values of gamma tried (0.5 and 0.75), which
  is no proof.
- **Rows nonlinear in the decision z** (the secondary part of the task). What I can say without new work:
  Lemma N0, Theorem N1 (a), (b), (c), Proposition N2, the reductions of Section 3 and the U* statement of 4.1 hold
  for any dependence on z, since they only use differentiability in z or nothing at all. In 3.1 and 3.2 the level
  c(z) may be any function of z. What needs convexity in z: the sufficiency part of Theorem N4 (rows convex in z),
  the semidefinite form and the rank bound of Proposition N5(c) (Q, d, e affine in z), the tractable robust
  counterparts of Section 7, and "a passed test proves optimality" in Theorem thm:test(a). With rows that are not
  convex in z a set smaller than U* can have z* as a stationary point without having it as a solution. No example
  was computed. NOT CHECKED beyond these remarks.
- The examples are in one or two data dimensions with one or two decisions. Sizes of the gain in realistic
  dimensions are the business of `nonlinear_numeric`. I did not read its work.
- Theorems thm:price and thm:test of the draft were used, not re-refereed.
- Every proof in this report is by an AI. The two with the most steps are Lemma N0 and Proposition N5(c).
