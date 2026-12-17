# Corrected statements and proofs: Theorems 2, 6, 3, 4 (and short repairs of 7(a), 8(b))

17 December 2026. Written by an AI referee. No person has checked it. Numbers refer to dfl_when/theory_when.md (Draft 4). "File" means that draft. External results are named where they are used, and Section 7 lists them.

# 1. Theorem 2

## 1.1 Setting

- Z = { z in R^n : d_j'z <= delta_j, j = 1..m }. An equality is two inequalities.
- Limits a_l'z + sigma_l xi_l <= b_l, l = 1..L, sigma_l > 0 fixed.
- xi has a positive log-concave density f on R^L. Any dependence is allowed, as long as the density exists. G is its joint cdf.
- s(z) = ( (b_l - a_l'z)/sigma_l )_l is the slack vector and V(z) = 1 - G(s(z)) the violation. F = { z : V(z) <= eps }, 0 < eps < 1.
- Sizes rho in [r0, infinity), r0 fixed (for example 0). LP(c, rho): minimize c'z over z in Z with a_l'z <= b_l - rho sigma_l for all l.
- **Calibrated size** rho(c): the smallest rho >= r0 at which LP(c, rho) has a solution with V <= eps. z0(c) is that solution. A limit is *tight* at z0 if a_l'z0 = b_l - rho(c) sigma_l. J is the set of certain constraints with d_j'z0 = delta_j.
- "Decision focus strictly helps" means: some protection vector s gives an LP decision with V <= eps and a cost below c'z0(c).
- A statement holds *for almost every cost* if the costs where it fails have Lebesgue measure zero in R^n.

## 1.2 Statement

**Theorem 2 (corrected).** Suppose some point of Z has V < eps. All of Z, a, b, sigma, f, eps, r0 are fixed. Only c varies.

(a) For almost every c the following holds. If rho(c) exists and **the normals { d_j : j in J } at z0(c) have rank at most n - 2,** then decision focus strictly helps. In particular this is so if z0(c) is a nondegenerate vertex and k >= 2 uncertain limits are tight.

(a') *The rank condition is generic.* Fix everything but b. For almost every b in R^L, every c, every solution z of LP(c, rho(c)) with V(z) = eps or rho(c) = r0: if two or more uncertain limits are tight at z, then rank { d_j : j in J } <= n - 2. So **for almost every (b, c), two tight uncertain limits are enough, without any nondegeneracy assumption.**

(b) Let z0 = z0(c) be a nondegenerate vertex with V(z0) = eps, rho(c) > r0, and exactly one tight uncertain limit, say limit 1. Let r_l = dG/ds_l at s(z0), which is positive, and v = sum_l r_l a_l / sigma_l. One size is optimal if and only if -c is in cone(v, d_j : j in J). If moreover rho(c) does not maximize the violation-free probability G along the line on which the n tight constraints stay tight, there is an open set of costs for which z0 is the calibrated decision and is optimal.

(c) If no uncertain limit is tight at z0(c), then z0(c) minimizes c'z over Z.

(d) *Fixed margins.* Let s be a fixed vector. For almost every c: if the solution z0 of "minimize c'z over Z, a_l'z <= b_l - s_l sigma_l" has V(z0) <= eps and rank { d_j : j in J } <= n - 2, then it is not optimal over F and Z. For almost every b the rank condition holds whenever two uncertain limits are tight. The same proof covers a family s(rho) with a smallest admissible size, if the rank condition is assumed.

**What changed.** (1) k and z0 depend on c, so the quantifier is spelled out. (2) The bold sentence "Any shape that ignores the cost" in the file omits nondegeneracy and is then false, see 1.5. (3) "Violation exactly eps" and "unique solution" are not needed in (a). (4) The open set in (b) needed an argument. (5) (a') is new.

## 1.3 Preliminaries

**(P1) G is continuously differentiable with dG/ds_l > 0.** log f is concave and finite on R^L, so f is continuous. Let f(x0) > 0. The set { f > f(x0)/e } is convex, has interior and finite volume, so it lies in a ball of some radius R - 1 about x0. For |x - x0| >= R concavity along the ray gives log f(x) <= log f(x0) - |x - x0|/R. So f(x) <= C exp(-|x|/R). Then dG/ds_l(s) = integral of f(s_l, x_{-l}) over { x_{-l} <= s_{-l} }, which is positive and, by dominated convergence, continuous in s.

**(P2) F is described by one convex differentiable function.** log G is concave (Prekopa). So h(z) = log(1 - eps) - log G(s(z)) is convex, finite and continuously differentiable on R^n, F = { h <= 0 }, and grad h(z) = v(z)/G(s(z)) with v(z) = sum_l (dG/ds_l) a_l / sigma_l.

**(P3) Generic costs.** Let M be the matrix of all rows a_l, d_j. Let N be the union of cone(M_S) over all sets S of at most n - 1 rows. N is a finite union of cones in proper subspaces, so it is null. Let -c be outside N, and let z solve LP(c, rho). By linear programming duality -c is a nonnegative combination of rows tight at z, and by Caratheodory of linearly independent ones. Since -c is not in N, there are exactly n of them, with positive coefficients. Call this set a basis B. Then z = z_B(rho), the unique point where the rows of B are tight, and z is the only solution: for any other solution z', every row of B is tight at z' because its multiplier is positive. z_B(rho) is affine in rho.

## 1.4 Proof

**(a) Step 1: finitely many decisions.** For a basis B (n linearly independent rows) let K_B = { rho >= r0 : z_B(rho) satisfies all constraints of size rho } and S_B = { rho in K_B : V(z_B(rho)) <= eps }. Both are closed and *neither depends on c*. Let -c be outside N with -c in the interior of cone(M_B). Then for every rho in K_B, z_B(rho) is the unique solution of LP(c, rho), because the multipliers are nonnegative and the point is feasible. So every rho in S_B is a size whose decision meets the target. Take the basis B of z0(c). Then rho(c) is in S_B, and no smaller element of S_B exists, since it would be a smaller admissible size. So rho(c) = min S_B and z0(c) = z_B(min S_B). Hence z0(c) lies in the finite set { z_B(min S_B) : B a basis with S_B nonempty }, which does not depend on c.

**Step 2: each decision is optimal only for a null set of costs.** Fix one point z0 of this set with rank { d_j : j in J } <= n - 2. Suppose it minimizes c'z over z in Z with h(z) <= 0. Some point of Z has h < 0 and the other constraints are affine, so multipliers exist (Rockafellar 1970, Theorem 28.2): -c = t grad h(z0) + sum_{j in J} mu_j d_j with t, mu_j >= 0, and t = 0 if V(z0) < eps. So -c lies in span( v(z0), d_j : j in J ), which has dimension at most 1 + (n - 2) = n - 1. This is a null set. Take the union over the finitely many z0 and N.

**Step 3: from a better decision to a better set.** For all other c there is z* in Z with V(z*) <= eps and c'z* < c'z0. Put s* = s(z*). z* is feasible for the LP with protection s*. If that LP has a solution z', then c'z' <= c'z* < c'z0 and s(z') >= s*, so V(z') <= eps. If it has no solution it is unbounded below, and then points of F and Z with arbitrarily low cost exist.

**Nondegenerate case.** The n tight rows are independent and k of them are uncertain, so rank = n - k <= n - 2. []

**(a')** Suppose limits 1 and 2 are tight at z and the rank of J is at least n - 1. There are finitely many choices of the pair and of J. Fix one.
- *Rank n.* z is one fixed point zbar. Then (b_1, b_2) = (a_1'zbar, a_2'zbar) + rho (sigma_1, sigma_2) lies on a line. Null in R^L (Fubini).
- *Rank n - 1.* z = zbar + t w with fixed zbar, w. Then (b_1, b_2) = const + t (a_1'w, a_2'w) + rho (sigma_1, sigma_2). If the two vectors are parallel, (b_1, b_2) lies on a line: null. Otherwise (t, rho) is an invertible affine function of (b_1, b_2). If rho = r0, (b_1, b_2) lies on a line: null. If V(z) = eps and L = 2, then G(rho, rho) = 1 - eps fixes rho: again a line. If V(z) = eps and L > 2, fix b_l for l not equal 3. Then z and rho are fixed and G(s(z)) is strictly increasing in b_3, so at most one b_3 is possible. Null by Fubini. []

(For -c outside N the case distinction "V = eps or rho(c) = r0" is complete. LP(c, rho) is solvable for every rho in [r0, rho(c)], because a smaller size enlarges the feasible set and the dual does not depend on rho. Its solution is unique by (P3), hence continuous in rho. If rho(c) > r0 and V(z0) < eps, a slightly smaller size would meet the target too.)

**(b)** The equivalence is Step 2 in both directions (for "if" see Rockafellar, Theorem 28.3). For the open set: write v = beta a_1 + sum_{j in J} gamma_j d_j, possible since { a_1, d_j } is a basis of R^n. Let z(rho) be the point where the n tight rows stay tight, with derivative w: a_1'w = -sigma_1 and d_j'w = 0. Since z0 is nondegenerate and rho(c) > r0, z(rho) is the decision for rho slightly below rho(c), so V(z(rho)) > eps there and the derivative of V at rho(c), which is v'w = -beta sigma_1, is at most 0. So beta >= 0. log G is concave along the line, so beta = 0 only if rho(c) maximizes G on the line, which is excluded. Hence beta > 0. Let O be the set of c' with -c' in the interior of cone(v, d_j) and in the interior of cone(a_1, d_j). O is open. It is not empty: v + M sum_j d_j = beta a_1 + sum_j (gamma_j + M) d_j is in both for large M. Let c' be in O.
1. z0 solves LP(c', rho(c)), and it is the unique minimizer of c''z over F and Z. (For z there, v'(z - z0) <= 0 and d_j'(z - z0) <= 0, and c''(z - z0) is minus a positive combination of these n independent quantities, so it is zero only for z = z0.)
2. *No smaller size meets the target for the cost c'.* Let rho' < rho(c) have a solution z' with V(z') <= eps. z0 is feasible at rho', so c''z' <= c''z0, and by 1. z' = z0. But at size rho' no uncertain limit is tight at z0. So -c' is in cone(d_j : j in J), which contains no interior point of cone(v, d_j). Contradiction.

So rho(c) is the calibrated size for c', z0 its decision, and it is optimal. []

**(c)** The multipliers of LP(c, rho(c)) sit on certain constraints only, so z0 is optimal over Z. []

**(d)** As (a), with the finite set { z_B : B } for the fixed right-hand side. For almost every b: as in (a'), two equations b_l = a_l'z + s_l sigma_l on a line (or at a point) put (b_1, b_2) on a line. []

## 1.5 Counterexamples at the edges (checks/thm2_edges.txt)

- **The bold sentence of the file.** Maximize z1 + c z2 with z1 + xi_1 <= 10, z2 + xi_2 <= 2.7, z2 <= 1, independent standard normal errors, eps = 10%. Fix the box with margins (1.5716, 1.7) before c is known. For every c > 0 both uncertain limits are tight. Yet this box is **optimal for every c >= 0.7992** (loss below 1e-13 at c = 0.8, 0.85, 1, 2, 5, 50). The set of bad costs is a half-line, not a null set. Reason: z2 <= 1 is tight too, so the rank is n - 1.
- **The calibrated size itself.** Replace 2.7 by 1 + 1.6322. Both uncertain limits and z2 <= 1 are tight at the calibrated size 1.6322. One size is optimal for every c >= 1. So nondegeneracy (or the rank condition) cannot be dropped from (a).
- **This is the case that matters in practice for designed sets.** A box built from the best margins for one cost c1 has *all* limits tight, and it stays optimal for a whole open set of costs around c1 whenever the best decision sits on n - 1 certain constraints.

## 1.6 Remarks

- **Log-concavity** is used only to turn "some point of Z has V < eps" into the multiplier rule. For any law with a continuously differentiable joint cdf, (a) holds if at each of the finitely many z0 some direction w has v'w < 0 and d_j'w <= 0 for j in J. A two-scale normal mixture gave no exception in 20,572 cost draws (law "mix").
- **Costs in a subspace E** (zero costs, epigraph variables). (a) holds for almost every c in E if E is contained neither in the span of any n - 1 rows nor in span(v(z0), d_j : j in J) for any of the finitely many z0. Nothing is guaranteed otherwise: the file's example (i).
- **No size.** The theorem gives no lower bound on the gain. In the random tests the smallest gain was 8e-7, and in 0.2 to 0.3% of the cost draws with k = 2 the unit vector -c was within 0.001 of the good cone (checks/thm2_random.txt).

# 2. Theorem 6

## 2.1 The class of problems

L >= 2, hazard lambda > 0, price shares q_l > 0 with sum 1, W > 0, a floor s_low and the prices g_l = W q_l lambda are known. Data: n independent copies of (xi_1, ..., xi_L), the L errors independent. **P(eps, eta, kappa)** is the set of laws with

- (E) some u_l > s_low with T_l(u_l) >= (1 + eta) eps q_l and T_l(s) = T_l(u_l) exp(-lambda (s - u_l)) for s >= u_l,
- (C) T_l continuous, strictly decreasing, and convex on [s_low, infinity),
- (K) KL(q || pi) <= kappa, with pi_l = T_l(rho)/eps and rho defined by sum_l T_l(rho) = eps.

A **rule** is a measurable function S = (S_1, ..., S_L) of the data and of an independent uniform variable, with S_l >= s_low, such that E sum_l T_l(S_l) <= eps **for every law in the class**. So randomized rules are allowed. A rule may give up on a limit only down to s_low. Without the floor the statement is false: protect limit 1 by -M with probability delta < eps and the others slightly more. The expected cost tends to minus infinity with M.

The best split has T_l(s*_l) = eps q_l. *Loss* = E sum_l g_l S_l - sum_l g_l s*_l. Put psi(y) = e^y - 1 - y, A = (L - 1)/(2 n eps).

## 2.2 Statement

**Theorem 6 (corrected).**

(a) *Full move.* Let k_l = (n + 1) eps q_l be whole numbers and let S_l be the k_l-th largest of the n errors of limit l, or s_low if that is larger. Uniformly over the class, for fixed L, q, eta, as n eps grows,

    loss  <=  W [ sum_l q_l h(k_l) - h(n + 1) ] + O( exp(-c(eta) n eps) )  =  W [ A + 1/(2 n eps) ] (1 + o(1)),      h(k) = log k - digamma(k),

with equality, and no error term, if the tails are exponential everywhere the rule can choose.

(b) *Any partial move.* Let KL = KL(q || pi) be of order 1/(n eps). Let s_l be the learned protection, rho_hat the calibrated one size and S_l = rho_hat + a (s_l - rho_hat) - t with a fixed a in [0, 1] and t restoring the expected total risk eps. To first order

    loss  =  W [ (1 - a)^2 KL + a^2 A + 1/(2 n eps) ].

So the move a beats one size **if and only if KL > A a/(2 - a)**. For the full move this is KL > A. For half a move it is KL > A/3. The best move is a = KL/(KL + A). It has loss W [ KL A/(KL + A) + 1/(2 n eps) ] and gains W KL^2/(KL + A) over one size, **for every KL > 0**.

(c) *Adaptive move.* For L >= 4 the data-driven a = max{0, 1 - (L - 3)/(n eps D)} has loss at most W min{ A, KL + 1/(n eps) } + W/(2 n eps) to first order.

(d) *Lower bound.* Let eps -> 0 and n eps -> infinity, with L, q, lambda, s_low and eta > 0 fixed and any kappa = kappa_n >= 0. Then for every rule sequence

    liminf  [ worst loss over P(eps, eta, kappa) ]  /  ( W [ 0.8 kappa A / ((1 + eta) kappa + A) + 1/(2 (1 + eta) n eps) ] )   >=  1.

For small eta this is the bound of the file. Since kappa A/(kappa + A) >= min{kappa, A}/2, the better of one size and the full move, with kappa known, is within a factor 2.5 (1 + eta) of the best possible worst case.

**What changed.** (1) The bold sentence "decision focus pays if and only if KL > A" is wrong for decision focus as defined in Section 0 of the file (any set, any training). It holds for the full move only. (2) The class and the order of limits are fixed. kappa need not tend to 0. (3) The floor is part of the class. (4) The proof of (d) below is complete and uses one external fact about a one-dimensional problem.

## 2.3 Proof of (a), (b), (c)

(a) T_l(xi) is uniform, so the true tail probability p_l of the k_l-th largest error is Beta(k_l, n + 1 - k_l), with mean k_l/(n + 1) = eps q_l and E log p_l = digamma(k_l) - digamma(n + 1). The mean gives the expected total risk eps. The floor only lowers it. On { p_l <= T_l(u_l) }, g_l (S_l - s*_l) = W q_l log(eps q_l / p_l). On the complement S_l <= u_l, so g_l (S_l - s*_l) <= W q_l log(eps q_l/T_l(u_l)) = W q_l [ log(eps q_l/p_l) + log(p_l/T_l(u_l)) ]. So the loss is at most the formula plus W sum_l q_l E[ log(p_l/T_l(u_l)) ]_+. Since T_l(u_l) >= (1 + eta) E p_l and p_l/E p_l is close to a Gamma(k_l)/k_l variable, this is O(exp(-c n eps)). Finally 1/(2k) < h(k) < 1/(2k) + 1/(12 k^2) and sum_l q_l/(2 k_l) = L/(2 (n + 1) eps).

(b) Let D_l be the log of (true risk of limit l)/(eps q_l). If the total risk is eps on average, loss = W E sum_l q_l psi(D_l) (Section 2.4, Step 1, with equality), to first order (W/2) E sum_l q_l D_l^2. The log risks of the learned split are D_l = zeta_l, independent with variance 1/(n eps q_l). Those of one size are theta_l + (sum_j q_j zeta_j), where theta_l = log(pi_l/q_l) up to a common constant: the pooled count has relative error sum_j q_j zeta_j. Since all hazards are equal, log risk is affine in the protection, so the move a gives D_l = a (zeta_l - zbar) + (1 - a) (theta_l - thetabar) + zbar + common shift, with bars for q-weighted means. Now E sum_l q_l (zeta_l - zbar)^2 = (L - 1)/(n eps), E zbar^2 = 1/(n eps), zbar is independent of the differences, and sum_l q_l (theta_l - thetabar)^2 = 2 KL to leading order. This gives the formula. (1 - a)^2 KL + a^2 A < KL is a A < (2 - a) KL. Minimize over a for the rest. []

(c) As in the file: in the coordinates sqrt(n eps q_l) D_l, restricted to the L - 1 directions orthogonal to (sqrt(q_l)), the differences are a normal vector with unit variances and squared mean length delta = 2 n eps KL. The move is the positive-part James-Stein estimator with d = L - 1 >= 3. Its risk is at most d - (d - 2)^2 E[1/|X|^2] <= d - (d - 2)^2/(d - 2 + delta) <= min{ d, 2 + delta }, by Jensen applied to 1/|X|^2 as a Poisson mixture. The expected losses converge because a is in [0, 1], so the squared error of the mix is at most twice the sum of the squared errors of its two parts, which are uniformly integrable. *As a usable rule, t must be the first-order expression in the file, which depends on the data only.* I did not re-derive that expression. A simulation supports it when KL is of order 1/(n eps): the remaining error in the expected total risk is at most 0.035/(n eps) for L = 4, 6 and a shift of up to two standard units, 0.29 and 0.17 for L = 10 and two units at 240 and 960 violations, and up to 0.9/(n eps) at five units, where KL is no longer small (checks/thm6_mix_t.txt).

## 2.4 Proof of (d)

**Step 1. Price out the target.** For a law in the class let l_l(s) = g_l (s - s*_l) + (W/eps) (T_l(s) - eps q_l). For every rule E sum_l T_l(S_l) <= eps = sum_l eps q_l, so

    loss >= E sum_l l_l(S_l).

l_l is convex on [s_low, infinity). Its derivative at s*_l is g_l - (W/eps) lambda eps q_l = 0. So l_l >= 0 = l_l(s*_l), and l_l is decreasing on [s_low, s*_l]. For s >= u_l put D = -lambda (s - s*_l). Then T_l(s) = eps q_l e^D and l_l(s) = W q_l psi(D).

**Step 2. A hard family.** Fix r > 0 and u = s_low + 1. For theta in R^L with |theta_l| <= r let limit l have

    T_l(u) = (1 + eta) e^r eps q_l e^{theta_l},    hazard lambda above u,    conditional density f_0 below u,

with f_0 fixed and positive, nonincreasing on [s_low, u), and f_0(u-) > 0. For small eps this law is in the class: (E) holds since e^{r + theta_l} >= 1. (C) holds on [s_low, u) since the density there, (1 - T_l(u)) f_0, is nonincreasing, and at u since (1 - T_l(u)) f_0(u-) >= lambda T_l(u) for small eps. At rho = u + log( (1 + eta) e^r sum_j q_j e^{theta_j} )/lambda > u the total risk is eps, and pi_l = q_l e^{theta_l} / sum_j q_j e^{theta_j}.

*Size of the KL.* With thetabar = sum_l q_l theta_l, KL(q || pi) = log sum_l q_l e^{theta_l - thetabar} <= sum_l q_l psi(theta_l - thetabar) <= (1/2) e^{2 max|theta|} sum_l q_l (theta_l - thetabar)^2, by log x <= x - 1 and psi(y) <= y^2 e^{max(y,0)}/2.

**Step 3. Only counts matter.** The likelihood of the data depends on theta only through N_l = number of errors of limit l above u: each error contributes (1 - T_l(u)) f_0 or T_l(u) lambda exp(-lambda(xi - u)). The N_l are independent, N_l ~ Bin(n, T_l(u)). f_0, u, eta, r may even be known to the rule.

**Step 4. Reduction to an estimation problem.** Put m = (1 + eta) e^r n eps, so n T_l(u) = m q_l e^{theta_l}. Here s*_l = u + (theta_l + log((1 + eta) e^r))/lambda >= u. Replacing S_l < u by u does not increase l_l (Step 1). Put t_l = lambda (max{S_l, u} - u) - log((1 + eta) e^r). Then l_l = W q_l psi(theta_l - t_l).
Local parameters: theta_l = h_l / sqrt(m q_l), and let h range over a bounded set, |h_l| <= H. Let y_m = 2 H / sqrt(m min_l q_l), which tends to 0. Let a_l be sqrt(m q_l) t_l clipped to [-H, H]. psi decreases on the negative and increases on the positive half-line, so clipping does not increase the loss. After clipping |theta_l - t_l| <= y_m and psi(y) >= e^{-y_m} y^2/2. So for every rule

    loss at h  >=  (W / 2m) e^{-y_m} E_h | h - a |^2.

**Step 5. Bayes.** Let nu be a distribution with finite support {h^1, ..., h^J} in this set. The worst loss is at least the nu-average, and by Step 3 at least (W/2m) e^{-y_m} B_m(nu), where B_m(nu) is the Bayes risk for squared error from the counts N. Randomization does not help, since the loss is convex.

**Step 6. Normal limit.** B_m(nu) -> B(nu), the Bayes risk when X ~ N(h, I_L) is observed. Put X_l = (N_l - m q_l)/sqrt(m q_l). Under h^j, n T_l(u) = m q_l + sqrt(m q_l) h^j_l + O(1), so X -> N(h^j, I) (Lyapunov; m -> infinity, eps -> 0). Let p^j, p^0 be T_l(u) under h^j and under h = 0, and dp = p^j - p^0 = O((m/n)/sqrt(m)). The log likelihood ratio of h^j to 0 for limit l is

    N_l h^j_l / sqrt(m q_l) + (n - N_l) log( 1 - dp/(1 - p^0) )
      = [ sqrt(m q_l) h^j_l + h^j_l X_l ] - n dp + (N_l - n p^0) dp/(1 - p^0) + n O(dp^2).

The third term is O_P(sqrt(m) (m/n)/sqrt(m)) = O_P(m/n) -> 0, the fourth O(m/n) -> 0, and n dp = sqrt(m q_l) h^j_l + (h^j_l)^2/2 + o(1). So the log ratio is h^j'X - |h^j|^2/2 + o_P(1). The posterior mean is therefore Phi(X) + o_P(1) with Phi the posterior mean of the normal problem, which is continuous and bounded. So E_{h^j} |h^j - posterior mean|^2 converges to its normal value for each j.

**Step 7. Choice of nu.** Let e = (sqrt(q_l))_l, a unit vector, and h = c e + sum_{i=1}^{L-1} f_i w_i with w_1, ..., w_{L-1} an orthonormal basis of the complement. Then sum_l q_l (theta_l - thetabar)^2 = (|h|^2 - (e'h)^2)/m = |f|^2/m. By Step 2 the law is in the class if |f|^2 <= 2 m kappa e^{-y_m}. Let d = L - 1. Let c and f_1, ..., f_d be independent under nu. In the rotated coordinates the normal observations are independent, so B(nu) is the sum of d + 1 one-dimensional Bayes risks.
- *Level c.* Not restricted by (K). Priors with finite support on [-M, M] have Bayes risk up to 1 - delta for large M (the minimax risk on [-M, M] is at least 1/(1 + pi^2/M^2) by van Trees, and the Bayes risk is continuous in the prior on a compact interval).
- *Differences f_i.* On [-tau, tau] with d tau^2 = R^2. The minimax risk of the bounded normal mean is at least **tau^2 / (1.25 (1 + tau^2))** (Ibragimov, Hasminskii 1984; Donoho, Liu, MacGibbon 1990), and finite supports come within delta of it. This cube lies in the ball |f| <= R, so the ball needs no separate theorem.

So B(nu) >= 1 + 0.8 d R^2/(d + R^2) - (d + 1) delta.

**Step 8. Collect.** Pass to a subsequence on which 2 m kappa -> K in [0, infinity]. Any finite R^2 < K is allowed for large m. Let delta -> 0, then R^2 -> K:

    liminf m (worst loss)/W  >=  (1/2) [ 1 + 0.8 d K/(d + K) ]      (read d K/(d + K) as d if K is infinite).

With K = 2 m kappa, d K / (2 m (d + K)) = kappa A'/(kappa + A') with A' = d/(2m) = A/((1 + eta) e^r). Let r -> 0. []

**The constant.** My own computation of the one-dimensional ratio gives at most 1.2466 on a grid of tau, with lower and upper values that agree to 1e-4 (checks/thm6_bounds.txt). With the uniform prior on a sphere in place of the cube, the factor between the better simple rule and the lower bound, level term included, is 1.38, 1.65, 1.75, 1.86, 1.98 for L - 1 = 1, 3, 5, 10, 100. So 2.5 is safe, and the numbers point to 2.

# 3. Theorem 3, shorter and sharper

Setting of the file: Z a polyhedron, constant spreads, P = sum_l T_l(s0_l), R = { s : sum_l T_l(s_l) <= P } with T_l convex on R and differentiable at s0, and some z in Z has total risk below P. J = certain constraints tight at z0, with normals d_j and right sides delta_j.

**Statement.** Let V_J be the least c'z over all z with total risk at most P and d_j'z <= delta_j for **j in J only**. (i) The smallest cap over all optimal duals at s0 equals c'z0 - V_J. (ii) The value is at most that, with equality if and only if the value without the slack constraints equals the value with them, for example if the minimizer of the reduced problem satisfies them. (iii) The value is zero if and only if the smallest cap is zero, if and only if some optimal dual has q = pi or g = 0.

*Proof.* (i) At s0 all uncertain limits are tight, so the optimal duals are Y = { y >= 0 : c + sum_l y_l a_l + sum_{j in J} mu_j d_j = 0 for some mu >= 0 }. By LP duality, max over y in Y of sum_l y_l sigma_l (s_l - s0_l) = min { c'w : a_l'w <= -sigma_l (s_l - s0_l) for all l, d_j'w <= 0 for j in J }. With z = z0 + w this is min { c'z : a_l'z <= b_l - s_l sigma_l, d_j'z <= delta_j, j in J } - c'z0. Minimize over s in R: the left side is minus the smallest cap (min and max exchange by Rockafellar 1970, Theorem 31.1, since the maximum is a polyhedral function and it is finite at a point of the interior of R), the right side is V_J - c'z0. (ii) The reduced problem has fewer constraints. (iii) If V_J < c'z0, take z with total risk at most P, d_J'z <= delta_J and c'z < c'z0. The segment from z0 to z keeps total risk at most P (convexity), and near z0 the slack constraints still hold. So a point close to z0 is cheaper. A cap of one dual is zero if and only if s0 minimizes g's over the convex set R, that is g_l = mu (-T_l'(s0_l)) = mu lambda_l p_l with mu >= 0. []

Check: 319 random linear programs with normal errors. Value above cap in 0, equal in 314, "value zero" and "cap zero" agree in all 319 (checks/small_checks.txt).

# 4. Theorem 4

**Add.** (1) Hazards may differ between pairs (x, l), but then pi(.|x) depends on the size. *Under a target in every context the second term must be computed with the risk shares of the size calibrated in that context.* The file says "only the second term remains". That is right if hazards are equal inside each context and wrong otherwise. Two contexts, two limits, hazards 1 and 3 in each: second term 2.605, true value 4.327 (checks/thm4_check.txt). (2) Compare only rules that keep every protection in the region where T is exponential or at least convex. The formula is the value among those.

# 5. Theorems 7(a) and 8(b)

- **7(a).** "Target" must mean the total risk sum_l p_l. If the target is the joint violation, the cap with budget eps on the sum is no bound: two identical errors, separate limits, prices 1 and 1, eps = 10%, give one size 1.2816 and the cap -0.727, while the value is 0. The last sentence should read: "the value of unequal over equal protection, **divided by the cost of protection**, tends to the same ratio for the **Lagrangian dual** of the problem (P8(c), (d))". A plain linear relaxation gives the same limit only if it describes the convex hull of each unit.
- **8(b).** Let (g, p, M) vary with q_l/pi_l -> 1. Needed: T_l twice continuously differentiable near s0 with lambda_l > 0. The second derivative of C is M + o(1) near s0, uniformly along the sequence. The smallest eigenvalue of H stays above a positive constant, and "near" means a fixed small ball. Check with normal tails, four limits, three sizes of M: exact/formula = 0.90 to 0.97, 0.97 to 0.99, 0.991 to 0.998 as the spread of log(q/pi) falls from 0.3 to 0.1 to 0.03.

# 6. Where an error is most likely to hide

Please check these by hand first.

1. **Theorem 2, proof of (a), Step 1:** rho(c) = min S_B. The whole theorem needs that K_B and S_B do not depend on c, and that the solver returns z_B(rho) at every rho in K_B (positive multipliers). If the calibrated size is chosen differently, for example on the cost, this breaks.
2. **Theorem 2(b), item 2,** and the parenthesis after (a'): what the decision does at sizes below rho(c).
3. **Theorem 6(d), Step 1:** the target is priced at W/eps, and the result is a lower bound only for rules that meet the target at *every* law of the family. The convexity of T_l down to s_low enters here and nowhere else.
4. **Theorem 6(d), Step 6:** the cancellation of n dp and N_l dp. A wrong treatment leaves a term of order sqrt(m) m/n that need not vanish.
5. **Theorem 6(d), Step 7:** the claim that the level costs a full 1/(2m) on top, which rests on the independence of level and differences in the rotated coordinates, and the claim that the loss metric sum_l q_l D_l^2 equals the information metric. The second one is why the answer depends on L - 1 only. It fails when hazards differ.

# 7. External results used

| Result | Used in | Hypotheses, and why they hold |
|---|---|---|
| Prekopa: the cdf of a log-concave density is log-concave | Thm 2, (P2) | log-concave density: assumed |
| Rockafellar 1970, Theorems 28.2, 28.3 (multipliers) | Thm 2, Step 2, (b) | convex function h with a point of Z where h < 0; other constraints affine |
| Caratheodory, LP duality | Thm 2, (P3) | none |
| Rockafellar 1970, Theorem 31.1 | Thm 3 | one function polyhedral; its domain meets the interior of R |
| Bounded normal mean: linear over nonlinear minimax risk at most 1.25 (Ibragimov, Hasminskii 1984; Donoho, Liu, MacGibbon, Ann. Statist. 18(3), 1990, 1416-1437) | Thm 6(d), Step 7 | one dimension, known variance, symmetric interval. I saw the statement in secondary sources only and reproduced the constant numerically |
| James-Stein positive part, Poisson mixture form of E[1/|X|^2] | Thm 6(c) | dimension L - 1 >= 3 |
| van Trees inequality (Gill, Levit 1995) | Thm 6(d), level only | smooth prior vanishing at the ends |

# 8. Step 4 of the plan: Theorem 6 with contexts

**Target statement.** Data: (x_i, xi_i), i = 1..n, independent copies. Given x, the L errors are independent. Known: the hazard lambda, the prices, W = E sum_l w_l(x), q(x, l) = w_l(x)/W (so E sum_l q = 1), bounded features phi(x, l) in R^d with E sum_l q phi = 0 and E sum_l q phi phi' = I, and a floor s_low(x). Class: in every (x, l) the tail is exponential for risks up to (1 + eta) eps q(x, l) and convex above the floor, and the one-size set has risk shares pi with log(pi/q) = theta'phi + constant and KL(q || pi) <= kappa. Target: E sum_l T_l(S_l(x) | x) <= eps, on average over contexts and data, for every law in the class. Put A = d/(2 n eps).

- (L) *Lower bound.* The formula of Theorem 6(d) holds with this A.
- (U) *Attained.* Some rule has worst loss at most W [ A + 1/(2 n eps) ] (1 + o(1)). For d >= 3 a shrunken one has at most W [ min{A, KL + 1/(n eps)} + 1/(2 n eps) ] (1 + o(1)).

**(L) looks within reach. The proof above needs three changes** (not carried out):
1. Step 3: N_l becomes the score sum_i sum_l phibar(x_i, l) ( 1{xi_il > u(x_i, l)} - p(x_i, l) ) / sqrt(m) with phibar = (1, phi). Its limit is N(h, I_{d+1}) because the features are bounded and eps -> 0 (Lindeberg). The thresholds u(x, l) vary, but the family may use one u.
2. Step 4: a rule is now any function S_l(x), not one of the class. Project: E sum_l q (theta'phibar - t(x, l))^2 >= |theta - theta_hat|^2, where theta_hat is the projection of t on the features in the q-weighted inner product. Clip first. Clipping is pointwise and still valid.
3. Step 7 is unchanged, because the loss metric E sum q phibar phibar' is again the information metric. That holds only with equal hazards, or with one size measured in units of 1/lambda(x, l).

**The main obstacle is (U).** The rule must be computed from errors in a region that is only known up to the unknown level. So the threshold depends on the data, and no exact order-statistic formula like (a) exists. Needed: (i) a uniform expansion of the weighted quantile regression in the class; (ii) convergence of its *expected* loss, not only in distribution: a fallback when the estimate is far off, and a bound on that probability of order exp(-c n eps), because the loss is exponential in the error; (iii) a common shift that restores the expected total risk without knowing the context distribution, to precision o(1/(n eps)).

**Do not prove "pays if and only if KL > A".** With contexts d is large and the full move is the wrong benchmark. The first-order gain of the best move is W KL^2/(KL + A), positive for every KL > 0. With the positive-part rule the break-even point is (1 + sqrt(1 + 2 (d - 2)))/(2 n eps), which is 0.73, 0.51, 0.15 of A for d = 5, 10, 99.

**If d grows with n eps** the normal limit is not enough. The van Trees inequality on the ball gives, without a limit, W kappa A/(kappa + c_d A) up to factors (1 + eta) and the cost of the level, with c_d = 4 j^2/d^2 and j the first zero of the Bessel function J_{d/2-1}: c_3 = 4.4, c_5 = 3.2, c_10 = 2.3, and c_d -> 1. This is a proposal, I have not written the proof.

**Outside this target:** features that miss the truth (loss of the best rule in the class plus a sandwich term), different or unknown hazards, moving prices, the joint violation.
