# When is one size enough? Statements and proofs

Version 5, 16 December 2026. Corrected after two rounds of independent checking (reports/R7_math_review.md). Section 1b was added later, checked once by a separate agent, and corrected. Sections 3b and 4c are new in version 5, checked once by a separate agent (Round 4) and corrected. Version 1 had a wrong many-contexts statement and several missing conditions. Changes are marked **[corrected]**.

## 0. Setting

Choose z in Z (Z may require whole numbers) to minimize c'z, with L uncertain limits that must all hold together with probability at least 1 - eps:

    a_l'z + e_l <= b_l,     l = 1..L.

- sigma_l > 0 is the spread of e_l. In Sections 1-4 it **does not depend on z**. Section 5 relaxes this.
- T(s) = P(e_l / sigma_l > s) is the tail, continuous and strictly decreasing. It may differ by limit. T is convex on s >= T^{-1}(eps). This holds for normal errors when eps < 1/2.
- A *protection vector* s replaces limit l by a_l'z <= b_l - s_l sigma_l. C(s) is the optimal cost. C_LP(s) is the same with the whole-number requirement dropped.
- *Equal protection* is s0 = (rho, ..., rho).
- A decision z keeps slack s_l(z) = (b_l - a_l'z) / sigma_l and breaks limit l with probability T(s_l(z)).

**Sets of allowed protection vectors.** Each contains every larger vector.

| Name | Definition | Covers |
|---|---|---|
| R_union | sum_l T(s_l) <= eps | Every method that certifies joint risk by a union bound |
| R_indep | prod_l (1 - T(s_l)) >= 1 - eps | Every decision that meets the joint chance constraint, if errors are independent |
| R_exact | P(e_l/sigma_l <= s_l for all l) >= 1 - eps | The same for any known dependence that does not change with z. Convex if the errors have a log-concave joint density, such as normal (Prekopa) |
| R_any | T(s_l) <= eps for every l | The same for any dependence. With equal tails its cheapest vector is equal protection, so it cannot show what unequal protection would gain |

## 1. One problem

**Proposition 1.** Let Z be a polyhedron and C(s0) finite. Take any optimal dual y >= 0 of the limits at s0 and the *prices* g_l = y_l sigma_l. Then for every s

    C(s0) - C(s) <= sum_l g_l (s0_l - s_l),

so no protection vector in a set R saves more than

    cap(R) = g's0 - inf { g's : s in R }.

*Proof.* C is the value of a linear program as a function of its right-hand side. It is convex in s and g is a subgradient at s0. []

- **Several optimal duals:** all are valid, but the caps differ. Use the one with the smallest cap. Ten copies of one limit have true saving 0, and a solver's dual gave a cap of 45% of the protection cost.
- **Whole numbers.** Take y from the plain relaxation at s0 = (rho, ..., rho). Then

      C(s0) - C(s) <= cap(R) + [ C(s0) - C_LP(s0) ]     for s in R.

  **[corrected]** Do not use the actual slacks of a whole-number decision as s0. That is valid for linear programs only.
- **Sharper, for one more solve.** inf over R of C_LP(s) is itself one convex program: the relaxation with L extra variables s_l. The bound C(s0) - inf_R C_LP(s) is never weaker than cap plus gap. For a linear program it is the exact best saving.
- **Cost of the cap:** one ordinary solve plus a one-dimensional search, g_l = kappa * (-T'(s_l)).

**What this is.** A textbook sensitivity argument. What may be new is its use: to say whether one size is enough, from prices the solver returns anyway.

## 1b. Many units: the whole-number part of the bound fades [corrected]

Let the problem consist of N units linked only by the L uncertain limits and K certain constraints:

    minimize sum_i c_i(z_i)   s.t.   sum_i A_i z_i <= b - s*sigma,   sum_i E_i z_i <= d,   z_i in Z_i.

Each Z_i is compact and may be whole-number or nonconvex. D(s) is the Lagrangian dual value with all L + K linking constraints priced. y holds the optimal prices of the uncertain limits at s0, and g_l = y_l sigma_l.

**Proposition 6.**

*(a)* Let C(s0) be finite and the maximum in D(s0) attained, which is automatic for mixed-integer linear units. For every s in R,

    C(s0) - C(s) <= [ C(s0) - D(s0) ] + cap(R).

s0 need not lie in R. The cap can then be negative.

*(b)* Let each c_i be continuous and the convexified problem feasible. Suppose one delta works for all units in this sense: any average of a unit's decisions can be replaced by one decision that uses no more of any linking constraint and costs at most delta more than the same average of the costs. Then C(s) - D(s) <= (L + K + 1) delta, whatever N is. Hence

    C(s0) - inf_R D(s) - (L + K + 1) delta  <=  best possible saving  <=  C(s0) - inf_R D(s).

So the bound with one extra relaxed solve is off by at most a constant that does not grow with N.

*(c)* Copy a fixed system k times, scale b and d by k, and keep L, K and s0 fixed. If the spreads also scale by k and D(s0) > D(0), the gap C(s0) - D(s0) is of order 1/k relative to the cost of protection. If the spreads scale by sqrt(k), it is of order 1/sqrt(k), provided some limit has a positive price without protection.

*Proof.* (a) D is a maximum over prices of functions affine in s. So C(s) >= D(s) >= D(s0) + g'(s - s0). (b) This is the Shapley-Folkman bound (Bertsekas 1982, Prop. 5.26), used at s0 and at the minimizer of D over R. (c) The cost of protection is at least k [D_1(s0) - D_1(0)] minus a constant in the first case. []

**Remarks.**
- The plain relaxation can always replace D in (a), with its own value and its own prices. (b) and (c) need it to describe the convex hull of each unit's decisions. That holds for our unit commitment model, which has minimum up and down times and no ramp limits.
- (b) is for inequality constraints. With equalities it can fail. Our hourly balance can be written as an inequality without changing C or D, because output has a positive cost and minimum outputs stay below demand.
- The number of limits L must not grow with N. N separate one-limit problems keep a constant relative gap.
- **The constant in (b) is far too large to be useful in numbers.** For our unit commitment it falls below the cost of protection only beyond 5,000 units. The computed gap shrinks much sooner.
- With the prices of one solve only, the limit is the cap of the relaxed problem. That can still be loose, for example when limits share decisions.
- Bertsekas, Lauer, Sandell, Posbergh 1983 prove that the relative gap vanishes for unit commitment with hourly demand and reserve limits. They do not compare equal with unequal protection.

**Numbers.** Unit commitment, independent hours, the same four days, 10% violation on average, as a share of the cost of protection:

| Units | Bound: prices of one solve | Bound: one extra relaxed solve | Best saving found |
|---|---|---|---|
| 10 | 68% | 64% | 7% |
| 20 | 25% | 22% | 8-9% |
| Limit of many copies, spreads in proportion | 10% | 10% | 10% |

At 20 units about 6 points come from the solver's tolerance. They do not fade with N.

**[corrected]** The first version of this section lacked conditions in (b) and (c), gave a wrong citation, and its table mixed different days and violation levels.

## 2. Many contexts [corrected]

Let each context x have its own problem, and let the violation be limited only **on average** over contexts. This is what calibration on held-out pairs guarantees.

**An average limit rewards giving up.** Dropping all protection in one of N contexts uses only 1/N of the budget, while the gain can be large.
- *Example.* 20 identical contexts, maximize z <= 30 with z + e <= 10, e standard normal, eps = 10%. Equal protection gives 8.72 per context. Giving up one context and protecting the other 19 at 1.62 keeps the average at 10% and gives 9.46, a gain of 8.5%.
- *Our own test problem* (limits with separate decisions, 4 random worlds): the best policy gives up 6 or 7 of 1,000 limit-context pairs and gains 10-17%. The best policy that never gives up gains 4-6%.

Version 1 claimed a bound that covered all such policies. That was wrong: without a floor the bound is infinite once N eps > 1.

**What is true.**
1. *Within contexts.* Keep each context's own risk fixed. Apply Proposition 1 in each context and average the caps. This is valid.
2. *Across contexts, with a floor.* Add the rule "every limit keeps at least s_low in every context", where T is convex beyond s_low (0 for normal errors). Limit the **average union risk**, the average over contexts of sum_l T(s_l(x)). The search over all contexts is then a convex problem with one scalar. Its cap is valid for every policy that respects both the floor and this budget, and only for those. It is *not* valid for a budget on the average joint violation: with 100 contexts and one of them priced fivefold, the saving was 78 and the cap 20.

**Consequence for experiments.** Report every context-dependent method twice: at equal average violation, and with every context held at the same violation. The first can improve because a method quietly sacrifices some contexts.

Moving risk between contexts is known for prediction sets with one uncertain outcome (Kiyani, Pappas, Roth, Hassani 2025, arXiv 2502.02561, eq. 10).

## 3. What drives the loss

**Proposition 2.** Let s0 use the whole union budget: p0_l = T(s0_l), sum_l p0_l = eps. Let lambda_l = -T'(s0_l)/T(s0_l), w_l = g_l/lambda_l, W = sum_l w_l > 0, and q = w/W. Assume the conditions of Section 1, and that log T is concave (normal, logistic, exponential errors).

*(a) Split by price.* The split p_l = eps q_l satisfies, **at fixed prices**,

    W KL(q || p0/eps)  <=  saving  <=  cap(R_union).

*(b) Half by price.* For 0 < alpha <= 1 the split p_l = alpha eps q_l + (1 - alpha) p0_l saves, at fixed prices, at least

    W max{ alpha KL(q || p0/eps),  KL(q || p0/eps) - log(1/alpha) }.

*Proof.* (a) As a function of log p, s is concave and decreasing with slope -1/lambda_l at p0_l. So s0_l - s_l >= (log p_l - log p0_l)/lambda_l. Multiply by g_l and sum. (b) Put pbar = p0/eps and m = alpha q + (1 - alpha) pbar. The same step gives W [KL(q||pbar) - KL(q||m)]. Convexity of KL in its second argument gives KL(q||m) <= (1 - alpha) KL(q||pbar), and m >= alpha q gives KL(q||m) <= log(1/alpha). []

**Reading.**
- w_l is what the objective gains, to first order, when limit l may fail e times as often. W is the gain when all of them may. **[corrected]** W is not the total price of protection, which is g's0.
- For normal errors, equal protection loses nothing at fixed prices exactly when each limit's share of w equals its share of the risk.
- The half rule never gives a limit less than half its equal share. So a limit that had price zero does not end up with huge protection.

**"At fixed prices" matters.** The cap is always valid. The lower bounds are not guaranteed savings: prices change once protection moves. When many limits share the same decisions they change fast.

The algebra in (a) is standard (reports/R6).

## 3b. When equal protection is exactly right [new in version 5]

Setting of Section 1 with L >= 2 limits. Equal protection s0 = (rho, ..., rho), rho > 0, uses the whole budget: sum_l T_l(rho) = eps. C(s0) is finite, and at least one vector with sum_l T_l(s_l) < eps is feasible. T_l is differentiable.

**Proposition 8.**

*(a) Linear programs.* No vector in R_union costs less than equal protection **if and only if** some optimal dual y at s0 satisfies

    y_l sigma_l = kappa * (-T_l'(rho))   for every l, with one common kappa >= 0.

With equal tails: if and only if some optimal dual gives every limit the same price y_l sigma_l.

*(b) What equal protection loses otherwise, linear programs.* Let s* be the best vector in R_union, if one exists, and kappa* the price of risk there. Then

    kappa* sum_l [ T_l(rho) - T_l(s*_l) - T_l'(s*_l) (rho - s*_l) ]  <=  C(s0) - C(s*)  <=  cap(R_union).

Every bracket is nonnegative, because T_l is convex. Unlike Proposition 2, this lower bound is a real saving and not one at fixed prices.

*(c) Whole numbers, many copies, spreads growing like k.* Take k copies as in Proposition 6(c), under the conditions of 6(b), with spreads k sigma. Let D_1 be the Lagrangian value of one copy (Section 1b). It takes the place of C in the setting above, and D_1(s0) > D_1(0). As k grows, the loss of equal protection divided by the cost of protection tends to the same ratio for the Lagrangian value,

    [ D_1(s0) - inf { D_1(s) : s in R_union } ] / [ D_1(s0) - D_1(0) ].

For mixed-integer linear units (a) applies to D_1. Then this is zero if and only if some optimal Lagrangian prices at s0 satisfy the condition in (a). A plain relaxation can have other prices.

*(d) The same with spreads growing like sqrt(k),* as for independent errors of separate units. The tails T_l do not change with k, as for normal errors. Let D_1 be finite slightly above zero protection and differentiable at zero, with prices g_l = y_l sigma_l that are not all zero. Then the ratio tends to

    [ g's0 - inf { g's : s in R_union } ] / g's0.

So in large systems with independent errors the prices stop moving. The cap at these prices becomes the best saving, and the lower bounds of Proposition 2 become true savings. The limit is zero if and only if g_l is proportional to -T_l'(rho).

*Proof.*
(a) *If.* With these prices s0 satisfies the first-order condition for minimizing g's over the convex set R_union. So cap(R_union) = 0, and Proposition 1 applies. *Only if.* s0 minimizes the convex function C over R_union. Some feasible vector lies in the interior of R_union, so C has a subgradient g at s0 for which -g is normal to R_union at s0 (Rockafellar 1970, Theorem 23.8). The normals at s0 are the vectors kappa (T_1'(rho), ..., T_L'(rho)) with kappa >= 0. The subgradients of C at s0 are the vectors (y_l sigma_l) with y an optimal dual.
(b) The upper bound is Proposition 1. By the argument of (a) at s*, C has the subgradient (-kappa* T_l'(s*_l)) there. So C(s0) - C(s*) >= -kappa* sum_l T_l'(s*_l) (rho - s*_l). If kappa* > 0, both vectors use the whole budget, so adding kappa* sum_l [T_l(rho) - T_l(s*_l)] = 0 changes nothing.
(c) Let G = (L + K + 1) delta. Proposition 6(b) gives 0 <= C_k(s) - k D_1(s) <= G whenever D_1(s) is finite. So the loss is within G of k [D_1(s0) - inf D_1], and the cost of protection is within G of k [D_1(s0) - D_1(0)]. Divide and let k grow.
(d) Now 0 <= C_k(s) - k D_1(s / sqrt(k)) <= G. By convexity D_1(s / sqrt(k)) >= D_1(0) + g's / sqrt(k) for every s, and for a fixed s the difference is o(1 / sqrt(k)). So the cost of protection is sqrt(k) g's0 + o(sqrt(k)), and the loss is sqrt(k) [g's0 - inf g's] + o(sqrt(k)). If some price is zero the infimum is not attained: for the loss, fix a vector of R_union with g's within eta of the infimum, let k grow, then let eta go to 0. Divide. []

**Remarks.**
- **A calibrated size is not s0.** The smallest size whose true violation, there and above, is at most eps is at most rho, because limits with slack add little risk. So it costs at most C(s0). If the condition in (a) holds, it is therefore at least as good as every method that certifies risk by a union bound. Three warnings. **[corrected]** A size found from n pairs (Section 4c) can exceed rho: with two independent tight limits it did in half of the draws, even at n = 99. The comparison does not cover unequal splits that are calibrated on joint violation themselves: with equal prices, three limits and errors 1 and 2 identical, the best one costs 4.80 against 4.90. And the converse fails, for example when some limits have slack: in Proposition 5(a) the prices can be very unequal, and yet one calibrated size loses nothing.
- **(c) and (d) measure the loss of s0, not of a calibrated size.** With prices (1, 0) they give 22%, while a calibrated size loses nothing.
- **The exact version for a calibrated size, linear programs.** Let z0 be the decision of the calibrated size, s(z0) its slacks, and suppose its joint violation is exactly eps. Let R_exact be convex with a smooth boundary at s(z0), and let some vector in its interior be feasible. Then z0 is the best decision that meets the joint chance constraint if and only if some optimal dual at s(z0) has y_l sigma_l proportional to the rate at which the violation probability falls as s_l grows. The proof is that of (a). At s(z0) several duals are optimal. The one a solver returns is zero on limits with slack and can fail the test although z0 is best.
- **Small whole-number problems are not covered.** There equal prices only give: the loss is at most C(s0) - D(s0).
- **Check.** 200 random linear programs (pilots/onesize.py): with equal prices the loss was 0 in all 100 cases, also when limits share decisions. With random prices it was positive in all 99 cases where the cap exceeded 0.1% of the cost of protection. For k copies with whole numbers the loss tended to the limits in (c) and (d), slowly in (d): 11.5% against 10.7% at 327,680 copies.

**What this is.** The optimality condition of risk allocation, read at equal protection. For two limits with separate decisions it is the multiple-constraints example of our own arXiv 2305.19225 (v7, Example 2.1, equation (12)): the margins differ unless c_1 sigma_1 = c_2 sigma_2. That example uses the exact joint constraint. See also Ono, Williams 2008. Added here: any linear program, including shared decisions, and whole numbers in the limit of many copies. (c) and (d) were not found in 6 searches. Closest: arXiv 1304.6701, whole-number staffing with joint risk and growing load, without prices. Related: arXiv 2504.07728, Theorem 5.2: with light tails the relative loss of any fixed split vanishes as eps falls to 0.

## 4. Learning the split from prices

Let p_theta(x,l) < 1 be the risk given to limit l in context x, s = T^{-1}(p), and

    F(theta) = average over x of [ C_x(s_theta(x)) + kappa sum_l p_theta(x,l) ].

**Proposition 3 (linear programs).** If every solve is feasible and C_x is differentiable at s_theta(x), then, with w_l(x) and lambda_l taken at the current s_theta(x),

    grad F = average over x of sum_l ( kappa p_theta(x,l) - w_l(x) ) grad log p_theta(x,l).

This is the gradient of a Poisson regression weighted by prices. It needs duals only, not derivatives through the solver. Shen et al. 2026 use the same argument for an ellipsoid (Section 8). Keep the floor of Section 2, otherwise the trained rule may give up on contexts.

**[corrected]** With whole numbers C_x is a step function and this fails. Use C_LP,x instead. The result is then a heuristic for the whole-number problem.

## 4b. When limits share decisions

**Proposition 5.** Constant spreads, any joint law of the errors, any Z (whole-number or nonconvex), any cost.

*(a) Same load.* Suppose a_l'z = alpha_l q(z) for every limit, with alpha_l > 0. Then the joint chance constraint is the same as q(z) <= v*, with v* the largest v such that P(some l: alpha_l v + e_l > b_l) <= eps. The size with min_l (b_l - rho sigma_l)/alpha_l = v* gives the same feasible set. So one calibrated size loses nothing. Neither does any other fixed split: **the split does not matter.**

*(b) Nearly the same load.* Suppose (1-d) alpha_l q(z) <= a_l'z <= (1+d) alpha_l q(z) with q >= 0, 0 <= d < 1, for a set of decisions that contains the best one and the ones returned. Choose sizes with

    min_l (b_l - rho_lo sigma_l)/alpha_l = v* (1+d)/(1-d),     min_l (b_l - rho_hi sigma_l)/alpha_l = v* (1-d)/(1+d).

Every decision allowed at rho_hi meets the joint chance constraint, and every decision that meets it is allowed at rho_lo. So one size loses at most the cost difference between the two. For a linear value maximized over a convex set that contains 0, one size reaches at least ((1-d)/(1+d))^2 of the best.

*Proof.* If z meets the joint constraint, then (1-d) q(z) <= v*, so a_l'z <= alpha_l v* (1+d)/(1-d). If z is allowed at rho_hi, the limit that attains the minimum gives q(z) <= v*/(1+d), so a_l'z <= alpha_l v* for every l. []

- Part (a) is elementary: it is one limit with a random capacity.
- The factor in (b) cannot be improved in general, but it is pessimistic. On our shared-decision test it guarantees about 90%, and one size reaches above 98%.
- It holds per problem. One size shared by many contexts can still lose between contexts.
- **It fails when spreads depend on z.** The referee has a three-decision counterexample.

## 4c. The guarantee of the calibrated size [new in version 5]

The split, learned or not, is fixed beforehand on other data. For every size in a finite list rho_1 < ... < rho_m, let z_rho(x) be the decision returned in context x, with a fixed solver, tolerance and tie-breaking. The decision may be whole-number, nonconvex or only locally optimal. Every size returns a decision, and at the safest size rho_m no limit is ever broken. Centre, spread and the list are also fixed beforehand. The pairs (x_i, u_i), i = 1..n, and the new pair n + 1 are exchangeable.

For pair i let S_i be the largest size in the list at which z_rho(x_i) breaks a limit under u_i, or minus infinity if there is none. Let k = ceil((1 - eps)(n + 1)). If k <= n, use the smallest size in the list that is strictly larger than the k-th smallest of S_1, ..., S_n. If k > n, use rho_m.

**Proposition 7.** For the new pair the decision breaks some limit with probability at most eps, on average over the n pairs and the new one.

*Proof.* If k > n, the decision at rho_m never violates. Otherwise call the chosen size r. If the new decision breaks a limit at size r, then S_{n+1} >= r, which is larger than the k-th smallest of S_1, ..., S_n. Each S_i depends on pair i only, so S_1, ..., S_{n+1} are exchangeable, and this has probability at most 1 - k/(n + 1) <= eps. []

**The safest size [corrected].** With normal errors every finite size can break a limit. Then let rho_m be a fallback such as "do nothing". If the fallback breaks a limit with probability at most eta, use it when no larger size exists. The bound becomes eps + eta.

**Per group of contexts.** Let the groups depend on x only and be fixed before calibration. Apply the rule separately to the pairs of each group. Given the group labels, the pairs of one group are exchangeable, so the violation is at most eps in every group, on average within it. Each group needs at least (1 - eps)/eps pairs: 9 at 10%, 19 at 5%. **[corrected]** The plan listed this as open. It is not.

**Known.** Corollary 1 of conformal risk control (arXiv 2208.02814, Section 2.4). Stratigakos et al. 2026, Proposition 1, use it for one size and continuous decisions. Cite it, do not claim it.

**What it does not give.**
- *Nothing for a single context.* A group average can still hide a bad context. Without assumptions on the distribution, data from other contexts say nothing about this one.
- *It is cautious when violations jump.* In a small whole-number test (pilots/calrule.py) about a third of the violating pairs jumped, and the violation came out at 7% for a target of 10%. One size for everybody left a badly modelled group at 12-13%. One size per group brought both groups to 7%.
- *The portfolio tests used a simpler rule:* scan from the safest level and stop when the average violation on the held-out cases exceeds 10%. This has no such guarantee. The true violation there was 8-10%.

## 5. When the spread depends on the decision

If uncertain data multiply z, the spread is sigma_l(z). C is then not convex in s and Proposition 1 can fail.

**Proposition 4 (any decisions, any spreads).** Z may be any set, whole-number or nonconvex. Let h(g) = inf { g's : s in R } and fix any y >= 0. Every z in Z whose slack vector lies in R costs at least

    D(y) = inf over z in Z of { c'z + sum_l y_l (a_l'z - b_l) + h( y_1 sigma_1(z), ..., y_L sigma_L(z) ) }.

*Proof.* a_l'z - b_l = -s_l(z) sigma_l(z). So c'z = c'z + sum_l y_l (a_l'z - b_l) + sum_l y_l sigma_l(z) s_l(z), and the last sum is at least h. If sigma_l(z) = 0, the limit is certain, a_l'z <= b_l, and its terms only lower the right side. []

- With constant spreads, Z a polyhedron and the optimal dual, this is Proposition 1.
- The infimum over z must be found globally. h is concave, so a local solution proves nothing.
- It can be loose (Section 7).

**5a. Every uncertain limit restricts one variable:** z_l (s_l sigma_l - m_l) <= b_l, z_l >= 0, b_l >= 0. Write it as z_l <= k_l(s_l) with k_l(s) = min{ zmax_l, b_l / max(s sigma_l - m_l, 0) }. Then for any kappa >= 0 and any s in R_union,

    C(s0) - C(s) <= kappa eps + sum_l sup_{s >= s_min} [ y_l k_l(s) - kappa T(s) ] - sum_l y_l k_l(s0_l),

with y_l the dual of z_l <= k_l(s0_l) and s_min = T^{-1}(eps). Each supremum must be global. With whole numbers add the relaxation gap. **[corrected]** It does not cover problems with other uncertain limits, such as the portfolio's sector limits.

**5b. Similar spreads.** Let z' be a known decision whose slacks lie in R, and let sigma_l^min <= sigma_l(z) for every z at least as good as z'. Assume eps < 1/2 and that the standardized error has the same tail for every z (normal errors). Let C^min be the cost of the relaxation with constant spreads sigma^min, and C^min(s0) finite. Then for every s in R

    C(s0) - C(s) <= [ C(s0) - C^min(s0) ] + cap of the constant-spread problem at s0.

**[corrected]** Version 1 said this contains the Hillier and Klopfenstein bounds. It does not.

## 6. What one set adds over separate margins

Take one set for all limits: a box cut by one face per limit,

    U = { centre + rho D v : |v_j| <= r, w_l'v <= s_l for all l }.

By linear programming duality, protecting limit a'u <= b against U costs the buffer

    rho * min over y >= 0 of { s'y + r || D a - W'y ||_1 },       W has rows w_l.

- **Only the right-hand sides are uncertain:** the vector a does not depend on z. Each limit gets one fixed number, so any set is the same as L margins.
- **Uncertain data multiply z:** the buffer moves with z. It is at most rho s_l at a decision with D a_l(z) = w_l, and changes piecewise linearly around it. Only here does the set do something margins cannot.
- The buffer is linear in (z, y), so a linear whole-number problem stays one.

## 7. When the certificate does not help

- **Linear problem, constant spreads:** the best split is one convex program. Solve that instead.
- **Many limits on the same decisions:** the cap was 4-7% where the true gain was 0.4-2%.
- **Spreads that depend on z:** Proposition 4 is valid but loose in our tests (see the plan, Section 4).
- **Small whole-number problems:** the relaxation gap dominates. It fades as the number of units grows (Section 1b).

## 8. New or not

**Not found in the literature so far:** using duals of one equal-protection solve to bound what unequal protection could save, at fixed eps and with whole numbers. Closest:

| Paper | What it has | Difference |
|---|---|---|
| Ono, Pavone, Kuwata, Balaram 2015, Theorem 2 | A loss bound from a price on total risk | Certifies an already risk-priced solution, with a full re-solve per price. Nothing on equal protection |
| Ono, Williams, Blackmore 2013, fixed risk relaxation | Every limit at the full eps | A second solve; this is R_any |
| Caserta et al. 2026, eq. (21) | Loss of one common level | Fixed schedule, no prices |
| Jaggi 2013 | Frank-Wolfe gap | Generic; the cap is an instance of it |

**[corrected]** *Training from duals without differentiating through the solver is known.* Shen, Chao, Lu, Jaillet 2026 (arXiv 2604.05167, Prop. 2 and eq. 5) train one ellipsoid for several reserve requirements this way. They then set its size by coverage on held-out data. Their problem is continuous. Not found: the same for a *split of a violation budget*, which is what the regression of Section 4 does. That is a small difference.

Proposition 5(b): two searches, nothing found.

**Known, to be cited:** the algebra of Proposition 2(a); Proposition 7; Proposition 8(a) for two limits with separate decisions (our own arXiv 2305.19225); moving risk between contexts; the set S(z*); one face per constraint; calibrating one number on violations; bounding a box from both sides (Hillier 1967, Klopfenstein 2010, Ivanov et al. 2023).
