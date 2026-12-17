# When does a decision-focused set help? The general case, with the three LRO examples

Draft 2, 17 December 2026. A separate agent refereed Draft 1 by hand. It found errors in Theorem 13(b), Theorem 14(b, c), Corollary 1 and several remarks. All are corrected here, but nobody has gone over the corrections again. Continues theory_when.md (Theorems 1 to 9), which covers data that stand alone on the right-hand side. Here the data may multiply the decisions, one unknown number may enter several rows, decisions may be whole numbers, the average cost may count, and the constraint may be a CVaR. No person has checked the proofs.

## 0. Setting

In context x we choose z from a closed set Z(x). Whole numbers are allowed. One entry of z may be the promised cost t. There are rows g_l(z,u,x) <= 0, l = 0..L. Row 0 is "cost f(z,u,x) minus promise t". In the LRO examples every row is linear in u for fixed z and linear in z for fixed u:

    g_l(z,u,x) = G_l(z,x)'u + c_l(z,x).

- **Robust decision for a set U:** minimize t over z in Z(x) with g_l(z,u,x) <= 0 for all u in U and all l.
- **One size:** U is the ellipsoid { mu(x) + rho Sigma(x)^{1/2} v : |v| <= 1 } with the true mean and covariance and one calibrated rho. Its decision is z0(x).
- **Rule:** any measurable choice z(x) in Z(x). **Goal:** h_x(z) = t + gamma E[f(z,u,x) | x], gamma >= 0.
- **Risk, two forms.** *Count:* V_x(z) = P(some row fails | x). This is what calibration and the tables of the LRO paper use. *Excess:* V_x(z) = E[ (max_l g_l - alpha)^+ | x ] for a fixed threshold alpha. This is the form behind CVaR, which training uses. A third form, *single risks*, is easier to compute with: V_x(z) = sum_l P(row l fails | x).
- **Target:** V_x(z(x)) <= eta in every context, or E V_x(z(x)) <= eta on average over contexts. Under an average target one size has E V = eta. Under a target in every context the size is calibrated in each context, so V_x(z0(x)) = eta for every x.
- **"Decision focus helps"** means: some rule with the same target reaches a strictly better goal than one size. If the goal is the promise and failures are counted, a rule at least as good always comes from an uncertainty set (Theorem 10(a)).

With an average target a rule can give up on a context: it promises an arbitrarily low cost there and always fails. So put a cap into Z(x), for example V_x <= 3 eta. It must be loose enough that one size satisfies it. If the cost has several linear pieces, each piece is a row.

## 1. A set can do what any rule can do

**Theorem 10.** Let z*(x) be any rule, t*(x) its promise, and U*(x) = { u : g_l(z*(x),u,x) <= 0 for all l }.
(a) *Goal = promise, counted failures.* P(u outside U*(x) | x) = V_x(z*(x)). Every decision that is feasible for the robust problem with U*(x) fails at most as often as z*(x), and the robust promise is at most t*(x). So **no rule beats the best set**, for any rows, whole numbers, either target, with or without cap. (If the minimum is not attained, take any robust decision with promise at most t*(x). z*(x) is one.)
(b) *Average cost counts too.* Some set returns z*(x) if and only if U*(x) does (up to ties). This holds if and only if no decision in Z(x) with a lower promise satisfies all rows in every scenario in which z*(x) does.
(c) If rows are linear in u, U*(x) is a polyhedron. For (a) it can be cut with a large ball if it must be bounded. The risk rises by at most the probability outside the ball.
(d) *Portfolio:* f = -u'y with y >= 0 and sum y = 1. Take any fixed invertible shape A, for example the fitted one. The ellipsoid with center -t* 1 + e AA'y*/|A'y*|, shape A and small size e returns exactly (y*, t*), if the other rows hold strictly at (y*, u = -t* 1). So if the center may be any function of x, a small size and a fixed shape are enough, in contexts where the other rows hold at that point. In the LRO portfolio this is so in about three quarters of 40 contexts: elsewhere some budget is smaller than its part of the promised loss.

*Proof.* (a) The first claim is the definition. If z is robust for U*(x), it can fail only outside U*(x). z*(x) itself is feasible, so the robust optimum is at most t*(x). (b) If U returns z*(x), then U is inside U*(x). Every decision that is robust for U*(x) is then robust for U, and z*(x) is robust for both. So z*(x) is optimal for U*(x) too. The last claim restates this. (c) Clear. (d) The worst cost of y is t* + e( |A'y| - (A'y)'(A'y*)/|A'y*| ) >= t*, by Cauchy-Schwarz, with equality only if A'y is a multiple of A'y*, that is y = y*. The other rows hold near u = -t* 1. []

**Reading.** Part (a) turns the question "what can a decision-focused set gain?" into "what does the best rule gain?", which the next theorem answers. With gamma > 0 or the excess form the best rule is an upper limit. Ellipsoids whose center and shape are simple functions of x can reach less.

## 2. One price of risk

**Assumption A.** h_x(z) and V_x(z) are measurable in (x,z) and lower semicontinuous in z. Some rule with finite E h has E V < eta. The best value is finite. The graph of Z is measurable, the context space is complete, and V_x(z) is finite.

**Theorem 11.** Average target, contexts without atoms, Assumption A. For a price of risk kappa >= 0 let

    gap_x(kappa) = h_x(z0(x)) + kappa V_x(z0(x)) - inf { h_x(z) + kappa V_x(z) : z in Z(x) }   >= 0.

Let z0 be any rule with E V_x(z0(x)) = eta and finite E h_x(z0(x)): one size, a trained set, anything. Then

    E h_x(z0(x)) - best value of any rule   =   min over kappa >= 0 of E gap_x(kappa).

So z0 is optimal **if and only if one single price kappa makes z0(x) optimal for h_x + kappa V_x in almost every context.** Nothing is assumed about convexity.

*Proof.* Let S be the set of pairs (E h, E V) over all rules with finite values. S is convex: for two rules and 0 <= w <= 1, Lyapunov's theorem gives a set A of contexts such that "first rule on A, second rule elsewhere" has exactly the w-average of both pairs. Minimizing the first coordinate over S under "second coordinate <= eta" is therefore a convex problem in the plane with a strictly feasible point. Its best value, as a function of the target, is convex, nonincreasing and finite around eta, so it has a finite slope -kappa <= 0 there. So there is no duality gap and the best price is attained:

    best value = max over kappa >= 0 of [ inf over rules of E( h + kappa V ) - kappa eta ].

The infimum over rules can be taken inside the expectation (Rockafellar, Wets 1998, Theorem 14.60; to keep both values finite, use a near-optimal choice where |h| and V are at most N, z0 elsewhere, and let N grow). Subtract from E h(z0) and use E V(z0) = eta. []

**Remarks.**
- *Finitely many contexts:* "=" becomes "<=". It stays "=" if h_x, V_x and Z(x) are convex.
- *Target in every context:* the loss is at most E[ inf over kappa of gap_x(kappa) + kappa (eta - V_x(z0(x))) ]. The last term is zero if the size is calibrated in each context. It is equal in convex problems where every context has a strictly feasible decision.
- *If z0 is safer than the target,* add kappa (eta - E V(z0)) inside the minimum.
- *Joint CVaR.* CVaR_eta(max_l g_l) <= 0 over contexts and data means: E (max_l g_l - alpha)^+ <= -alpha eta for some alpha <= 0. So a best rule for the CVaR is a best rule for the excess form at its own threshold, with target -alpha eta in place of eta. If some rule is strictly below this target, **one price and one threshold serve all contexts.**
- *Use:* the theorem audits any set that has been trained. Every kappa gives an upper limit on what is still missing, if the inner minimum is global. A local minimum can make the gap look too small. Every other rule that meets the target gives a lower limit.

## 3. The test, and where a gain can come from

Let h_x and V_x be differentiable at z0(x) and let N_x be the normal cone of Z(x) there.

**Which scenarios matter.** Each row has a weight r_l >= 0 and a critical scenario u_l^crit, with

    gradient of V_x  =  sum_l r_l  grad_z g_l( z0, u_l^crit ).                                    (1)

- Count: r_l = density of g_l at 0 times P(the other rows hold | g_l = 0), and u_l^crit = mean of u given that row l is at its limit and the other rows hold.
- Excess: r_l = P(row l is the worst one and exceeds alpha), and u_l^crit = mean of u in those cases.

(1) is known (Uryasev 1994 and van Ackooij, Henrion 2014 for the count; Rockafellar, Uryasev 2000 for the excess). Rows must be linear in u; otherwise use the conditional mean of grad_z g_l. The excess form needs finite means and no ties. The count needs a density that decays fast enough, no two rows with the same boundary (so one unknown number alone must not drive two tight rows in the same direction), and no row whose u-coefficients vanish at z0. If they vanish, as for the promise row of the inventory example, treat "no u in this row" as a certain constraint first. Then z0 is compared only with rules that also keep u out of this row: a failed test still proves a gain, a passed test does not exclude one.

**Which scenarios the one-size set uses.** Row l of the robust problem is g_l(z, u_l^wc) <= 0 with the worst-case point u_l^wc = mu + rho Sigma G_l / s_l, where s_l = |Sigma^{1/2} G_l(z0)| is the spread of row l. Assume that the robust problem has dual prices y_l (if s_l = 0, u_l^wc is some point of the set). y_l is 0 for slack rows, and for these we may set u_l^wc = u_l^crit. Then -grad t = sum_l y_l grad_z g_l(z0,u_l^wc) + n with n in N_x.

**Theorem 12.** (a) Under the assumptions of Theorem 11: if z0 is optimal, then one kappa >= 0 satisfies, in almost every context,

    -grad h_x(z0) - kappa grad V_x(z0)  in  N_x.                                                     (2)

If h_x + kappa V_x and Z(x) are convex, (2) is also sufficient. This always holds for the excess form with linear rows, linear cost and convex Z(x). Under a target in every context the same holds with a kappa for each context, given a constraint qualification.
(b) The left side of (2) equals n plus the sum of four terms, for any numbers kappa_x:

    - gamma grad E f                                                        the average cost counts
    + sum_l ( y_l - kappa_x r_l ) grad_z g_l(z0,u_l^wc)                       several rows
    + ( kappa_x - kappa ) sum_l r_l grad_z g_l(z0,u_l^wc)                     several contexts, one target
    + kappa sum_l r_l [ grad_z g_l(z0,u_l^wc) - grad_z g_l(z0,u_l^crit) ]     the set looks at the wrong scenarios

*Proof.* (a) By Theorem 11 one kappa makes z0(x) a minimizer of h_x + kappa V_x over Z(x) for almost every x. (2) is the first-order condition. In the convex case it implies that every gap is zero. (b) Insert (1) and the dual equation. []

**These are the four conditions listed in the LRO paper** (average cost, several constraints, joint guarantee, non-normal data), now with a formula for each. If all four terms vanish, one size is optimal (convex case). One nonzero term alone does not prove a gain, because terms can cancel. Only the sum of the second and third term is determined. To tell them apart fix kappa_x, for example kappa_x = (sum_l y_l s_l / lambda_l) / (sum_l p_l), as in Theorem 4.

**When the fourth term vanishes.** It is zero if the data stand alone in all rows. It is also zero for elliptical data and single risks (counted), because then E[u | g_l = 0] = u_l^wc for every tight row. For the joint count a part remains, because the other rows must hold too.

**The test in numbers.** Elliptical data with the same law in all contexts, single risks, gamma = 0. Let p_l be the risk of row l and lambda_l its hazard, as in theory_when.md. Then r_l = lambda_l p_l / s_l, so the second and third terms vanish if

    y_l s_l / lambda_l  =  kappa p_l      for all rows and contexts: price share = risk share.

With one size all tight rows have the same p and lambda. If t is free and the cost is one row that is uncertain at z0, this row has dual price 1. So **every tight row needs y_l s_l = s_0, the standard deviation of the cost, and s_0 must be the same in all contexts.** If the row gradients and the active certain normals are linearly independent and slack rows have no risk, this is also necessary. If the cost is certain at z0, leave the promise row out: y_l s_l must then be one common number for all tight rows and contexts. For the joint count the right side becomes kappa p_l P(the other rows hold | row l is at its limit).

**In the excess form the factor s_l disappears.** The second and third terms vanish if y_l = kappa P(row l is the worst one and exceeds alpha). The spreads still enter through this probability, unless alpha = 0. The fourth term usually remains, also for elliptical data, unless the data stand alone. So training with a CVaR and training with counted failures in general want different sets. Calibrating one size afterwards does not remove this difference in general.

## 4. When never

**Corollary 1.** One uncertain row, elliptical data, gamma = 0, counted failures or conditional CVaR, target in every context, size calibrated in each context: one size is optimal. (Theorem 1(a). Proposition 2.1 of the LRO paper for CVaR and normal data.) It is false for the excess form with a fixed threshold: alpha = 0, normal errors, target 0.0833, two decisions with mean and spread (0, 1) and (-1.5, 2). The first meets the target with promise 1.00. The calibrated size 1.34 picks the second, with promise 1.18.

**Corollary 2 (one uncertain cost, average target).** Let f = m_x(z) + s_x(z) xi with the same law of xi everywhere, gamma = 0, and let s_0(x) = s_x(z0(x)).
(a) *Count.* Let xi have a continuous density that is positive at rho. One size is optimal only if s_0 is the same in almost all contexts (Theorem 14(a) gives a lower limit for the loss if the hazard does not fall). For normal xi this is also sufficient if protections below 0 are excluded and s_x(z_x(s)) exp(s^2/2) does not fall in s >= 0, where z_x(s) minimizes m_x + s s_x.
(b) *Joint CVaR.* The best average promise is E[ min_z CVaR_eta( f(z,u,x) | x ) ]. For a continuous law with a unique (1-eta)-quantile, one size reaches it if and only if s_0 is the same in almost all contexts.

*Proof.* (a) The entry of (2) for t reads 1 = kappa phi(rho) / s_0(x), with phi the density of xi. For the second claim let A(s) = min_z m_x(z) + s s_x(z). Its derivative is s_x(z_x(s)). With kappa = s_0 / phi(rho) the derivative of A(s) + kappa P(xi > s) is s_x(z_x(s)) - kappa phi(s). It is zero at rho and has the sign of s_x(z_x(s)) exp(s^2/2) - s_0 exp(rho^2/2), so rho is the minimum. The same kappa works in all contexts, so Theorem 11 applies. (b) CVaR(Y) = min over a of a + E(Y - a)^+ / eta. A common threshold a is less flexible than one per context, so the joint CVaR is at least the average of the conditional ones, with equality if and only if f - t has the same VaR in almost all contexts. So a joint CVaR of at most 0 gives E t >= E CVaR_eta(f | x), and t(x) = VaR_eta(f | x) + constant reaches this. One size has t = m + rho s_0, so the VaR of f - t is (VaR(xi) - rho) s_0. It must be constant. The same inequality gives rho >= CVaR(xi) > VaR(xi), so s_0 is constant. Conversely, if s_0 is constant, calibration gives rho = CVaR(xi), so z0 minimizes the conditional CVaR. []

**Corollary 3 (average cost, one uncertain cost, target in every context).** Let gamma > 0, rho > 0, E xi = 0, let failures be counted and let the set use the true spread. The best decision minimizes m + (rho/(1+gamma)) s: it is the decision of a *smaller* size, while the promise keeps size rho. So decision focus helps if and only if the decision of size rho does not also minimize m + (rho/(1+gamma)) s. In the portfolio one ellipsoid does both: size rho/(1+gamma) and a center lowered by the same number in every entry.

*Proof.* The best promise for z is m + rho s, so the goal is (1 + gamma) m + rho s. In the portfolio, lowering all entries of the center by d raises every worst cost by d, because sum y = 1. []

## 5. One case is enough

**Theorem 13.** Let contexts have a positive density on an open connected set O. On O let z0(x), grad h, grad V and the normals d_j of the active certain constraints be real-analytic functions of x, with the same active constraints throughout.
(a) *Target in every context,* one size calibrated in each context. If grad h, grad V and all d_j are linearly independent at **one** point of O, decision focus strictly helps at **almost every** point of O.
(b) *Average target, assumptions of Theorem 11.* Continuity is enough, if the d_j are linearly independent at every point of O. If then no single kappa passes test (2) on all of O, decision focus strictly helps.

*Proof.* (a) The determinant of the Gram matrix of these vectors is real-analytic and not zero everywhere, so its zeros have measure zero (Mityagin 2015, arXiv 1512.07276). Elsewhere the vectors are independent. Then there is a direction that lowers h, V and all active certain constraints at once (equalities are kept). A small step along it is strictly better. (b) The coefficients of the d_j in (2) are unique and continuous, so for each kappa the points that pass form a closed set in O. The points that fail form an open set, which is not empty, so it has positive probability. By Theorem 12(a) z0 is not optimal. []

With whole numbers, hold them fixed at z0(x) and apply the theorem to the other entries. The theorem needs at least two free directions. This plays the role of "two tight uncertain constraints" in Theorem 2. Without the independence in (b) the claim is false: the normal cone can collapse at single contexts. Analyticity is assumed, not shown, for the LRO examples.

## 6. How much

**Theorem 14.**
(a) *One uncertain cost as in Corollary 2, counted, average target, any gamma.* Let xi have a nondecreasing hazard lambda (for example normal), and let q(x) = s_0(x) / E s_0, with eta q(x) below the cap. Then decision focus gains at least

    W E[ q log q ],      W = E s_0 / lambda(rho).

(b) *Local estimate.* Let Z(x) be convex, let h_x + kappa V_x have a minimizer over Z(x), and let m be the projection of the left side of (2) on the tangent cone of Z(x). If the second derivative along the segment from z0(x) to the minimizer is at least a > 0, then gap_x(kappa) <= |m|^2 / (2a). If z0 + m/b is in Z(x) and the second derivative along the segment to it is at most b, then gap_x(kappa) >= |m|^2 / (2b).
*Proof.* (a) Keep z0(x) and change only the promise: protect by s(x) with risk eta q(x). Since E q = 1 the target holds. -log of the tail is convex with slope lambda(rho) at rho, so rho - s(x) >= log q(x) / lambda(rho). Multiply by s_0(x) and average. (b) Write -gradient = m + n with n in N_x and m orthogonal to n. For z in Z(x) the decrease of h_x + kappa V_x is at most m'(z - z0) - a|z - z0|^2/2 <= |m|^2/(2a). At z = z0 + m/b it is at least |m|^2/b - |m|^2/(2b). []

**A warning about (a).** This gain comes from the promise alone. The decisions stay the same. Contexts with a wide spread promise less caution, the others more. So always report the promise **and** the realized cost.

**The fixed-price formula** W KL(price share || risk share), with all shares taken at the one-size decision, is a first estimate for several rows and contexts (Theorems 3 and 4). For single risks it is a lower bound if prices do not move, log-tails are concave and the split "risk in proportion to price" respects the cap. For the joint count it is only an estimate: with two identical errors and prices 1 and 4 nothing can be gained, yet KL = 0.19. It can be far too large if rows share decisions and prices move (Theorem 8).

## 7. The three LRO examples

All numbers use the true distribution, no training and no estimation: what could the best rule gain over the ellipsoid with the true mean and covariance, at 10% violation on average over contexts? The scripts are in checks/.

**Example 1: newsvendor.** Two products, f = k'z - p'min(z,u), margins c_i = p_i - k_i > 0, critical ratios b_i = c_i / p_i.

*Lemma.* With n products and sum b_i < 1, every nonempty compact set U of nonnegative demands has exactly one robust decision: z_i = lowest demand of product i in U, with promise -c'z.

*Proof.* Write f = -c'z + sum_i p_i (z_i - u_i)^+. Let l_i be the lowest demand of product i in U and d_i = (z_i - l_i)^+. For each i some u in U has u_i = l_i, so the worst cost of z is at least -c'z + max_i p_i d_i. Also c'z <= c'l + sum_i b_i p_i d_i. So the worst cost is at least -c'l + (1 - sum b_i) max_i p_i d_i >= -c'l, with equality only if d = 0 and z = l. And z = l costs -c'l for every u in U. []

The condition holds in 99.4% of the contexts. Consequences:
- A set is nothing but a choice of orders. It fails if demand for some product is below its order.
- Protecting product i by one more standard deviation costs sigma_i [ (1 + gamma) c_i - gamma p_i P(short of i) ].
- *Count, gamma = 0:* one size is optimal only if margin times spread is the same for all ordered products in contexts with the same number of ordered products (independent demands). Here margins are random, so it cannot be.
- *Excess form with alpha = 0:* the best set has P(short of i) proportional to b_i for ordered products. Then gamma has no effect at all after calibration. (With gamma > 0 a rule that no set can copy may do slightly better.)
- The data stand alone, so the fourth source is zero.
- f - t = sum_i p_i (z_i - u_i)^+ >= 0 in every draw. So "CVaR of the worst row <= 0", the constraint used in training, would forbid every shortage. As long as shortages are no more frequent than eta, training in effect puts a price on the expected cost of shortages, which is the excess form with alpha = 0.

| 1,000 contexts (cost, negative = profit) | Promise | Average | CVaR90 |
|---|---|---|---|
| one size | -1.345 | -1.175 | 0.410 |
| best set, goal = promise | -1.656 | -1.380 | 0.253 |
| best set, excess form | -1.551 | -1.358 | 0.249 |

The gain in the promise is 0.311 and the average gap at the common price is 0.310. They agree up to the grid, as Theorem 11 predicts. The formula gives 0.193 (0.049 between products, 0.144 between contexts), which is below the gain. If every context must meet the target, the gain falls from 23% to 6%.

**Example 2: portfolio.** 14 rows: the promise, 3 sector budgets, 10 stock budgets. Returns multiply the weights.
- To a first approximation (returns are not normal, failures are joint) every tight budget would need y_l s_l = s_0, the spread of the portfolio return. This fails clearly: the promise carries 85% of the price and 21% of the risk, the stock budgets 15% of the price and 69% of the risk. This suggests, and the search confirms, that the best rule lets the promise fail more often and the budgets less.
- Contexts matter little: 0.03 of the KL of 1.05.
- The formula says 0.062 for the promise. The best rule found gains 0.032. A likely reason is that rows share decisions, so prices move.

| 40 contexts (loss) | Promise | Average, all draws | VaR90 | CVaR90 | Average, feasible draws |
|---|---|---|---|---|---|
| one size | 0.105 | -0.060 | 0.084 | 0.137 | -0.075 |
| best rule, goal = promise | 0.073 | -0.076 | 0.084 | 0.142 | -0.088 |
| best rule, goal = promise + average | 0.075 | -0.096 | 0.082 | 0.145 | -0.114 |
| best rule, CVaR as in training | 0.085 | -0.093 | 0.080 | 0.142 | -0.112 |

The average improves by more than half once it is part of the goal. VaR90 hardly moves and CVaR90 gets slightly worse.

**Example 3: inventory.** Ten shops share a fixed stock. Sales follow linear rules, so demands multiply the coefficients of the rules. 21 rows.
- One size makes revenue certain in all 200 contexts: the promise row carries no risk. The 20 rows "sell at most the stock" and "sell at most the demand" share the risk.
- The formula says that the promise can gain 0.8%. The best rule found gains 0.6%. Choosing the size by context gains 0.1%.
- The average cost matters only where demand is low. There the best rule sells what is demanded and lets revenue vary: about 5% better average and fewer failures, for a promise that is about 1% worse.

| 100 contexts, all draws (cost, negative = profit) | Violation | Promise | Average | VaR90 | CVaR90 |
|---|---|---|---|---|---|
| one size | 0.089 | -457.0 | -456.5 | -259.0 | -197.8 |
| best rule, counted failures, goal = promise + average | 0.090 | -458.2 | -461.1 | -274.1 | -207.7 |
| one size | 0.095 | -457.4 | -457.0 | -259.3 | -198.0 |
| best rule, excess form (as in training) | 0.096 | -456.2 | -456.2 | -264.9 | -204.1 |

So the best linear rule found gains little on average (1%) and about 5% in the tails. The excess form gives up part of it. The LRO paper reports 2% for the average, 15% for VaR90 and 21% for CVaR90, on feasible draws. Section 8 shows one way such numbers can arise.

**Which source matters where**

| | Several rows | Several contexts | Average cost |
|---|---|---|---|
| Newsvendor | some | **most** | little |
| Portfolio | **most** | little | much |
| Inventory | little | little | only if demand is low |

The fourth source, wrong scenarios, is zero for the newsvendor and was not measured for the other two. The best rules above include it.

## 8. Scores on feasible draws only

The LRO tables compute average cost, VaR and CVaR on feasible draws only. This is not neutral.

**Proposition 15.** Let F be the event that a draw is feasible, P(F) > 0 and E|f| finite. Then

    E[ f | F ]  =  E f  -  Cov( f, draw is infeasible ) / P(F).

*Proof.* E[f 1_F] = E f P(F) + Cov(f, 1_F), and 1_F = 1 - indicator of infeasible. []

So of two rules with the same true average cost and the same share of infeasible draws, the one whose infeasible draws cost **more** looks better. This covers the average. For VaR and CVaR the test below is the evidence.

**Test on the inventory example.** Take the ellipsoid with the true moments, but with size 1.3 in the 20% least profitable contexts and 2.8 elsewhere. The violation is still 10% on average. On "all draws", impossible sales are cut to what can be sold.

| | Violation | Feasible draws: average, VaR90, CVaR90 | All draws |
|---|---|---|---|
| one size | 0.098 | -457.8, -261.4, -199.6 | -458.3, -261.4, -201.6 |
| fails more in unprofitable contexts | 0.100 | **-465.7, -302.3, -229.8** | -451.1, -268.3, -207.6 |
| LRO paper, Oracle | 0.090 | -456.8, -275.4, -207.1 | not reported |
| LRO paper, LRO from the Oracle | 0.096 | **-466.1, -315.9, -250.2** | not reported |

A set that is worse on average can show most of the gain in the table. The LRO paper keeps the three configurations with violation below 10% and the lowest VaR90 on feasible validation draws, then takes the lowest average. This favors such sets. **Whether the trained sets do this is open:** the trained models are not on this computer. The check is simple: report the violation in the 20% least profitable contexts, and the scores on all draws. The newsvendor is not affected, because only the promise can fail there.

## 9. Known or new

From a web search by an agent on 17 December 2026. "Not found" is no proof of novelty.

| Result | Known before |
|---|---|
| Thm 10(a) | **Known.** Hong, Huang, Lam (arXiv 1704.04342, Sec. 2.4.1, Thms 3, 4), several joint rows, no contexts. With contexts and one uncertain utility: Kiyani et al. (arXiv 2502.02561, Thm 2.3), and Conformal Robustness Control (ICLR 2026, Thm 3.1, seen only in a summary). Here it is stated for rows, contexts and integers together |
| Thm 10(b) | Not found, but hardly searched. Nearest topic: inverse robust optimization (Chassein, Goerigk, arXiv 1606.07380) |
| Thm 10(d) | **Known in substance.** Bertsimas, Gupta, Paschalidis 2012 (inverse Black-Litterman), Prop. 1, 3, eq. (15) |
| Thm 11 | **Built from known parts.** No gap through Lyapunov, one multiplier: Aumann, Perles 1965; Ribeiro 2012, Thm 1; Kalogerias, Pougkakiotis (arXiv 2206.11948), also CVaR; for coverage Wang, Dobriban (arXiv 2602.00989). The upper limit is Everett 1963. "Smallest average gap = duality gap" for finitely many units: Hua, Baldick (arXiv 1605.05002). "Price of risk": Ono, Williams. New is only the use: an exact audit of any trained set |
| Thm 12 | Not found. The gradients are known (also Tasche, arXiv 0708.2542). That an ellipsoid spreads risk evenly and that this is suboptimal: Vitus, Tomlin 2011. The within-context rule for normal data is in our October notes (Theorem 1), the four conditions as a list in our LRO paper |
| Cor. 2(b) | The inequality is known for coherent risk measures (arXiv 2210.13573, Sec. 2) |
| Thm 13 | Not found for estimated sets. The tool is Mityagin's lemma |
| Thm 14(a) | Not found. E[q log q] is the Theil index of the spreads |
| Thm 14(b) | Standard bound |
| Prop. 15 | Formula not found. The problem has been noticed: arXiv 2609.32465, App. A.1; arXiv 2510.04951, Sec. 5.2 |

## 10. Limits

1. Everything is about what a set **can** gain if the distribution is known. How much data it takes is answered only for fixed prices (Theorem 6).
2. Theorem 10(b): with an average cost the best rule may not be reachable by any set. Example: a single number u, f = m(z) + s(z) u, gamma > 0 (Corollary 3).
3. The test (2) is local when the problem is not convex, which is the normal case for counted failures.
4. Formula (1) for counted failures needs the stated conditions. They should be checked for the paper, not assumed.
5. In the checks for portfolio and inventory the best rule is a local optimum, so the true possible gain may be larger.
