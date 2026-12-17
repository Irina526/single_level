# When does a decision-focused set help? The general case, with the three LRO examples

Draft 3, 17 December 2026. Draft 2 went through two more rounds of AI referees (research_group/proofs_general, research_group/crosscheck_general). They found a false lower limit in Theorem 14(a) and Corollary 2(a), two citations that do not cover what they were used for, missing conditions in Theorems 12 and 13, and wrong statements about the examples. All are corrected here. A third agent read the last repairs (Lemma A with broken rows, Theorems 12(a'), 13 and 14(a), and the last paragraph of Section 3; research_group/crosscheck_new). It found no false theorem except one missing condition in 14(a)(ii), which is in. Continues theory_when.md (Theorems 1 to 9), which covers data that stand alone on the right-hand side. Here the data may multiply the decisions, one unknown number may enter several rows, decisions may be whole numbers, the average cost may count, and the constraint may be a CVaR. **No person has checked the proofs.**

## 0. Setting

In context x we choose z from a closed set Z(x). Whole numbers are allowed. One entry of z may be the promised cost t. There are rows g_l(z,u,x) <= 0, l = 0..L. Row 0 is "cost f(z,u,x) minus promise t". In the LRO examples every row is linear in u for fixed z and linear in z for fixed u:

    g_l(z,u,x) = G_l(z,x)'u + c_l(z,x).

- **Robust decision for a set U:** minimize t over z in Z(x) with g_l(z,u,x) <= 0 for all u in U and all l.
- **One size:** U is the ellipsoid { mu(x) + rho Sigma(x)^{1/2} v : |v| <= 1 } with the true mean and covariance and one calibrated rho. Its decision is z0(x). (Newsvendor: the moments of demand before it is cut at 0, see Section 7.)
- **Rule:** any measurable choice z(x) in Z(x). **Goal:** h_x(z) = t + gamma E[f(z,u,x) | x], gamma >= 0.
- **Risk, two forms.** *Count:* V_x(z) = P(some row fails | x). This is what calibration and the tables of the LRO paper use. *Excess:* V_x(z) = E[ (max_l g_l - alpha)^+ | x ] for a fixed threshold alpha. This is the form behind CVaR, which training uses. A third form, *single risks*, is easier to compute with: V_x(z) = sum_l P(row l fails | x).
- **Target:** V_x(z(x)) <= eta in every context, or E V_x(z(x)) <= eta on average over contexts. Under an average target one size has E V = eta. Under a target in every context the size is calibrated in each context, so V_x(z0(x)) <= eta for every x. It can be below eta, because V_x jumps when the decision jumps, and is 0 when nothing uncertain is tight.
- **"Decision focus helps"** means: some rule with the same target reaches a strictly better goal than one size. If the goal is the promise and failures are counted, a rule at least as good always comes from an uncertainty set (Theorem 10(a)).

With an average target a rule can give up on a context: it promises an arbitrarily low cost there and always fails. So put a cap below 1 into Z(x), for example V_x <= 3 eta. It must be loose enough that one size satisfies it. If the cost has several linear pieces, each piece is a row.

## 1. A set can do what any rule can do

**Theorem 10.** Let z*(x) be any rule, t*(x) its promise, and U*(x) = { u : g_l(z*(x),u,x) <= 0 for all l }.
(a) *Goal = promise, counted failures.* P(u outside U*(x) | x) = V_x(z*(x)). Every decision that is feasible for the robust problem with U*(x) fails at most as often as z*(x), and the robust promise is at most t*(x). So **no rule beats the best set**, for any rows, whole numbers, either target, with or without cap. (If the minimum is not attained, take any robust decision with promise at most t*(x). z*(x) is one.)
(b) *Average cost counts too.* Some set returns z*(x) if and only if U*(x) does (up to ties). This holds if and only if no decision in Z(x) with a lower promise satisfies all rows in every scenario in which z*(x) does.
(c) If rows are linear in u, U*(x) is a polyhedron. For (a) it can be cut with a large ball if it must be bounded. The risk rises by at most the probability outside the ball. (If this breaks the target, the claim of (a) holds for the best value under an average target, not for a single set.)
(d) *Portfolio:* f = -u'y with y >= 0 and sum y = 1. Take any fixed invertible shape A, for example the fitted one. The ellipsoid with center -t* 1 + e AA'y*/|A'y*|, shape A and small size e returns exactly (y*, t*), if the other rows hold strictly at (y*, u = -t* 1). So if the center may be any function of x, a small size and a fixed shape are enough, in contexts where the other rows hold at that point. In the LRO portfolio this is so in 30 of 40 contexts at the one-size decision, and in all 40 at the best rule.

*Proof.* (a) The first claim is the definition. If z is robust for U*(x), it can fail only outside U*(x). z*(x) itself is feasible, so the robust optimum is at most t*(x). (b) If U returns z*(x), then U is inside U*(x). Every decision that is robust for U*(x) is then robust for U, and z*(x) is robust for both. So z*(x) is optimal for U*(x) too. The last claim restates this. (c) Clear. (d) The worst cost of y is t* + e( |A'y| - (A'y)'(A'y*)/|A'y*| ) >= t*, by Cauchy-Schwarz, with equality only if A'y is a multiple of A'y*, that is y = y*. The other rows hold near u = -t* 1. []

**Reading.** Part (a) turns the question "what can a decision-focused set gain?" into "what does the best rule gain?", which the next theorem answers. With gamma > 0 or the excess form the best rule is an upper limit. Ellipsoids whose center and shape are simple functions of x can reach less.

## 2. One price of risk

**Assumption A.** h_x(z) and V_x(z) are measurable in (x,z) and lower semicontinuous in z. Some rule with finite E h has E V < eta. The best value is finite. Z(x) is closed with a measurable graph, the context space is complete, and h_x(z), V_x(z) are finite.

**Theorem 11.** Average target, contexts without atoms, Assumption A. For a price of risk kappa >= 0 let

    gap_x(kappa) = h_x(z0(x)) + kappa V_x(z0(x)) - inf { h_x(z) + kappa V_x(z) : z in Z(x) }   >= 0.

Let z0 be any rule with E V_x(z0(x)) = eta and finite E h_x(z0(x)): one size, a trained set, anything. Then

    E h_x(z0(x)) - best value of any rule   =   min over kappa >= 0 of E gap_x(kappa).

So z0 is optimal **if and only if one single price kappa makes z0(x) optimal for h_x + kappa V_x in almost every context.** Nothing is assumed about convexity.

*Proof.* Let S be the set of pairs (E h, E V) over all rules with finite values. S is convex: for two rules and 0 <= w <= 1, Lyapunov's theorem gives a set A of contexts such that "first rule on A, second rule elsewhere" has exactly the w-average of both pairs. Minimizing the first coordinate over S under "second coordinate <= eta" is therefore a convex problem in the plane with a strictly feasible point. Its best value, as a function of the target, is convex, nonincreasing and finite around eta, so it has a finite slope -kappa <= 0 there. So there is no duality gap and the best price is attained:

    best value = max over kappa >= 0 of [ inf over rules of E( h + kappa V ) - kappa eta ].

The infimum over rules can be taken inside the expectation: take a measurable near-optimal choice where |h| and V are at most N, z0 elsewhere, and let N grow. (Theorem 14.60 of Rockafellar, Wets 1998 does not cover this step, because rules with finite averages are not a decomposable space.) Subtract from E h(z0) and use E V(z0) = eta. Full proof: Appendix A. []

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

(1) is known for one row (van Ackooij, Henrion 2014) and for several linear rows with normal data (van Ackooij, Henrion 2016, WIAS preprint 2230, Theorem 5.1), and for the excess (Rockafellar, Uryasev 2000). **Lemma A in Appendix B proves it for linear rows and any density that decays.** Its conditions at z0: every row has nonzero u-coefficients, or is certain with c_l(z0) not 0; no two rows have the same boundary, so one unknown number alone must not drive two tight rows in the same direction; the density has a bounded, integrable, decreasing envelope and is continuous at almost every boundary point. The excess form needs finite means and no ties. Rows that are nonlinear in u are not covered.

**V jumps at tight certain rows.** If a row is tight at z0 and no u is left in it, V_x is not continuous there. This is common: in the inventory it holds for the promise row and for 1 to 10 (median 7) of the 20 other rows per context. In the newsvendor the same jump occurs for every product that is not ordered (64% of contexts have one), because demand is cut at 0 and equals 0 with positive probability. How to use the test there is at the end of this section.

**Which scenarios the one-size set uses.** Row l of the robust problem is g_l(z, u_l^wc) <= 0 with the worst-case point u_l^wc = mu + rho Sigma G_l / s_l, where s_l = |Sigma^{1/2} G_l(z0)| is the spread of row l. Assume that the robust problem has dual prices y_l (if s_l = 0, u_l^wc is some point of the set). y_l is 0 for slack rows, and for these we may set u_l^wc = u_l^crit. Then -grad t = sum_l y_l grad_z g_l(z0,u_l^wc) + n with n in N_x.

**Theorem 12.** N_x is the regular (Frechet) normal cone of Z(x) at z0(x), without the cap.
(a) *Average target.* Under the assumptions of Theorem 11: if z0 is optimal, then one kappa >= 0 satisfies

    -grad h_x(z0) - kappa grad V_x(z0)  in  N_x                                                      (2)

in almost every context in which h_x and V_x are differentiable at z0(x) and the cap is not reached. If h_x + kappa V_x and Z(x) are convex and (2) holds in almost every context, z0 is optimal. Convexity always holds for the excess form with linear rows, linear cost and convex Z(x).
(a') *Target in every context.* Let Z(x) be given near z0(x) by finitely many continuously differentiable constraints, let h_x and V_x be differentiable at z0(x), and let z0(x) be optimal. If V_x(z0(x)) < eta, (2) holds with kappa = 0. If V_x(z0(x)) = eta and the Mangasarian-Fromovitz condition holds for V_x and the active constraints (independent gradients of the equalities, and a direction that keeps them and strictly lowers V_x and all active inequalities), (2) holds with some kappa_x >= 0.
(b) The left side of (2) equals n plus the sum of four terms, for any numbers kappa_x:

    - gamma grad E f                                                        the average cost counts
    + sum_l ( y_l - kappa_x r_l ) grad_z g_l(z0,u_l^wc)                       several rows
    + ( kappa_x - kappa ) sum_l r_l grad_z g_l(z0,u_l^wc)                     several contexts, one target
    + kappa sum_l r_l [ grad_z g_l(z0,u_l^wc) - grad_z g_l(z0,u_l^crit) ]     the set looks at the wrong scenarios

*Proof.* (a) By Theorem 11 one kappa makes z0(x) a minimizer of h_x + kappa V_x over Z(x) for almost every x. Where V_x is differentiable it is continuous, so the cap is slack near z0(x) and z0(x) is a local minimizer without the cap. (2) is the first-order condition (Rockafellar, Wets 1998, Theorem 6.12). In the convex case it implies that every gap is zero.
(a') If V_x(z0) < eta, z0 is a local minimizer of h_x over Z(x), as in (a). Otherwise suppose some direction w has grad h'w < 0, grad V'w < 0, grad i_j'w < 0 for the active inequalities i_j, and keeps the equalities to first order. By the implicit function theorem there is a curve z0 + tau w + o(tau) on which the equalities hold. For small tau it satisfies all constraints, and h_x and V_x are both below their values at z0: a contradiction. So there is no such w. By Motzkin's theorem of the alternative there are multipliers alpha_0, alpha_1, mu_j >= 0, not all zero, and nu_j with alpha_0 grad h + alpha_1 grad V + sum mu_j grad i_j + sum nu_j grad e_j = 0. If alpha_0 = 0, multiply by the direction of the Mangasarian-Fromovitz condition: alpha_1 = mu_j = 0 for all j, a contradiction. So alpha_0 > 0. Divide by it. The combination of constraint gradients is in N_x.
(b) kappa_x cancels between the second and third term, and the u^wc part with factor kappa between the third and fourth. Use (1) and the dual equation. []

**These are the four conditions listed in the LRO paper** (average cost, several constraints, joint guarantee, non-normal data), now with a formula for each. If all four terms vanish, one size is optimal (convex case). One nonzero term alone does not prove a gain: terms can cancel, or be absorbed by the certain constraints (what counts is whether n plus the sum is in N_x). **So the four terms are a test, not a division of the gain.** Only the sum of the second and third term is determined. To tell them apart fix kappa_x, for example kappa_x = (sum_l y_l s_l / lambda_l) / (sum_l p_l), as in Theorem 4.

**When the fourth term vanishes.** It is zero if the data stand alone in all rows. It is also zero for elliptical data and single risks (counted), because then E[u | g_l = 0] = u_l^wc for every tight row. For the joint count a part remains, because the other rows must hold too.

**The test in numbers.** Elliptical data with the same law in all contexts, single risks, gamma = 0. Let p_l be the risk of row l and lambda_l its hazard, as in theory_when.md. Then r_l = lambda_l p_l / s_l, so the second and third terms vanish if

    y_l s_l / lambda_l  =  kappa p_l      for all rows and contexts: price share = risk share.

With one size all tight rows have the same p and lambda. If t is free and the cost is one row that is uncertain at z0, this row has dual price 1. So **every tight row needs y_l s_l = s_0, the standard deviation of the cost, and s_0 must be the same in all contexts.** If the row gradients and the active certain normals are linearly independent and slack rows have no risk, this is also necessary. If the cost is certain at z0, leave the promise row out: y_l s_l must then be one common number for all tight rows and contexts. For the joint count the right side becomes kappa p_l P(the other rows hold | row l is at its limit).

**In the excess form the factor s_l disappears.** The second and third terms vanish if y_l = kappa P(row l is the worst one and exceeds alpha). The spreads still enter through this probability, unless alpha = 0. The fourth term usually remains, also for elliptical data, unless the data stand alone. So training with a CVaR and training with counted failures in general want different sets. Calibrating one size afterwards does not remove this difference in general.

**Tight certain rows.** Let K(x) be the rows that are tight at z0(x) and contain no u there (G_l(z0) = 0, c_l(z0) = 0). Keep them certain: replace Z(x) by Z'(x) = { z in Z(x) : G_l(z) = 0 and c_l(z) <= 0 for l in K(x) }, and V_x by V'_x(z) = P(some row outside K(x) fails | x). On Z'(x) both probabilities are the same, but only V'_x has a gradient. z0 still solves the robust problem over Z'(x), and the terms y_l grad_z g_l of the rows in K(x) belong to the normal cone of Z'(x). **If z0 is optimal, (2) holds for Z' and V':** by Theorem 11 one kappa makes z0(x) a minimizer of h_x + kappa V_x over Z(x), hence also over the smaller Z'(x), where V_x = V'_x. (Under a target in every context apply Theorem 12(a') to Z' and V'. Its Mangasarian-Fromovitz condition must hold there, after removing redundant equations from G_l(z) = 0.) So a failed test proves a gain. A passed test says nothing about rules that make such a row uncertain. **This must be done for every tight certain row, not only for the promise.** In the newsvendor keep z_i = 0 for the products that are not ordered: their rows z_i <= u_i then never fail.

## 4. When never

**Corollary 1.** One uncertain row, elliptical data, gamma = 0, counted failures or conditional CVaR, target in every context, size calibrated in each context: one size is optimal. (Theorem 1(a). Proposition 2.1 of the LRO paper for CVaR and normal data.) It is false for the excess form with a fixed threshold: alpha = 0, normal errors, target 0.0833, two decisions with mean and spread (0, 1) and (-1.5, 2). The first meets the target with promise 1.00. The calibrated size 1.34 picks the second, with promise 1.18.

**Corollary 2 (one uncertain cost, average target).** Let f = m_x(z) + s_x(z) xi with the same law of xi everywhere, gamma = 0, let s_0(x) = s_x(z0(x)), and let the promise t be free and enter no other row.
(a) *Count.* Let **s_0 > 0 in almost every context,** let the cap be above eta, and let xi have a continuous density that is positive at rho. One size is optimal only if s_0 is the same in almost all contexts (Theorem 14(a) gives a lower limit for the loss if the hazard does not fall). Without s_0 > 0 this is false, see the example after Theorem 14. For normal xi this is also sufficient if protections below 0 are excluded and s_x(z_x(s)) exp(s^2/2) does not fall in s >= 0, where z_x(s) minimizes m_x + s s_x.
(b) *Joint CVaR.* The best average promise is E[ min_z CVaR_eta( f(z,u,x) | x ) ]. For a continuous law with a unique (1-eta)-quantile, one size reaches it if and only if s_0 is the same in almost all contexts.

*Proof.* (a) The entry of (2) for t reads 1 = kappa phi(rho) / s_0(x), with phi the density of xi. For the second claim let A(s) = min_z m_x(z) + s s_x(z). Its derivative is s_x(z_x(s)). With kappa = s_0 / phi(rho) the derivative of A(s) + kappa P(xi > s) is s_x(z_x(s)) - kappa phi(s). It is zero at rho and has the sign of s_x(z_x(s)) exp(s^2/2) - s_0 exp(rho^2/2), so rho is the minimum. The same kappa works in all contexts, so Theorem 11 applies. (b) CVaR(Y) = min over a of a + E(Y - a)^+ / eta. A common threshold a is less flexible than one per context, so the joint CVaR is at least the average of the conditional ones, with equality if and only if f - t has the same VaR in almost all contexts. So a joint CVaR of at most 0 gives E t >= E CVaR_eta(f | x), and t(x) = VaR_eta(f | x) + constant reaches this. One size has t = m + rho s_0, so the VaR of f - t is (VaR(xi) - rho) s_0. It must be constant. The same inequality gives rho >= CVaR(xi) > VaR(xi), so s_0 is constant. Conversely, if s_0 is constant, calibration gives rho = CVaR(xi), so z0 minimizes the conditional CVaR. []

**Corollary 3 (average cost, one uncertain cost, target in every context).** Let gamma > 0, rho > 0, E xi = 0, let failures be counted and let the set use the true spread. The best decision minimizes m + (rho/(1+gamma)) s: it is the decision of a *smaller* size, while the promise keeps size rho. So decision focus helps if and only if the decision of size rho does not also minimize m + (rho/(1+gamma)) s. In the portfolio one ellipsoid does both: size rho/(1+gamma) and a center lowered by the same number in every entry.

*Proof.* The best promise for z is m + rho s, so the goal is (1 + gamma) m + rho s. In the portfolio, lowering all entries of the center by d raises every worst cost by d, because sum y = 1. []

## 5. One case is enough

**Theorem 13.** Let contexts have a positive density on an open connected set O. On O let there be finitely many certain constraints, affine in z, let the same ones be active at z0(x) throughout, with normals d_j(x), let the cap be slack and h_x, V_x differentiable at z0(x).
(a) *Target in every context,* one size calibrated in each context. Let grad h, grad V and the d_j be **continuous** in x. If they are linearly independent at one point x1 of O, decision focus strictly helps at every point near x1, hence with positive probability.
(a') If they are also **real-analytic** in x on O, it strictly helps at **almost every** point of O.
(b) *Average target, assumptions of Theorem 11.* Let grad h, grad V and the d_j be continuous and the d_j linearly independent at every point of O. If then no single kappa passes test (2) on all of O, decision focus strictly helps.

*Proof.* (a) The determinant of the Gram matrix of these vectors is continuous and positive at x1, hence near x1. Where it is positive there is a direction that lowers h, V and all active inequalities at once and keeps the equalities. A small step along it is strictly better, and the first step 2^{-i} that works is a measurable choice. (a') The determinant is real-analytic and not zero everywhere, so its zeros have measure zero (Mityagin 2015, arXiv 1512.07276, Prop. 0). (b) The coefficients of the d_j in (2) are unique and continuous, so for each kappa the points that pass form a closed set in O. The points that fail form an open set, which is not empty, so it has positive probability. By Theorem 12(a) z0 is not optimal. []

With whole numbers, hold them fixed at z0(x) and apply the theorem to the other entries. (If z0 is not optimal among these decisions, it is not optimal at all.) The theorem needs at least two free directions. This plays the role of "two tight uncertain constraints" in Theorem 2. Without the independence in (b) the claim is false: the normal cone can collapse at single contexts. **"Smooth" is not enough for (a'):** with two separate limits, costs 1 and 1 + beta(x), and beta infinitely differentiable but zero for x <= 1/2, the gain is 0 on half of the contexts. A change of the active constraints breaks (a') as well. Analyticity is assumed, not shown, for the LRO examples. For the newsvendor O can contain only contexts in which the same products are ordered, all of them if V is to be differentiable.

## 6. How much

**Theorem 14.**
(a) *One uncertain cost as in Corollary 2, counted, average target, any gamma.* Let s_0(x) **> 0 in almost every context,** E s_0 finite, T(rho) = eta, and T continuous and strictly decreasing with hazard lambda > 0 at rho. Let q(x) = s_0(x) / E s_0, W = E s_0 / lambda and K = cap/eta > 1.
(i) If the hazard is nondecreasing (for example normal) and eta q(x) is below the cap, decision focus gains at least **W E[ q log q ].**
(ii) If the hazard is nondecreasing and eta q(x) can exceed the cap, use r*(x) = min( c q(x), K ) with E r* = 1. The gain is at least W E[ q log r* ], which is positive unless q is constant.
(iii) If the hazard is nonincreasing from T^{-1}(cap) on, no change of the promise alone gains more than W E[ q log q ]. (If eta q(x) is below the cap, (i) and (iii) both hold for exponential tails, with equality.)
(iv) If s_0 = 0 with probability a > 0, then T(rho) = eta/(1 - a), and the limit in (i) becomes W ( E[ q log q ] + log(1 - a) ). It can be 0.
(b) *Local estimate.* Let Z(x) be convex, let h_x + kappa V_x have a minimizer over Z(x), and let m be the projection of the left side of (2) on the tangent cone of Z(x). If the second derivative along the segment from z0(x) to the minimizer is at least a > 0, then gap_x(kappa) <= |m|^2 / (2a). If z0 + m/b is in Z(x) and the second derivative along the segment to it is at most b, then gap_x(kappa) >= |m|^2 / (2b).
*Proof.* (a) Keep z0(x) and change only the promise: protect by s(x) with risk eta r(x), where r <= K and E r <= 1. Target and cap hold. If the hazard does not fall, -log T is convex with slope lambda at rho, so rho - s(x) >= log r(x) / lambda. Multiply by s_0(x) and average: the gain is at least W E[ q log r ]. (i) is r = q. (ii) c exists because E min(c q, K) rises continuously from at most 1 at c = 1 to K. For every allowed r, concavity of log gives E[ q log r ] <= E[ q log r* ] + E[ (q/r*)(r - r*) ]. Here q/r* = 1/c where r* < K, and q/r* >= 1/c where r* = K, where r - r* <= 0. So the last term is at most E[r - r*]/c <= 0: r* is the best choice, the only one by strict concavity, and r = 1 gives 0. (iii) Now rho - s <= log r / lambda, and E[ q log(r/q) ] <= log E r <= 0. (iv) Apply (i) to the contexts with s_0 > 0. Details: research_group/proofs_general/repaired.md, Section 7. (b) Write -gradient = m + n with n in N_x and m orthogonal to n. For z in Z(x) the decrease of h_x + kappa V_x is at most m'(z - z0) - a|z - z0|^2/2 <= |m|^2/(2a). At z = z0 + m/b it is at least |m|^2/b - |m|^2/(2b). []

**Why s_0 > 0 is needed.** Let s_0 be 0 or 1 with probability 1/2, with exponential tail, fixed z and eta = 0.1. W E[q log q] = 0.347, but the true gain is 0, because all contexts with s_0 = 1 are alike. The LRO inventory has s_0 = 0 in all contexts. For heavy tails (i) fails too: t(3) with spreads 1 and 3 gives 0.255 against a best promise of 0.228.

**A warning about (a).** This gain comes from the promise alone. The decisions stay the same. Contexts with a wide spread promise less caution, the others more. So always report the promise **and** the realized cost.

**The fixed-price formula** W KL(price share || risk share), with all shares taken at the one-size decision, is a first estimate for several rows and contexts (Theorems 3 and 4). For single risks it is a lower bound if prices do not move, log-tails are concave and the split "risk in proportion to price" respects the cap. For the joint count it is only an estimate: with two identical errors and prices 1 and 4 nothing can be gained, yet KL = 0.19. It can be far too large if rows share decisions and prices move (Theorem 8).

## 7. The three LRO examples

All numbers use the true distribution, no training and no estimation: what could the best rule gain over the ellipsoid with the true mean and covariance, at 10% violation on average over contexts? The scripts are in checks/, later and larger runs in research_group/crosscheck_general/. The cap is V_x <= 30%.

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

*What the ellipsoid uses.* The moments of demand **before it is cut at 0**. This is the stricter comparison. On 19,870 contexts the gain is 0.311 (standard error 0.006) against this set, and 0.344 against the ellipsoid with the true moments of the cut demand.
*The cap matters.* The gain is 0.261, 0.311, 0.340 at a cap of 20, 30, 50%. Contexts are the largest source only because the cap is loose: products alone give 0.086 and contexts alone 0.227 at 30%, but 0.086 and 0.083 (together 0.180) at 15%.

**Example 2: portfolio.** 14 rows: the promise, 3 sector budgets, 10 stock budgets. Returns multiply the weights.
- To a first approximation (returns are not normal, failures are joint) every tight budget would need y_l s_l = s_0, the spread of the portfolio return. This fails clearly: the promise carries 85% of the price and 21% of the risk, the stock budgets 15% of the price and 69% of the risk. This suggests, and the search confirms, that the best rule lets the promise fail more often and the budgets less.
- Contexts are a minor source, but not a negligible one. The formula gives them 3% (0.03 of the KL of 1.05). Found by search: 0.0310 if every context keeps its one-size violation, 0.0352 with one price of risk, so contexts add 12% (14% in 80 new contexts). Moving only the promises between contexts, with fixed decisions, gives 0.0069.
- The formula says 0.062 for the promise. The best rule found gains 0.035 (0.032 in the table, from an earlier search). A likely reason is that rows share decisions, so prices move.

| 40 contexts (loss) | Promise | Average, all draws | VaR90 | CVaR90 | Average, feasible draws |
|---|---|---|---|---|---|
| one size | 0.105 | -0.060 | 0.084 | 0.137 | -0.075 |
| best rule, goal = promise | 0.073 | -0.076 | 0.084 | 0.142 | -0.088 |
| best rule, goal = promise + average | 0.075 | -0.096 | 0.082 | 0.145 | -0.114 |
| best rule, CVaR as in training | 0.085 | -0.093 | 0.080 | 0.142 | -0.112 |

The average improves by more than half once it is part of the goal. VaR90 hardly moves and CVaR90 gets slightly worse.

**Example 3: inventory.** Ten shops share a fixed stock. Sales follow linear rules, so demands multiply the coefficients of the rules. 21 rows.
- One size makes revenue certain in all 200 contexts: the promise row carries no risk. The 20 rows "sell at most the stock" and "sell at most the demand" share the risk.
- Of these 20 rows, 1 to 10 per context (median 7) are tight with no uncertainty left, and they carry a median of 62% of the dual price. The formula and the test keep them certain (end of Section 3).
- Like for like, with these rows kept certain, the formula says that the promise can gain 0.81% and the best rule found gains 0.77% (0.62% if every context keeps its one-size violation). Choosing the size by context gains 0.1%. Whether making these rows uncertain gains more is open: the search was too weak.
- The average cost matters only where demand is low. There the best rule sells what is demanded and lets revenue vary: about 5% better average and fewer failures, for a promise that is about 1% worse.

| 100 contexts, all draws (cost, negative = profit) | Violation | Promise | Average | VaR90 | CVaR90 |
|---|---|---|---|---|---|
| one size | 0.089 | -457.0 | -456.5 | -259.0 | -197.8 |
| best rule, counted failures, goal = promise + average | 0.090 | -458.2 | -461.1 | -274.1 | -207.7 |
| one size | 0.095 | -457.4 | -457.0 | -259.3 | -198.0 |
| best rule, excess form (as in training) | 0.096 | -456.2 | -456.2 | -264.9 | -204.1 |

So the best linear rule found gains little on average (1%) and about 5% in the tails, on all draws. The excess form gives up part of it. The LRO paper reports 2% for the average, 15% for VaR90 and 21% for CVaR90, on feasible draws. Section 8 shows one way such numbers can arise.

**Which source matters where**

| | Several rows | Several contexts | Average cost |
|---|---|---|---|
| Newsvendor | some | **most** at a 30% cap, as much as rows at a 15% cap | little |
| Portfolio | **most** | 12 to 14% of the gain in the promise | much |
| Inventory | most of a small gain | little | only if demand is low |

These shares come from solving restricted problems. They overlap and are not the four terms of Theorem 12. The fourth source, wrong scenarios, is zero for the newsvendor and was not measured for the other two. The best rules above include it.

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
| LRO paper, Oracle | 0.090 | -456.8, -275.4, -207.1 | -457.3, -277.5, -210.2 |
| LRO paper, LRO from the Oracle | 0.096 | **-466.1, -315.9, -250.2** | -454.6, -285.9, -219.8 |

A set that is worse on average can show most of the gain in the table. The LRO paper keeps the three configurations with violation below 10% and the lowest VaR90 on feasible validation draws, then takes the lowest average. This favors such sets. **The trained sets do this** (research_group/audit, on the stored models of the paper; "all draws" was added there). In the 20% least profitable contexts the LRO sets fail in 37, 27 and 25% of the draws (linear, MLP, from the Oracle), their baselines in 7 to 10%. On all draws the average gain of LRO in the inventory disappears, and its gain in CVaR90 falls to less than half. The newsvendor is not affected, because only the promise can fail there.

## 9. Known or new

From a web search by an agent on 17 December 2026. "Not found" is no proof of novelty.

| Result | Known before |
|---|---|
| Thm 10(a) | **Known.** Hong, Huang, Lam (arXiv 1704.04342, Sec. 2.4.1, Thms 3, 4), several joint rows, no contexts. With contexts and one uncertain utility: Kiyani et al. (arXiv 2502.02561, Thm 2.3), and Conformal Robustness Control (ICLR 2026, Thm 3.1, seen only in a summary). Here it is stated for rows, contexts and integers together |
| Thm 10(b) | Not found, but hardly searched. Nearest topic: inverse robust optimization (Chassein, Goerigk, arXiv 1606.07380) |
| Thm 10(d) | **Known in substance.** Bertsimas, Gupta, Paschalidis 2012 (inverse Black-Litterman), Prop. 1, 3, eq. (15) |
| Thm 11 | **Built from known parts.** One multiplier for all contexts: Wang, Fu, Zeng 2018 (PMC6051551, Thm 1, for a yes/no treatment; read in full). No gap through Lyapunov, one multiplier: Aumann, Perles 1965; Ribeiro 2012, Thm 1; Kalogerias, Pougkakiotis (arXiv 2206.11948), also CVaR; for coverage Wang, Dobriban (arXiv 2602.00989). The upper limit is Everett 1963. "Smallest average gap = duality gap" for finitely many units: Hua, Baldick (arXiv 1605.05002). "Price of risk": Ono, Williams. New is only the use: an exact audit of any trained set |
| Thm 12 | Not found. The gradients are known for one row and for normal data (van Ackooij, Henrion 2014, 2016; also Tasche, arXiv 0708.2542). Lemma A for other densities was not found, but hardly searched. That an ellipsoid spreads risk evenly and that this is suboptimal: Vitus, Tomlin 2011. The within-context rule for normal data is in our October notes (Theorem 1), the four conditions as a list in our LRO paper |
| Cor. 2(b) | The inequality is known for coherent risk measures (arXiv 2210.13573, Sec. 2) |
| Thm 13 | Not found for estimated sets. The tool is Mityagin's lemma |
| Thm 14(a) | Not found. E[q log q] is the Theil index of the spreads |
| Thm 14(b) | Standard bound |
| Prop. 15 | Formula not found. The problem has been noticed: arXiv 2609.32465, App. A.1; arXiv 2510.04951, Sec. 5.2 |

## 10. Limits

1. Everything is about what a set **can** gain if the distribution is known. How much data it takes is answered only for fixed prices (Theorem 6).
2. Theorem 10(b): with an average cost the best rule may not be reachable by any set. Example: a single number u, f = m(z) + s(z) u, gamma > 0 (Corollary 3).
3. The test (2) is local when the problem is not convex, which is the normal case for counted failures.
4. Formula (1) for counted failures needs the conditions of Lemma A. They fail in most contexts of the newsvendor and of the inventory, because rows are tight with no uncertainty left. There the test compares only with rules that keep these rows certain.
5. In the checks for portfolio and inventory the best rule is a local optimum, so the true possible gain may be larger. No upper limit was computed.
6. The formula explains these three examples with the true law. As a prediction from data it failed its preregistered test on real power-system data (theory_when.md, Section 6b, and research_group/confirm).

# Appendix A. Full proof of Theorem 11

Written by an AI referee and gone over by a second one. **Please check first:** Step 3.

**Theorem 11, with all conditions.** k is the price called kappa in the text. A *finite rule* is a measurable z(.) with z(x) in Z(x) and E|h_x(z(x))|, E V_x(z(x)) finite. Assume
- (A1) P has no atoms; Z(x) is closed with measurable graph; h_x(z) and V_x(z) are real, jointly measurable, and lower semicontinuous in z;
- (A2) some finite rule has E V < eta;
- (A3) phi(eta) > -infinity, where phi(b) = inf { E h : finite rules with E V <= b };
- (A4) z0 is a finite rule with E V_x(z0(x)) = eta.

With m_k(x) = inf { h_x(z) + k V_x(z) : z in Z(x) } and gap_x(k) = h_x(z0) + k V_x(z0) - m_k(x) >= 0,

    E h_x(z0(x)) - phi(eta) = min over k >= 0 of E gap_x(k),

and the minimum is attained. E gap_x(k) may be +infinity for other k.

*Proof.*
**Step 1, phi is convex.** Let z1, z2 be finite rules with E V_i <= b_i and 0 < w < 1. The vector measure A -> ( E[1_A (h(z1) - h(z2))], E[1_A (V(z1) - V(z2))] ) is finite and has no atoms. By Lyapunov its range is convex. So some A has w times its total mass. The rule z1 on A, z2 elsewhere is finite and has exactly the averages w E h(z1) + (1-w) E h(z2) and w E V(z1) + (1-w) E V(z2).

**Step 2, multiplier.** By (A2) phi < infinity on [b0, infinity) for some b0 < eta. If phi(b) = -infinity for some b > eta, then convexity between b0 and b gives phi(eta) = -infinity, against (A3). For b0 < b < eta, phi(b) >= phi(eta). So phi is finite, convex and nonincreasing near eta. It has a subgradient -k* <= 0 there: phi(b) >= phi(eta) - k*(b - eta) for all b. For a finite rule with E V = b this gives E h + k* E V - k* eta >= phi(b) + k*(b - eta) >= phi(eta). Rules with E V <= eta show the reverse for the infimum. Hence

    inf over finite rules of E( h + k* V ) = phi(eta) + k* eta.     (i)

**Step 3, interchange.** For every k >= 0: inf over finite rules of E(h + kV) = E m_k.     (ii)
"At least" is clear. For "at most" fix e > 0 and let c_e = max(m_k, -1/e) + e > m_k. (A1) makes (x,z) -> h + kV + indicator of Z(x) a normal integrand. So m_k is measurable and there is a measurable z_e(x) in Z(x) with (h + kV)(z_e) <= c_e. Let A_N = { |h(z_e)| <= N, V(z_e) <= N }. Since h and V are real, A_N increases to the whole space. Let z_N = z_e on A_N and z0 elsewhere. This is a finite rule and

    E(h + kV)(z_N) <= E[ c_e 1_{A_N} ] + E[ (h + kV)(z0) 1_{not A_N} ].

The second term tends to 0. Since -1/e <= c_e <= ((h + kV)(z0))^+ + 2e, the first tends to E c_e. As e falls to 0, c_e decreases to m_k and is bounded above by an integrable function, so E c_e -> E m_k.

**Step 4.** By (i), (ii) and (A4), E h(z0) - phi(eta) = E[ h(z0) + k* V(z0) ] - E m_{k*} = E gap_x(k*). For any k and any finite rule with E V <= eta, E h >= E(h + kV) - k eta >= E m_k - k eta. So E h(z0) - phi(eta) <= E gap_x(k). []

**Corollary.** z0 is optimal if and only if one k makes z0(x) a minimizer of h_x + k V_x over Z(x) for almost every x. "If" needs neither (A1) without atoms nor (A2).

**Contexts with atoms.** "<=" always holds (Step 4). "=" can fail: research_group/proofs_general/checks/a11.txt has seven exact instances with three contexts, loss 0.0167 against 0.0191 in the first. Equality returns if randomized rules are allowed, or if h_x, V_x, Z(x) are convex.

# Appendix B. Lemma A: the gradient of the joint violation

Same source. The case c_l(z0) > 0 in Step 1 and remark 1 are later additions, read by a third agent. **Please check first:** Steps 3 to 5 (the two-row term is o(eps), and the limit under the integral).

**Lemma A.** Let u in R^d have density p, and g_l(z,u) = G_l(z)'u + c_l(z), l = 0..L, with G_l, c_l differentiable at z0. Assume
- (i) each row has G_l(z0) != 0, or is certain and not tight: G_l(z0) = 0 and c_l(z0) != 0. If a row of the second kind exists, E|u| is finite.
- (ii) the hyperplanes H_l = { u : g_l(z0,u) = 0 } of the rows with G_l(z0) != 0 are pairwise different.
- (iii) p(u) <= pi(|u|) with pi bounded, nonincreasing and integral of r^{d-1} pi(r) dr finite; and p is continuous at almost every point of each H_l (surface measure).

Then V(z) = P( max_l g_l(z,u) > 0 ) is differentiable at z0 and

    grad V(z0) = sum_l r_l grad_z g_l( z0, u_l^crit ),
    r_l = (1/|G_l|) * integral over H_l, other rows <= 0, of p,
    u_l^crit = mean of u under that (normalized) surface density,

the sum over rows with G_l(z0) != 0. r_l is the density of g_l at 0 times P(other rows hold | g_l = 0).

*Proof.* Write z = z0 + delta, eps = |delta|, a_l(u) = grad_z g_l(z0,u), which is affine in u, so |a_l(u)| <= M(1+|u|). Let D_l(u) = g_l(z0+delta,u) - g_l(z0,u). Then |D_l(u) - a_l(u)'delta| <= w(eps) eps (1+|u|) with w(eps) -> 0. So |D_l(u)| <= M' eps (1+|u|) for small eps, M' = M + 1. Let B_l, B_l^d be the events g_l > 0 at z0 and at z0 + delta.

**Step 1, certain rows.** The probability that such a row changes its status is at most P( M' eps (1+|u|) >= |c_l(z0)| ) = o(eps), because R P(|u| > R) -> 0 if E|u| is finite. If some c_l(z0) > 0, this row fails with probability 1 - o(eps) near z0. So V(z0 + delta) = V(z0) + o(eps) with V(z0) = 1, and the gradient is 0. The formula gives 0 too, because the other rows never all hold. If all c_l(z0) < 0, drop these rows.

**Step 2, one row.** Use u = v + (y/|G_l|) n_l with v in H_l, n_l = G_l/|G_l|, y = g_l(z0,u). Then du = dsigma(v) dy/|G_l|. If v_perp is v minus the point of H_l nearest to 0, then |u| >= |v_perp|, so p(u) <= pi(|v_perp|). The status of row l can change only on N_l = { |g_l(z0,u)| <= M' eps (1+|u|) }. For small eps, N_l lies in { |y| <= C eps (1+|v_perp|) }. Moreover

    K_l = integral over H_l of (1+|v_perp|) pi(|v_perp|) dsigma is finite,     (iii')

because in d-1 dimensions it is a constant times the integral of r^{d-2}(1+r) pi(r), and pi is bounded. (For d = 1, H_l is a point.)

**Step 3, two rows.** For l != k, H_l and H_k are different hyperplanes, so g_k(z0,v) != 0 for almost every v in H_l. For such v, and eps small enough (depending on v), no point of the line segment over v within |y| <= C eps (1+|v_perp|) is in N_k. So (1/eps) times the y-length of N_l and N_k over v tends to 0, and it is at most 2C(1+|v_perp|). With (iii') dominated convergence gives P(N_l and N_k) = o(eps).

**Step 4, reduction.** Outside all N_l nothing changes. On N_l, outside the other N_k, only row l can change, and it matters only if all other rows hold. So

    V(z0+delta) - V(z0) = sum_l E[ (1_{B_l^d} - 1_{B_l}) 1{ g_k(z0,u) <= 0 for k != l } ] + o(eps).

**Step 5, limit.** Let delta/eps -> e along a sequence. Put y = eps s. The l-th term divided by eps is

    (1/|G_l|) int_{H_l} dsigma(v) int ds [ 1{ s + D_l(u)/eps > 0 } - 1{ s > 0 } ] 1{others hold at u} p(u),    u = v + eps s n_l/|G_l|.

For almost every v: D_l(u)/eps -> a_l(v)'e, the indicator of the other rows tends to its value at v (g_k(z0,v) != 0), and p(u) -> p(v). The integrand is 0 for |s| > C(1+|v_perp|) and at most pi(|v_perp|). By dominated convergence with (iii') and int ( 1{s > -a} - 1{s > 0} ) ds = a, the limit is (1/|G_l|) int_{H_l, others <= 0} a_l(v)'e p(v) dsigma = r_l a_l(u_l^crit)'e. Every sequence has such a subsequence and the limit is linear in e. So V is differentiable. []

**Remarks.**
1. *Data cut at a bound (newsvendor, demand max(u_i, 0)).* The law is a finite mixture: for each set S of products with demand 0, the others have a density. Apply Lemma A to each part, with u_i = 0 inserted for i in S, and add. Conditions (i) to (iii) are needed on each part after inserting u_i = 0: two boundaries can coincide on a part though they differ in the full space. The envelope carries over, because integrating pi over the cut coordinates leaves a bounded decreasing function of the rest with the required finite integral. On such a part the row z_i - u_i of i in S is certain: broken if z_i > 0, which condition (i) allows. If z_i = 0 it is tight, Lemma A does not apply, and V really jumps, by the probability that u_i = 0 and the other rows hold, as soon as z_i > 0.
2. *Condition (i) is needed.* If a row is tight and certain at z0, V is in general not even continuous: all money in cash and promise equal to the cash return give V = 0, and V = 0.31 after moving 1e-8 into a risky asset (research_group/proofs_general/checks/a12.txt).
3. *Finite E|u| is needed* with certain rows: with 0.3, 0.5 or 1 degrees of freedom the difference quotients do not converge, with 1.5 and 4 they do. *Different boundaries are needed:* two rows with the same boundary give different one-sided slopes (research_group/crosscheck_general/out/lemmaA.txt).
4. *Excess form.* If E|u| is finite, P(max g = alpha) = 0, and ties between worst rows above alpha have probability 0, then (max_l g_l - alpha)^+ is differentiable in z almost surely with Lipschitz constant C(1+|u|), so dominated convergence gives (1) with r_l = P(row l worst, above alpha). Vanishing u-coefficients are allowed unless they create ties.
5. *Check.* (1) agrees with finite differences to 4e-11 for three rows, normal and t(4) returns.
