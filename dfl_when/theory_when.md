# When does decision-focused learning help if the constraints are uncertain? Statements and proofs

Draft 4, 16 December 2026. A separate agent refereed Drafts 1 and 2 by hand and then went over the repairs (reports/T4_math_review.md). All its corrections are in. No person has checked the proofs. **Data that multiply the decisions, the average cost, CVaR and the three LRO examples are in theory_general.md (Theorems 10 to 14).** Uses Propositions 1, 4, 5, 6, 8 of ../holistic_set/theory.md (called P1, P4, ...).

## 0. Setting

In context x: minimize c'z over z in Z subject to a_l'z + sigma_l xi_l <= b_l for l = 1..L. Means are inside b_l. Z may require whole numbers. All data may depend on x. The errors xi_l are standardized and their joint law does not depend on z. T_l(s) = P(xi_l > s) is continuous, strictly decreasing, and convex at all protections that can occur (normal tails are convex for s >= 0).

- **Protection vector** s: limit l keeps s_l standard deviations. C(s) is the optimal cost.
- **Statistical set, one size:** s = (rho, ..., rho), where rho is the smallest size whose decision meets the target. An ellipsoid fitted to the covariance does exactly this, because its margin for limit l is rho times the standard deviation of that limit's error.
- **Decision-focused set:** any set, any training. With uncertain right-hand sides, a set U acts only through the margins max { u_l : u in U }. So **every set is some protection vector s(x)**, and the results hold for all shapes and all training methods.
- **Single risks** p_l = T_l(s_l), total risk P = sum_l p_l. The exact joint violation is at most P and close to it when violations are rare and not strongly dependent.
- **Target:** eps, either in every context or on average over contexts.
- **Value of decision focus:** cost of the calibrated one-size set minus the best cost of any rule that meets the same target.

## 1. When it can never help

**Theorem 1.** Target in every context. Any cost, any Z, also whole numbers and nonconvex.
(a) *One uncertain constraint.* The spread sigma(z) may depend on z. If the set uses the true sigma(z) up to a common factor, one size per context loses nothing.
(b) *Several constraints with the same load,* a_l'z = alpha_l q(z) with alpha_l > 0, and constant spreads: one calibrated size loses nothing (P5a).

*Proof.* (a) z meets the target if and only if (b - a'z) / sigma(z) >= T^{-1}(eps). That is the robust constraint with size T^{-1}(eps). []

If the spreads have the wrong shape, (a) fails: true spreads 1 and 2, assumed 2 and 1, slacks 1.3 and 2, values 9 and 10.

## 2. When it helps: count the tight uncertain constraints

**Theorem 2.** Target in every context. Z is a polyhedron in R^n, spreads are constant, and the errors have a continuous, positive, log-concave joint density (for example normal with a nonsingular correlation matrix). Let z0 be the decision of the calibrated size. Assume that its violation is exactly eps, that z0 is the unique solution and a nondegenerate vertex, and that some point of Z has violation below eps. Let k be the number of uncertain limits that are tight at z0.

(a) If k >= 2, decision focus strictly helps for **almost every cost vector** c in R^n.
(b) If k = 1, one size is optimal if and only if -c is a nonnegative combination of v = sum_l r_l a_l / sigma_l and the normals of the tight certain constraints. Here r_l > 0 is the rate at which the violation falls when s_l grows. Except in a degenerate case (see the proof), this holds for an open set of costs.
(c) If k = 0, protection costs nothing and one size is optimal.

*Proof.* Let F be the set of z with violation at most eps. It is convex (Prekopa) and its boundary is smooth with normal v. v is not zero, since some point has violation below eps. By the assumption on Z, the costs for which z0 is best over F and Z together are exactly those with -c in cone(v) + cone(d_j : j tight certain constraint).
(a) At z0 exactly n constraints are tight, k uncertain and n - k certain ones, with independent normals. So this cone has dimension at most 1 + n - k <= n - 1, hence measure zero. It remains to see that only finitely many points z0 occur. Fix the choice of tight constraints. The set of sizes at which it is optimal does not depend on c: in a linear program the cost decides whether a choice is optimal, the right-hand side whether it is feasible. Only the smallest size in this set that meets the target can be the calibrated one. So each choice gives one point, and there are finitely many choices.
(b) The same cone now has dimension n. It overlaps the cone of costs for which z0 is the one-size decision: both contain t v plus large multiples of all d_j, because the coefficient of the tight a_l in v is positive at the smallest size that meets the target. (If that coefficient is zero the claim about an open set can fail.)
(c) z0 minimizes c'z over Z. []

**Any shape that ignores the cost.** The proof does not use equal protection. It works for every family of protections s(rho) with a calibrated size, and for fixed margins too. So: **fix any set in the space of the right-hand sides, or any family of such sets with a calibrated size, before the cost is known. For almost every cost at which it leaves two or more uncertain limits tight, it is not optimal.** Sets in larger spaces are different, see Section 8.

**Limits of the statement.** (i) The cost must vary in all directions. Maximize z1 subject to z1 + z2 + xi_1 <= 10 and z1 - z2 + xi_2 <= 10: two tight limits, yet one size is best by symmetry. (ii) k = 1 gives both answers. Maximize z1 + c z2 subject to z1 + xi_1 <= b, z2 + xi_2 <= 2.7, z2 <= 1 (normal, eps = 10%): one size is best for c >= 0.80 and loses 11% of the cost of protection at c = 0.1.

**Reading.** A perfect statistical model does not make the statistical set optimal. With two tight uncertain limits the answer to "does it help?" is yes. The real question is how much.

## 3. How much: price share against risk share

Take the calibrated one-size decision z0 and its slack vector s0_l = (b_l - a_l'z0) / sigma_l. This is rho on tight limits and more on the others. For each limit:
- **true risk** p_l = T_l(s0_l), **risk share** pi_l = p_l / P. Both can be counted on held-out data.
- price g_l = y_l sigma_l, with y an optimal dual of the linear program at s0. It is zero on limits with slack, or can be chosen so.
- hazard lambda_l = -T_l'(s0_l) / T_l(s0_l), and w_l = g_l / lambda_l: what the cost falls, to first order, if limit l may fail e times as often
- W = sum_l w_l, **price share** q_l = w_l / W.

**Theorem 3.** Z a polyhedron, constant spreads, some decision has total risk below P. Compare all sets with total risk at most P.
(a) *Upper limit.* For every optimal dual y, no set saves more than cap(y) = g's0 - inf { g's : sum_l T_l(s_l) <= P }. So the value is at most the smallest cap over all optimal duals. It is equal to it if no further dual becomes optimal on the way to the best split.
(b) *Formula.* If the tails are exponential, cap(y) = W KL(q || pi). If log T_l is concave (normal, logistic), cap(y) >= W KL(q || pi).
(c) *Zero.* One size is best if and only if some optimal dual has q = pi or all prices zero.

*Proof.* (a) C(s) >= C(s0) + g'(s - s0) for every optimal dual (P1), so C(s) >= C(s0) + max_y g'(s - s0). Near s0 this is an equality. Minimize over the convex set { sum_l T_l(s_l) <= P }. Min and max can be exchanged and the smallest cap is attained (Fenchel duality, Rockafellar 1970, Theorem 31.1; it applies because the set of optimal duals is a polyhedron and some decision has total risk below P). (b) is P2 and its proof: for exponential tails s_l is linear in log p_l, so every inequality there is an equality and the cheapest split is p = P q. (c) A cap is zero exactly if s0 minimizes g's over that set, that is, if q = pi or g = 0. If no cap is zero, the smallest one is positive. The right side of the inequality above then falls on a line from s0 to a split where it is below C(s0), and near s0 it equals C. So a short step on this line saves. []

**Wrong models are covered.** If the spreads are wrong, the one-size set has uneven true risks pi. Use these true risks and the true hazards. So decision focus helps when price share and true risk share differ, whatever the reason. A wrong model can even be better than the true one, if its errors push risk toward the expensive constraints.

**Rule of thumb.** As a share of the cost of protection g's0, the formula is about KL / (s lambda(s)). For normal errors s lambda(s) is 3.3 at s = 1.63 and 6.2 at s = 2.33. So large gains need very uneven prices.
*Example of our LRO paper:* prices 1 and 4, eps = 10%. Price shares 0.2 and 0.8, risk shares 0.5 and 0.5, KL = 0.193. The formula gives 5.8%, the true saving is 6.6%.

**Universal limit, any Z, any dependence, target in every context.** Every single limit must hold with probability 1 - eps. So no set saves more than C(rho, ..., rho) - C(t, ..., t) with t_l = T_l^{-1}(eps). This takes one more solve. At fixed prices and independent normal errors it is, as a share of the cost of protection, 21% for two limits, 30% for three, 44% for ten at eps = 10%, and 10% for two at eps = 1%. (Known as fixed risk relaxation, Ono et al. 2013.)

## 3b. Prices that move

When limits share decisions, shifting protection changes the prices, and the fixed-price formula can be far too large. R = { s : sum_l T_l(s_l) <= P }.

**Theorem 8.** For a symmetric positive semidefinite matrix M let

    value(M) = max over s in R of  g'(s0 - s) - (s - s0)'M(s - s0)/2.

(a) *Two-sided.* Suppose C(s) >= C(s0) + g'(s - s0) + (s - s0)'M1(s - s0)/2 for all s in R, and the opposite inequality with M2 holds at a vector that attains value(M2). Then

    value(M2)  <=  C(s0) - min { C(s) : s in R }  <=  value(M1).

(b) *Small differences.* Let every uncertain limit be tight with a positive price, and let C be twice continuously differentiable near s0 with second derivative M. This covers strictly convex costs, and one split shared by many contexts. As q_l / pi_l tends to 1 for every l,

    C(s0) - min { C(s) : s in R, s near s0 }  =  r'H^{-1}r / 2  +  smaller terms,
    H = W diag(pi) - diag( w_l lambda_l' / lambda_l^2 ) + diag(1/lambda) M diag(1/lambda),     r = w - kappa p,

with kappa chosen so that p'H^{-1}r = 0, if H is positive definite. With exponential tails and M = 0 this is (W/2) sum_l (q_l - pi_l)^2 / pi_l, the leading term of W KL(q || pi). A strong response of the relative prices makes the value small. If all prices rise together nothing changes.
(c) *Data that multiply the decisions.* (b) also holds when the spreads depend on z, with g_l = y_l sigma_l(z0), for the sum of single risks, if each standardized error keeps its law for every z. It then describes the best split near s0 only, because C need not be convex.

*Proof.* (a) Maximize both inequalities over s in R. (b) Write the risk of limit l as p_l exp(D_l). Then s_l - s0_l = -D_l/lambda_l - lambda_l' D_l^2 / (2 lambda_l^3) + ..., so the saving is w'D + sum_l w_l lambda_l' D_l^2 / (2 lambda_l^2) - D'diag(1/lambda) M diag(1/lambda) D / 2 + ..., subject to sum_l p_l (D_l + D_l^2/2) + ... = 0. With multiplier kappa, which is W/P to leading order, the maximum of r'D - D'HD/2 is at D = H^{-1}r. (c) The envelope theorem gives dC/ds_l = y_l sigma_l(z). []

In a single linear program prices are constant or jump. Then M = 0 and Theorem 3(a) is the right tool. Using average price changes in (b) is a rule of thumb, but it works well in the packing problems below (gain in % of the one-size value, target in every context, M from price changes over moves of 0.3):

| Limits per item | Fixed prices | Moving prices | True best split |
|---|---|---|---|
| 1 of 10 (separate) | 3.3 | 3.7 | 3.8 |
| 5 of 10 | 3.6 | 3.5 | 3.3 |
| 10 of 10 (all shared), two worlds | 4.9, 6.2 | 1.1, 1.4 | 0.9, 1.3 |

## 4. Between constraints and between contexts

Use pairs (x, l), with the price share q(x, l) and the risk share pi(x, l) over all pairs, both weighted by how often x occurs.

**Theorem 4.** Exponential tails and fixed prices. The target limits the average sum of the single risks, one size serves all contexts, and the best split keeps every protection where T is convex. Then

    value under an average target   = W KL(q || pi)
                                    = W KL(q_X || pi_X)   +   W sum_x q_X(x) KL( q(.|x) || pi(.|x) )
                                      between contexts         between constraints, inside each context

Under a target in every context, with one size calibrated in each context, only the second term remains.

*Proof.* Theorem 3(b) for all pairs, and the chain rule of KL. In context x alone the best split is p_l(x) = P(x) q(l|x). []

**Consequences.**
- *One uncertain constraint:* decision focus can help only under an average target, and only if the price share differs from the risk share between contexts. For one size with equal tails: only if price times spread differs between contexts. This completes Theorem 1(a).
- If one common size must meet the target in every context, add W sum_x q_X(x) log(eps / P(x)), where P(x) is the risk this size leaves in context x.
- An average target rewards contexts with a low price for being safe and expensive contexts for failing. If a floor on the protection binds, the formula is only an upper bound. Without a floor the best rule can give up on contexts and gain more than the formula.

## 5. Strict targets: light against heavy tails

**Theorem 5.** Equal tails, equal protection T^{-1}(eps/L), and prices g that stay the same at both protections for all small eps. Let eps go to 0.
(a) If T^{-1}(eps) / T^{-1}(eps/L) tends to 1 (normal, exponential, lognormal), the loss of one size as a share of the cost of protection tends to 0.
(b) If T(s) = k s^{-alpha} for large s, it tends to

    1 - ( sum_l g_l^{alpha/(1+alpha)} )^{(1+alpha)/alpha} / ( L^{1/alpha} sum_l g_l ),

which is positive unless all prices are equal.

*Proof.* (a) is the universal limit. (b) Minimize sum g_l s_l subject to k sum s_l^{-alpha} = eps. The solution has s_l proportional to g_l^{-1/(1+alpha)}. Insert it and divide by the cost of equal protection. The sign is Hoelder's inequality. []

As a share of the cost of protection the loss fades in (a), slowly for lognormal tails, and stays for power tails. For alpha = 2, (b) equals 1 - F^{-1/2}, where F is the risk factor in equation (21) of Caserta et al. 2026.

## 6. How much data it needs

**Setting.** Fixed positive prices, independent errors, n samples, eps small. The tails are exponential with known hazards lambda_l, but this is known only for risks up to about the levels used here, eps q_l. Everything else is unknown, in particular the level of each tail. (The errors need not have variance exactly 1. With a known body, that would reveal the level.) So the price shares q are known, the risks are not. pi is the risk share of the one-size set. Every rule keeps every protection where T_l is convex. All rules are compared at the same expected total risk eps, which is what calibration gives. Let

    A = (L - 1) / (2 n eps) = number of extra levels / (2 x number of violations in the data).

**Theorem 6.**
(a) *Learned split.* Protect limit l by the k_l-th largest of its n errors, k_l = (n + 1) eps q_l (whole numbers). If the exponential form holds for every error that can be chosen, its expected extra cost over the best split is exactly W [ sum_l q_l h(k_l) - h(n + 1) ], with h(k) = log k - digamma(k), which lies between 1/(2k) and 1/(2k) + 1/(12k^2). For one size with equal tails it is exactly W [ KL(q || pi) + h(K) - h(nL + 1) ], K = (nL + 1) eps / L. To first order, for equal hazards and small eps:

    learned split:  W A + W/(2 n eps)          one size:  W KL(q || pi) + W/(2 n eps)

So **decision focus pays if and only if KL(price share || risk share) > A.** (With unequal hazards one size pays W v/(2 n eps) more, where v is the squared coefficient of variation of the hazards under q.)
(b) *A safe mix.* Let L >= 4, let all hazards equal lambda, and let pi be close to q, of order (n eps)^{-1/2}. Let s_l be the learned protection, rho the one size, D the variance under q of lambda (s_l - rho), and a = max{ 0, 1 - (L - 3)/(n eps D) }. Protect limit l by

    rho + a (s_l - rho) - t,

where the common shift t restores the expected total risk eps. (To first order t = [ a (L - 3)/2 - 2 (1 - a) f ] / (n eps lambda), and t = 0 if a = 0, where f is the share of D that comes from limits with s_l < rho. In practice t comes from calibration.) The loss is at most W min{ A, KL + 1/(n eps) } + W/(2 n eps), to first order. So the mix is never worse than the learned split and at most W/(n eps) worse than one size.
(c) *No method does much better.* Let all hazards be equal. Take any rule with expected total risk at most eps, trained in any way on the n samples. Over all problems of this kind with KL(q || pi) <= kappa its worst expected loss is at least

    W [ 0.8 kappa A / (kappa + A) + 1/(2 n eps) ]   >=   W [ 0.4 min{ kappa, A } + 1/(2 n eps) ],

to first order as n eps grows and kappa goes to 0. For known kappa the better of one size and the learned split has W [ min{ kappa, A } + 1/(2 n eps) ]. **So in the worst case no method beats the rule in (a) by more than a factor 2.5. The mix in (b) is within a factor 3 for every kappa, without knowing it.**

*Proof.* Write the true risk of limit l as eps q_l exp(D_l). The cost is W sum_l q_l (-D_l) above the best. Adding the price W/eps for every unit of total risk gives the loss W sum_l q_l (e^{D_l} - 1 - D_l) >= 0. At expected total risk eps both have the same mean, and at a smaller expected risk the extra cost is larger than the loss.
(a) The k-th largest of n errors has true tail probability with law Beta(k, n + 1 - k), whose mean is k/(n + 1) and whose logarithm has mean digamma(k) - digamma(n + 1). For one size apply this to the nL pooled errors.
(b) To first order log(risk) of the learned split is off by zeta_l, independent with variance 1/(n eps q_l), and the loss is (W/2) sum_l q_l D_l^2. In the coordinates sqrt(q_l) D_l the noise has the same variance 1/(n eps) in every direction, and the common level is orthogonal to the L - 1 differences. So the mix is the positive-part James-Stein estimator in L - 1 dimensions, with one size as the center. Its risk is at most (W/(2 n eps)) [ d - (d - 2)^2 / (d - 2 + delta) ] <= (W/(2 n eps)) min{ d, 2 + delta }, with d = L - 1 and delta = 2 n eps KL. Two effects move the total risk of the mix without t. Averaging protections averages the risks geometrically, which lowers the log of the total risk by a(1 - a) D/2 = a (L - 3)/(2 n eps). And a is large when the learned split is far from one size, where its true risk tends to be higher. This adds 2 (1 - a) f/(n eps) on average (integration by parts, as in Stein's identity). The shift t cancels both.
(c) It is enough to look at one family of problems. Take one common threshold u. Let limit l exceed it with probability (1 + eta) eps q_l exp(theta_l), fix the law below u, and let it be exponential with hazard lambda above. At theta = 0 one size is best. The counts N_l of errors above u are sufficient for theta. They are independent binomials, so for large n eps and small eps the problem is to estimate theta from independent normal observations with variance 1/((1 + eta) n eps q_l) under the loss in (b) (local asymptotic minimax theorem). The common level is free and costs W/(2 n eps). The L - 1 differences lie in a ball with squared radius 2 kappa. The best linear rule on this ball has risk W kappa A/(kappa + A), and no rule is better than 1/1.25 of that (Donoho, Liu, MacGibbon 1990). Let eta go to 0 last. []

**More trust, more data.** If the exponential shape is trusted up to m times the risk levels used here, count there: the data then hold m times as many useful errors, and A falls by the factor m.

**A test on data.** The true KL is not known. Count the violations of the one-size set on every limit, N_l, with sum N. The plug-in value KL^ = sum_l (N_l/N) log( (N_l/N) / q_l ) is too high by A on average, to first order. (For small differences both directions of the KL agree. This one stays finite when a limit has no violation.) So W (KL^ - 2A) estimates the net gain, and the learned split is worth it if

    2 N KL^  >  2 (L - 1).

The left side is the likelihood-ratio statistic for "violations are spread like prices", and the rule is AIC. In words: **decision focus pays when the data can show that violations do not fall where protection is expensive.** In checks/training.py (six limits, 50 violations) the plug-in value is too high by 50 to 54 for A = 50 (in 1/1000) as long as KL is below 1.6 A, and by more for larger KL, where the choice is clear anyway. The rule picks the learned split in 8% of the cases if KL = 0 and in 95% if KL = 3.4 A.

**How the split is learned matters.**
- *Prices and hazards first (the split above):* loss W A. If the hazards are estimated from the same violations, about 2 W A.
- *Direct training: minimize the cost subject to the number of violations counted in the data.* The loss falls only like (n eps)^{-2/3}. In checks/training.py it is 1.8, 2.9, 4.9, 7.3 times the loss of the split above with 25, 100, 400, 1,600 violations. (Standard for counted losses, Kim and Pollard 1990; not proved here. Training with a smooth constraint such as CVaR, as in our LRO paper, is not covered.)
- *Prices and a trusted tail shape:* no extra violations needed. Both sets then share the same error in the spreads, and the price split is better at every large n.

**Other tails, dependence, contexts.**
- *Normal tails.* For small price differences the data needed is (s/lambda)^2 times the rule, about 0.64 to 0.76. Take q at the best split.
- *Dependent errors.* For the sum of single risks, positive dependence makes the learned split cheaper to estimate. For the joint violation the rule can be wrong: with identical errors one size is best, whatever the prices.
- *Contexts (sketch).* Let a rule with d parameters, not counting the common level, set s_l(x) = theta'phi(x, l) under an average target. Fit it by quantile regression in which limit l in context x gets risk eps q_l(x), with weights proportional to the hazards. The sandwich formula gives W d / (2 n eps) above the best rule of this form. checks/learncost_ctx.py finds 0.026, 0.013, 0.060, 0.019 against 0.030, 0.010, 0.060, 0.020.

## 7. Whole numbers

**Theorem 7.**
(a) *One problem.* The value is at most the cap of P1 at s0 = (rho, ..., rho) with budget eps, plus the gap to the relaxed problem. As similar units are added, the value of unequal over equal protection tends to the value in the relaxed problem (P8c, d).
(b) *Learned rules, separate limits.* Let z_l be a whole number limited only by z_l + sigma_l xi_l <= b_l, with value v_l > 0 per unit. Let the fractional part of b_l be uniform, and independent of the errors and of everything the rule sees. Then for every such rule s(x)

    expected value = the same as in the relaxed problem, minus v_l / 2 for every limit,
    risk of limit l = T~_l(s_l), with T~_l(s) = average of T_l(s + t / sigma_l) over t in [0, 1].

So a learned rule helps in the whole-number problem if and only if it helps in the relaxed problem with the tails T~_l, and by the same amount.

*Proof.* z_l = floor(b_l - s_l sigma_l) = b_l - s_l sigma_l - t, with t uniform on [0, 1) whatever s_l is. []

**Reading.** Under an average target, fixed protections are also best among rules that do see b_l, because the risk of one more unit depends on the slack only. If every single problem must meet the target, there is more to gain: risk can move from limits with rounding slack to limits that just miss a unit. A rule that does not see b_l cannot use this. Re-solving the single problem can.

**Theorem 9 (no simple test).** For integer linear programs with two independent normal uncertain constraints, it is NP-hard (weakly) to decide whether some unequal protection strictly beats the calibrated one size. This holds even if the one-size decision is given.

*Proof.* From subset sum: positive integers a_1, ..., a_n and B. Items have sizes 2a_1, ..., 2a_n and one extra item has size 2B - 1. Let B' = 2B, eps = 10%, and let both errors be standard normal and independent.
- Block 1: choose items with total size q, limit q + xi_1 <= B' + 1.5, value q.
- Block 2: choose nothing, option 1 (load 1, value 1) or option 2 (load 1.3, value 1.5), limit load + xi_2 <= 3.

Selections with the extra item have q = B' - 1 or q >= B' + 1. So q = B' is possible if and only if some a_i sum to B, and q = B' - 1 is always possible, with the extra item alone and in no other way. The slacks are B' + 1.5 - q in block 1, and 3, 2 or 1.7 in block 2. The joint violation is 8.8% for (q = B', option 1), 10.8% for (q = B', option 2), and 5.1% or less for (q <= B' - 1, option 2). Any q >= B' + 1 has slack at most 0.5 and breaks the target.
- *One size.* Sizes up to 1.5 allow q = B' and option 2. If q = B' is possible they return (B', option 2), which breaks the target, or an even larger q. Sizes just above 1.5 return (B' - 1, option 2), which meets it. If q = B' is not possible, (B' - 1, option 2) is returned already at 1.5 or below. Larger sizes return nothing better. So in both cases the one-size decision is the extra item with option 2, value B' + 0.5.
- *Best decision.* If q = B' is possible, protection (1.5, 2) returns (B', option 1) with value B' + 1, which is strictly better. If not, every allowed decision has q <= B' - 1, and the one-size decision is best.

So unequal protection helps if and only if some a_i sum to B. []

For linear programs one more small linear program decides the same question for the sum of single risks: is there an optimal dual with q = pi or all prices zero (Theorem 3(c))? For the joint violation of independent errors, use p_l / (1 - p_l) in place of p_l.

## 8. What decision focus cannot do

With the true model and a target in every context, no set beats the solution of the joint chance-constrained problem, and the set with that solution's margins equals it. So the value of decision focus is exactly what one size loses against that optimum. A learned rule is a cheap substitute for solving that problem every time. Under an average target with a floor, solving context by context is not enough either: all contexts must share one price of risk.

**Sets in larger spaces.** The results concern sets in the space of the right-hand sides, with each constraint protected on its own. A closed convex feasible region is always one robust linear constraint with a set in a larger space. That set can be built from the distribution and the constraint data, without the cost. It is then exact for every cost. So the paper must fix the allowed shapes in its first definition.

## 9. Known or new

From reports T1, T2, T3 and a few extra searches. "Not found" is not proof of novelty.

| Result | Known before |
|---|---|
| Thm 1(a) | Textbook (Boyd, Vandenberghe 2004, Sec. 4.4.2; Calafiore, El Ghaoui 2006, Thm 2.1; our LRO paper for CVaR) |
| Thm 2 | Not found. Closest: the two-constraint example in our LRO paper |
| Thm 3(b) | **Our own October notes** (cvxro_experiments/experiments/inventory/analysis/WHY_LRO_BEATS_PRETRAIN.md, Theorem 2) have the normal case for small differences: relative loss = Var(log(price x spread)) / (2 s^2). The best split for exponential costs is in Chen, Li 2016 (arXiv 1605.08481, Sec. 4). "Loss = KL" is known for betting (Kelly). Hazards, dual prices and the lower bound not found |
| Thm 3(c) | It is the optimality (KKT) condition. Normal case with equal protection: October notes, Theorem 1. Same rule in inventory (Mitchell 1982, Thms 1, 2; Teunter et al. 2017), risk budgeting (Bruder, Roncalli 2012), multiple testing (Wasserman, Roeder 2006). Mitchell also asks when uneven service pays, but answers with computed two-item examples: no theorem, no dual prices, nothing on data |
| Thm 4 | One constraint, average target: Kiyani et al. 2025 (arXiv 2502.02561, Thm 3.2). Splitting the gain in two parts not found |
| Thm 5 | Largely known: arXiv 2504.07728, Thm 5.2; arXiv 2604.25202, eq. (6) |
| Thm 6 | "Extra parameters must pay for themselves" is classical in statistics (AIC, James-Stein; arXiv 2608.01082). Similar thresholds: pooling (Chen et al., JMLR 2023, Thm 8), decision-focused fitting under a wrong model (Lan et al., arXiv 2510.18215), forecast weights (Elliott, Liao 2025). No theorem found that compares a trained with an estimated uncertainty set and counts the sampling error |
| Thm 7(a) | Vujanic et al., arXiv 1411.1973; Aubin, Ekeland 1976 |
| Thm 7(b), 8 | Not found. Short computations |
| Thm 9 | Finding the best split is strongly NP-hard (Xie, Ahmed, Jiang 2022, Thm 8). Deciding whether any split helps, given the one-size decision, not found |

## 10. Checks (checks/, all synthetic, seconds of computing)

| File | What it shows |
|---|---|
| tight | Two or more tight limits: loss in 28 of 28 problems. One: no loss in 21 of 33. None: no loss |
| kl_contexts | Formula against measured gain, 12 worlds: 3.0 and 3.4% for separate limits, 3.1 and 2.7% half shared, 5.8 and 1.2% all shared |
| prices_move | Theorem 8, table in Section 3b |
| kl_portfolio | Portfolio, inside the estimated model: the formula gives about 70% of the best gain |
| learncost, learncost_ctx | Theorem 6 without and with contexts |
| training | Exact version of Theorem 6(a), training by counting, the test on data, the mix. At equal expected risk (six limits, 50 violations, in 1/1000 of W) the mix costs 26, 37, 51, 60 for KL = 0, 21, 80, 277. One size costs 10, 31, 90, 287 and the learned split 61 to 65. With the first-order t the expected risk is within 0.25% of eps |
| hard | Theorem 9 in 400 of 400 random cases |

## 11. Open

1. Whole-number problems with shared decisions: useful sufficient conditions.
2. Uncertain data that multiply the decisions: theory_general.md gives the exact value (Theorem 11) and a test (Theorem 12). A simple formula for the size of the gain is still missing when prices move.
3. Theorem 6 when prices move, when hazards are unknown, and for the joint violation under dependence.
4. Theorem 6 with contexts as a full proof.
