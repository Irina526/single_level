# When does decision-focused learning help if the constraints are uncertain? Statements and proofs

Draft 5, 17 December 2026. Draft 4 went through a second round of AI referees (research_group/proofs_simple, research_group/crosscheck_step4). It had false sentences after Theorems 2 and 6 and a wrong second part in Theorem 4. These are corrected here, and the full proofs of Theorems 2 and 6(c) are in Appendices A and B. Theorem 16 is new. A fresh agent refereed it and the other late repairs (research_group/crosscheck_new), and its corrections are in. **Machine-checked in Lean (../lean/README.md): Theorems 2(a), (a'), (c), (d), 3(a) and (b) for exponential tails, the lower limit in 3(b), 3(c) at fixed prices, 4, 8(a) and 16. No person has checked the other proofs, or that the Lean statements say the same as the text.** **Data that multiply the decisions, the average cost, CVaR and the three LRO examples are in theory_general.md (Theorems 10 to 14).** Uses Propositions 1, 4, 5, 6, 8 of ../holistic_set/theory.md (called P1, P4, ...).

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

**Theorem 2.** Target in every context. Z is a polyhedron in R^n, spreads are constant, and the errors have a positive, log-concave joint density (for example normal with a nonsingular correlation matrix; perfectly correlated errors are excluded). Some point of Z has violation below eps. Everything is fixed except the cost c. Let z0 = z0(c) be the decision of the calibrated size rho(c), let k be the number of uncertain limits that are tight at z0, and let d_j, j in J, be the normals of the tight certain constraints.

(a) For **almost every cost vector** c in R^n: if the normals d_j, j in J, have rank at most n - 2, decision focus strictly helps. This is so if z0 is a nondegenerate vertex (exactly n tight constraints with independent normals, an equality counted once) and k >= 2.
(a') Nondegeneracy is the normal case: for almost every right-hand side b and almost every c, k >= 2 alone is enough.
(b) If k = 1, z0 is a nondegenerate vertex, its violation is exactly eps and rho(c) is above the smallest size allowed, then one size is optimal if and only if -c is a nonnegative combination of v = sum_l r_l a_l / sigma_l and the d_j. Here r_l > 0 is the rate at which the violation falls when s_l grows. Except in a degenerate case (Appendix A), this holds for an open set of costs.
(c) If k = 0, protection costs nothing and one size is optimal.
(d) *Any set fixed before the cost is known.* Fix the margins s_l sigma_l. For almost every b and almost every c: if the decision of this set meets the target and leaves two or more uncertain limits tight, it is not optimal.

*Idea of the proof* (complete in Appendix A). The decisions with violation at most eps form a convex set with a smooth boundary. So z0 can be best only if -c lies in the cone of v and the d_j. With two tight uncertain limits this cone has dimension at most n - 1, hence measure zero. And only finitely many points z0 occur, because the sizes at which a given choice of tight constraints is optimal do not depend on c.

**Any shape that ignores the cost.** Part (d) holds for every shape of set in the space of the right-hand sides, because such a set acts only through its margins. "For almost every right-hand side" cannot be dropped. In example (ii) below the box with margins (1.5716, 1.7) leaves both uncertain limits tight for every c > 0, and it is optimal for every c >= 0.80, because the certain limit z2 <= 1 is tight too. A box built from the best margins for one cost has all its limits tight, so this exception is typical for designed sets. Sets in larger spaces are different, see Section 8.

**Limits of the statement.** (i) The cost must vary in all directions. Maximize z1 subject to z1 + z2 + xi_1 <= 10 and z1 - z2 + xi_2 <= 10: two tight limits, yet one size is best by symmetry. (ii) k = 1 gives both answers. Maximize z1 + c z2 subject to z1 + xi_1 <= b, z2 + xi_2 <= 2.7, z2 <= 1 (normal, eps = 10%): one size is best for c >= 0.80 and loses 11% of the cost of protection at c = 0.1.

**Reading.** A perfect statistical model does not make the statistical set optimal. With two tight uncertain limits the answer to "does it help?" is almost always yes. The real question is how much, and how much of it can be learned.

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

(b) *Small differences.* Let every uncertain limit be tight with a positive price, and let C be twice continuously differentiable near s0 with second derivative M. This covers strictly convex costs, and one split shared by many contexts. Let the T_l be twice continuously differentiable near s0 with positive hazards. Along the sequence the second derivative of C must be M + o(1) near s0, uniformly, the smallest eigenvalue of H (below) must stay above a positive constant, and "near" means a fixed small ball. As q_l / pi_l tends to 1 for every l,

    C(s0) - min { C(s) : s in R, s near s0 }  =  r'H^{-1}r / 2  +  smaller terms,
    H = W diag(pi) - diag( w_l lambda_l' / lambda_l^2 ) + diag(1/lambda) M diag(1/lambda),     r = w - kappa p,

with kappa chosen so that p'H^{-1}r = 0. With exponential tails and M = 0 this is (W/2) sum_l (q_l - pi_l)^2 / pi_l, the leading term of W KL(q || pi). A strong response of the relative prices makes the value small. If all prices rise together nothing changes.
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

Under a target in every context, with one size calibrated in each context, only the second term remains, **computed with the risk shares pi(.|x) of the size calibrated in context x.** If the hazards are equal inside each context, these are the risk shares of the common size. If not, they differ: with two contexts and hazards 1 and 3 in each, the common size gives 2.605 and the true value is 4.327 (research_group/proofs_simple/checks/thm4_check.txt).

*Proof.* Theorem 3(b) for all pairs, and the chain rule of KL. For the target in every context apply Theorem 3(b) in each context at its own calibrated size. []

The formula is the value among rules that keep every protection where T is convex. How it splits further into "one split common to all contexts" and "a split that depends on the context": research_group/step4_contexts/theorem.md, Theorem 6.

**Consequences.**
- *One uncertain constraint:* decision focus can help only under an average target, and only if the price share differs from the risk share between contexts. For one size with equal tails: only if price times spread differs between contexts. This completes Theorem 1(a).
- If one common size must meet the target in every context, add W sum_x q_X(x) log(eps / P(x)), where P(x) is the risk this size leaves in context x.
- An average target rewards contexts with a low price for being safe and expensive contexts for failing. If a floor on the protection binds, the formula is only an upper bound. Without a floor the best rule can give up on contexts and gain more than the formula.

## 5. Strict targets: light against heavy tails

**Theorem 5.** Equal tails, equal protection T^{-1}(eps/L), and prices g that stay the same at both protections for all small eps. The problem stays feasible as eps goes to 0.
(a) If T^{-1}(eps) / T^{-1}(eps/L) tends to 1 (normal, exponential, lognormal), the loss of one size as a share of the cost of protection tends to 0.
(b) If T(s) = k s^{-alpha} for large s, it tends to

    1 - ( sum_l g_l^{alpha/(1+alpha)} )^{(1+alpha)/alpha} / ( L^{1/alpha} sum_l g_l ),

which is positive unless all prices are equal.

*Proof.* (a) is the universal limit. (b) Minimize sum g_l s_l subject to k sum s_l^{-alpha} = eps. The solution has s_l proportional to g_l^{-1/(1+alpha)}. Insert it and divide by the cost of equal protection. The sign is Hoelder's inequality. []

As a share of the cost of protection the loss fades in (a), slowly for lognormal tails, and stays for power tails. Part (b) is about the equal split. Other sets with one calibrated number can do better under power tails: scaling a CVaR-based solution has a vanishing relative gap (arXiv 2504.07728, Prop. 5.1). For alpha = 2, (b) equals 1 - F^{-1/2}, where F is the risk factor in equation (21) of Caserta et al. 2026.

## 6. How much data it needs

**Setting.** Fixed positive prices, independent errors, n samples, eps small. The tails are exponential with known hazards lambda_l, but this is known only for risks up to about the levels used here, eps q_l. Everything else is unknown, in particular the level of each tail. (The errors need not have variance exactly 1. With a known body, that would reveal the level.) So the price shares q are known, the risks are not. pi is the risk share of the one-size set. Every rule keeps every protection where T_l is convex. All rules are compared at the same expected total risk eps, which is what calibration gives. Let

    A = (L - 1) / (2 n eps) = number of extra levels / (2 x number of violations in the data).

**Theorem 6.**
(a) *Learned split.* Protect limit l by the k_l-th largest of its n errors, k_l = (n + 1) eps q_l (whole numbers). If the exponential form holds for every error that can be chosen, its expected extra cost over the best split is exactly W [ sum_l q_l h(k_l) - h(n + 1) ], with h(k) = log k - digamma(k), which lies between 1/(2k) and 1/(2k) + 1/(12k^2). For one size with equal tails it is exactly W [ KL(q || pi) + h(K) - h(nL + 1) ], K = (nL + 1) eps / L. To first order, for equal hazards and small eps:

    learned split:  W A + W/(2 n eps)          one size:  W KL(q || pi) + W/(2 n eps)

So **the full learned split beats one size if and only if KL(price share || risk share) > A.** (With unequal hazards and pi close to q, one size pays W v/(2 n eps) more, where v is the squared coefficient of variation of the hazards under q. In general the factor 1 + v is E_q[lambda] E_pi[lambda^2] / E_pi[lambda]^3, with means under q and pi. It can be below 1.) This is not the condition for decision focus to pay, because one need not go all the way:
(a') *Partial move.* Let all hazards be equal and KL = KL(q || pi) of order 1/(n eps). Move the protections by a fixed fraction a from one size toward the learned split and restore the expected total risk with a common shift. To first order

    loss = W [ (1 - a)^2 KL + a^2 A + 1/(2 n eps) ].

It beats one size if and only if KL > A a/(2 - a). For half a move this is KL > A/3. The best move a = KL/(KL + A) gains **W KL^2/(KL + A)** over one size, to first order, for every KL of this order. It needs KL, which (b) replaces by an estimate.
(b) *A safe mix.* Let L >= 4, let all hazards equal lambda, and let pi be close to q, of order (n eps)^{-1/2}. Let s_l be the learned protection, rho the one size, D the variance under q of lambda (s_l - rho), and a = max{ 0, 1 - (L - 3)/(n eps D) }. Protect limit l by

    rho + a (s_l - rho) - t,

where the common shift t restores the expected total risk eps. (To first order t = [ a (L - 3)/2 - 2 (1 - a) f ] / (n eps lambda), and t = 0 if a = 0, where f is the share of D that comes from limits with s_l < rho. This expression was checked by simulation, not derived again by the second referee. In practice t comes from calibration.) The loss is at most W min{ A, KL + 1/(n eps) } + W/(2 n eps), to first order. So the mix is never worse than the learned split and at most W/(n eps) worse than one size.
(c) *No method does much better.* Let all hazards be equal. Fix L, q, the hazard, a floor s_low under the protections and eta > 0. Consider all problems whose tails are exponential for risks up to (1 + eta) eps q_l and convex above the floor, with KL(q || pi) <= kappa (class P in Appendix B). Take any rule, trained in any way on the n samples and possibly randomized, whose expected total risk is at most eps in every one of these problems. As eps goes to 0 and n eps to infinity, for any kappa (it may change with n), its worst expected loss is at least, to first order,

    W [ 0.8 kappa A / ((1 + eta) kappa + A) + 1/(2 (1 + eta) n eps) ].

For small eta this is at least W [ 0.4 min{ kappa, A } + 1/(2 n eps) ]. For known kappa the better of one size and the learned split has W [ min{ kappa, A } + 1/(2 n eps) ]. **So in the worst case no method beats the better of the two by more than a factor 2.5 (1 + eta). The mix in (b) is within a factor 3 for every kappa and small eta, without knowing kappa.** The floor is needed: without it a rule could give up on one limit with a small probability and lower its expected cost without end.

*Proof.* Write the true risk of limit l as eps q_l exp(D_l). The cost is W sum_l q_l (-D_l) above the best. Adding the price W/eps for every unit of total risk gives the loss W sum_l q_l (e^{D_l} - 1 - D_l) >= 0. At expected total risk eps both have the same mean, and at a smaller expected risk the extra cost is larger than the loss.
(a) The k-th largest of n errors has true tail probability with law Beta(k, n + 1 - k), whose mean is k/(n + 1) and whose logarithm has mean digamma(k) - digamma(n + 1). For one size apply this to the nL pooled errors.
(b) To first order log(risk) of the learned split is off by zeta_l, independent with variance 1/(n eps q_l), and the loss is (W/2) sum_l q_l D_l^2. In the coordinates sqrt(q_l) D_l the noise has the same variance 1/(n eps) in every direction, and the common level is orthogonal to the L - 1 differences. So the mix is the positive-part James-Stein estimator in L - 1 dimensions, with one size as the center. Its risk is at most (W/(2 n eps)) [ d - (d - 2)^2 / (d - 2 + delta) ] <= (W/(2 n eps)) min{ d, 2 + delta }, with d = L - 1 and delta = 2 n eps KL. Two effects move the total risk of the mix without t. Averaging protections averages the risks geometrically, which lowers the log of the total risk by a(1 - a) D/2 = a (L - 3)/(2 n eps). And a is large when the learned split is far from one size, where its true risk tends to be higher. This adds 2 (1 - a) f/(n eps) on average (integration by parts, as in Stein's identity). The shift t cancels both.
(a') and (c): Appendix B. []

**More trust, more data.** If the exponential shape is trusted up to m times the risk levels used here, count there: the data then hold m times as many useful errors, and A falls by the factor m.

**A test on data.** The true KL is not known. Count the violations of the one-size set on every limit, N_l, with sum N. The plug-in value KL^ = sum_l (N_l/N) log( (N_l/N) / q_l ) is too high by A on average, to first order. (For small differences both directions of the KL agree. This one stays finite when a limit has no violation.) So W (KL^ - 2A) estimates the net gain of the full learned split, and it is worth it if

    2 N KL^  >  2 (L - 1).

The left side is the likelihood-ratio statistic for "violations are spread like prices", and the rule is AIC. In words: **the full split pays when the data can show that violations do not fall where protection is expensive.** The mix in (b) needs no such test. In checks/training.py (six limits, 50 violations) the plug-in value is too high by 50 to 54 for A = 50 (in 1/1000) as long as KL is below 1.6 A, and by more for larger KL, where the choice is clear anyway. The rule picks the learned split in 8% of the cases if KL = 0 and in 95% if KL = 3.4 A.

**How the split is learned matters.**
- *Prices and hazards first (the split above):* loss W A. If the hazards are estimated from the same violations, about 2 W A.
- *Direct training: minimize the cost subject to the number of violations counted in the data.* The loss falls only like (n eps)^{-2/3}. In checks/training.py it is 1.8, 2.9, 4.9, 7.3 times the loss of the split above with 25, 100, 400, 1,600 violations. (Standard for counted losses, Kim and Pollard 1990; not proved here. Training with a smooth constraint such as CVaR, as in our LRO paper, is not covered.)
- *Prices and a trusted tail shape:* no extra violations needed. Both sets then share the same error in the spreads, and the price split is better at every large n.

**Other tails, dependence, contexts.**
- *Normal tails.* For small price differences the data needed is (s/lambda)^2 times the rule, about 0.64 to 0.76. Take q at the best split.
- *Dependent errors.* For the sum of single risks, positive dependence makes the learned split cheaper to estimate. For the joint violation the rule can be wrong: with identical errors one size is best, whatever the prices.
- *Contexts.* With contexts and d free parameters besides the common level, research_group/step4_contexts/theorem.md proves more than (c): the best possible worst-case loss is, to first order, W/(2m) [ 1 + r_d(2 m KL) ] with m = (1 + eta) n eps and r_d the minimax risk of d bounded normal means. The full learned split loses W (d + 1)/(2m). checks/learncost_ctx.py finds 0.026, 0.013, 0.060, 0.019 for the part W d/(2 n eps), against 0.030, 0.010, 0.060, 0.020. **No general number of violations per parameter is enough.** At 5 per parameter the first-order formula holds for balanced contexts and exponential tails. It is too low by a factor 2 with a rare context and unequal prices, 2 to 3 if the tail is steeper just below the trusted part, and about 3 if violations come in blocks of three (research_group/crosscheck_step4).

## 6b. When prices and risks have moved

A split learned from old or few data meets prices and risks that differ from those it was built for. Marks ' refer to the period in which it is used. Risks are counted at the protections, p_l = T_l(s_l), also for limits whose decision leaves more slack.

**Theorem 16.**
(a) *What an earlier split gains.* In the new period let prices be fixed and tails exponential with hazards lambda'_l at all protections compared. Let p'_l be the single risks of the one size calibrated in the new period, P their sum, pi' = p'/P, and w'_l = g'_l/lambda'_l, W' = sum_l w'_l > 0, q' = w'/W'. Take any protections s with the same total risk P in the new period, wherever they come from, and let r be their risk shares there. Then

    cost of one size  -  cost of s   =   W' [ KL(q' || pi') - KL(q' || r) ].

**So an earlier split helps if and only if its risk shares are closer to the new price shares than those of one size, in the sense of KL.**
(b) *The price split.* Let in addition all hazards be equal to one number lambda, the same in both periods. Let all old price shares q_l be positive. (A limit that had slack in the old period has q_l = 0. The old split would protect it without end, however small the move.) Learn the split from old shares q, pi, move a fraction a of the way, and restore the total risk in the new period by a common shift. Then r_l is proportional to pi'_l (q_l/pi_l)^a and the gain is

    G(a) = W' [ a sum_l q'_l log(q_l/pi_l)  -  log sum_l pi'_l (q_l/pi_l)^a ].

For a = 1 the loss against the best split is W' KL(q' || q) if only prices moved, and W' [ log sum_l q_l u_l - sum_l q_l log u_l ] with u_l = pi'_l/pi_l if only risks moved. A small move helps if and only if sum_l (q'_l - pi'_l) log(q_l/pi_l) > 0.
(c) *Partial moves are safer, also when prices react.* Let the optimal cost C(s) be convex and nondecreasing in the protections. This holds for every convex problem with constant spreads. Let the set S of protections that meet the target be closed and convex, and contain with s every larger vector. This holds for the total risk **if every tail is convex at all protections compared.** For normal tails this means protections of at least 0. In one context with P < 1/2 that is automatic. On average over contexts it must be imposed, for example by a cap of at most 50% in every context. For the joint violation it holds in one context if the errors have a log-concave density. Let s0 be the one size calibrated with the same count of violations, d any direction, s_a = s0 + a d + t(a) with the smallest common shift t(a) that meets the target, and G(a) = C(s0) - C(s_a). Then G is concave with G(0) = 0, so

    G(a) >= a G(1)     for 0 <= a <= 1.

**Half a move keeps at least half of the gain and risks at most half of the loss.** If the full earlier split helps, every partial move helps. If it hurts, a partial move can still help.

*Convex tails are needed.* Without a floor on the protection, a rule that gives up on a rare context can gain while half the move loses. Example: one limit, normal tails, two contexts with weights 0.95 and 0.05 and prices 1 and 1.2, 10% violation on average, and a move that ends at protections 1.62 and -4.38. The full move gains 0.018, half of it loses 0.124.

*The target must be counted at the protections.* If it is counted at the decision, as in the usual calibration, limits with slack fail less often than their protection says, S is in general not convex, and (c) can fail. In random linear programs it failed in 11 of 320 cases, by up to 3.5% of the cost of protection, against 0 of 1,442 with the target at the protections.

*Proof.* (a) Both protections lie in the exponential region, so lambda'_l (s_l - s0_l) = log( p'_l/(P r_l) ) = log( pi'_l/r_l ). Hence the cost of s minus that of one size is sum_l g'_l (s_l - s0_l) = W' sum_l q'_l log( pi'_l/r_l ) = W' [ KL(q' || r) - KL(q' || pi') ].
(b) The old split differs from its one size by log(pi_l/q_l)/lambda up to a common number. At equal hazards the common shift multiplies all risks by the same factor, so r_l is proportional to pi'_l exp( a log(q_l/pi_l) ). (If the common hazard moves to lambda', replace a by a lambda'/lambda.) Insert r into (a). If pi' = pi then r = q. If q' = q then r_l = q_l u_l / sum_j q_j u_j. The derivative of G/W' at a = 0 is sum_l q'_l log(q_l/pi_l) - sum_l pi'_l log(q_l/pi_l).
(c) t(0) = 0 by calibration. If s0 + a d + t and s0 + a~ d + t~ are in S, so is every average of them. So t(a) is convex. For 0 <= w <= 1 the vector s at w a + (1 - w) a~ is therefore at most the average of s_a and s_a~. C is nondecreasing and convex, so C(s_a) is convex in a. []

**What it means.** (a) does not ask why r is off: old data, few data and a wrong model all count. A small drift in the risk shares costs as much as the same relative drift in the price shares. For large drifts the two costs differ: for q = (0.5, 0.5) and factors (1, 9) the loss is 0.37 W' if only prices move and 0.51 W' if only risks move. If both drift by the same factors nothing is lost, because only the ratio of price share to risk share matters. All formulas in (b) need the new shares, so they explain a gain and do not predict it.

**Check on real data** (28 power-system cases, research_group/why). The fixed-price formula with the shares of the training years has rank correlation 0.66 and 0.77 with the realized gain, at 10% and 5% violation. Formula (a) with the shares of the test years has 0.95 at both. Half a move kept at least half of the gain of the full move in 25, 23 and 23 of the 28 cases at 10, 5 and 1% violation. The other cases miss by at most 0.34% of the cost of protection, which (c) does not exclude, because the joint violation counted in data is not exactly convex. On average half a move gained 1.84, 1.71 and 1.47%, the full move 1.85, 1.87 and 1.00%.

## 7. Whole numbers

**Theorem 7.**
(a) *One problem, target on the total risk.* The value is at most the cap of P1 at s0 = (rho, ..., rho) with budget eps, plus the gap to the relaxed problem. As similar units are added, the value of unequal over equal protection, divided by the cost of protection, tends to the same ratio for the Lagrangian dual of the problem (P8c, d). A plain linear relaxation gives this limit only if it describes the convex hull of each unit. (For a target on the joint violation the cap is no bound: with two identical errors it is -0.727 and the value is 0.)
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
| Thm 2 | Not found. Closest: the two-constraint example in our LRO paper. SSRN 7371978 (Jiang, Li, Dugundji, Zhao 2026, read in full) proves only that optimized budgets are never worse than equal ones (Prop. 1), not when they are strictly better |
| Thm 3(b) | **Our own October notes** (cvxro_experiments/experiments/inventory/analysis/WHY_LRO_BEATS_PRETRAIN.md, Theorem 2) have the normal case for small differences: relative loss = Var(log(price x spread)) / (2 s^2). The best split for exponential costs is in Chen, Li 2016 (arXiv 1605.08481, Sec. 4). "Loss = KL" is known for betting (Kelly). Hazards, dual prices and the lower bound not found. **Unread:** Zhang, Xu, He 2026 (doi 10.1109/CICED71805.2026.11762935) sets uneven risks from the dual prices of an equal-split solve. Whether it bounds the gain is not known. SSRN 7371978 has gains for fixed prices as computed examples, without a formula. In its setup, with our own random draws (exact gains agree with its Tables B.9 to B.11), the formula is 7 to 12% below the exact gain for normal tails (log-concave) and 1.5 to 1.8 times too large for Cantelli (log-convex tails, not covered by (b)). Check: research_group/literature/ssrn_check.py |
| Thm 3(c) | It is the optimality (KKT) condition. For Bernstein certificates of joint chance constraints it is in SSRN 7371978, Prop. 3, which also says that an equal split violating it cannot be optimal. Normal case with equal protection: October notes, Theorem 1. The rule is from structural design in the 1960s (Hilton, Feigen 1960; Switzky 1965; seen as abstract and through a NASA report). Same rule in inventory (Mitchell 1982, Thms 1, 2; Teunter et al. 2017), risk budgeting (Bruder, Roncalli 2012), multiple testing (Wasserman, Roeder 2006). Mitchell also asks when uneven service pays, but answers with computed two-item examples: no theorem, no dual prices, nothing on data |
| Thm 4 | One constraint, average target: Kiyani et al. 2025 (arXiv 2502.02561, Thm 3.2). The algebra is the chain rule of KL. Common and context-dependent splits are compared in T. Wang, arXiv 2604.25202, Thm 4. The reading as decision cost with prices was not found |
| Thm 5 | Largely known: arXiv 2504.07728, Thm 5.2 (and Prop. 5.1, see Section 5); arXiv 2604.25202, eq. (6) |
| Thm 6 | "Extra parameters must pay for themselves" is classical in statistics (AIC, James-Stein; arXiv 2608.01082). Similar thresholds: pooling (Chen et al., JMLR 2023, Thm 8), decision-focused fitting under a wrong model (Lan et al., arXiv 2510.18215), forecast weights (Elliott, Liao 2025). **The cost of the full split is essentially known:** Kabaila, Syuhada (arXiv 0901.1911, Section 3) give a formula that for exponential tails yields (d + 1)/(2m) on average. Upper bounds on the excess size of a learned error split: COLA (arXiv 2511.12065, Thm 2). A lower bound on length for splits fixed before calibration: T. Wang (arXiv 2604.25202, Thm 1). The mix: Gupta, Kallus (arXiv 1906.00255), Hansen 2016. Not found: the sample size at which a learned split starts to beat the equal one, and that no method can do much better. Conformal Robustness Control (ICLR 2026, main text and Appendix B read) has upper bounds only, for one uncertain constraint: excess cost over the best set of the class of order sqrt(d log n / n) (Thms 3.2, 3.3), with no comparison to a calibrated one-size set |
| Thm 7(a) | Vujanic et al., arXiv 1411.1973; Aubin, Ekeland 1976 |
| Thm 7(b), 8 | Not found. Short computations |
| Thm 9 | Finding the best split is strongly NP-hard (Xie, Ahmed, Jiang 2022, Thm 8). Deciding whether any split helps, given the one-size decision, not found |
| Thm 16 | One web query on 17 December found nothing. Hardly searched. (a) and (b) are short computations with Theorem 3, (c) is a convexity argument |

## 10. Checks (checks/, all synthetic, seconds of computing)

| File | What it shows |
|---|---|
| tight | Two or more tight limits: loss in 28 of 28 problems. One: no loss in 21 of 33. None: no loss. The script drops a problem when its solver fails. Without dropping: 30 of 30 and 21 of 32 |
| kl_contexts | Formula against measured gain, 12 worlds: 3.0 and 3.4% for separate limits, 3.1 and 2.7% half shared, 5.8 and 1.2% all shared |
| prices_move | Theorem 8, table in Section 3b |
| kl_portfolio | Portfolio, inside the estimated model: the formula gives about 70% of the best gain |
| learncost, learncost_ctx | Theorem 6 without and with contexts |
| training | Exact version of Theorem 6(a), training by counting, the test on data, the mix. At equal expected risk (six limits, 50 violations, in 1/1000 of W) the mix costs 26, 37, 51, 60 for KL = 0, 21, 80, 277. One size costs 10, 31, 90, 287 and the learned split 61 to 65. With the first-order t the expected risk is within 0.25% of eps |
| hard | Theorem 9 in 400 of 400 random cases |
| ../research_group/why/referee_check, ../research_group/crosscheck_new | The limits of Theorem 16, the factor for unequal hazards in Theorem 6(a), Theorem 6(a') in five designs |
| ../research_group/why/thm16_check | Theorem 16: (a), (b) exact in 2,000 random cases. (c) without exception in 1,280 linear programs for the total risk and 162 for the joint violation. With the target counted at the decision, which (c) does not cover, 11 exceptions in 320 |

## 11. Open

1. Whole-number problems with shared decisions: useful sufficient conditions.
2. Uncertain data that multiply the decisions: theory_general.md gives the exact value (Theorem 11) and a test (Theorem 12). A simple formula for the size of the gain is still missing when prices move.
3. Theorem 6 when prices move, when hazards are unknown, and for the joint violation under dependence.
4. How fast price and risk shares drift in practice, and what that does to the data rule. Theorem 16 takes the new shares as given.
5. A sample-size rule that also works for rare contexts, clustered violations and tails that are steep below the trusted part.

# Appendix A. Full proof of Theorem 2

Written by an AI referee (research_group/proofs_simple/repaired.md, Section 1) and gone over by a second one (research_group/crosscheck_step4). **(a), (a'), (c) and (d) are proved in Lean** (../lean), without any assumption on the errors if they are independent and normal, and otherwise given (P1) and Prekopa's theorem. The Lean proof is shorter at two places, see A.5. **Please check first:** (b), item 2, which is not in Lean.

### A.1 Setting

- Z = { z in R^n : d_j'z <= delta_j, j = 1..m }. An equality is two inequalities, but counts once among the tight constraints.
- Limits a_l'z + sigma_l xi_l <= b_l, l = 1..L, sigma_l > 0 fixed.
- xi has a positive log-concave density f on R^L. Any dependence is allowed, as long as the density exists. Perfectly correlated errors have none and are excluded. G is its joint cdf.
- s(z) = ( (b_l - a_l'z)/sigma_l )_l is the slack vector and V(z) = 1 - G(s(z)) the violation. F = { z : V(z) <= eps }, 0 < eps < 1.
- Sizes rho in [r0, infinity), r0 fixed (for example 0). LP(c, rho): minimize c'z over z in Z with a_l'z <= b_l - rho sigma_l for all l.
- **Calibrated size** rho(c): the smallest rho >= r0 at which LP(c, rho) has a solution with V <= eps. z0(c) is that solution. A limit is *tight* at z0 if a_l'z0 = b_l - rho(c) sigma_l. J is the set of certain constraints with d_j'z0 = delta_j.
- "Decision focus strictly helps" means: some protection vector s gives an LP decision with V <= eps and a cost below c'z0(c).
- A statement holds *for almost every cost* if the costs where it fails have Lebesgue measure zero in R^n.

### A.2 Preliminaries

**(P1) G is continuously differentiable with dG/ds_l > 0.** log f is concave and finite on R^L, so f is continuous. Let f(x0) > 0. The set { f > f(x0)/e } is convex, has interior and finite volume, so it lies in a ball of some radius R - 1 about x0. For |x - x0| >= R concavity along the ray gives log f(x) <= log f(x0) - |x - x0|/R. So f(x) <= C exp(-|x|/R). Then dG/ds_l(s) = integral of f(s_l, x_{-l}) over { x_{-l} <= s_{-l} }, which is positive and, by dominated convergence, continuous in s.

**(P2) F is described by one convex differentiable function.** log G is concave (Prekopa). So h(z) = log(1 - eps) - log G(s(z)) is convex, finite and continuously differentiable on R^n, F = { h <= 0 }, and grad h(z) = v(z)/G(s(z)) with v(z) = sum_l (dG/ds_l) a_l / sigma_l.

**(P3) Generic costs.** Let M be the matrix of all rows a_l, d_j. Let N be the union of cone(M_S) over all sets S of at most n - 1 rows. N is a finite union of cones in proper subspaces, so it is null. Let -c be outside N, and let z solve LP(c, rho). By linear programming duality -c is a nonnegative combination of rows tight at z, and by Caratheodory of linearly independent ones. Since -c is not in N, there are exactly n of them, with positive coefficients. Call this set a basis B. Then z = z_B(rho), the unique point where the rows of B are tight, and z is the only solution: for any other solution z', every row of B is tight at z' because its multiplier is positive. z_B(rho) is affine in rho.

### A.3 Proof

**(a) Step 1: finitely many decisions.** For a basis B (n linearly independent rows) let K_B = { rho >= r0 : z_B(rho) satisfies all constraints of size rho } and S_B = { rho in K_B : V(z_B(rho)) <= eps }. Both are closed and *neither depends on c*. Let -c be outside N with -c in the interior of cone(M_B). Then for every rho in K_B, z_B(rho) is the unique solution of LP(c, rho), because the multipliers are nonnegative and the point is feasible. So every rho in S_B is a size whose decision meets the target. Take the basis B of z0(c). Then rho(c) is in S_B, and no smaller element of S_B exists, since it would be a smaller admissible size. So rho(c) = min S_B and z0(c) = z_B(min S_B). Hence z0(c) lies in the finite set { z_B(min S_B) : B a basis with S_B nonempty }, which does not depend on c.

**Step 2: each decision is optimal only for a null set of costs.** Fix one point z0 of this set with rank { d_j : j in J } <= n - 2. Suppose it minimizes c'z over z in Z with h(z) <= 0. Some point of Z has h < 0 and the other constraints are affine, so multipliers exist (Rockafellar 1970, Theorem 28.2): -c = t grad h(z0) + sum_{j in J} mu_j d_j with t, mu_j >= 0, and t = 0 if V(z0) < eps. So -c lies in span( v(z0), d_j : j in J ), which has dimension at most 1 + (n - 2) = n - 1. This is a null set. Take the union over the finitely many z0 and N.

**Step 3: from a better decision to a better set.** For all other c there is z* in Z with V(z*) <= eps and c'z* < c'z0. Put s* = s(z*). z* is feasible for the LP with protection s*. Its dual is feasible too, because the dual constraints do not depend on the right-hand side and LP(c, rho(c)) has a solution. So it has a solution z', with c'z' <= c'z* < c'z0 and s(z') >= s*, so V(z') <= eps.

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

### A.4 Counterexamples at the edges (research_group/proofs_simple/checks/thm2_edges.txt)

- **A set fixed in advance.** Maximize z1 + c z2 with z1 + xi_1 <= 10, z2 + xi_2 <= 2.7, z2 <= 1, independent standard normal errors, eps = 10%. Fix the box with margins (1.5716, 1.7) before c is known. For every c > 0 both uncertain limits are tight. Yet this box is **optimal for every c >= 0.7992** (loss below 1e-13 at c = 0.8, 0.85, 1, 2, 5, 50). The set of bad costs is a half-line, not a null set. Reason: z2 <= 1 is tight too, so the rank is n - 1.
- **The calibrated size itself.** Replace 2.7 by 1 + 1.6322. Both uncertain limits and z2 <= 1 are tight at the calibrated size 1.6322. One size is optimal for every c >= 1. So nondegeneracy (or the rank condition) cannot be dropped from (a).
- **This is the case that matters in practice for designed sets.** A box built from the best margins for one cost c1 has *all* limits tight, and it stays optimal for a whole open set of costs around c1 whenever the best decision sits on n - 1 certain constraints.

### A.5 Remarks

- **A shorter proof, used in Lean.** *Step 1 without duality:* if z solves LP(c, rho), then c lies in the span of the rows tight at z, because otherwise some direction orthogonal to all of them lowers the cost. For almost every c these rows therefore span R^n, and the pair (rho, z) is the one with the smallest rho among all pairs that make these rows tight, are feasible and meet the target. This description does not contain c. *(a') without cases:* let sigma be the vector of spreads. Replace b by b + u sigma and rho by rho + u: the decision z stays. If z meets the target with equality, its slacks grow with u and the violation falls strictly. So every line in the direction sigma contains at most one bad b for each choice of rows with V(z) = eps, and Fubini gives measure zero, for any number of limits.

- **Log-concavity** is used only to turn "some point of Z has V < eps" into the multiplier rule. For any law with a continuously differentiable joint cdf, (a) holds if at each of the finitely many z0 some direction w has v'w < 0 and d_j'w <= 0 for j in J. A two-scale normal mixture gave no exception in 20,572 cost draws (law "mix").
- **Costs in a subspace E** (zero costs, epigraph variables). (a) holds for almost every c in E if E is contained neither in the span of any n - 1 rows nor in span(v(z0), d_j : j in J) for any of the finitely many z0. Nothing is guaranteed otherwise: example (i) in Section 2.
- **No size.** The theorem gives no lower bound on the gain. In the random tests the smallest gain was 8e-7, and in 0.2 to 0.3% of the cost draws with k = 2 the unit vector -c was within 0.001 of the good cone (research_group/proofs_simple/checks/thm2_random.txt).

# Appendix B. Full proof of Theorem 6(a') and (c)

Same source, Section 2. **Please check first:** Step 1 of B.3 (the target is priced at W/eps, and the rule must meet it in every problem of the class), the cancellation in Step 6, and in Step 7 that the level costs a full 1/(2m) on top.

### B.1 The class of problems

L >= 2, hazard lambda > 0, price shares q_l > 0 with sum 1, W > 0, a floor s_low and the prices g_l = W q_l lambda are known. Data: n independent copies of (xi_1, ..., xi_L), the L errors independent. **P(eps, eta, kappa)** is the set of laws with

- (E) some u_l > s_low with T_l(u_l) >= (1 + eta) eps q_l and T_l(s) = T_l(u_l) exp(-lambda (s - u_l)) for s >= u_l,
- (C) T_l continuous, strictly decreasing, and convex on [s_low, infinity),
- (K) KL(q || pi) <= kappa, with pi_l = T_l(rho)/eps and rho defined by sum_l T_l(rho) = eps.

A **rule** is a measurable function S = (S_1, ..., S_L) of the data and of an independent uniform variable, with S_l >= s_low, such that E sum_l T_l(S_l) <= eps **for every law in the class**. So randomized rules are allowed. A rule may give up on a limit only down to s_low. Without the floor the statement is false: protect limit 1 by -M with probability delta < eps and the others slightly more. The expected cost tends to minus infinity with M.

The best split has T_l(s*_l) = eps q_l. *Loss* = E sum_l g_l S_l - sum_l g_l s*_l. Put psi(y) = e^y - 1 - y, A = (L - 1)/(2 n eps).

### B.2 Proof of (a) inside the class, and of (a')

(a) If the exponential form holds only up to the trusted risk levels, the exact formula in (a) becomes an upper bound up to a term of order exp(-c n eps). T_l(xi) is uniform, so the true tail probability p_l of the k_l-th largest error is Beta(k_l, n + 1 - k_l), with mean k_l/(n + 1) = eps q_l and E log p_l = digamma(k_l) - digamma(n + 1). The mean gives the expected total risk eps. The floor only lowers it. On { p_l <= T_l(u_l) }, g_l (S_l - s*_l) = W q_l log(eps q_l / p_l). On the complement S_l <= u_l, so g_l (S_l - s*_l) <= W q_l log(eps q_l/T_l(u_l)) = W q_l [ log(eps q_l/p_l) + log(p_l/T_l(u_l)) ]. So the loss is at most the formula plus W sum_l q_l E[ log(p_l/T_l(u_l)) ]_+. Since T_l(u_l) >= (1 + eta) E p_l and p_l/E p_l is close to a Gamma(k_l)/k_l variable, this is O(exp(-c n eps)). Finally 1/(2k) < h(k) < 1/(2k) + 1/(12 k^2) and sum_l q_l/(2 k_l) = L/(2 (n + 1) eps).

(a') Let D_l be the log of (true risk of limit l)/(eps q_l). If the total risk is eps on average, loss = W E sum_l q_l psi(D_l) (Step 1 below, with equality), to first order (W/2) E sum_l q_l D_l^2. The log risks of the learned split are D_l = zeta_l, independent with variance 1/(n eps q_l). Those of one size are theta_l + (sum_j q_j zeta_j), where theta_l = log(pi_l/q_l) up to a common constant: the pooled count has relative error sum_j q_j zeta_j. Since all hazards are equal, log risk is affine in the protection, so the move a gives D_l = a (zeta_l - zbar) + (1 - a) (theta_l - thetabar) + zbar + common shift, with bars for q-weighted means. Now E sum_l q_l (zeta_l - zbar)^2 = (L - 1)/(n eps), E zbar^2 = 1/(n eps), zbar is independent of the differences, and sum_l q_l (theta_l - thetabar)^2 = 2 KL to leading order. This gives the formula. (1 - a)^2 KL + a^2 A < KL is a A < (2 - a) KL. Minimize over a for the rest. []

### B.3 Proof of (c)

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

**The constant.** My own computation of the one-dimensional ratio gives at most 1.2466 on a grid of tau, with lower and upper values that agree to 1e-4 (research_group/proofs_simple/checks/thm6_bounds.txt). With the uniform prior on a sphere in place of the cube, the factor between the better simple rule and the lower bound, level term included, is 1.38, 1.65, 1.75, 1.86, 1.98 for L - 1 = 1, 3, 5, 10, 100. So 2.5 is safe, and the numbers point to 2.
