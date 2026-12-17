# R7. Mathematical review of theory.md

Own derivations, tiny runs (scripts not kept).

**Overall.** For one problem, Propositions 1 and 2 and statements A and B are right. The many-contexts version is wrong. So are the whole-number advice and three remarks. 4a and 4b need conditions.

## 1. Proposition 1

**One problem, LP: correct** (textbook: Boyd and Vandenberghe, Sec. 5.6). Add "C(s0) is finite". Infeasible s: harmless. Infeasible s0: no dual, so no certificate.

**Several duals: all valid, different caps.** Ten copies of one limit: true saving 0; cap 45% of the protection cost with the solver's dual, 0 with the averaged one. Fix: "take the optimal dual at the actual slacks with the smallest cap."

**Table: correct** for constant spread. Extra slack is harmless: R contains every larger vector. Add "T is the true tail or an upper bound".

**Whole numbers: correct** for s in R, with y from the plain relaxation (no cuts).

**"Use the actual slacks": wrong for whole numbers.** Max z, z+e1<=3.345, second limit with slack 2.4, eps=10%, rho=1.645. Then z=1 has extra slack but price 1. True saving 1 (z=2), valid bound 1.06, this recipe 0.36. Fix: "LPs only. With whole numbers keep s0=(rho,...,rho)."

**Many contexts: wrong.** Giving up one limit (s to minus infinity) uses 1/N of an average budget, while the linear bound falls forever. So the cap is infinite once N*eps>1. The scalar search finds a stationary point, not the minimum.
- *Example.* 20 identical contexts, max z<=30, z+e<=10, e standard normal, eps=10%. The search says 0. Giving up one context and protecting the rest at 1.62 keeps 10% average risk and gains 8.5%.
- *Your test* (ctxdial, q=1, seeds 0-3): certificate 4.2-6.1%. The best policy gives up 6 or 7 of 1,000 limit-context pairs, uses no more union risk, and gains 10-17%. The code's floor s>=0.3 is missing from the note.
- *Fix.* "The average union risk is at most eps, and s_l(x)>=s_low in every context, with T convex beyond s_low (0 for normal errors). Policies that give up on a limit are not covered."
- The difference of two caps does not bound the gain between contexts.

## 2. One-dimensional search

**Correct** for normal tails and eps<1/2. Zero price means infinite s: write inf, not min. **Other tails need T convex beyond T^{-1}(eps).** Rare jump (8% chance of +3), two limits, equal prices, eps=10%: the equal split solves the equation but costs 5.81, the best split 4.02.

## 3. Proposition 2

**Inequalities correct,** also with zero prices and different tails. Two remarks are wrong:
- *"Exactly when"* also needs T convex beyond T^{-1}(eps). Take T=1-e^s (s<=0) and equal prices: the equal split costs -0.1026, all risk on one limit -0.1054.
- *"Total price of protection"* is g's0, not W. For equal sizes W=g's0/(rho*hazard), 16% of it at 1% per limit. Fix: "W is the first-order gain from letting every limit fail e times as often."

## 4. Proposition 3

**Correct for LPs,** with "g and lambda at the current s_theta(x), p<1, every solve feasible". Convexity and the fixed-point claim hold. **Wrong for whole numbers:** C_x is a step function, derivative zero. Fix: use C_LP,x.

## 5. Section 4a

**Correct only if every uncertain limit restricts one variable, z>=0, b>=0.**
- If s*sigma<=m there is no cap, but the formula turns negative. The bound is infinite when m_l>=s_min*sigma_l and y_l>0. Fix: k_l(s)=min(zmax_l, b_l/max(s*sigma_l-m_l,0)).
- *Sector limits break it.* With slack stock caps the bound says 0, but moving risk to a sector limit s*z<=1 gains 28%. Fix: re-solve with sector protections at s_min, use those duals, add the cost difference.
- Each maximum must be global. With whole numbers add the gap.

## 6. Section 4b

**Correct for every s in R if** eps<1/2, the known decision's own slacks lie in R, C^min is the relaxation, and the standardized error has the same tail for every z (normal, not uniform). **"Reduces to Hillier / Klopfenstein" is wrong:** they charge each chosen item, this charges a constant.

## 7. When it is useless

- LP, constant spread: the best split is itself one convex program. With whole numbers, C(s0)-min_R C_LP(s) is never weaker than cap plus gap.
- Shared variables: your runs give 3.8-7.1%, truth 0.4-2.1%.
- R_any with equal tails: its cheapest vector is equal protection, so it never tests inequality.

## 8. New statements

**A and Claim 2: correct,** negative slacks included (Lagrangian weak duality).
- Add: "h is an inf. If sigma_l(z)=0, s_l(z) is infinity when a_l'z<=b_l, minus infinity otherwise."
- The minimum over z must be global. It is nonconvex even for continuous z (h concave, sigma convex), so a local solution is no bound.
- Can be loose. R6 example: truth and 4a 0.117, A 0.145 with the best y, 0.293 with the equal-protection dual. Tiny knapsacks: truth 0.04, A 0.48, 4b 0.73.

**B: correct,** at fixed prices. Stronger: at least W*max(alpha*KL, KL-log(1/alpha)). It also avoids infinite sizes.

**R_exact: yes, convex** (Prekopa; also multivariate Student t). Proposition 1 needs no convexity; computing the minimum does.
- The joint law must not depend on z: fine for Sections 1-3 and 4a, not 4b.
- Use tangent cuts of log F. A merely feasible s gives a cap that is too small.
- Not for rare jumps or averages over contexts.
- It repairs dependence. Ten limits, correlation 0.7, equal prices: R_any gives 36% of the protection cost, R_exact 0.

## 9. Second round

**P5a: correct but trivial.** All limits hold exactly when q(z)<=min_l (b_l-e_l)/alpha_l. That is one limit with a random capacity, and v* is its eps-quantile. The sup is finite and attained, because only strict excess violates, and the set is closed. Classical, from memory: Charnes and Cooper 1959; p-efficient points (Prekopa; Dentcheva et al. 2000).
- With finite Z no smallest acceptable size exists. Write "any size just above the infimum". It costs the same as rho*. Violation never rises with the size, so bisection is safe.
- The proof never uses sigma, so every fixed positive split is equally exact. Say "the split does not matter", not "equal protection is right".
- It holds per problem, not for one size shared across contexts.

**P5b: correct** (400 random cases). The set must contain the best decision and the one returned at rho_hi.
- The factor is sharp. Maximize 1.1x+0.909y with 1.1x+0.9y+e_1<=2.222, 0.9x+1.1y+e_2<=3, e_1=+-1, e_2=2 (20%) or -0.5, eps=10%. One size reaches 67.6%, the guarantee is 66.9%.
- With equal tails, T^{-1}(eps) and T^{-1}(eps/L) also bracket. Use the tighter size on each side.
- Your shared test has delta about 0.03: guarantee at most about 90%, truth above 98%.

**Spreads that depend on z: both fail.** Two limits, equal loads and spreads, b=(10,11), independent normal errors, eps=10%. Decisions (load, spread, value): (9.355,0.5,9), (4.2,4,10), (0,1,1). The first is best; one size returns the last. A slack version survives if the standardized errors keep one joint law. If gamma(t(z)-d)<=s(z)<=gamma(t(z)+d) on one strictly increasing curve, bracket with min_l gamma_l(t*-2d) and min_l gamma_l(t*+2d). Here t* is the smallest t with gamma(t) in R_exact.

**Version 2, still to fix**
- *Section 2, item 2 is wrong* for average joint violation. 100 contexts, ten limits, one context priced fivefold, floor 0: saving 78, cap 20. Write "average union risk".
- Section 4 needs the same floor.
- Section 3: the cap needs Section 1's conditions.
- 5a: with whole numbers add the gap. 5b: C^min(s0) must be finite.
- Section 6: the buffer is piecewise linear, and can fall away from w_l.


# Round 3. Section 1b, many units (checked after Version 3; numbering as in the first draft of that section)

**Overall:** (a), (b) right for inequality constraints; (c) lacks conditions; the 1983 citation and the 20-unit row are wrong; "becomes sharp" is unproved.

**1. (a) Correct,** all directions right. s0 outside R is fine: the cap is about -27% of protection in your 10-unit runs. Add: "C(s0) is finite and the maximum in D(s0) is attained" (automatic for mixed-integer linear units). Equality prices may have either sign.

**2. (b) Correct, constant valid.** Matches Bertsekas 1982, Prop. 5.26, p. 374 (read; inequalities only). Add: relaxed problem feasible at s0; c_i continuous; "at most delta more than the same average of the costs"; one delta for all units. Aubin-Ekeland use different assumptions (book, p. 381).

**3. (c) Needs conditions.** Write: "Copy a fixed system k times, scale b and d by k, keep L, K, s0 fixed. Spreads times k: order 1/k if D(s0) > D(0). Spreads times sqrt(k): order 1/sqrt(k) if some limit has a positive price at zero protection." L cannot grow like N: N disjoint one-limit problems keep a constant ratio.

**4. Unit commitment**
- **Hull: correct.** At fixed prices p_t is 0 or its maximum, so the objective is linear in (u,v,w), whose polytope is integral. 250 random objectives agreed.
- **"Only if" is wrong.** In (a) the plain relaxation is always valid, with its own value and prices. Only (b), (c) need the hull.
- **Equality: (b) fails as written.** Units producing 0 or 10, demand 10j+5: infeasible for every N, relaxation feasible.
- **Wrong citation.** The 1983 paper writes demand as >= (eq. 2.4); its bound is (6.13).
- **Fix:** "Minimum outputs total 440 MW per 10 units, demand is at least 560, output costs are positive. So = can become >= without changing C or D, and (b) applies with 'always on' as replacement."
- **(b) is vacuous here.** delta is about 85,600; 49 delta is 400 times the cost of protection at 20 units, and below it only beyond 5,000-7,000 units.

**5. Limit row: right, with conditions.** D_k = k D_1 exactly. The size converges (1.8, 2.1, 2.5) if relaxed slacks are unique and violation falls strictly through 10% there. Otherwise, with two limits, one free, the answer is 0% or 21% depending on the solver. Valid only for spreads proportional to k.

**Table errors.** 45-50% and 19% are the extra-solve bound; prices-only gives 48-53% and 21%. The 20-unit bound was taken at 3.7% violation, on 4 days against 9. Same 4 days, 10% violation:

| Units | Prices only | Extra solve | Best found |
|---|---|---|---|
| 10 | 68% | 64% | 7% |
| 20 | 25% | 22% | 8-9% |
| Limit | 10% | 10% | 10% |

About 6 points at 20 units are solver tolerance, which does not fade with N.

**"Sharp":** prices-only tends to the linear-program cap, which can be loose. Add: "best saving >= C(s0) - inf_R D(s) - (L+K+1) delta", by (b) at the relaxed minimizer.

**Prior work:** not found in 5 searches. Closest: the 1983 paper, Section VI (relative gap vanishes with hourly demand and reserve limits; nothing on uniform versus unequal).

Not opened: Rajan-Takriti, Aubin-Ekeland. Table script: pilots/ucsame.py


# Round 4. Sections 3b and 4c

**Overall.** Propositions 7 and 8 hold, with small additions. Two remarks are wrong (items 1, 4).

**1. "A calibrated size is not s0": wrong for the size of Section 4c.** Two independent tight limits, eps=10%: the size found from n pairs exceeds rho in 60% of draws at n=9, 50% at n=99. Write: "The smallest size whose true violation, there and above, is at most eps is at most rho. One found from n pairs can exceed rho."
- Add: "This does not cover unequal splits with a calibrated size." Equal prices, three limits, errors 1 and 2 identical: 4.80 against 4.90 for one calibrated size.
- The converse also fails without slack. Write "for example when".

**2. 8(a), 8(b): correct.** Write "some optimal dual gives every limit the same price" (ten copies of one limit).

**3. 8(c): correct,** also for unbounded s: G does not depend on s. Replace "relaxed value" by "Lagrangian value (Section 1b)". Plain relaxations can have other prices.

**4. 8(d): needs a condition.** Add: "The tails T_l do not change with k, as for normal errors." Add to the proof, for zero prices: "For the loss, fix a vector of R_union with g's within eta of the infimum, let k grow, then eta vanish."
- *"Proposition 2 becomes exact": wrong.* In your example the KL formula gives 9.0%, the limit is 10.7%. Write: "The cap becomes the best saving, the lower bounds become true savings."
- Add: "(c), (d) measure the loss of s0, not of a calibrated size." Prices (1,0): 22% against 0.
- Your test gives both the same limit. Mine separates and confirms them.

**5. Exact version: correct.** Add: "At s(z0) several duals are optimal. The solver's, zero on limits with slack, can fail the test although z0 is best."

**6. Proposition 7, groups: correct,** also with ties. Corollary 1 confirmed.
- *Safest size: needs a condition.* With normal errors every finite size can break. Add: "rho_m may be a fallback such as 'do nothing'. If it breaks with probability at most eta, use it when no larger size exists; the bound is eps + eta."
- Add: "Centre, spread and list are also fixed beforehand. Every size returns a decision. Groups depend on x only."

**7. Sources.** I found your quoted sentence only in main_rev.tex, about the exact joint constraint. Check that it is posted. (c), (d): not found in 6 searches. Closest: arXiv 1304.6701 (whole-number staffing, joint risk, growing load; no prices). Cite arXiv 2504.07728, Theorem 5.2: for light tails, any fixed split's relative loss vanishes as eps falls to 0.

Not checked: Stratigakos et al.
