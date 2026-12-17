# R6. Price share and KL loss for splitting a violation budget (C7): is it new?

"Own check" marks my own short derivation or hand arithmetic, not a paper.

## 1. Verdict per item

**Item 1 (risk share = price share, loss = KL): TAKEN as mathematics. A close variant is also in chance constraints.**
- Split: Ushakov 2013, eqs (3.16)-(3.18): share_j = w_j / sum(w), w_j = c_j / (-ln q_j) = price / hazard rate. Same formula.
- Loss: Li and Long 2026, Theorem D.1: a wrong union-bound split q pays exactly KL(rho || q).
- Closest in our field: Caserta et al. 2026. They have the shadow-price rule (Prop. EC.4) and the exact loss of one common level, eq. (21).
- Difference: one price for all rows, fixed schedule, Cantelli tails, loss not a KL. Own check: if margins grow like p^(-k), the best share is proportional to (price x std)^(1/(1+k)). Caserta is k = 1/2. Item 1 is the limit k = 0.
- Not found: per-row dual prices as weights, or a KL loss, for a joint chance constraint.

**Item 2 (cap from one equal-protection solve): PARTLY TAKEN.**
- The cap is the Frank-Wolfe gap (Jaggi 2013, eq. (2)) at the equal-protection point.
- Closest: Caserta's index (21) says when one common level is enough. Difference: standard deviations only, fixed schedule, no duals, no bound for the re-solved problem.
- Also close: Fixed Risk Relaxation (Ono et al. 2013, Lemma 6) bounds every split from below, but by a second solve with the full budget on each row.
- Not found: duals of one solve used to certify equal protection.

**Item 3 (between and within contexts): TAKEN as algebra, PARTLY TAKEN for error budgets.**
- The algebra is the KL chain rule (value of side information in Kelly betting).
- Closest: T. Wang 2026, Theorem 4(a): a common split is as good as context-specific splits if and only if the ratio of tail scales is constant.
- Difference: two tails of one prediction interval, power-law tails, full budget in every context (so only the within part), no prices, no KL.

**Item 4 (learn the split with prices as weights): PARTLY TAKEN.**
- Closest: Zhang, Wen, Wu 2023. A network maps context to the split of a fixed miss budget, trained on operating cost without differentiating the solver. Difference: two limits of one uncertain number, a bandit over a menu of splits, no prices.
- Also close: Gauthier, Bach, Jordan 2026, eq. (9): your penalized form (set size + lambda x error level), for one error level per input.
- The fixed-point claim is a standard surrogate condition, (A3) in Razaviyayn et al. 2012. It gives a stationary point, not an optimum.
- Not found: Poisson or logistic regression with dual prices as weights.

## 2. Papers

| Paper | What it does | Item | Leaves open | Read |
|---|---|---|---|---|
| [Caserta et al. 2026](https://arxiv.org/abs/2608.03931) | Surgery scheduling, risk level per case | 1, 2 | Row-specific prices, learning | READ |
| [Ushakov 2013](https://gnedenko.net/library/Ushakov/Optimal_Redundancy_13.pdf), Ch. 3 | Cheapest redundancy under a failure budget | 1 | Loss of a wrong split | READ |
| [J. Wang, Liu 2026](https://arxiv.org/abs/2610.08219), eq. (41) | delta_t = eps a_t / sum(a) for algorithm steps | 1 | Loss, duals | READ |
| [Li, Long 2026](https://arxiv.org/abs/2611.21241) | Union-bound weights are code lengths | 1 | Decision problems | READ |
| [Own group, v7](https://arxiv.org/abs/2305.19225), eq. (12) | Equal marginal cost of risk across rows | 1 | Shares, KL | READ |
| Hou 2023, Wisconsin thesis, eq. (7.13) | Shares leftover risk by raw duals | 1 | Std, hazard rate, any bound | READ |
| [Zhang, Xu, He 2026](https://doi.org/10.1109/ciced71805.2026.11762935) | "Dual marginal values" from an equal-split solve feed a "strictly convex allocator" of risks | 1, 2 | Formula unknown | ABSTRACT ONLY |
| [Wasserman, Roeder 2006](https://arxiv.org/abs/math/0604172), eq. (9) | Best p-value weight (m/alpha) Phibar(xi/2 + c/xi) | 1 | Maximizes power, no log or KL | READ |
| [Ono, Williams, Blackmore 2013](https://arxiv.org/abs/1402.0579) | Lower bound over all splits | 2 | Certificate for equal split | READ |
| [Jaggi 2013](http://proceedings.mlr.press/v28/jaggi13.pdf) | Duality gap from one gradient | 2 | Generic | READ |
| Thonemann, Brown, Hausman 2002 | Inventory: gain of unequal over equal service | 2 | Coupled problems | ABSTRACT ONLY |
| [T. Wang 2026](https://arxiv.org/abs/2604.25202) | Best split of two tails, loss of equal split | 1, 3 | More rows, prices | READ |
| [Zhang, Wen, Wu 2023](https://arxiv.org/abs/2210.04152) | Context sets the lower/upper split | 4 | More rows, prices | READ |
| [Gauthier et al. 2026](https://arxiv.org/abs/2510.04318) | Learned error level per input | 4 | Split over rows | READ |
| [Forster et al. 2025](https://arxiv.org/abs/2509.02683) | Random forest predicts a three-way error split | 4 | Prices | READ |
| [Shen et al. 2026](https://arxiv.org/abs/2604.05167) | Duals train a reserve set | 4 | Budget split | READ |
| [Razaviyayn et al. 2012](https://arxiv.org/abs/1209.2385) | Convergence of surrogate methods | 4 | Generic | READ |

READ means the relevant sections only. I saw no bound on the loss of an equal split in Ono, Williams 2008; Nemirovski, Shapiro 2006; Vitus, Tomlin 2011 (READ); Chen et al. 2010; Xie et al. 2022 (PARTLY).

## 3. Exact quotes

- **Caserta et al., Sec. 5.2:** "the best single common reliability target inflates the day's failure-bound surrogate by a factor of exactly" n (sum σ_j)^2 / (sum σ_j^(2/3))^3 (21). **Remark EC.4:** "The audit factors are computable from historical duration variances before solving the full MILP: values near one indicate a nearly homogeneous day, for which scalar buffer rules approximate the menu".
- **Li, Long, Sec. 3.3:** "any mismatched prior pays the exact Kullback–Leibler redundancy KL(ρ∥q)."
- **T. Wang, Theorem 4(a):** "The best common and covariate-specific allocations give the same leading mean width if and only if aL(X)/aU(X) is almost surely constant."

## 4. What a referee would say

**"Items 1 and 3 are Shannon, Kelly, a Lagrange rule and Caserta et al."** True. State them as a credited lemma. Put the claim on per-row dual prices, the cap for the re-solved problem, and the price-weighted fit.

**"Is V convex in s?"** Guaranteed only if row standard deviations do not depend on z and the problem is convex in a continuous z. Otherwise the cap can fail. Own check: maximize z1 + z2 with s_l sigma_l z_l <= b_l, b/sigma = 3 and 1, eps = 0.05. The cap says at most 0.068. The true saving is at least 0.099. The brief's a_l(z)'u can have this problem. With integers and fixed standard deviations, the LP cap plus the integrality gap at the equal-protection solution is still valid (own check).

**"Normal tails are not log-linear."** A theorem would answer this. Own check, needs a proof: if prices stay fixed and the hazard rate increases with s (as for normal tails), then W x KL(price shares || equal) <= saving of the price-share split <= cap. So KL is a guaranteed saving and the cap is the limit.

**"Your budget is a union bound, but you calibrate joint violation."** The cap covers the union-bound budget only. Say so, or redo it.

**Experiments.** Plot cap and KL against the true gain on several problem families (Caserta's Fig. 4 compares four variance profiles). Compare the price-share split with equal, raw dual share (Hou), a supervised predictor (Forster) and the fully optimized split. Include rows that share decisions: in H_review's small test the price rule lost to one common size there.

## 5. Not checked

- **Zhang, Xu, He 2026: closed access. Get it from the library first.** Its formula decides whether "duals set the split" is taken.
- Abstract only: Federowicz, Mazumdar 1968; Bischiniotis et al. 2016; Ma, Vichik, Borrelli 2012; Ono, Williams 2010 (risk markets).
- Not opened: Kelly 1956; Cover, Thomas (I used lecture notes); AGREE and ARINC handbooks. OCBA: snippets only.
- Alpha spending: one search, no closed form found.
- The shared search budget ran out, so my last search (duals for risk splits in conformal control) did not run. I did not search for the bounds I suggest in Section 4. Caserta et al. and Zhang, Wen, Wu came from report R2, not my searches. Other close papers may be missing.
