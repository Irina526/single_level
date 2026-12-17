# R5. When is one common size enough? (claim C4)

**Short answer.** The two-sided bound is not new. The box form dates from 1967. A joint version for one common size, at any fixed eps and normal errors, is in Ivanov et al. 2023. Not found: a bound, for uncertain limits, that says in advance when equal protection loses, using prices, correlation or shared decisions. Only that part of C4 looks open.

## 1. Verdicts

| Part of C4 | Verdict | Closest | Exact difference |
|---|---|---|---|
| A box at a small size gives an upper bound; size 1.28/sqrt(k) | **Taken** | Hillier 1967; Klopfenstein 2010 | Hillier, equal variances: the same box, with all n items instead of k_max. Klopfenstein: our alpha, one per row. |
| Small set plus a feasible decision brackets the optimum, limits taken jointly | **Taken** | Ivanov et al. 2023; Ono et al. 2013 | Ivanov: a ball, not a box; normal errors. Ono: nonconvex, inside branch and bound. |
| k items need sqrt(k), a box charges k | **Taken** | Bertsimas & Sim 2004; Poss 2014 | They treat one uncertain row or cost. Same point. |
| One number is exactly enough for ONE limit | **Taken in special cases** | Fortz & Poss 2010 | Needs identical errors, or variance proportional to mean. |
| Loss from equal protection over several limits | **Partly taken** | Ivanov et al. 2023; Deo & Murthy 2025; Caserta et al. 2026 | Ivanov: gap between two solves. Deo: no first-order loss as eps goes to 0, light tails. Caserta: exact factor, fixed decision. None uses a price per limit, correlation or shared decisions. |
| When tuned rules match decision-focused ones, uncertain limits | **Not found** | Elmachtoub et al. 2025 | Their limits are known. They name chance constraints as open. |

**What is left of our bound.** We take the smallest ratio only over decisions at least as good as a known one. Even this has a relative: Klopfenstein 2009 (Appendix D) tightens a bound with the largest item count of an optimal decision.

**How others choose the small size.** Hillier: exact when all items are chosen. Klopfenstein: smallest ratio over item sets. Ivanov: normal quantile at 1 - eps.

**For C3.** Klopfenstein 2009 (Lemma 4, "fast algorithm"): one solve covers an interval of sizes for uncertain 0-1 limits, with joint violation checked at each step.

## 2. Papers (all touch C4)

| Paper | In one line | Leaves open | Read |
|---|---|---|---|
| [Hillier 1967](https://doi.org/10.1287/mnsc.14.1.34) ([1966 report](https://ntrs.nasa.gov/api/citations/19670009160/downloads/19670009160.pdf)) | Looser and tighter linear limits around 0-1 chance constraints; searches one weight between them (also C3) | Joint violation, data | READ (report) |
| [Klopfenstein 2010](https://optimization-online.org/2007/11/1842/) | Largest relaxing box in a given direction. One row, 200 items: starting bound 0.06% above optimum | Judging a tuned box | READ (preprint) |
| [Klopfenstein 2009](https://optimization-online.org/2007/06/1696/) | Tunes robust sizes. Joint, 5 rows, 20 items, 10%: 0.6-0.7% below optimum | Theory of the loss | READ (preprint) |
| [Ivanov, Kibzun, Akmaeva 2023](https://doi.org/10.1134/S0005117923080039) | One radius tuned on joint probability, with bounds on both sides (also C3) | Prices, correlation, non-normal errors | READ (Russian) |
| [Deo & Murthy 2025](https://arxiv.org/abs/2504.07728) | Any fixed split is optimal to first order as eps goes to 0 | Fixed eps, whole-number decisions | READ |
| [Caserta et al. 2026](https://arxiv.org/abs/2608.03931) | Factor lost by one common level; integer surgery tests follow it | Limit prices, coupling | PARTLY |
| [Ono, Williams, Blackmore 2013](https://arxiv.org/abs/1402.0579) | Each limit at full eps bounds the cost; untuned equal split costs 8% more in one example | A bound on that 8% | READ |
| [Bertsimas & Sim 2004](https://www.mit.edu/~dbertsim/papers/Robust%20Optimization/Robust%20Discrete%20Optimization%20under%20Ellipsoidal%20Uncertainty%20Sets.pdf) | Size depends on item count; one number on a variance-weighted box is exact for an uncertain cost | Several limits | READ |
| [Poss 2014](https://optimization-online.org/wp-content/uploads/2013/02/3768.pdf) | Savings from a size that grows like sqrt(k) | Distance to true optimum | READ |
| [Fortz & Poss 2010](https://orbi.uliege.be/bitstream/2268/323935/1/Easy-distributions-combinatorial-optimization-problems.pdf) | One smaller capacity is exact | Several limits | READ |
| [Atamtürk & Narayanan 2008](https://doi.org/10.1016/j.orl.2008.04.006), via [follow-up](https://arxiv.org/abs/1705.05915) | All best linear bounds for one row, independent normal errors | Several rows | PARTLY |
| [Xie & Ahmed 2020](https://optimization-online.org/2018/01/6411/) | Scaling a relaxed covering decision: cost and violation each within factor 2 | Integers | READ |
| [Elmachtoub et al. 2025](https://arxiv.org/abs/2304.06833) | Fit-then-optimize wins if the model is right, loses if wrong | Uncertain limits | PARTLY |
| [Nemirovski & Shapiro 2006](https://doi.org/10.1137/050622328); [Chen, Sim, Sun, Teo 2010](https://optimization-online.org/2007/01/1562/); [Xie, Ahmed, Jiang 2022](https://optimization-online.org/2017/02/5860/); [Hou 2023](https://asset.library.wisc.edu/1711.dl/WCZHKH5GOCBYS8E/R/file-b8b6f.pdf) | Compare equal and other splits | Any ratio | PARTLY |

## 3. Exact statements

**Hillier (report pages).** Theorem 2, p. 14-15, independent errors, 0-1 case: for y >= v_i,
sum_j [sqrt(y) - sqrt(y - sigma_ij^2)] x_j + sqrt(Var b_i) <= sqrt(Var{sum_j a_ij x_j - b_i}), with equality at y = v_i when every item is chosen.
- p. 27: an integer program "whose set of feasible solutions includes all solutions that are feasible for the original problem".
- p. 29: "search for the best feasible solution yielded by using a weighted average of the two sets of constraints".

*Our cheap alpha is this bound* when variances are equal, the right side is known and k_max = n: each item is charged 1.28 sigma/sqrt(n) (my one-line check). Otherwise same idea, other weights.

**Klopfenstein 2010.**
- Lemma 1: "If εj = ε for all j ∈ J, then: X′ ⊆ X." (X′ is joint, X separate.) So a relaxation of X also works for X′.
- Lemma 10: "Let v ∈ IR^n such that v_i > 0 for all i ∈ I_u(j), and v_i = 0 otherwise. Then A_j + λ*.v ∈ cl(B_j)", with λ* the minimum over item sets I1 of D_j(I1) / sum_{i in I1} v_i. D_j(I1) is the margin I1 needs. Scenarios in cl(B_j) give valid limits (Lemma 2).

*Ours is a corollary.* Start from the means and let v be the standard deviations. Then λ* is our alpha for that row. Independence is not needed.

**Ivanov et al. 2023** (minimization). ψ(r) is the cost with a ball of radius r, φ_α the true optimum at probability α, ρ the normal quantile, R_α the radius of a ball with probability α, β = 1 - (1 - α)/k for k linear pieces.
- Eq. (10): ψ(ρ_α) ⩽ φ_α ⩽ min{ψ(R_α), ψ(ρ_β)}.
- Theorem 4: 0 ⩽ ψ(R) - ψ(ρ) ⩽ (R - ρ)L, if the small-size decision also meets the limits at the large size. So it covers uncertain cost, not binding uncertain limits.

*Ours is the box version.* Their conclusion says the algorithm also works for discrete decisions. Nothing in (10) needs convexity (my reading).

**Deo & Murthy 2025,** Theorem 5.2(a), light tails, any fixed split: "v_α^apx ∼ v* s_α^r". The true optimum has the same limit (Theorem 3.1). Proposition 5.1: one scale tuned on the true joint violation is also optimal in the limit. *Different:* this settles small eps only.

**Caserta et al. 2026,** eq. (21): at equal total buffer, one common level raises their failure-bound surrogate by exactly n(sum σ_j)^2 / (sum σ_j^(2/3))^3. *Different:* fixed schedule, one price for all.

**Poss 2014,** Theorem 1: z(CO^γ)/z(CO^Γ) >= (γ(⌈Γ⌉) - 1)/⌈Γ⌉. *Different:* it compares two safe problems.

## 4. What a referee would say

1. **"Your bound is Hillier, Klopfenstein and Ivanov."** Agree and cite them. Use it as a tool to grade a tuned box, one alpha per row. Show the standard relaxation next to it (each row alone at eps). That one is never weaker.
2. **"So when does one size lose?"** This needs a theorem for uncertain limits. A first step, my own calculation, checked by nobody:
   - Take L binding limits with fixed prices and errors of the same shape. Let tau be the tuned size and s(p) the size one limit needs at risk p. One size costs at most tau/s(eps) times the cheapest unequal protection, and tau <= s(eps/L). Normal errors at 10%: at most 1.43 times for 3 limits, 1.82 for 10. Nothing is lost if all errors move exactly together.
   - My guess: uneven prices and weak correlation drive the loss, not sharing as such (R6 has a formula with prices). Cheap test: compute price shares from saved runs, shared and separate.
3. **"Try variance-weighted box sides."** Add this baseline.

## 5. Not checked

- Published versions of Hillier and both Klopfenstein papers.
- [Han et al. 2016](https://doi.org/10.1007/s10107-015-0931-0), bounds for a chance-constrained knapsack: closed. [Ryu & Park 2021](https://arxiv.org/abs/2105.11875) (READ) is similar.
- [Thonemann et al. 2002](https://doi.org/10.1287/mnsc.48.9.1213.173) and [Hausman et al. 1998](https://doi.org/10.1016/S0377-2217(97)00152-5), equal against optimal service levels in inventory: abstracts only.
- [Goyal & Ravi 2010](https://doi.org/10.1016/j.orl.2010.01.003), [Nikolova 2010](https://doi.org/10.1007/978-3-642-15369-3_26), [Swamy 2011](https://doi.org/10.1137/1.9781611973082.126), [Dentcheva et al. 2002](https://doi.org/10.1016/S0166-218X(01)00329-8), approximation factors and bounds: abstracts or second hand.
- "Effective bandwidth" work on packing with random sizes: not searched.
