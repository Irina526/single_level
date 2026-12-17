# T2. Uncertain constraints: when does learning from cost beat fitting plus one calibrated number?

Web reading, 16 December 2026. READ: I saw the theorem. (mine): my inference, not the paper's.

## Papers

|Paper, theorem|Compared and proved|Data|Constraints|Context, guarantee|Integers|Leaves open|
|---|---|---|---|---|---|---|
|**No gain**|||||||
|[Calafiore–El Ghaoui 2006](https://people.eecs.berkeley.edu/~elghaoui/Pubs/DistRobLP_JOTA2007.pdf), Thm 2.1. READ|Chance constraint "is equivalent to" an ellipsoid with one radius. Thm 3.1: same for the worst case given mean and covariance|Elliptical; risk ≤ 0.5|One, linear|No context|Fine (mine)|Several constraints|
|[Gupta 2019](https://optimization-online.org/wp-content/uploads/2015/07/4983.pdf), Thms 2, 7, 10. READ|A smallest valid set "exists if, and only if, VaR… is convex". With much data it is an ellipsoid with one radius. Coverage-calibrated sets are too large, by a factor growing like √dimension|Uncertain parameter; same geometry for random data in [1401.0212](https://arxiv.org/abs/1401.0212) Thm 1, READ|Each alone|Per data set|Fine (mine)|Shared risk budget|
|[Bertsimas–Brown 2009](https://arxiv.org/abs/1010.5445), via survey §3.2. PARTLY|Under a CVaR limit, a set built from the distribution alone is exact|Any|One, linear|No context|Fine (mine)|Several constraints|
|[2611.35987](https://arxiv.org/abs/2611.35987), Prop 1. READ|Quantile prediction "reproduces the individual chance-constrained feasible set exactly"|Any continuous|One, random right-hand side|Per context|Yes|Several constraints|
|[2305.19225v7](https://arxiv.org/abs/2305.19225), Prop 2.1. READ|"no reshaping of A and no shift of b can enlarge the feasible region"|Gaussian, CVaR|One, linear|Per context|Fine (mine)|Gain elsewhere|
|[2502.02561](https://arxiv.org/abs/2502.02561), Thm 3.2; [2602.00989](https://arxiv.org/abs/2602.00989), Thm 3.3. READ|True distribution plus one scalar β gives the best sets. They use the utility, and coverage varies by context|Continuous contexts|One event|Average|Any actions|Comparison with constant coverage|
|[2504.07728](https://arxiv.org/abs/2504.07728), Thm 5.2. READ|As risk → 0, the extra cost of any fixed risk split "vanishes if the distribution… is light-tailed"; not with heavy tails|Known|Several|No context|No|Ordinary risk levels|
|**Gain**|||||||
|[2305.19225v7](https://arxiv.org/abs/2305.19225), Example 2.1. READ|Equal margins are "strictly suboptimal" unless c₁σ₁=c₂σ₂; 6.6% in one case|Independent Gaussian|Two|No context|No|General theorem, size|
|[2608.03931](https://arxiv.org/abs/2608.03931), Props EC.5, EC.6. READ|One common level against best levels, same total buffer: loss factor m(Σσ)²/(Σσ^⅔)³, equal to 1 "if and only if all variances are equal"|Known variances|Several|No context|Relaxed|It is a risk bound, not cost; no learning|
|[2604.25202](https://arxiv.org/abs/2604.25202), Thm 4(a). READ|Common and context-specific tail splits tie "if and only if" the tail ratio is constant|Heavy tails, risk → 0|One interval|Per context|–|It is length, not cost|
|[1704.04342](https://arxiv.org/abs/1704.04342), Thm 4; [2609.24496](https://arxiv.org/abs/2609.24496), Props 2.2, 2.4. READ|Reshaping around a first solution, or calibrating on safe decisions, is never worse|Any|Several|Second: contexts, average|Second: yes|Strictness, size|
|[Xie et al. 2022](https://optimization-online.org/2017/02/5860/), Thm 1 (preprint). READ. [Ono–Williams 2008](https://groups.csail.mit.edu/mers/papers/Ono-Williams_CDC08.pdf), Lemma 1. PARTLY|Optimized risk split is never worse than equal split; same for one constraint|Family of distributions; Gaussian|Several|No context|First: yes|Size|
|[Teunter et al. 2017](https://orca.cardiff.ac.uk/id/eprint/96198/), eq. 4. READ. [Thonemann et al. 2002](https://ideas.repec.org/a/inm/ormnsc/v48y2002i9p1213-1225.html). ABSTRACT ONLY|Best miss rate is proportional to price: "a lower price implies a higher desired fill rate". Second: approximate savings formula|Any; Poisson|Many items|Average over items|No|Exact gain|
|[2304.06833](https://arxiv.org/abs/2304.06833), Thms 2, 3, 5, 6. READ|Correct model: fitting first wins. Wrong model: order reverses|Large samples|Known ones only|Both|No|Uncertain constraints|

**No "when" theorem for uncertain constraints.** READ: 2604.05167, 2606.02081, 2409.20534, 2605.08506, 2507.04716, 2310.10003, 2403.04670, 2505.22881, 2510.04951, 2604.11533, 2510.08748, 2602.07286, 2102.13273 (reserves). PARTLY: 2609.23170, 2609.23739, 1805.04712 (reserves), 2310.02957 (power flow).

**Not opened.** [Conformal Robustness Control](https://openreview.net/forum?id=bt4Ahpemmi) (ICLR 2026; claims optimality guarantees; ABSTRACT ONLY) and [SSRN 7371978](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7371978) (optimized risk budgets) refused access. Either could overlap; check both by hand.

## Answers

**1. Is the statistical set ever proved optimal?** Yes, for one constraint with a guarantee in every context.
- Linear constraint, elliptical data: ellipsoid with one radius (Calafiore–El Ghaoui 2.1; 2305.19225v7 2.1).
- Random right-hand side: one quantile, any continuous distribution (2611.35987).
- General rule: a smallest set exists if and only if value-at-risk is convex (Gupta 2).
- Under CVaR the right shape always exists (Bertsimas–Brown). So non-Gaussian data gives a gain only over ellipsoids, not over every statistical set (mine).

With an average guarantee, one scalar suffices only for sets built from the utility. For several constraints I found only special cases: symmetry, or light tails at extreme reliability. With several random right-hand sides the exact region is "a union of polyhedra" ([review](https://par.nsf.gov/servlets/purl/10332321), Example 1, PARTLY), so cost decides which box is right (mine).

**2. Is a strict gain proved with a correct model?** Only in special cases: 2608.03931 EC.6 (exact size, but of a risk bound; at equal risk the extra buffer is its square root, mine), 2604.25202 4(a) (exact condition, but for length), 2305.19225v7 Example 2.1 (cost, but an example). I found no theorem on decision cost for learned sets with contexts or integers.

**3. Are the two channels separated?** I found no one who does. Nearest is 2608.03931 EC.5: risk postures "differ only in how they price days, not in how a priced day allocates reliability". It measures no gain, and days are not contexts. 2305.19225v7 names both channels only. [2611.37335](https://arxiv.org/abs/2611.37335) has a two-context example (reward 0.80 under an average limit, 0.55 per context), no theorem.

**4. Would the paper look new?** Partly.
- Known to referees: no gain for one linear constraint; gain from unequal risk between constraints.
- Apparently new: one exact condition for several constraints and contexts, the size of the cost gain, its split into two channels, and the data needed to learn it.
- Closest: 2305.19225v7 §2.4. It has one no-gain proposition and one example, but no size and no context result.
- Closest by others: 2608.03931 EC.6, which lacks cost weights, contexts and learning. Then 2304.06833, the same question with known constraints.
- Warning: the theorem must fix the allowed set shapes. Under CVaR, a set in a larger space, built from the distribution alone, is exact even for several constraints (my hand derivation, unchecked by others).
