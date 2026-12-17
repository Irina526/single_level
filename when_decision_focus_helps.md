# Paper idea: when does decision-focused learning help if the constraints are uncertain?

17 December 2026. This is the theory-led version of the paper in holistic_set_plan.md. Statements and proofs: dfl_when/theory_general.md (general case, covers the three LRO examples) and theory_when.md (simple case: the uncertain data stand alone on the right-hand side, with sharper results).

## 1. Short answer

**Yes, this can be a paper, if it is about uncertainty sets for uncertain constraints with a target on how often they may be violated.** For uncertain objectives the question is largely settled: if the model is right, fitting first is better; if it is wrong, the order reverses (Elmachtoub, Lam, Zhang, Zhao, arXiv 2304.06833; for nearly right models Lan et al., arXiv 2510.18215).

**What "uncertain constraints" means here.** Something must hold with a given probability, and unknown numbers decide whether it does. An uncertain cost counts too, if it is written as "cost stays below t" with a given probability, as in our LRO paper. Left out are problems where unknown numbers only change the cost and only the average cost matters. Several constraints, whole numbers, context, and unknown numbers that multiply the decisions are all included. **So all three examples of the LRO paper are covered.**

With uncertain constraints the answer changes. As soon as two of them are tight, a set fitted to the data is suboptimal for almost every cost, **even if the statistical model is exactly right.** How much is lost, and whether data can recover it, fits in one line:

    net gain  ~  W x [ KL(price share || risk share)  -  extra parameters / (2 x violations in the data) ]

- **Price share:** how the cost of protection divides over constraints and contexts. Dual times spread, from one ordinary solve.
- **Risk share:** how the violations divide over them.
- **W:** what the objective gains, to first order, if every constraint may fail e times as often.

In words: **decision focus pays when the data can show that violations do not fall where protection is expensive.** (If the risk share is counted on the same data, subtract the last term twice, because the counted KL is too high by that amount on average.)

"Gain" is always measured against a statistical set whose single size is calibrated to the same violation target.

## 2. What the paper would prove

**General case** (newsvendor, portfolio and inventory are included)

| Question | Result | Status |
|---|---|---|
| What can a set gain at most? | If the goal is the promised cost and failures are counted: exactly what the best decision rule gains. If the average cost counts too, at most that | Proved, largely known (Hong, Huang, Lam; Kiyani et al.) |
| When is one size already best? | If and only if one single price of risk fits every context. The loss of any trained set is the smallest average gap at such a price | Proved. The tools are known, the use as an audit is ours |
| Where can a gain come from? | Four places, each with a formula: the average cost counts, several constraints, several contexts under one target, the set looks at the wrong scenarios. These are the four conditions listed in the LRO paper | Proved. Not found elsewhere |
| How common is it? | If the goal, the risk and the active limits pull in independent directions in one context, one size loses in almost all similar ones | Proved for smooth problems. Not found elsewhere |

**Simple case** (uncertain data stand alone)

| Question | Result | Status |
|---|---|---|
| When never? | One uncertain constraint with a target in every context, or constraints that all load the decisions the same way. Any cost, integers included | Proved. The first case is textbook |
| When does it help? | Linear programs: for almost every cost with two or more tight uncertain constraints. The same holds for any set of the usual kind that is fixed before the cost is known | Proved. Not found elsewhere |
| How much? | The KL term if prices are fixed. Less if relative prices react, with a formula for small differences | Proved under stated conditions. The optimality rule behind it is old; the loss formula with dual prices was not found |
| Where from? | The KL term splits exactly into "between constraints" and "between contexts". The second part exists only under an average target | Proved for exponential tails and fixed prices. Not found elsewhere |
| How strict is the target? | As the allowed violation goes to zero, the relative gain fades for light tails and stays for power tails | Proved, but largely known (arXiv 2504.07728) |
| How much data? | A learned split beats one size only if KL exceeds extra parameters / (2 x violations). In the worst case no method beats the better of the two by more than a factor 2.5. With four or more constraints, a mix of both is never worse than the learned split and never much worse than one size | Proved for fixed prices and exponential tails with equal, known decay. Such trade-offs are classical in statistics; for uncertainty sets not found |
| Integers? | Separate constraints: a learned rule gains what it gains in the relaxed problem. In general it is NP-hard to decide whether any unequal protection helps | Proved. Not found elsewhere in this form |

"Proved" means that a written proof exists. Section 6 says how it was checked.

## 3. What small tests say

All our test data are synthetic.

**The three LRO examples.** Best rule against the ellipsoid with the true mean and covariance and one size, at the same violation of about 10% on average. Both know the true distribution. Nothing is trained. Costs are scored on all draws.

| Example | Promise: formula | Promise: best rule found | Average cost | Mean of the worst 10% | Main source |
|---|---|---|---|---|---|
| Newsvendor | 14% | 23% | 17% better | 38% better | contexts |
| Portfolio | 59% | 31% | 28% better, 61% if it is part of the goal | 4 to 6% worse | constraints, average cost |
| Inventory | 0.8% | 0.6% | 1% better | 5% better | average cost, when demand is low |

The formula needs only the one-size solution. It tells the inventory apart from the other two before anything is trained. It is too low for the newsvendor (normal tails) and too high for the portfolio (prices move).

**Simple problems:**

- **Counting tight constraints:** with two or more, one size lost something in 28 of 28 random linear programs. With one, it lost nothing in 21 of 33.
- **Size of the gain in 12 packing problems** (formula, then measured, in % of the objective): 3.0 and 3.4 for separate constraints, 3.1 and 2.7 if half the decisions are shared, 5.8 and 1.2 if all are shared. With the correction for moving prices the last case becomes 1.1 to 1.4 against 0.9 to 1.3.
- **Example of our LRO paper:** formula 5.8%, true 6.6%.
- **Data:** the better method switched at or just after the predicted sample size in all four settings, for example at 137 violations.
- **How one trains matters:** minimizing the cost subject to counted violations lost 2.9 times as much as a split computed from prices, at 100 violations.
- **LRO portfolio:** the formula sees about 70% of what is possible inside the fitted model. The true gains we measured earlier were far smaller.

**Outside evidence that the question matters.** Stratigakos, Wen, Spyrou and Pinson (arXiv 2606.02081, Section 6.2) adapt trained sets from our LRO work and from Mieth and Poor to a 5-bus power network. These sets were safer than required at every target, and the cheaper one cost about 3.6% more than a two-step set calibrated on violations. I found no mention of calibrating the trained sets afterwards, and no explanation of why they lose.

## 4. Likely objections

1. **"Why not solve the chance-constrained problem?"** With the right model and a target in every context that is always at least as good. Decision focus is the cheap substitute. The paper measures what one size loses against it, and should say so on page one.
2. **"The optimality rule is textbook."** True: price proportional to marginal risk is a KKT condition. Mitchell (1982, 1988) and Teunter et al. (2017) use it for service levels in inventory. New would be the result for almost every cost, the loss formula, the two parts of the gain, the data limit and the integer results.
3. **"This is in the LRO paper."** That paper has one proposition (one constraint, no gain), one example (two constraints, 6.6%) and a list of four conditions. Our October notes in the inventory folder (WHY_LRO_BEATS_PRETRAIN.md) already have the equal-price rule for normal data and a formula for small differences. The new paper must cite the first and start after both.
4. **"The assumptions are strong."** The general results need little: no normal data, no convexity for the exact value. The sharp formulas and the data limit still need fixed prices and simple tails. *CVaR or probability?* The LRO paper trains with CVaR, but compares all methods at 10% probability of violation. The theory covers both, and shows that in general they want different sets.
5. **"Other shapes may avoid the loss."** Yes: a set in a larger space can be exact for every cost. The first definition must fix the allowed shapes.
6. **"The proofs are short."** True. The lower bound on data is the deepest part.

## 5. Order of work

1. **Check the LRO tables before using them as evidence.**
   - *Feasible draws only.* Average cost, VaR and CVaR leave out draws that break a constraint. A set that fails more often where profit is low then looks better. In the inventory example such a set, at the same 10% violation, shows -466, -302, -230 (average, VaR90, CVaR90) instead of -458, -261, -200, although its true average is worse. The paper reports -466, -316, -250 for LRO. Whether the trained sets do this is open. Report the violation in the 20% least profitable contexts, and the scores on all draws.
   - *Newsvendor Oracle.* news_oracle.py uses the unit cost as price and the price as unit cost. Its check tries both orders, but compares each with a formula that uses the same order, so the first always passes. This affects the Oracle and the LRO run that starts from it. The paper does not report them, as far as I can see.
2. **A person checks the proofs,** Theorems 2, 6(c), 12 and 14(a) first.
3. **Open by hand what I could not:** Conformal Robustness Control (ICLR 2026, openreview.net/forum?id=bt4Ahpemmi), Wang, Fu, Zeng 2018 (pmc.ncbi.nlm.nih.gov/articles/PMC6051551), SSRN 7371978, Zhang, Xu, He 2026 (doi 10.1109/CICED71805.2026.11762935), Switzky 1965 (doi 10.2514/3.43644).
4. **Extend the data theorem** to contexts with a full proof, then to unknown tail decay and moving prices.
5. **Real data.** One problem with several uncertain right-hand sides, such as power dispatch with load and wind forecasts. Compute the formula before training anything, then see whether it predicts which cases gain.
6. **Decide what stays in the LRO paper.**

If step 2 or 3 breaks Theorem 2 or 6, what remains is a section for the LRO paper, not a paper of its own.

## 6. How far to trust this

- The proofs were written by an AI assistant. A separate AI agent refereed the simple case twice and the repairs once, and the general case once. Every round found errors, in the general case also one false theorem part. All are fixed, but the last repairs to the general case have not been checked again. No person has checked anything.
- "Not found" means not found by three reading agents and a few extra searches. It is not proof of novelty.
- The tests are small and mostly satisfy the assumptions. They check the formulas, not how realistic they are.
- The formula says what a good split can gain. A trained method may reach less.
- For the portfolio and the inventory "best rule" means the best one found by a local search.

Reports: dfl_when/reports (T1 uncertain objectives, T2 uncertain constraints, T3 novelty of each theorem, T4 proofs). Tests: dfl_when/checks.
