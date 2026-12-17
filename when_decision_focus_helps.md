# Paper idea: when does decision-focused learning help if the constraints are uncertain?

17 December 2026. This is the theory-led version of the paper in holistic_set_plan.md. Statements and proofs: dfl_when/theory_general.md (general case, covers the three LRO examples) and theory_when.md (simple case: the uncertain data stand alone on the right-hand side, with sharper results). Corrected on 17 December after a second round of checks, see research_group/PROPOSED_CHANGES.md for what changed and why.

## 1. Short answer

**Yes, this can be a paper, if it is about uncertainty sets for uncertain constraints with a target on how often they may be violated.** For uncertain objectives the question is largely settled: if the model is right, fitting first is better; if it is wrong, the order reverses (Elmachtoub, Lam, Zhang, Zhao, arXiv 2304.06833; for nearly right models Lan et al., arXiv 2510.18215).

**What "uncertain constraints" means here.** Something must hold with a given probability, and unknown numbers decide whether it does. An uncertain cost counts too, if it is written as "cost stays below t" with a given probability, as in our LRO paper. Left out are problems where unknown numbers only change the cost and only the average cost matters. Several constraints, whole numbers, context, and unknown numbers that multiply the decisions are all included. **So all three examples of the LRO paper are covered.**

With uncertain constraints the answer changes. As soon as two of them are tight, a set fitted to the data is suboptimal for almost every cost, **even if the statistical model is exactly right.** For fixed prices and exponential tails, how much is lost and how much of it data can recover fits in three lines. Write KL for KL(price share || risk share):

    one size loses                  W x KL
    gain of the full learned split  ~  W x (KL - A),          A = extra parameters / (2 x violations in the data)
    gain of the best partial move   ~  W x KL^2 / (KL + A)

- **Price share:** how the cost of protection divides over constraints and contexts. Dual times spread, from one ordinary solve.
- **Risk share:** how the violations divide over them.
- **W:** what the objective gains, to first order, if every constraint may fail e times as often.

In words: **decision focus can pay when violations do not fall where protection is expensive, and when that pattern is stable enough to learn from past data.** The full move needs KL above A. Half a move needs only A/3. (If the risk share is counted on the same data, the counted KL is too high by A on average.)

**The formula explains gains better than it predicts them.** On real power data it failed the test we had fixed in advance (Section 3).

"Gain" is always measured against a statistical set whose single size is calibrated to the same violation target.

## 2. What the paper would prove

**General case** (newsvendor, portfolio and inventory are included)

| Question | Result | Status |
|---|---|---|
| What can a set gain at most? | If the goal is the promised cost and failures are counted: exactly what the best decision rule gains. If the average cost counts too, at most that | Proved, largely known (Hong, Huang, Lam; Kiyani et al.) |
| When is one size already best? | If and only if one single price of risk fits every context. The loss of any trained set is the smallest average gap at such a price | Proved. The tools are known, the use as an audit is ours |
| Where can a gain come from? | Four places, each with a formula: the average cost counts, several constraints, several contexts under one target, the set looks at the wrong scenarios. These are the four conditions listed in the LRO paper | Proved, with an exception: at tight rows with no uncertainty left, common in the newsvendor and the inventory, it covers only decisions that keep these rows certain. A test for a gain, not a division of it. Not found elsewhere |
| How common is it? | If the goal, the risk and the active limits pull in independent directions in one context, one size loses in almost all similar ones | Proved if the data are real-analytic in the context. With continuity only: in an open set of contexts. Not found elsewhere |

**Simple case** (uncertain data stand alone)

| Question | Result | Status |
|---|---|---|
| When never? | One uncertain constraint with a target in every context, or constraints that all load the decisions the same way. Any cost, integers included | Proved. The first case is textbook |
| When does it help? | Linear programs: for almost every cost with two or more tight uncertain constraints. For almost every right-hand side and cost this also holds for any set of the usual kind that is fixed before the cost is known. (Not for every right-hand side: a box that leaves two limits tight can be optimal for a whole range of costs) | Proved. Not found elsewhere, but SSRN 7371978 is unread |
| How much? | The KL term if prices are fixed. Less if relative prices react, with a formula for small differences | Proved under stated conditions. The optimality rule behind it is old; the loss formula with dual prices was not found, but Zhang, Xu, He 2026 is unread |
| Where from? | The KL term splits exactly into "between constraints" and "between contexts". The second part exists only under an average target | Proved for exponential tails and fixed prices. The algebra is known, the reading with prices was not found |
| How strict is the target? | As the allowed violation goes to zero, the relative gain fades for light tails and stays for power tails | Proved, but largely known (arXiv 2504.07728) |
| How much data? | The full learned split beats one size only if KL exceeds extra parameters / (2 x violations). A partial move needs less. In the worst case no method beats the better of the two by more than a factor 2.5. With four or more constraints, a mix of both is never worse than the learned split and never much worse than one size. With contexts: an exact worst-case limit for every method, to first order | Proved for fixed prices and exponential tails with equal, known decay, with contexts in research_group/step4_contexts. The cost of the full split follows from a known formula (Kabaila, Syuhada, arXiv 0901.1911). The limit for all methods was not found |
| What if prices or risks have moved? | An earlier split helps if and only if its risk shares are closer to the new price shares than those of one size. Half a move keeps at least half of the gain and risks at most half of the loss | Proved (Theorem 16, new). The first part for fixed prices and exponential tails. The second for convex problems with constant spreads, if violations are counted at the protections and no context is given up (normal tails: protections of at least 0). Counted at the decision, as in the usual calibration, it failed in 11 of 320 random problems. Novelty not searched |
| Integers? | Separate constraints: a learned rule gains what it gains in the relaxed problem. In general it is NP-hard to decide whether any unequal protection helps | Proved. Not found elsewhere in this form |

"Proved" means that a written proof exists. Section 6 says how it was checked.

## 3. What small tests say

The tests in this section are synthetic, except the last part.

**The three LRO examples.** Best rule against the ellipsoid with the true mean and covariance (newsvendor: the moments before demand is cut at 0) and one size, at the same violation of about 10% on average. Both know the true distribution. Nothing is trained. Costs are scored on all draws.

| Example | Promise: formula | Promise: best rule found | Average cost | Mean of the worst 10% | Main source |
|---|---|---|---|---|---|
| Newsvendor | 14% | 23% | 17% better | 38% better | contexts, with the cap on violations at 30% |
| Portfolio | 59% | 31 to 34% | 28% better, 61% if it is part of the goal | 4 to 6% worse | constraints, average cost. Contexts give 12 to 14% of the gain in the promise |
| Inventory | 0.8% | 0.8% | 1% better | 5% better | average cost, when demand is low |

The formula needs only the one-size solution. With the true distribution it tells the inventory apart from the other two before anything is trained. It is too low for the newsvendor (normal tails) and too high for the portfolio (prices move).

- *Newsvendor:* 19,870 contexts give 22%. Against the ellipsoid with the true moments of the cut demand the gain is a tenth larger. At a cap of 15% contexts and products matter equally.
- *Inventory:* both 0.8% keep those stock and demand limits certain that are tight with no uncertainty left (a median of 7 of 20 per context). Whether freeing them gains more is open.

**Simple problems:**

- **Counting tight constraints:** with two or more, one size lost something in 30 of 30 random linear programs. With one, it lost nothing in 21 of 32.
- **Size of the gain in 12 packing problems** (formula, then measured, in % of the objective): 3.0 and 3.4 for separate constraints, 3.1 and 2.7 if half the decisions are shared, 5.8 and 1.2 if all are shared. With the correction for moving prices the last case becomes 1.1 to 1.4 against 0.9 to 1.3.
- **Example of our LRO paper:** formula 5.8%, true 6.6%.
- **Data:** the better method switched at or just after the predicted sample size in all four settings, for example at 137 violations. This holds for balanced contexts and exponential tails. With a rare context, a tail that is steeper below the trusted part, or violations in blocks, the learned split lost 2 to 3 times what the formula says. So no general number of violations per parameter is safe.
- **How one trains matters:** minimizing the cost subject to counted violations lost 2.9 times as much as a split computed from prices, at 100 violations.
- **LRO portfolio:** the formula sees about 70% of what is possible inside the fitted model. The true gains we measured earlier were far smaller.

**Real data: the prediction failed.** Task: buy reserves per zone against forecast errors in power systems, at 10% and 5% joint violation. Criteria, cases and code were fixed before any gain was computed. Gains are in % of the cost of protection.

| Study | Cases | Rank correlation with the realized gain (needed 0.7) | Sign right (needed 80%) | Verdict |
|---|---|---|---|---|
| First | 20 cases, 4 systems | 0.14, 0.16 | 85%, 85% | failed |
| Second, new systems | 28 cases, 8 systems | 0.66, 0.77 | 79%, 71% | 2 of 6 criteria met: not confirmed |

- *Nested limits* broke the first study. The limits share decisions and fail together, and there the formula itself is wrong. The 16 cases with separate zones had looked perfect. That pattern was found after the fact and did not hold up in the second study.
- *Why the second study failed (found afterwards):* mostly the inputs. The formula promised 3.4% on average and 1.9% was realized, at 10%. With the price and risk shares of the test years it gives 2.2%, with rank correlation 0.95. The shares drift between years, and they are noisy: on random halves of the same training weeks 3.6% was promised and 1.4% realized.
- *Prices matter less than we thought.* In most cases a split that only knows the size of each zone does as well. In the 8 cases with very different prices, knowing them adds a median of 1.6 to 1.9 points, from -9 to +14.
- *Half a move* earned on average as much as the full move at 10% (1.84 and 1.85), slightly less at 5% (1.71 and 1.87) and more at 1% (1.47 and 1.00), with the full training period. With two weeks of data it beat the full move in all 28 cases, but one size beat both on average.

**Outside evidence that the question matters.** Stratigakos, Wen, Spyrou and Pinson (arXiv 2606.02081, Section 6.2) adapt trained sets from our LRO work and from Mieth and Poor to a 5-bus power network. These sets were safer than required at every target, and the cheaper one cost about 3.6% more than a two-step set calibrated on violations. Most of this gap is missing calibration: at equal reliability it is about 0.4%, read off their tables. So this is weak evidence.

## 4. Likely objections

1. **"Why not solve the chance-constrained problem?"** With the right model and a target in every context that is always at least as good. Decision focus is the cheap substitute. The paper measures what one size loses against it, and should say so on page one.
2. **"The optimality rule is textbook."** True: price proportional to marginal risk is a KKT condition. Mitchell (1982, 1988) and Teunter et al. (2017) use it for service levels in inventory. New would be the result for almost every cost, the loss formula, the two parts of the gain, the data limit and the integer results.
3. **"This is in the LRO paper."** That paper has one proposition (one constraint, no gain), one example (two constraints, 6.6%) and a list of four conditions. Our October notes in the inventory folder (WHY_LRO_BEATS_PRETRAIN.md) already have the equal-price rule for normal data and a formula for small differences. The new paper must cite the first and start after both.
4. **"The assumptions are strong."** The general results need little: no normal data, no convexity for the exact value. The sharp formulas and the data limit still need fixed prices and simple tails. *CVaR or probability?* The LRO paper trains with CVaR, but compares all methods at 10% probability of violation. The theory covers both, and shows that in general they want different sets.
5. **"Other shapes may avoid the loss."** Yes: a set in a larger space can be exact for every cost. The first definition must fix the allowed shapes.
6. **"The proofs are short."** True. The lower bound on data is the deepest part.
7. **"Your formula does not predict."** True on real data, and the paper must show it. It explains where gains come from, and Theorem 16 says what drift and noise do to them. Do not write "compute the formula first and you know whether to train".

## 5. Order of work

**Done on 17 December** (research_group/)

1. **LRO tables checked.** The concern was right. In the inventory example the LRO sets fail in 37, 27 and 25% of the draws in the 20% least profitable contexts (linear, MLP, from the Oracle), their baselines in 7 to 10%. Scored on all draws, the average gain in the inventory disappears and the gain in CVaR90 falls to less than half. In the portfolio the average gain stays, and CVaR90 is worse than MSE in all comparisons. The LRO paper has not been edited.
   - *Newsvendor Oracle:* confirmed. news_oracle.py (lines 133 to 142) uses the unit cost as price and the price as unit cost. The paper does not use it, RESULTS_FIN.md does. Not patched.
2. **Proofs checked again by AI agents.** Theorems 2, 6(c), 11 and 12 survive with repaired proofs. Some sentences and parts of Theorems 4 and 14(a) were false and are corrected.
3. **Data theorem with contexts:** proved and cross-checked (research_group/step4_contexts/theorem.md).
4. **Real data:** two studies, both failed their criteria (Section 3).

**Still to do**

1. **A person checks the proofs,** Theorems 2, 6(c), 12, 14(a) and 16 first. Each appendix says where an error is most likely to hide.
2. **Read three papers that could take a main result:**
   - SSRN 7371978 (Jiang, Li, Dugundji, Zhao 2026): could take Theorem 2.
   - Zhang, Xu, He 2026 (doi 10.1109/CICED71805.2026.11762935): could take the loss formula with dual prices.
   - Conformal Robustness Control (ICLR 2026, openreview.net/forum?id=bt4Ahpemmi): could narrow Theorem 6.
   - Less urgent: Switzky 1965 (doi 10.2514/3.43644) and Hilton, Feigen 1960 (doi 10.2514/8.8702), the source of "price share = risk share".
3. **Decide which draws the LRO paper reports,** and what stays in it.
4. **Extend the data theorem** to unknown tail decay and moving prices, and find a sample-size rule that survives rare contexts and clustered violations.

If a paper in 2 or the check in 1 takes or breaks Theorem 2 or 6, what remains is a section for the LRO paper, not a paper of its own. If both survive, build the paper on two results: one size is almost never optimal, and how much data it takes to do better.

## 6. How far to trust this

- The proofs were written by an AI assistant. Separate AI agents refereed the simple case four times and the general case three times. **Every round found errors,** the last ones also false statements. A fresh agent then read Theorem 16 and the last repairs: no core formula was wrong, but two sentences were false and two conditions were missing. All known errors are fixed. Expect a person to find more. No person has checked anything.
- "Not found" means not found by four reading agents and a few extra searches. It is not proof of novelty. Of the five papers we had marked as unread, only Wang, Fu, Zeng 2018 has been read in full since then. The others were seen as abstracts or not at all.
- The synthetic tests are small and mostly satisfy the assumptions. They check the formulas, not how realistic they are. The real-data tests are stylized: prices are taken as given and reserves cover forecast errors only.
- The formula says what a good split can gain. A trained method may reach less.
- For the portfolio and the inventory "best rule" means the best one found by a local search.

Reports: dfl_when/reports (T1 uncertain objectives, T2 uncertain constraints, T3 novelty of each theorem, T4 proofs). Tests: dfl_when/checks. Second round: research_group (BRIEF.md says who did what).
