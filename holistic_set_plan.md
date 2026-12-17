# One uncertainty set for several constraints: is it new, does it pay, what next

**Replaced on 17 December 2026 by when_decision_focus_helps.md.** Kept as a record.

16 December 2026. It replaced Sections 1, 5, 6 and 8 of integer_sets_proposal.md, which stayed in the older project folder (single_level_orig).

A theory-led version of this paper, on when decision-focused learning helps and when it does not, is outlined in when_decision_focus_helps.md.

**Words used here**
- **Limit:** one uncertain constraint. All limits must hold together with probability 90%.
- **One size:** every limit gets the same number of standard deviations of protection. That number is calibrated on how often the final decisions break a limit.
- **Uneven protection:** different limits get different numbers.
- **Price of a limit:** how much the cost rises if that limit is tightened by one standard deviation. The solver returns it.
- **Context:** what is known before deciding, such as a forecast.

## 1. Short answer

**Is the idea new? As first stated, no.** One set with one face per limit, uneven protection, training on cost, and calibration on violations all exist (Section 3).

**Does uneven protection pay?**
- *Whole-number decisions: little.* One calibrated size was close to the best possible for the knapsack and for unit commitment. Where each limit has its own decisions, 2-4% was available, but the simple price rule found little of it. A learned split gained 1.5% in the one test we ran, with every context at the target.
- *Continuous decisions, separate limits: yes.* In the portfolio test a learned split gained 12% when only the average violation is limited, and 4% when every context must meet the target.

**Recommended paper:** *When is one set size enough for several uncertain limits, and how to spread protection when it is not.* I did not find these three parts elsewhere:

1. **A bound, from one ordinary solve, on what any uneven protection could still gain.** It holds with whole numbers. It is loose for small systems. In unit commitment it tightens as units are added, and is nearly exact in the limit.
2. **Where the gain comes from.** Some comes from shifting protection between limits. The rest comes from letting some contexts carry more risk, up to giving them up. An average violation target rewards this. It was more than half of the gain in the portfolio, and about 80% with whole numbers.
3. **A map of when one size is enough,** across problem types. For linear programs there is an exact condition: all limits have the same price. With whole numbers it is proved only in the limit of many similar units. The rest of the map is test evidence.

**How strong is this?** The mathematics is elementary. The paper would stand on the breadth of its evidence, and it needs real data, which we do not have yet.

## 2. The set and the method

One set for all limits, in context x:

    U(x) = { centre(x) + rho D(x) v :  |v_j| <= r for all j,   w_l'v <= s_l(x) for every limit l }

D(x) holds the spreads. Face l belongs to limit l, and s_l(x) is its distance. rho is the one calibrated number.

1. **Fit** centre and spread by ordinary statistics.
2. **Solve with one size** and read the price of each limit.
3. **Compute the bound.** If it is small, stop: one size is enough.
4. **Otherwise spread the protection.**
   - *Continuous decisions:* learn s_l(x) from context, trained with the prices. Keep a floor, so that no limit is abandoned.
   - *Whole numbers:* put the split inside the model as extra variables. Prices of the relaxed problem helped in one test and not in another (Sections 4.2, 4.3).
5. **Calibrate rho** on held-out violations of the final decisions. If groups of contexts are known in advance, calibrate one size per group. Each group needs at least 9 held-out cases for a 10% target, and more in practice.

**When is this really one set, and not just separate margins?** Only when uncertain data multiply the decisions. If only the right-hand sides are uncertain, any set gives each limit one fixed margin.

## 3. What exists and what is left

| Piece | Closest paper | Status |
|---|---|---|
| One face per limit | Hong, Huang, Lam 2021; Xie, Chen, Pinson (arXiv 2411.03138), with whole numbers and context | **Taken** |
| Uneven protection, chosen per problem | Ono, Williams 2008; Bertsimas, Gupta, Kallus 2018; Xie, Ahmed, Jiang 2022 | **Taken** |
| Set that depends on context, trained on cost | Our own arXiv 2305.19225 | **Taken** |
| Training from prices, without derivatives through the solver | Shen, Chao, Lu, Jaillet 2026 (arXiv 2604.05167): one ellipsoid for several reserve limits | **Taken** for the shape of a set. Not found for splitting a violation budget |
| One number calibrated on violations of the new decision | Stratigakos et al. 2026 (arXiv 2606.02081); Karg et al. 2021 | **Taken.** The same proof covers whole numbers |
| Protection that follows prices, with whole numbers | Tseng, Oren, Svoboda, Johnson 1999: reserve as a hand-chosen function of its price. No violation target, no bound | **Partly taken** |
| Moving risk between contexts | Kiyani et al. 2025 (arXiv 2502.02561), for prediction sets | **Partly taken** |
| Bounding a box from both sides | Hillier 1967; Klopfenstein 2010; Ivanov et al. 2023 | **Taken** |
| **Bound on the gain from uneven protection, from the prices of one solve** | Ono et al. 2015, Theorem 2, bounds a solution that already has a price of risk | **Not found** |
| **Gain split into "between limits" and "between contexts"** | T. Wang 2026 (arXiv 2604.25202), for the two tails of one interval | **Not found** for several limits |
| **Map of when one size is enough, with whole numbers** | Bertling et al. 2026 (arXiv 2611.35987): one tuned level beats a trained method, without saying when. Caserta et al. 2026 (arXiv 2608.03931): a fixed surgery schedule | **Not found** |

"Not found" rests on roughly 200 searches and the reference lists of the closest papers. It is not proof. Section 8 lists five papers we could not open.

**Against Bertsimas, Gupta, Kallus in particular.** Choosing uneven levels under one union bound is theirs. They treat one problem at a time, without context, and do not calibrate on the decisions. I found no statement there about when uneven levels matter. Section 4.2 compares with their method directly.

## 4. What the tests say

All data are synthetic. "Gain" is the improvement over one size at the same violation.

### 4.1 Does uneven protection pay?

Here every problem, or every context, is held at 10% violation.

| Problem | Whole numbers? | Limits share decisions? | Best possible gain | Simple price rule |
|---|---|---|---|---|
| Knapsack, 50 items, 3 limits | yes | yes | at most 0.6-0.8 points of value, for any method | loses 0.2-0.9 (small version) |
| Unit commitment, 24 hourly limits, 10-20 units | yes | partly | 2-8% of the cost of protection, at most 0.1% of total cost | 0-3% of the cost of protection |
| Packing, 10 limits | yes | no | 1.9-2.4% | not run |
| the same | yes | half of them | 0.7-1.2% | not run |
| the same | yes | all | 0.1-1.5% | not run |
| Ten departments, six projects each | yes | almost none | 2.1% (equal values), 2.3% (some differences), 3.9% (large differences) | -0.5%, -0.1%, 0.6% |
| Packing, 10 limits | no | no | 0.2-7.7%, more when values differ | nearly all of it |
| the same | no | all | 0.4-2.1% | none |
| Portfolio, 13 limits, with context | no | mostly not | not known | 2%; the learned split 4% |
| Portfolio in 5% lots, at most 6 stocks | yes | mostly not | not known | 0%; the learned split 1.5% |

A saving of 0.1% of total cost is small here, but can be real money in a power system.

### 4.2 The portfolio in detail

10 stocks, 13 limits, estimated moments, 10 random worlds. Every method has the same objective. Standard errors are below 1 point in the first two columns and about 2 in the third.

| Method | Gain at the same average violation | Gain with every context at 10% | Gain after calibration on 200 held-out cases | Contexts above 20% violation (first column) |
|---|---|---|---|---|
| One size | 0 | 0 | 0 | 2% |
| Own size per limit, same in all contexts | -1% | -2% | -3% | 3% |
| **Own size, learned from context** (one solve) | **+12%** | **+4%** | **+12%** | 4% |
| Price rule, no training (two solves) | +6% | +2% | +9% | 2% |
| Set rebuilt at the first solution (two solves) | 0% | 0% | +1% | 2% |
| Bertsimas-Gupta-Kallus, 10% budget in every context | +5% | +3% | +6% | 3% |
| The same, one price of risk for all contexts (our extension) | +13% | +3% | +17% | 10% |

- **More than half of the learned split's gain disappears once every context must meet the target.** With true moments it falls from 13% to 6%.
- The learned split matches the strongest version of Bertsimas-Gupta-Kallus on average violation. It abandons fewer contexts and needs one solve.
- Estimation error hurts re-optimizing more. With true moments that strongest version gains 17% and 5%, against 13% and 3% with estimated ones. The learned split goes from 13% and 6% to 12% and 4%.

**The same portfolio with whole numbers** (5% lots, at most 6 stocks, six worlds). The learned split gains 8% at the same average violation and 7% (standard error 2) after calibration. With every context at the target it gains 1.5%. In about one context in seven it cannot reach the target at any level, although one size can. So use one size as the fallback there.

### 4.3 What did not work

- **The price rule with whole numbers.** In the departments test with very different values it gains 3-4% at the same average violation, where the best possible is 7%. With every context at the target it gains 0.6-0.8%, where the best possible is 3.9%. So most of its gain came from moving risk between contexts.
- **Rebuilding the set at the first solution, with whole numbers.** Between -0.5% and +0.8% in four worlds. The new set mostly locks in the first solution: 64-100% of the choices stay the same.
- **One fixed split for all contexts.** At best 1-2% better than one size, and usually no better.

### 4.4 How good is the bound?

It was never below the true gain in any test. The last row compares at the same average violation. In the others each problem or day keeps its own violation.

| Problem | Bound | Best gain |
|---|---|---|
| Continuous, separate limits | 0.25-8.1% | 0.22-7.7% |
| Continuous, all limits share decisions | 4-7% | 0.4-2.1% |
| Whole numbers, separate limits | 7-13% | 1.9-2.4% |
| Whole numbers, limits half shared | 3% | 0.7-1.2% |
| Unit commitment, 10 units, share of the cost of protection | 64-68% | 7% |
| Unit commitment, 20 units, same four days | 22-25% | 8-9% |
| **Unit commitment, limit of very many units** | **10%** | **10%** |
| Departments: uncertain data multiply the decisions, so a weaker bound is needed | 12-18% | 2.5-7% |

**On small whole-number problems the bound is valid but loose.** It tightens as units are added, because the gap to the relaxed problem stops growing while the cost of protection keeps growing (theory.md, Section 1b).

## 5. Theory so far

Statements and proofs are in holistic_set/theory.md. A separate agent checked them in three rounds and found errors each time, now corrected. The two statements marked "new" were added later. The same kind of check found two wrong remarks and some missing conditions, now fixed. No person has checked any of them.

| Statement | Status |
|---|---|
| Bound from one solve, when spreads do not depend on the decision | Proved. A textbook argument |
| The same with whole numbers: add the gap to the relaxed problem | Proved |
| The bound tightens as similar units are added | Proved under conditions, from a classical result. The proved rate is far too weak to explain the numbers in Section 4.4 |
| Across contexts | **My first version was wrong.** It holds within each context. Between contexts it needs a floor on every limit's protection |
| Uncertain data that multiply the decisions | Proved, but loose |
| If all limits load the decisions the same way, one size loses nothing | Proved. For nearly the same way: proved, but pessimistic |
| When one size is exactly right: all limits have the same price | **New.** Proved for linear programs under a union bound, if and only if. For a size calibrated on the final decisions it is enough, but not necessary. With whole numbers, proved in the limit of many similar units. Extends the two-limit example in our arXiv 2305.19225 |
| The calibrated size meets the violation target, on average over contexts or within each group fixed in advance | **New here, known elsewhere** (conformal risk control). Also covers whole numbers. I had wrongly listed the per-group version as open |
| The same for every single context | Needs assumptions on the distribution |
| When one size is enough for small whole-number problems | **Open.** No general statement. For a single problem there are only bounds: tight for the knapsack (at most 0.6-0.8 points on average, with a normal approximation), loose for the others |

## 6. Order of work

1. **Decide whether this is the paper (you).** The alternative is a methods paper on the learned split. I advise against it: training from prices appeared as a preprint in April, and more than half of the gain came from moving risk between contexts.
2. **Get the five closed papers (you, through the library) and read them.** *Stop rule: if Zhang, Xu, He 2026 bounds the gain from uneven protection, drop part 1 as a claim and lead with parts 2 and 3.*
3. **Theory.** Most useful: a condition under which one size is provably close to the best for small whole-number problems. Second: a bound on the gain from moving risk between contexts that covers the average joint violation, which is what calibration controls. Today it covers only the sum of the limits' risks, with a floor.
4. **Real data with separate limits.** Candidates are staffing at separate sites (Rath et al. 2026, doi 10.1287/opre.2023.0438) and surgery schedules (Caserta et al. 2026). Whether we can get either data set is still to be checked. *Stop rule: if uneven protection gains under 1% with every context at the target, the message becomes "one size is enough", with the portfolio as the exception.*
5. **Larger tests, on a faster machine.** Unit commitment with real forecast errors and 50-100 units, where the bound should be much tighter. The published knapsack with its published rivals. Sets trained by our own earlier method, on the same portfolio.
6. **Whole numbers with the split inside the model.** Calibrate one price of risk, with a floor. For ten departments, listing the choices of each department and solving one integer program was enough.

Steps 2 and 3 need no computing. Step 4 decides the message.

## 7. Likely objections

- **"The bound is just sensitivity analysis."** Yes. What is new is its use: it says when to stop looking for a better set.
- **"This is Bertsimas, Gupta, Kallus."** See Section 3. Their method is a baseline here, and the results show when its extra effort pays.
- **"Why not optimize the split every time?"** For linear problems with fixed spreads, do that. With whole numbers it is hard in general (Xie, Ahmed, Jiang 2022), and one size was nearly as good in two of the tests.
- **"These are margins, not a set."** True if only right-hand sides are uncertain (Section 2).
- **"The finding is negative."** The useful form is: calibrate one number on violations, check the bound, and stop. That is cheap and close to the best possible in common whole-number problems.

## 8. How far to trust this

- **Data:** synthetic everywhere, with 1-10 random worlds per test. No real data.
- **True distribution known** in all tests except the portfolio.
- **Learned split with whole numbers:** one test only (Section 4.2). It failed to reach the target in some contexts.
- **Scripts:** mine, reviewed by nobody else. Copies are in holistic_set/pilots/.
- **Corrected along the way:** the 35% portfolio gain; the bound across contexts; the claim that two-sided bounds were new; the claim that training from prices was new; and a range of sizes that was too narrow in the departments test, which had made one size look 0.3-2.3 points too good. I then checked the context packing, unit commitment and portfolio tests for the same fault.
- **Not read, closed access:**
  - Zhang, Xu, He 2026 (doi 10.1109/CICED71805.2026.11762935). Most important: by its abstract, dual values from an equal-split solve set the uneven risks.
  - Ling, Wu 2026 (doi 10.1109/TPWRS.2026.3673265)
  - Liang et al. 2024 (doi 10.1109/TPWRS.2024.3351435)
  - Lu et al. 2025 (doi 10.1145/3679240.3734624)
  - Wu 2025 (doi 10.1016/j.epsr.2025.111573)

Literature reports and the maths review: holistic_set/reports/ (R1-R7).
