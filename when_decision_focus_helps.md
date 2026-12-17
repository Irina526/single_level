# Paper plan: when does decision-focused learning help if the constraints are uncertain?

17 December 2026. **This is the only current plan.** It replaces holistic_set_plan.md and research_group/PROPOSED_CHANGES.md, which stay as records. Changes to the LRO paper are not part of this project.

Proofs: dfl_when/theory_when.md (Theorems 1 to 9, 16), dfl_when/theory_general.md (Theorems 10 to 14), research_group/step4_contexts/theorem.md (data, called D1 to D6 here).

## 1. The paper in one paragraph

A decision must satisfy several uncertain constraints with a given probability. The usual recipe fits an uncertainty set to the data and calibrates one number, its size. Decision-focused learning shapes the set by the cost of the decision instead. **When is that worth it?** For uncertain objectives the answer is known: if the model is right, fitting first is better (Elmachtoub et al., arXiv 2304.06833). For uncertain constraints it is different. **One size is suboptimal for almost every cost as soon as two uncertain constraints are tight, even if the model is exactly right. But the gain is often only a few percent of the cost of protection, and learning it takes a number of observed violations that we can state, together with a limit that no method can beat.**

**Is it a paper?** Yes, if the proofs of the first two results below survive a check by a person. The mathematics is solid, not deep.

**Words**
- *One size:* every constraint keeps the same number of standard deviations, calibrated on violations.
- *Price share q:* how the cost of protection divides over constraints and contexts. Dual price times spread, divided by the hazard (how fast the violation probability falls as protection grows). All of it comes from the one-size solution.
- *Risk share pi:* how the violations divide over them.
- *KL:* KL(q || pi), the distance between the two.
- *W:* what the cost falls, to first order, if every constraint may fail e times as often.
- *A:* (free parameters of the split) / (2 x violations in the data).

## 2. What the paper claims

Three results, in this order. The first and third carry the paper.

| # | Result | Statement | Holds for | New? |
|---|---|---|---|---|
| **1** | **One size is almost never optimal** (Thm 2) | With two or more tight uncertain constraints, one calibrated size is suboptimal for almost every cost, unless the solution is degenerate, which is the exception. For almost every cost and right-hand side, the same is true of any set fixed before the cost is known | Linear programs, constant spreads, joint density positive and log-concave, uncertainty on the right-hand side, target in every context | Not found. The two-constraint case is in the LRO paper |
| 2 | What it costs (Thms 3, 4, 8) | Loss = W x KL. It splits into a part between constraints and a part between contexts. The second exists only if the target is an average over contexts | Equality: fixed prices, exponential tails. Normal tails: a lower bound. If prices react, a smaller value with its own formula | Rule "price share = risk share": old. Loss formula with dual prices: not found, see Section 4 |
| **3** | **How much data it takes** (D1, D3) | The best worst-case loss of any method is W/(2m) [1 + r_d(2m KL)], with m the violations one can count and r_d the known difficulty of estimating d normal means. The full learned split beats one size only if KL > A. With three or more parameters, a split shrunk toward one size pays earlier, from KL of order sqrt(d)/m on | Fixed prices, exponential tails with known decay, independent errors, many violations | Lower bound over all methods: not found. Cost of the full split: essentially known (Kabaila, Syuhada, arXiv 0901.1911) |

**Supporting results,** short in the text, proofs in the appendix:
- *Never:* one uncertain constraint with a target in every context (Thm 1). It explains why one needs several constraints or an average target.
- *Moved prices or risks:* an earlier split helps if and only if its risk shares are closer to the new price shares than those of one size. Half a move keeps at least half of the gain and risks at most half of the loss (Thm 16). The second part needs convex tails and violations counted at the protections. Counted at the decision, as usual, it failed in 11 of 320 random problems.
- *Beyond linear programs:* one size is optimal if and only if one price of risk fits all contexts (Thm 11, mostly known), and a first-order test with four possible sources of a gain (Thm 12). These cover the newsvendor, the portfolio and the inventory. Where a constraint is tight with no uncertainty left, as often in the newsvendor and the inventory, the test compares only with decisions that keep it certain.

**Left out of the paper:** whole numbers (Thms 7, 9), strict targets (Thm 5, largely known), Theorem 10 (known, cite it), Theorems 13 and 14, and Theorem 6(b), (c). D1 and D3 contain 6(b) and 6(c): take one constant context and d = number of constraints minus 1. They reproduce the older simulation without contexts within 1 to 7%. **This leaves one hard data proof to check instead of two.**

**What the paper must not say**
- "Compute the formula first and you know whether to train." It failed as a prediction on real data.
- "The gain comes from knowing prices." On real data, knowing zone sizes was usually enough.
- "Five violations per parameter are enough." False with rare contexts, clustered violations, or tails that are steeper below the trusted part.
- That the optimality rule, the risk-splitting methods, or the idea of training sets on cost are ours.

## 3. Outline and what exists for each section

| Section | Content | Have | Missing |
|---|---|---|---|
| 1. Introduction | The question, the two-constraint example (price shares 0.2 and 0.8: formula 5.8%, true 6.6%), the three results, "why not solve the chance-constrained problem directly" | All numbers | Text |
| 2. Setting | One size, decision-focused set, target. Fix the allowed shapes here: a set in a larger space can be exact for every cost | Definitions | Text |
| 3. One size is almost never optimal | Thms 1, 2, with the symmetric counterexample | Proofs. Random linear programs: a loss in 30 of 30 with two or more tight constraints, none in 21 of 32 with one | Check by a person |
| 4. What it costs | Thms 3, 4, 8 | Proofs. 12 packing problems. The published setup of SSRN 7371978: formula 7 to 12% below the true gain for normal tails, 1.5 to 1.8 times too large for its heavy-tailed certificate | Check by a person |
| 5. How much data | D1, D3, partial moves, why counting violations directly is slow | Proofs. Simulations with up to 99 parameters. Failure cases | Check by a person. **Experiment with a trained set (Section 5, step 3)** |
| 6. Beyond linear programs | Thms 11, 12 and the three examples below | Proofs, results with the true distribution | Text |
| 7. Real data | Both power-system studies with the failed criteria, why they failed, Thm 16 | Done | Figures |
| 8. Related work, limits | Section 4 below | List | Text |

**The three examples** (best rule found against one size, true distribution, about 10% violation on average, nothing trained):

| Example | Promised cost: formula | Promised cost: best rule | Average cost | Mean of the worst 10% |
|---|---|---|---|---|
| Newsvendor | 14% | 23% | 17% better | 38% better |
| Portfolio | 59% | 31 to 34% | 28% better, 61% if it is part of the goal | 4 to 6% worse |
| Inventory | 0.8% | 0.8% | 1% better | 5% better |

The formula tells the inventory apart from the other two. It is too low for the newsvendor (normal tails) and too high for the portfolio (prices react).

**Real data** (reserves per zone against forecast errors, gains in % of the cost of protection, criteria fixed in advance):

| Study | Cases | Rank correlation, 10% and 5% violation (needed 0.7) | Sign right (needed 80%) | Verdict |
|---|---|---|---|---|
| First | 20, 4 systems | 0.14, 0.16 | 85%, 85% | failed |
| Second, new systems | 28, 8 systems | 0.66, 0.77 | 79%, 71% | failed, 2 of 6 criteria met |

- *Why:* nested limits broke the first study, because they share decisions and fail together. In the second the price and risk shares were off. They drift between years and are noisy. At 10% violation 3.4% was promised and 1.9% realized. With the shares of the test years, which nobody has in advance, the rank correlation is 0.95.
- *Half a move* earned 1.84% at 10% violation against 1.85% for the full move, 1.71 against 1.87 at 5%, and 1.47 against 1.00 at 1%.
- The 28 cases come from 8 systems, so they are at most 8 independent units.

## 4. Related work and the paper we cannot get

**Zhang, Xu, He 2026** (IEEE CICED, doi 10.1109/CICED71805.2026.11762935) is not available to us. From the abstract: it reads dual prices from an equal-risk solve and turns them into unequal risks. The abstract mentions no formula for the gain. **The plan does not depend on it:**
- Credit it for the method: prices from an equal-risk solve set the split.
- For Result 2 write "we derive", not "first". Do not list the loss formula among the main contributions.
- Say in the paper's working notes that only the abstract was read. Do not cite it for anything the abstract does not say.
- If it turns up later and has the formula, one sentence in Section 4 of the paper changes. Results 1 and 3 are untouched. Worth trying once: interlibrary loan, or an email to the authors.

**Must be cited, and what each one has**

| Paper | Has | Does not have |
|---|---|---|
| Jiang, Li, Dugundji, Zhao 2026 (SSRN 7371978, read in full) | Optimized budgets are never worse than equal ones. The rule for Bernstein certificates. Gains by simulation | When the gain is positive, a formula, sample size |
| Conformal Robustness Control (ICLR 2026, main text read) | A trained set comes close to the best of its class, one constraint | Comparison with one calibrated size, lower bound |
| Polyhedral conformal sets (arXiv 2605.08506, theorem read) | The same kind of upper bound, for coverage | The same |
| COLA (arXiv 2511.12065); T. Wang (arXiv 2604.25202) | Excess size of a learned error split. Lower bound for splits fixed before calibration | Prices, the point where learning starts to pay |
| Gupta, Kallus (arXiv 1906.00255); Hansen 2016 | Shrinkage for many decisions, and toward a restriction | A risk target |
| Hilton, Feigen 1960; Switzky 1965; Mitchell 1982; Ono, Williams 2008 | The rule "price share = risk share" | Loss for almost every cost. (The first two were not read, only seen through an abstract and a NASA report) |
| Our LRO paper (arXiv 2305.19225) and our October notes | One constraint, a two-constraint example, the four sources as a list, a small-difference formula for normal data | Results 1 and 3 in general |

arXiv 2606.21773 is called "Decision-Focused Learning: When and Why Traditional Prediction Models Fail". Choose a clearly different title, for example *When one size is not enough: decision-focused uncertainty sets for uncertain constraints.*

## 5. What to do next, in order

1. **A person checks the proofs of Results 1 and 3.** Nothing else should be written before this.
   - Thm 2: Appendix A of theory_when.md. Start with Step 1 of (a): the sizes at which a basis is optimal do not depend on the cost.
   - D1, lower bound: Section 3 of theorem.md. Then the rule, Section 4. Section 0 there lists the eight most fragile steps.
   - Then Thms 3, 4, 8 (short), 16(c), 11, 12.
2. **Decide the form of Result 3.** The rule in the proof splits the sample and reaches the formula only near 10,000 violations. The rule without splitting reaches it at about 5 violations per parameter in balanced designs, but is proved only for the full move with one constraint. *Recommendation:* state D1 as the theorem, use the rule without splitting in the experiments, and say so.
3. **Run one experiment with a set that is really trained.** This is the largest gap: the data results have been tested with splits computed from prices and with a two-constraint toy that trains by counting violations. A referee will ask about the methods people use.
   - *Problem:* the packing linear program with 10 constraints, with and without contexts, exponential and normal tails.
   - *Methods:* one size; full split from prices; shrunken split; a split fitted without the cost; a set trained on cost with a CVaR constraint, all calibrated in the same way.
   - *Vary:* 25 to 1,600 violations in the data, and KL from 0 to several times A.
   - *Question, fixed before running:* from which KL on does the trained set beat one size, compared with A? And how far is its worst loss over all KL tested from the best possible worst loss? (The lower bound is about the worst case. A method may beat it on a single problem, so that alone proves nothing.)
4. **Write Sections 2 to 5,** then 6 and 7, then the introduction.
5. **Optional:** unknown tail decay, and a sample-size rule that survives rare contexts and clustered violations. Good for a second paper. Do not wait for them.

**If something breaks**
- *Thm 2 fails:* no paper in this form. Result 3 could stand alone as a short paper on learned risk splits.
- *The lower bound of D1 fails:* a shorter paper on Results 1 and 2, with the cost of learning as a known ingredient.
- *The trained set behaves very differently from the formula:* report it. The formula is about splits computed from prices, so this would be a finding about training, not an error in the theorems.

**For you to decide:** who checks the proofs, and the venue. I would aim at an operations research journal, because the paper stands on its theorems and its real-data test is a negative result.

## 6. Likely objections

1. **"Why not solve the chance-constrained problem?"** With the right model and a target in every context that is at least as good. Decision focus is the cheap substitute. Say so on page one.
2. **"The rule is textbook."** True, and we say so. New are the result for almost every cost and the data limit.
3. **"The gains are small."** Often, yes: on average 1.9% of the cost of protection in the second real study. That is a finding: one calibrated size is a strong baseline. Gains get large when prices are very uneven.
4. **"The assumptions are strong."** Result 1 needs no special tail shape. Results 2 and 3 need fixed prices and simple tails. Section 6 of the paper shows what remains without them.
5. **"Your formula does not predict."** True on real data, and shown openly. It explains gains.
6. **"The first proof is short."** True. The lower bound is the deepest part.

## 7. How far to trust this

- All proofs were written and refereed by AI agents. Every round of refereeing found errors, some of them false statements. The known ones are fixed. No person has checked anything.
- "Not found" means not found in a limited search. The last one, on 17 December, also covered Thm 16 (one query) and found nothing. It is not proof of novelty.
- The synthetic tests mostly satisfy the assumptions. In the real-data tests prices are taken as given and reserves cover forecast errors only.
- In the portfolio and the inventory "best rule" is the best one a local search found.

**Where things are:** dfl_when/reports (literature and proof reports), dfl_when/checks (tests), research_group (second round: referees, data theorem, real data in realdata/ and confirm/, literature).
