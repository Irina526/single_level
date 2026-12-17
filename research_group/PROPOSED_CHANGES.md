# Results of the research group, and the changes they call for

**Record only.** The current plan is ../when_decision_focus_helps.md. The part on the LRO paper is no longer part of this project.

17 December 2026. Covers Section 5 "Order of work" of when_decision_focus_helps.md. **Applied on 17 December** to when_decision_focus_helps.md, dfl_when/theory_when.md (Draft 5), dfl_when/theory_general.md (Draft 3), README.md, the comment in slurm/checks.sh, and step4_contexts/theorem.md. Line numbers below are those of the versions before. **The LRO paper was not touched.** Nothing is committed. All proofs and checks here were done by AI agents. No person has checked them.

## 1. Where each step stands

| Step | Result | Left for you |
|---|---|---|
| 1. LRO tables | The concern was right. Several claims hold on feasible draws only | Which scores the LRO paper reports |
| 2. Proofs | Theorems 2 and 6(c) survive with repaired proofs. Several other sentences were false, see Section 3 | A person reads the proofs. Riskiest steps: top of proofs_simple/repaired.md, proofs_general/repaired.md and step4_contexts/theorem.md |
| 3. Unread papers | Only one of the five was read in full (Wang, Fu, Zeng). The other four were seen as abstracts. Three of them could take or narrow a main result | Fetch them (Section 4) |
| 4. Data theorem with contexts | Proved and cross-checked, after small fixes | As step 2 |
| 5. Real data | The formula does **not** reliably predict who gains. Two studies, both failed their own criteria | - |
| 6. What stays in the LRO paper | Not started | Your decision |

## 2. What the paper can and cannot say

**It can say (theorems, after the fixes and a human check):**
- With two or more tight uncertain constraints, one calibrated size is suboptimal for almost every cost, even with the right model.
- The loss has a KL formula for fixed prices and exponential tails.
- How much data a learned split needs, with contexts: the worst-case loss of the best possible rule is W/(2m) [1 + r_d(2m KL)] to first order. This is now the strongest result.
- A partial move toward the learned split needs less data than the full one. On 28 real cases with two weeks of data, half a move beat the full move every time. One size was still better than both on average at that point.

**It cannot say:**
- *"Compute the formula first and you know whether to train."* On 28 new cases from 8 power systems it met 2 of 6 preregistered criteria (rank correlation 0.66 and 0.77, right call in 79% and 71%, at 10% and 5% violation). The earlier 16 of 16 was found after looking at the data and did not hold up.
- *"The gain comes from knowing prices."* In most real cases a split that uses zone sizes only does as well. Prices add 1.6 to 1.9 points (median) in the 8 cases where they differ strongly, with a range of -9 to +14.
- *"About five violations per parameter are enough."* See Section 3, step 4.

**Why the prediction failed (found afterwards, why/why.py and why2.py, 28 cases):** mostly the inputs, not the formula. Average gain in % of protection cost, at 10% and 5% violation:

| | 10% | 5% |
|---|---|---|
| Promised by the formula from training data | 3.4 | 2.9 |
| Formula for the same split, with the shares of the test years | 2.2 | 2.0 |
| Realized in the test years | 1.9 | 1.9 |

- With the test years' shares the formula has rank correlation 0.95 with the realized gain at both targets, 26 and 25 of 28 right calls, and every size within a factor 2 where it gives at least 1%. This explains, it does not predict: it uses the test data.
- The shares are off for two reasons. They drift: in Australia the split works on other weeks of the same years (2.8 in case A1) and loses in later years (-0.5). And they are noisy: on random halves of the training weeks, where nothing drifts, 3.6 promised becomes 1.4 realized.
- The errors (2.3 points on average) are as large as the gains (median 2.0), so calls near the 1% line are easily wrong.
- The formula is not exact either. On the training data themselves it promises 3.3 and 2.8, and the split gives 2.3 and 2.1. The largest gaps are Belgian solar (E1) and the US Midwest (M1, M3), where zones often fail together.
- Nested limits (first study, N8 to N10) are different. There the formula itself is wrong, because the limits share decisions and fail together.

Added to the theory as Theorem 16 (fixed prices, exponential tails, equal total risk): a split learned earlier gains W' [KL(q' || pi') - KL(q' || r)], where q' and pi' are the new price and risk shares and r is the new risk share under the old split. It pays only if r is closer to the new prices than one size is. Half a move keeps at least half of the gain and risks at most half of the loss, if violations are counted at the protections and tails are convex there. These new parts were refereed once more (crosscheck_new/REPORT.md) and corrected.

## 3. Changes, file by file

### when_decision_focus_helps.md

| Line | Now | Change to |
|---|---|---|
| 11, 39 | Suboptimal for almost every cost. "The same holds for any set ... fixed before the cost is known" | The first part stands. The second is false: a box with margins (1.5716, 1.7) is optimal for every c >= 0.80 in our own example. Say "for almost every right-hand side and cost" |
| 13, 19, 43 | Net gain ~ W [KL - A]. Decision focus pays if KL exceeds A | True for the full move only. The best partial move gains W KL^2/(KL + A). Half a move pays from KL > A/3 |
| 32 | "Proved for smooth problems" | "Proved for real-analytic data". With continuity only, the gain holds on an open set of contexts |
| 40 | "The loss formula with dual prices was not found" | Keep, but add that Zhang, Xu, He 2026 is unread |
| 43 | "For uncertainty sets not found" | The cost of the full move follows from a known formula (Kabaila, Syuhada, arXiv 0901.1911, Section 3). The lower bound over all rules was not found |
| 56 | Newsvendor, "true mean and covariance" | The script uses the moments before demand is cut at 0. With the true moments the gain is 0.344 instead of 0.311. *Applied differently:* 0.311 stays, because it is the stricter comparison, with the right words and 0.344 next to it |
| 57 | Portfolio: constraints, average cost | Add: contexts give 12 to 14% of the gain in the promise once decisions may change |
| 58 | Inventory: formula 0.8%, found 0.6% | Like for like: 0.81% and 0.77%. Both keep rows that are tight with no uncertainty left. Whether freeing them gains more is open |
| 60 | "It tells the inventory apart ... before anything is trained" | Keep for these three examples with the true law. Add that it failed as a predictor on real data |
| 64 | 28 of 28, and 21 of 33 | The script drops problems when its solver fails. Without dropping: 30 of 30, and 21 of 32. |
| 71 | Trained sets cost 3.6% more, "no explanation of why they lose" | Most of the gap is missing calibration. At equal reliability it is about 0.4%, read off their tables |
| 85 | "Whether the trained sets do this is open" | They do. LRO fails in 37, 27 and 25% of the draws in the 20% least profitable contexts, the baselines in 7 to 10%. Give the scores on all draws |
| 86 | Newsvendor Oracle "uses the unit cost as price" | Confirmed. It is in news_oracle.py lines 133 to 142. The paper does not use it, RESULTS_FIN.md does |
| 90 | "see whether it predicts which cases gain" | Done. It does not, reliably. Report both studies, with the failures |
| 97, 98 | Trust section | Add the second round of referees, and that the papers of Section 4 are unread |

Proposed text for lines 13 and 19:

    gain of the best partial move  ~  W x KL^2 / (KL + A),     A = extra parameters / (2 x violations in the data)
    gain of the full move          ~  W x (KL - A)

"Decision focus can pay when violations do not fall where protection is expensive, and when that pattern is stable enough to learn from past data."

### dfl_when/theory_when.md

| Place | Change |
|---|---|
| Line 39, "any shape" | False as written. Add the rank condition of proofs_simple/repaired.md, or "almost every right-hand side" |
| Theorem 2 | Uniqueness and "violation exactly eps" are not needed. Nondegeneracy is. Count an equality once. Perfectly correlated errors are excluded |
| Line 141, "if and only if KL > A" | Full move only |
| Theorem 4, second part | Wrong if hazards differ within a context. Use the risk shares of the size calibrated in that context |
| Theorem 5 | Add: the linear program stays feasible as eps goes to 0. Part (b) holds for the equal split only |
| Theorem 6(c) | Replace the sketch by the full proof |
| Theorem 7(a) | Only if the target is the total risk |
| Theorem 8(b) | Add the uniformity conditions |

### dfl_when/theory_general.md

| Place | Change |
|---|---|
| Theorem 14(a), Corollary 2(a) "only if" | False as written. Both need s_0 > 0 almost surely. Counterexample: claimed gain 0.347, true gain 0 |
| Formula (1), count | The cited theorem covers one row. Use Lemma A of proofs_general/repaired.md. For normal data cite van Ackooij, Henrion 2016 (WIAS preprint 2230, Theorem 5.1) |
| Theorem 12(a) | State it context by context, where V is differentiable. V jumps in 64% of the newsvendor contexts. 13(b) inherits this |
| Theorem 13 | Analytic data is essential. Add the version with continuity only |
| Line 166, "Contexts matter little" | Not supported, see line 57 above |
| Line 180, inventory 0.8% and 0.6% | See line 58 above |

proofs_general/repaired.md itself has four gaps (G1 to G4 in the cross-check report). None makes a theorem false. They are closed in theory_general.md, Draft 3.

### step4_contexts/theorem.md (ours, new today)

| Place | Change |
|---|---|
| Theorems 1 and 2 | The rule also needs eta, kappabar and bounds on F and qmax. The sentence "(C) is used in the lower bound only" is wrong |
| Theorem 2b | State: continuous errors given the context, eps max q <= 1, eps going to 0 |
| Theorem 3(d) | Needs c going to 1 + eta |
| Theorem 4, under (b) | "No rule is better than one size somewhere and nowhere worse" is false for larger KL. A rule that tests first is a counterexample |
| Theorem 5, corollary | The upper bound for one size with growing d is not proved |
| Theorem 6(e) | I_q may replace KL(q||r_0) only if every limit has its own slopes |
| Table 6 | Not a bound at finite m. Its m is too large by a factor 3.3 at m = 100 |
| Advice "unsplit rule from 5d violations" | **Withdraw.** See below |

Why the advice fails, full move at 5d violations, loss against the formula. All four rows were rerun with separate code:

| Setting | Loss / formula | Risk above target |
|---|---|---|
| Balanced contexts, exponential tail | 0.9 to 1.0 | 0 to 2% |
| A rare context and unequal prices | 1.9 to 2.0 | 13 to 15% |
| Tail steeper just below the trusted part | 2.2 to 3.2 | 50 to 130% |
| Violations in blocks of three (at 10d) | 2.8 | 26% |

The cross-check reported up to 9.3 for the third row. It brought the risk back to target as if the tail were exponential. The exact shift gives 2.2 to 3.2.

Possible replacement, found after seeing these results and not yet tested on new settings: count violations per cluster, require at least twice the largest leverage max |phibar|^2, and otherwise use one size.

### README.md

| Line | Change |
|---|---|
| 13 to 15, table | Add research_group/ |
| 22, 36 | The default environment lropt_rev lacks ecos, so the script stops. Say so next to the pip line |
| 23 | 45 minutes, not 15 |
| 34 | `tight` can also differ, because it drops problems when its solver fails |

### LRO paper (not edited)

Scored on all draws: the average gain in inventory disappears (linear +1.9, MLP +8.7, Oracle start +2.7, lower is better). Its tail gain shrinks to less than half (CVaR90 -28.9, -13.8, -9.6, against -68.1, -39.2, -43.0 in the paper). In the portfolio the average gain stays, and CVaR90 is worse than MSE in all six comparisons and all 12 ablation settings.

Affected: main_rev.tex lines 2325, 2346, 2464, 2466, 2470, 2480, and aux_ablation.tex lines 77, 85, 89, 91, 224. The inventory linear row (0.15, 5) averages 7 seeds, not 10.

## 4. Papers to fetch first

*Update, 17 December: 1 and 3 are read and take nothing. 2 is still open. See the addendum in literature/REPORT.md.*

1. **SSRN 7371978** (Jiang, Li, Dugundji, Zhao, "Optimized Risk-Budget Allocation for Safe Approximations of Joint Chance Constraints"). Could take Theorem 2 if it has a theorem for generic costs.
2. **Zhang, Xu, He 2026**, doi 10.1109/CICED71805.2026.11762935. Could take the loss formula with dual prices.
3. **Conformal Robustness Control**, ICLR 2026, openreview.net/forum?id=bt4Ahpemmi. Free, but it needs a normal browser. Could narrow Theorem 6 if its optimality bound compares with a calibrated set and contains the number of violations.
4. **Switzky 1965**, doi 10.2514/3.43644, and Hilton, Feigen 1960, doi 10.2514/8.8702. The rule "price share = risk share" is theirs. Check whether they also give the loss of equal risks.

Must be cited and delimited in any case: COLA (arXiv 2511.12065), T. Wang (2604.25202), Gupta and Kallus (1906.00255), Wang, Fu, Zeng 2018, Kabaila and Syuhada (0901.1911), Hansen 2016, Campi and Garatti (2004.05839), Gibbs, Cherian, Candes (2305.12616). arXiv 2606.21773 has nearly our title.

## 5. Recommendation

Read the first three papers before any more work. If none takes Theorem 2, the loss formula or the data theorem, write the theory paper around two results: one size is almost never optimal, and how much data it takes to do better. Present the formula as an explanation, not as a screening tool, and show the failed real-data test openly. If one of them does, fold the rest into a section of the LRO paper, as line 93 of the outline already says.
