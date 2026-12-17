# Cross-check of proofs_general

*Written by an AI agent on 17 December 2026. No person has checked it. The agent could not write this file itself, so it was saved from the report it delivered, with its wording unchanged.*

## Summary

| Claim of proofs_general | Verdict |
|---|---|
| Inventory: certain tight rows, median 61% of the price | CONFIRMED: 1 to 10 rows (never 0 in 500 contexts), median 7, 62 to 63% of the price. Independent of the solver |
| V jumps there; test and 0.8% formula keep these rows certain | CONFIRMED |
| Portfolio: moving only promises gains 0.0070 | CONFIRMED: 0.0069 on fresh draws, optimism 0.0002 |
| Portfolio: "contexts matter little" is unsupported | HALF RIGHT: the formula's 3% is wrong, but contexts add only 12 to 14% of the gain once the rows are free |
| Newsvendor: 0.330 instead of 0.299 | CONFIRMED as a shift: 0.344 instead of 0.311 on 19,870 contexts |
| repaired.md: Lemma A, Theorems 11, 12, 13, 14 | CONFIRMED: no false theorem, four gaps |
| REPORT.md table: newsvendor V differentiable at one size | REFUTED: V jumps in 64% of contexts |
| Making certain inventory rows uncertain gains more | UNDECIDED: my search is too weak |

**Errors in repaired.md**
- **G1.** Remark 1 after Lemma A does not cover demand cut at 0. There a row can be certain and broken, or certain and tight.
- **G2.** Theorem 12(a) assumes V is differentiable in almost every context, which fails for the newsvendor. State it context by context. 13(b) inherits this.
- **G3.** 12(a') cites Karush-Kuhn-Tucker, which needs continuously differentiable functions. Lemma A gives a gradient at one point only. Fixable.
- **G4.** For certain tight rows, V must be replaced by the probability that another row fails.

**Citation missed.** van Ackooij and Henrion, WIAS preprint 2230, Theorem 5.1, already proves formula (1) for several linear rows with Gaussian data. Lemma A is new only for other densities.

**What a paper can say (promise only)**
- **Newsvendor:** 22% gain at a 30% cap. Contexts are the largest source only because the cap is loose.
- **Portfolio:** 0.035 gain, nearly all from shifting risk between rows inside a context.
- **Inventory:** one size is within about 0.8% of the best promise we found.

Files: /scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/crosscheck_general/code and .../out

---

# Full text for REPORT.md

Part A was coded and first run before I opened proofs_general/checks/. I read REPORT.md and repaired.md after the first numbers existed. File names refer to out/.

## A1. Inventory

**The definitions agree.**
- data_factor_copy.py differs from the paper's data_factor.py in one docstring passage.
- With the sizes of the paper's Oracle run, my own formulation returns the paper's numbers to four decimals. Repetition 0: average cost -465.5510, violation 0.1120. Repetition 1: -453.1124, 0.0420. (inv_agree.txt)
- The check script tolerates 0.02 per row, the paper 1e-5. One size is 2.17 against 2.19.
- The paper's regularizer (1e-4) is used in training, not in calibration.

**Certain rows among the 20** (inv_rows_s4242.txt, inv_rows_s1000.txt)

| | File's 200 contexts | 300 new contexts |
|---|---|---|
| Count, min / 10% / median / 90% / max | 1 / 3 / 7 / 10 / 10 | 1 / 4 / 7 / 10 / 10 |
| Price share, 10% / median / 90% | 21 / 63 / 81% | 22 / 62 / 82% |
| Contexts with all 10 | 94 | 131 |

The promise row was certain in all 500.

**Does it depend on the solver?**
- *Certificate:* the dual vector of each such row lies strictly inside the dual cone. So its u-coefficients are zero in every optimal solution.
- *Duals:* over all optimal duals the share moves by less than 0.0003 (checked in 300 contexts).
- *Other solutions:* MOSEK gives the same count in all 500 contexts. A randomly tilted objective differs in one.
- *Tolerance:* 1e-7 to 1e-3 gives the same count in all but one context. At 0.05, 44 contexts gain 1 to 3 rows.
- *Regularizer:* with 1e-4 the median stays, but single contexts lose up to 4 rows and the count can be 0. With 1e-2 most of these rows become uncertain.

**Jump.** Raising one such row by 0.0001 gives V = 1. Giving it a spread of 0.001 or 0.01, protected with size 1.5, raises V from 0.100 to 0.139 in both cases. So V has no gradient there.

**A fair check of the formula** (not asked for). Own local search, 200 contexts, 8,000 draws to optimize, 40,000 fresh draws to score. (inv_best_sum.txt)

| Goal = promise, same violation | Gain |
|---|---|
| Formula | 0.81% |
| Best rule found, certain rows kept certain | 0.77% (0.81% for 80 contexts after an exact polish, inv_best2_sum.txt) |
| Same, every context keeps its one-size violation | 0.62% |

So the formula is right for what it describes. The search with everything free ended in worse local solutions in about 98% of the contexts (inv_free_vs_kept.txt). It therefore says nothing about making certain rows uncertain.

## A2. Portfolio

**Only promises moved, decisions fixed** (port_prom_40.txt, port_prom_200.txt)

| | File's 40 contexts, 100,000 draws | 200 new contexts, 40,000 draws |
|---|---|---|
| In sample | 0.0070 | 0.0069 |
| Fresh draws, shifted to the same violation | 0.0069 | 0.0064 |
| With 1,000 draws: in sample / honest | 0.0107 / 0.0055 | 0.0108 / 0.0051 |
| Formula, between contexts | 0.0016 | 0.0037 |

Sampling error is about 0.0003. Caps from 15% to 50% give the same. The referee also used 100,000 draws, so his optimism is negligible.

**What contexts add** (own local search; port_best_40.txt, port_best_80_s5.txt)

| | 40 contexts | 80 new contexts |
|---|---|---|
| All free, every context keeps its one-size violation | 0.0310 | 0.0311 |
| All free, one price of risk | 0.0352 | 0.0362 |
| Added by contexts | 0.0042 (12%) | 0.0051 (14%) |

This is more than the file's 0.032. At the same violation in the same context, 119 of 120 contexts gain clearly (port_percontext.txt). Contexts are a minor source: 12 to 20%, depending on the order in which the two sources are counted.

## A3. Newsvendor

19,870 contexts, cap 30% (news_20000.txt)

| One size built from | Promise | Gain |
|---|---|---|
| Moments before the cut | -1.404 | 0.311 +- 0.006 |
| Same, cut exactly with u >= 0 (the paper's Oracle set) | -1.403 | 0.313 |
| True moments | -1.371 | 0.344 +- 0.006 |

- With 1,000 contexts the standard error is 0.025, which explains the referee's lower levels.
- The true-moment set is the worse one, so 0.311 is the stricter comparison. Keep 0.311 and correct the words to "moments before demand is cut at 0".
- The gain depends on the cap: 0.261 at 20%, 0.311 at 30%, 0.340 at 50%.

**Split** (7,948 contexts, moments before the cut, news_split.txt)

| Cap | Products only | Contexts only | Both |
|---|---|---|---|
| 30% | 0.086 | 0.227 | 0.309 |
| 15% | 0.086 | 0.083 | 0.180 |

## B. repaired.md, line by line

| Statement | Verdict and how |
|---|---|
| Theorem 10 | CONFIRMED by hand. In (c), the continuity argument covers the average target only, not a target in every context or an active cap |
| Theorem 11 | CONFIRMED by hand, including integrability when m_k is minus infinity. About 200 random nonconvex cases solved two ways agree (thm1114.txt) |
| Lemma A | CONFIRMED by hand. Two-variable t law with 0.3 to 4 degrees of freedom matches difference quotients. With a certain slack row it holds at 1.5 and 4 and fails at 0.3, 0.5 and 1, so finite E\|u\| is needed. Two rows with the same boundary give different one-sided slopes (lemmaA.txt) |
| 12(a), 12(b) | CONFIRMED by hand, with gaps G2 and G4 |
| 12(a') | CONFIRMED after fix G3 |
| 13(a'), (a), (b) | CONFIRMED by hand, including the measurable step size. (b) inherits G2 |
| 14(a)(i), (ii), (iv) | CONFIRMED by hand and in 177 random cases. Equality for exponential tails. The file's original formula failed in 57 cases with s_0 = 0 possible |
| 14(a)(iii) | CONFIRMED by hand and in 59 power-tail cases |
| 14(b) | CONFIRMED by hand |

**Gaps in detail**
- **G1.** On the face u_i = 0 the row z_i - u_i is certain. If z_i > 0 it is broken, which condition (i) does not allow. Fix: allow c_l(z0) > 0. If z_i = 0 it is tight, and V really jumps.
- **G2.** At one size 64% of the newsvendor contexts have a product that is not ordered (60% with true moments). There V jumps by P(u_i = 0), median 0.25, once z_i > 0. The conclusion "one size is not optimal" survives: among the 36% of contexts with both products ordered, the two products need prices more than 10% apart in 94% (news_jump.txt, mfcq_c1.txt).
- **G3.** Rockafellar-Wets 6.15 needs C1 functions. The result still holds, because V is one inequality and the other constraints are smooth. Move along a curve in those constraints and expand V at z0.
- **G4.** On Z'(x) the two probabilities are equal, but only the replacement has a gradient.

**Citations**

| Source | Opened | Result |
|---|---|---|
| Rockafellar-Wets 6.12, 6.14, 6.15, 14.6, 14.33, 14.34, 14.37, 14.59, 14.60 | Book PDF on the author's page, sites.math.washington.edu/~rtr | Match. 14.60 needs a decomposable space, so the direct proof is justified |
| Lyapunov | Statement in arXiv 1102.2534, not the original | Hypotheses met. Split signed measures into positive and negative parts |
| Mityagin, Prop. 0 | arXiv 1512.07276 | Matches |
| van Ackooij, Henrion 2014 | WIAS preprint 1799 | One row only, as the referee says |
| van Ackooij, Henrion 2016 | WIAS preprint 2230 | Theorem 5.1: several linear rows, Gaussian, all slack at the mean, any two rows independent |
| Uryasev | Working paper IIASA WP-91-038. The 1994 article was not opened | Several rows, but bounded set, twice differentiable, all active gradients independent. Does not cover the examples |
| Kibzun, Uryasev 1998; Rockafellar, Uryasev 2000 | Not opened | Could not verify. Not needed for the proofs |

## C. What a paper can honestly claim

Everything here is for a known distribution, goal = promise, 10% joint violation on average. For portfolio and inventory "best" means best found by a local search.

- **Newsvendor.** A set is only a choice of orders. The best choice lowers the promised cost by 22% at a 30% cap. Contexts are the larger source at that cap, but equal to products at a 15% cap. State the cap with the claim.
- **Portfolio.** The promise should fail more often and the budgets less often, inside each context. That lowers the promise from 0.104 to 0.073. Moving risk between contexts brings it to 0.069. Do not quote 3% or 0.0070 as the share of contexts.
- **Inventory.** We found 0.8%: about 0.6% inside contexts, the rest between them. At one size 1 to 10 of the 20 stock and demand rows hold with certainty, so a small change either keeps them certain or makes violations jump. I did not study average cost or tails, so this neither explains nor refutes the paper's tail gains.
- **All three.** The four terms of Theorem 12 are a test, not a division of the gain. The splits above come from solving restricted problems, and they overlap.

## Not done

- Average cost, VaR, CVaR, and the training form of the constraint.
- Any upper limit on the gain for portfolio or inventory.
- The referee's a11, smooth and Theorem 10(d) scripts were not rerun.
- Real-analyticity for the examples.
