# Plan: when does decision-focused learning help if the constraints are uncertain?

26 December 2026. **The paper is written: [paper/main.tex](paper/main.tex).** This file says what it claims, what it must not claim, and what is left to do. The proof status, the sources of the numbers and the citations to open are in [paper/NOTES.md](paper/NOTES.md). The plan of 25 December, with the theorem numbers of the older notes, is kept as research_group/plan_20261225.md (on the cluster only). Changes to the LRO paper are not part of this project.

## 1. The message

**One calibrated size protects all constraints equally, although protection does not cost the same everywhere. So once two uncertain constraints are tight, one size is almost never optimal, even if the statistical model is exactly right.** The loss is measured by the divergence between two shares: where protection is expensive (price share q) and where the violations occur (risk share pi). It is often a few percent of the cost of protection, and it can be recovered only if the data contain enough violations.

**Words**
- *Protection vector:* how many standard deviations each constraint is protected. *One size:* the same number for all of them.
- *Price share q:* dual price times spread, divided by the hazard (how fast the violation probability falls as protection grows), as a share of the total. All of it comes from the one-size solution.
- *Risk share pi:* how the violations divide over the constraints.
- *W:* what the cost falls, to first order, if every constraint may fail e times as often.
- *d, m:* free shares of a split, violations in the data.

## 2. What the paper claims

| # | Result | Errors on the right-hand side | Data that multiply the decision |
|---|---|---|---|
| 1 | One size is almost never optimal with two tight uncertain constraints | Strictly suboptimal for almost every cost and right-hand side, for the joint violation | The same for normal data and the sum of the violation probabilities, if no uncertain constraint becomes certain at the decision. Also with an uncertain cost. **New on 26 December, no person has read the proof** |
| 2 | What it loses | W x KL(q, pi) for exponential tails and fixed prices. Upper bound for heavier tails and moving prices, lower bound for lighter tails and fixed prices | The same formula is an estimate, not a bound. An upper bound W (max q/pi - 1) if the risks are convex |
| 3 | How much data it takes | The learned split loses W (d + 1)/(2m), so for exponential tails it pays only if KL > d/(2m). For large m no method can promise to cut the loss of the better of the two by much more than half | Not proved |

**What the paper must not say**
- "Two tight constraints are enough" for data that multiply the decision, without "all spreads are positive". If a tight constraint becomes certain at the decision, one size can be optimal for a whole open set of problems.
- "Compute the formula first and you know whether to train." It failed as a forecast on real data.
- "No other method can do better." A partial move does better near the threshold.
- "The gain comes from knowing prices." On real data, knowing zone sizes was usually enough.
- That the rule "risk share = price share", the splitting of a risk budget, or the idea of training sets on cost are ours.

## 3. What to do next, in order

1. **You read the paper.** Start with the introduction and Table 1, then Sections 3 to 6.
2. **A person checks the proofs** in the order given in paper/NOTES.md. The data theorem comes first, then the theorem on data that multiply the decision.
3. **Open the citations** listed in paper/NOTES.md.
4. **Decide:** the title (it contains a colon, alternatives below), the authors, and the venue. I would aim at an operations research journal.
5. *Optional, would make the paper stronger:* trained sets when prices move or data multiply the decision, an upper limit on the gain in the portfolio and the inventory, and a sample-size rule for clustered violations.

**Titles without a colon:** "Decision-Focused Uncertainty Sets When One Size Is Not Enough", "The Value of Decision-Focused Uncertainty Sets under Uncertain Constraints". arXiv 2606.21773 is called "Decision-Focused Learning: When and Why Traditional Prediction Models Fail", so stay clear of that wording.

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
| Bertsimas, Gupta, Kallus 2018 (Math. Programming, arXiv 1401.0212; Sections 3.2 and 9 read on 25 December in the ar5iv copy, appendix EC.3 not read) | **The method of a separate level for each constraint, chosen for the cost:** the levels eps_j are decision variables under a union bound, found by alternating solves (Sec. 9, Thm 13). The guarantee survives the choice from the same data, because their sets are valid for all levels at once (Thm 3). In a queueing example the bound falls from 34.6 to 25.8 | When an uneven split is strictly better, a formula for the gain, how much data the split needs, contexts. They call the equal split "somewhat arbitrary" and give no result on it |
| Hilton, Feigen 1960; Switzky 1965; Mitchell 1982; Ono, Williams 2008 | The rule "price share = risk share" | Loss for almost every cost. (The first two were not read, only seen through an abstract and a NASA report) |
| Our LRO paper (arXiv 2305.19225) and our October notes | One constraint, a two-constraint example, the four sources as a list, a small-difference formula for normal data | Results 1 and 3 in general |

arXiv 2606.21773 is called "Decision-Focused Learning: When and Why Traditional Prediction Models Fail". Choose a clearly different title, for example *When one size is not enough: decision-focused uncertainty sets for uncertain constraints.*

## 5. Likely objections

1. **"Why not solve the chance-constrained problem?"** With the right model and a target in every context that is at least as good. Decision focus is the cheap substitute (Section 2.3 of the paper).
2. **"The rule is textbook."** True, and we say so. New are the result for almost every cost and the data limit.
   - **"This is Bertsimas, Gupta, Kallus."** Choosing a level for each constraint by the cost is theirs, and the related work says so. Their method is one way to collect the gain, for one problem at a time. We say when the gain exists, how large it is from one solve, and what it costs in data once the set is calibrated and no longer conservative. Their guarantee holds for every split at once, so learning the split is free for them. The price is paid before, in sets that are valid at all levels.
3. **"The gains are small."** Often, yes: on average 1.8% of the cost of protection in the second real study at a violation of 10%. That is a finding: one calibrated size is a strong baseline. Gains get large when prices are very uneven.
4. **"The assumptions are strong," in particular "the data must stand on the right-hand side."** Section 6 of the paper is about data that multiply the decision. Result 1 holds there for normal data, Result 2 only as an estimate, and Result 3 is not proved there. Table 1 of the paper says so on page three. Result 1 needs no special tail shape. Results 2 and 3 need fixed prices and simple tails.
5. **"Your formula does not predict."** True on real data, and shown openly. It explains gains.
6. **"The first proof is short."** True. The lower bound is the deepest part.

## 6. How far to trust this

- All proofs were written and refereed by AI agents. Every round of refereeing found errors, some of them false statements. The known ones are fixed. On 26 December Lean checked all three results, also for data that multiply the decision ([lean/README.md](lean/README.md)). The only step it assumes is Lemma 25 of the paper on the law of dependent errors. **No person has compared the Lean statements with the paper.** Examples, simulations and data studies have been checked by AI agents only.
- "Not found" means not found in a limited search. It is not proof of novelty.
- The synthetic tests mostly satisfy the assumptions. In the real-data tests prices are taken as given and reserves cover forecast errors only. The 28 cases come from 8 systems.
- In the portfolio and the inventory "best policy" is the best one a local search found.

**Where things are:** dfl_when/reports (literature and proof reports), dfl_when/checks (tests), research_group (referees, data theorem, real data in realdata/ and confirm/, trained sets in trained/, data that multiply the decision in beyond_rhs/, checks of the paper in paper_check/).
