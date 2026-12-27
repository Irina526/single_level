# Working notes for paper/main.tex

State of 27 December 2026. This file is for the authors and is not part of the paper. The paper was written and checked by AI agents. **No person has checked it.**

## How the paper is built

- `main.tex` is one file. It is assembled from `parts/*.tex` with `python parts/assemble.py main.tex`. **Edit either the parts or `main.tex`, not both.** If you edit `main.tex` directly, stop using `parts/`.
- Build: `pdflatex main && bibtex main && pdflatex main && pdflatex main`. Figures: `figs/make_figures.py` (reads stored results, trains nothing).
- `old/` holds the draft before the rewrite (`main_20261226_before_rewrite.tex`), the versions that the reviewers read (`rewrite_v1` to `rewrite_v5`), and the last version before the Lean corrections (`main_20261226_before_lean.tex`), the version before the experiments with data that multiply the decision were worked in (`main_20261226_before_multiply_trained.tex`), and the version before Theorem 24 and the repeated price split (`main_20261226_before_theorem.tex`). **Theorem 24 is new, so every later number is one higher than in all older versions and reports.** Proposition 58 and Table 9 are new too.
- The author line is a placeholder.

## Status of the statements

"Lean" means proved in Lean 4 with Mathlib (folder `lean/`, names and files in `lean/README.md`). Lean checks proofs, not whether the statement says what the paper says, so a person should compare the two. "AI" means proved by one AI agent and checked line by line by at least one other. All Lean theorems together (3,278, helper lemmas included) use only the three standard axioms.

| Statement | Status |
|---|---|
| Proposition 5 | Lean |
| Theorem 6(a), (b), (c) | Lean, given Lemma 26 |
| Theorem 6(d) | Lean |
| Lemma 26 | Lean for independent normal errors only. **The only theorem, proposition, lemma or corollary that is not proved in Lean in general.** Log-concavity is Prékopa's theorem, the rest is a short argument in the paper, so read that proof |
| Lemma 25, Lemma 27, Lemma 28, Lemma 29 | Lean |
| Proposition 30 | Lean, given Lemma 26 |
| Lemma 9, Theorem 10 (a) to (d), Corollary 11, constraints with slack | Lean |
| Theorem 13, Theorem 14, Proposition 32 | Lean |
| Lemma 33, Lemma 34, Theorem 15(a), Proposition 35 | Lean. The values 0.46, 0.78, 0.90 were recomputed, not proved |
| Theorem 15(b), bound and limit | Lean, nothing assumed |
| Lemma 16, Theorem 17, Corollary 18, Proposition 37, Proposition 21, Proposition 36 | Lean |
| Theorem 19, Corollary 20 | Lean, for normal data nothing is assumed |
| Theorem 23, Proposition 38, Proposition 39, Proposition 40, Theorem 41, Theorem 42, Example 43 | Lean. The printed percentages were recomputed, not proved |
| Theorem 44, Theorem 45, Proposition 46, Proposition 47, Example 48 | Lean |
| Lemma 50, Lemma 54, Theorem 55, Proposition 57 | Lean |
| Example 56 | Lean that one size is not optimal. The size, the best decision, the gain and the coverage were recomputed, not proved |
| Proposition 52 | Lean |
| Example 12, Example 8, Example 22, Example 7, Example 31, Example 53, all random problems and data studies | Numerical, recomputed by agents |
| Theorem 24, Proposition 58 (learning the split when the data multiply the decision) | Lean, nothing assumed. New since 26 December. Two reviews by another agent and an independent simulation agree with it |
| Rest of Section 6.6 and Appendix I.2 | The formula for the price split under exponential tails is in Lean. The loss of one size, the threshold near d/(2m), repeated steps and shrinking are **second-order approximations, not theorems**, and the paper says so |
| Example 59 | Numerical integration, confirmed by simulation |

## Errors that the Lean check found

| Where | Error | Fix |
|---|---|---|
| Section 5.2 | "The learned split pays only if the divergence exceeds d/(2m)" was claimed for every law in the class of Section 5.1. **False**, because the tails below the exponential region can be flat and a protection that falls there by chance saves much | Stated for tails that are exponential at all protections that occur, or for the split raised to the start of that region. The abstract and Section 1.1 already said "for exponential tails" |
| Section 5.1 | The laws in the class cannot be standardized, but Section 2 says all errors are | Said explicitly that Section 5 does not ask for mean zero and variance one. **Open** whether the lower bound holds for standardized errors |
| Section 4.2 | The interval for constraints with slack had no conditions | Conditions and the protection vector added |
| Proposition 5 | Asked for a positive spread, Table 1 did not | One sentence added |
| Theorem 15(a) | A derivative that need not exist at the boundary of the class, and a loss that can be minus infinity | Right derivative, and a sentence after the theorem |
| Theorem 15(b) | Order of the choices and the range of the maximum were not explicit | Both spelled out |
| After Theorem 45 | "A passed test proves optimality if the tail is convex at every slack that occurs". **False**, counterexample in Lean | The tail must be convex on an interval that contains these slacks |
| After Theorem 45 | For a target in every context, "a failed test proves a gain" needs a better policy and not only better decisions | Condition added |
| Proposition 46 | Asked for a strictly decreasing tail, which excludes exponential tails that the text uses | Not needed, dropped |
| Proposition 57(b) | "Any fixed shape" of the ellipsoid. **False** for a flat ellipsoid | "Any fixed positive definite shape" |
| Proofs of Proposition 52(c) and Lemma 54 | One step each was not said | Added |

So two claims in the text and one numbered statement, Proposition 57(b) in an appendix, were false as printed. All main theorems were right up to conditions that had to be spelled out.

## What a person should check, in this order

1. Whether each Lean statement says what the paper says, first for Theorem 15, Theorem 19 and Corollary 20 (`lean/README.md`).
2. Section 5.2, which was rewritten after the Lean check.
3. The sentence on features in Section 5.2 is stated without proof, and the paper says so. The formula for partial moves and the paragraphs on shrinkage and limits in Appendix D are not in Lean.
4. The citations below.

## What the experiments with multiplying data changed

They are worked into the whole paper and not kept in one section.

| Place | Change |
|---|---|
| Abstract, Section 1, Table 1, Section 1.1 | It matters how the split is learned. Repair of the model and division of the risk are two different gains |
| Sections 4.3 and 5.2 | Repeat the price split until prices and protections agree, in small steps. Pointer to Section 6.6 |
| Section 6.6, Appendix I | New. Why the threshold survives for the price split, why training on the cost needs more, why the size must be right during training. The limit laws are now Theorem 24, the threshold itself is still an approximation |
| Section 7.1 | Second half new, with Figure 3 and Table 2 |
| Section 7.2 | New, repair against division, Table 3 |
| Section 7.4 | The price split of the reserve study was not repeated. Tested on 26 December, see the next section |
| Section 8 | Four steps for building a set |

The curvature of normal tails was put into the calculation **after** the results were known. The paper says so in Appendix I. The registered version was 7 to 17% too high. The passages were checked twice by a second agent, which found the calculation right and several sentences wrong (all fixed). **Repeating the price split with full steps does not converge when prices react strongly** (0 of 20 nearly parallel problems), so the paper advises small steps.

## Theorem 24 and the repeated price split

Both were added on 26 December, after the experiments above.

| Topic | What to know |
|---|---|
| What Theorem 24 says | For many data, the loss of the price split and of a set trained on the cost have known limit laws. For elliptical data and uncorrelated constraints the price split is stochastically at least as good |
| What it does not say | Both ways know the size and the hazards at the best vector. With wrong hazards both keep an error that does not vanish (Proposition 58(d)). Nothing is said about data that are not elliptical |
| The condition on correlations is needed | With two dependent constraints a trained set can lose 25% less than the price split (Example 59, `learnmult_theorem/dependent_example.py`). The numbers were chosen to make the difference large. A scan in the referee's report found 30% in a larger example |
| Order of events | The theorem was proved **after** the simulations of Section 7.1. The paper says so |
| Repeated split, nested reserve regions | The single pass loses 6 to 33% in the three nested cases. Small repeated steps that measure the joint violation give 0.3, 0.3 and 9.8% at the 10% target, about as much as a direct search (0.5, -0.3 and 8.6%) |
| How strong this evidence is | One power system with shared errors, so one observation. The criteria were fixed before the final run, but both versions of the steps were developed on the training period of the same cases, and test results of a close relative of the first version were already known. The main criterion was met, four of the eight were not |
| What it costs elsewhere | In the 13 cases with one limit per zone the repeated split gains 6.0% against 6.4% for the single pass at the 10% target |

Sources are `research_group/learnmult_theorem` (note, two referee reports) and `research_group/repeated_split` (PREREGISTRATION.md, REPORT.md).

## Citations

Checked on 27 December by an AI agent, from free copies. Titles, volumes and pages of the journal articles below agree with the publisher records.

**Corrected in the paper**

| Reference | What was wrong |
|---|---|
| van Ackooij and Henrion 2014 | We cited Theorem 2.2, which is its number in the preprint. In the journal it is **Theorem 3.10** |
| Vovk et al. 2005 (book) | Not opened, and not confirmed as the source of the beta law. Replaced by Vovk 2012, arXiv:1209.2673, Appendix A, which states it. The version in the proceedings leaves the appendix out |
| Kabaila and Syuhada 2010 | Their result is for parametric models and in the sample size. The sentence now says so |

**Opened, and they say what the paper cites them for**

| Reference | What was read |
|---|---|
| Rockafellar and Wets 1998 | Book, Theorem 6.12 and Chapter 14 (14.6, 14.29, 14.36, 14.37) |
| Ben-Tal et al. 2009 | Book, authors' copy, Definitions 1.2.3 to 1.2.5 |
| Bertsimas et al. 2011 | arXiv version |
| Bertsimas, Gupta, Kallus 2018 | Journal version. The levels as decision variables are in its display (10) |
| van Ackooij and Henrion 2014 | Journal version |

**Confirmed only through other sources. Open these if you can**

| Reference | What we have |
|---|---|
| van der Vaart 1998 (used in the proof of Theorem 24) | The two facts in Appendix I are Example 19.7 with Corollary 19.35 (p. 288), and Lemma 19.31 (p. 284), according to lecture slides and an arXiv paper that quote them. Look these up first |
| Rockafellar 1970, Theorems 28.2 and 28.3 | An arXiv paper states both and cites them by these numbers |
| van Ackooij and Henrion 2017, Theorem 5.1 | Read in the preprint. The number should be the same in the journal, because a later paper by the same authors cites journal numbers that fit the journal's way of counting |
| James and Stein 1961 | The loss function and the authorship of the covariance result are confirmed by a later paper |
| Everett 1963 | Abstract, and a search excerpt of a RAND note that quotes his main theorem (p. 401) |
| Hilton and Feigen 1960, Switzky 1965 | A NASA review of 1974 describes both papers as we do |
| Xie et al. 2022, Hong et al. 2021 | Read as preprints. The paper quotes no theorem numbers from them |
| Zhang, Xu, He 2026 | Abstract only, no free copy found. Cite it for nothing else |

The threshold 0.11 in Theorem 9 of the preprint of Xie et al. does not follow from its proof. The paper does not quote it.

## Where the numbers come from

| Place | Source |
|---|---|
| Section 1, Example 12, Example 8, Figure 1 | Recomputed by two agents. `figs/make_figures.py` |
| Section 4.5, Appendix C table | `prices_move` in `dfl_when/checks` |
| Factors 0.46, 0.78, 0.90 after Theorem 15 | `research_group/paper_check/data`, third digit corrected in `paper_check/round2/math_core` |
| Section 6.3, Appendix E.6 | `research_group/beyond_rhs/convexity/out`, `beyond_rhs/referee_linear_theory` |
| Section 7.1 (first half), Figure 2 | `research_group/trained` (REPORT.md, analysis.txt) |
| Section 6.6, Section 7.1 (second half), Section 7.2, Appendix I, Tables 2, 3, 6, 7, Figure 3 | `research_group/multiply_trained` (REPORT.md, analysis_main.txt, curvature_exact_table.txt, iteration_main.txt). Predictions and their changes in PREREGISTRATION.md, hashes in LOG.txt |
| Section 7.3 | `lro_newsvendor`, `lro_portfolio`, `lro_inventory` in `dfl_when/checks`, `research_group/crosscheck_general/out` |
| Section 7.4 (nested regions), Table 9 | `research_group/repeated_split` (REPORT.md, analysis.txt, results.csv) |
| Section 7.4 (the rest), Appendix J, Figure 4 | `research_group/realdata`, `research_group/confirm`, `research_group/why`, `research_group/search2` |

**A yardstick outside the theory.** The first reserve study also has a direct search for the best protection vector on the training hours (column `R_search` in `realdata/out/results.csv`). At 10% it gains 4.5% on average over all 20 cases, 6.3% in the 13 zonal cases (price split 6.4%) and -0.3 to 8.6% in the three nested cases (price split -7.6 to -33%). The nested losses therefore come from the price split and not from uneven protection. The repeated split of 26 December removes them (Table 9). In the second study a direct search was added on 26 December, with the verdict rule fixed before (`research_group/search2`). It gains 1.7% on average at both targets against 1.8 and 1.9% for the price split, a tie. In hindsight 5.5 and 5.2% were possible. **This is the answer to a referee who calls the price split or one size a weak comparison.**

**One difference explained.** The report of the second reserve study gives 1.5% for the full move with all data in its table of training weeks and 1.85% in its main result. The table is scored on evenly spaced test hours and complete weeks only. The paper uses 1.85% and stops Table 10 at 32 weeks.

## Main changes against the draft of 25 December

| Topic | Before | Now |
|---|---|---|
| Form | A draft with working notes, no introduction, no data section | A complete paper with introduction, contributions, related work, data section, figures and conclusions |
| Data limit | Not in the draft. Choice between van Trees and an asymptotic statement was open | One theorem with an exact risk for the learned split and an explicit lower bound for every sample size. The asymptotic result is left out |
| Multiplying data | One size fails the test for almost every pair of a cost and a target, in general position | For every target, almost every cost and right-hand side and normal data, one size is suboptimal, also with an uncertain cost. Also under the joint violation, there with a set that is not a protection vector |
| Uneven tails | Upper bound for exponential tails | Also for heavier tails |
| Section 6 | Stated for coefficients that are any function of the decision | Stated for linear programs with uncertain coefficients. The general form is in Appendix E.4 |
| Reserve study | "About two percent" for twelve systems | Both studies, 1.3 and 1.8% on average at 10%. The losses in nested regions, the failed data threshold, the failed price test and the gain at a 1% target are reported |

Errors found in the checks and how they were fixed are in `research_group/paper_check/*/REPORT.md` (first round), `round2/`, `round3/` and `round4/`.

The reports of the Lean check are in `research_group/lean_20261226/`.
