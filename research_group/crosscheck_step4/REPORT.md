# Cross-check of step4_contexts and of the corrected Theorem 2

*Written by an AI agent on 17 December 2026. No person has checked it. The agent could not write this file itself, so it was saved from the report it delivered, with its wording unchanged. One correction, found afterwards: the factors 2.0 to 9.3 for the steep law bring the risk back to target as if the tail were exponential. With the exact shift they are 2.2 to 3.2 at 5d.*

**Most serious problem: the advice, not a theorem.** "Unsplit rule, at least 5d violations" fails outside balanced designs with exponential tails everywhere.
- **Rare context, unequal prices:** at 5d the full move loses 2.0x the formula, with risk 15% over target. At 30d the loss is still 1.4x, and S+ loses to one size at its claimed break-even.
- **Steep law just below the trusted tail (allowed by the class):** 2.0 to 9.3x at 5d when trusted to 1.25-2x the target risk.
- **Clustered rows (blocks of 3):** 3x loss; risk 26-29% high at raw 10d.

**Verdicts, A** (every step reread)

| Theorem | Verdict |
|---|---|
| 1 | Confirmed with fix: the rule also needs eta, kappabar and bounds on F, qmax (for omega_n) |
| 2 | Confirmed with the same fix. "Loss =" also uses (C), contrary to the note |
| 2b | Confirmed with fix: state continuous xi given x, eps·max qhat <= 1, eps -> 0. Risk exact in 18 of 18 cells; loss 20-50% above formula at n·eps = 10-30 |
| 3 | Confirmed; (d) needs c -> 1+eta |
| 4 | Confirmed. The sentence under (b), "no rule is better somewhere and nowhere worse", is **false** beyond KL ~ 1/(n eps): a pretest rule is a counterexample |
| 5 | Bound confirmed. Gap in the corollary: one size's upper bound for growing d is unproved |
| 6 | Confirmed, except (e): replacing KL(q‖r0) by I_q fails for general features (ratio 1.39); fine with own slopes per limit |

- The split rule reaches the formula even on the steep law, but only at 10^4 to 10^5 violations.
- No thresholding, pooling or sparse rule beat the lower bound (12 settings).
- Table 6 is **not** a finite-sample bound: its m overstates (1+eta)·n·eps by at least 3.3x at m=100. The proper bound at m=1000, K=3 is 1.90, not 2.32.

**Verdict, B: confirmed**, including (a'), (b) and correlated errors.
- 128,000 costs, including degenerate, equality and unbounded cases: 0 exceptions in 10,757 qualifying cases.
- Small fixes: count an equality once; perfectly correlated errors are excluded (no density); the unbounded case in Step 3 cannot occur.

**Novelty**
- **The full-move cost is essentially known.** Kabaila and Syuhada (arXiv 0901.1911, Section 3) give a formula that, for exponential tails, yields |phibar(x)|²/(2m), which averages to (d+1)/(2m). My simulation matches it per context.
- The shift 1/m-type correction is the Barndorff-Nielsen-Cox/Vidoni one (seen through that paper; originals and Smith not opened).
- Loss equals W times a generalized KL, whose p/(2n) leading term is standard (Aslan, arXiv 0708.0177).
- Also cite Campi-Garatti (2004.05839), Bai et al. (2106.05515), Gibbs et al. (2305.12616), Hansen 2016 (abstract only).
- **Not found:** the lower bound over arbitrary rules with factor 1+eta, or df for shrinkage.

**What a paper can state**
- **As theorems, after the fixes and a human check:** 1-6, 2b, and B.
- **As simulation only:** the unsplit rule for several errors per row or shrunken shapes, and every sample-size rule.

**Advice that survives** (found after seeing results, so needs a fresh test). Let lev = max |phibar|², computable from contexts and prices.
- Require m >= 2·lev, and m >= 5·lev/log²(1+eta) if the tail is trusted only to 1+eta times the target.
- Replace m by m/g (g = cluster factor) in the threshold, shrinkage and shift; this restored the theory for identical blocks. Real clusters were not tested.
- Otherwise use one size, and check that its risks also stay in the trusted tail.

**Still running:** 1 of 12 part-B tasks and 3 of 18 split-rule tasks; not counted above.

**Files:** /scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/crosscheck_step4/
- code/
- out/: suite_summary.txt, collapse.txt, ex.*, split.*, be.*, cl.*, lower.txt, lower2.txt, gloss.txt, ks_formula.txt, thmB_total.txt
