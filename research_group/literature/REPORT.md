# Literature check

*Written by an AI agent on 17 December 2026. No person has checked it. The agent could not write this file itself, so it was saved from the report it delivered, with its wording unchanged.*

# SUMMARY

The literature does not break Theorem 2 or 6, but it narrows both.

1. **Most threatening: two papers I could read only as abstracts.**
   - *Zhang, Xu, He 2026:* dual prices from a uniform solve set uneven risks, so that method is taken. The abstract mentions no bound on the gain; whether the paper has one is unchecked.
   - *SSRN 7371978 (August 2026):* "equal allocation can be inefficient when constraints differ in uncertainty or economic importance", with gains up to 28.4%. If that is a theorem for generic costs, Theorem 2 is taken. Read both before writing anything up.
2. **Theorem 6: the novelty sentence must change.** Sampling error of learned splits has been studied: COLA (arXiv 2511.12065, Thm 2), and T. Wang (2604.25202, Thms 1 to 3), which the project cites only for Thm 4 and eq. (6). Gupta and Kallus (1906.00255) is the uncited ancestor of the mix in 6(b). Not found: the threshold KL > A and the lower bound 6(c).
3. **The 3.6% evidence is mostly missing calibration.** The number is right, but those trained sets were never calibrated and were far safer than required. At equal reliability they cost 0.4% more on average (range -0.6% to +1.1%, 30 comparisons, a reading I chose after seeing the tables).
4. **Taken:**
   - Price share = risk share: Switzky 1965 (abstract), and Hilton and Feigen 1960 (through a NASA report).
   - One price of risk across contexts: Wang, Fu, Zeng 2018, Thm 1 (full text read).
   - Thm 10(a), as the project already says.
5. **Weaken:**
   - *Theorem 4:* the algebra is the KL chain rule. Common and context-dependent splits are compared by T. Wang (Thm 4). The project lacks the best common split.
   - *Theorem 2:* the two-constraint case is already in the LRO paper.
   - *Theorem 5(b):* holds for the equal split only (2504.07728, Prop. 5.1).
6. **Not found elsewhere:** Theorems 9, 12, 13, 14(a). Theorems 9 and 13 were searched only lightly.
7. **2026 competitors:** no paper found that proves when decision-focused sets help with uncertain constraints. Nearest: arXiv 2505.03953 (IJCAI 2026, point forecasts). The title of 2606.21773 collides with ours.

**Access.** Of the ten papers requested, one was opened in full (Wang, Fu, Zeng), eight as abstracts, and Hilton and Feigen not at all. Conformal Robustness Control is free, but OpenReview demands a browser check. The nine arXiv papers you listed were all opened.

**Files:** scripts/check_3p6_claim.py and scripts/check_3p6_claim.out in /scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/literature/. Nothing else was changed.

---

# FULL TEXT FOR REPORT.md

# Addendum, 17 December 2026: two of the open papers read

This replaces what is said below about SSRN 7371978 and Conformal Robustness Control.

| Paper | Read | Answer to the open question |
|---|---|---|
| SSRN 7371978 | In full | Theorem 2 is not taken. Prop. 1: optimized budgets are never worse than equal ones, nothing on strict gains or generic costs. Prop. 3: the KKT rule for Bernstein certificates, our Theorem 3(c). Prop. 6: unique optimum for fixed prices. No gain formula, no sample size. Gains by simulation (up to 7.66% Bernstein, 28.41% Cantelli). With coupling there is a gain even for equal constraints (2.73%). On held-out data the violation can exceed the target |
| Conformal Robustness Control | Main text, Appendix B, D.1. Other proofs only skimmed | Theorem 6 is not taken. Thms 3.2, 3.3: upper bounds of order sqrt(d log n / n) against the best set of the class. No comparison with a calibrated set, no lower bound, and the number of violations n eps does not appear. Its baselines are calibrated on coverage and reach 96 to 99.9% robustness at a target of 90%, so part of its reported gain is missing calibration, not shape |
| Polyhedral conformal sets, arXiv 2605.08506 (Chen, Zhou, Zhu) | Theorem 2 | Upper bound on the gap to the best set of the class, of order m^(-1/2) + sqrt(log n / n), for coverage. No comparison with one calibrated size, no lower bound |
| Zhang, Xu, He 2026 | Still abstract only | Open, and not available to us. The plan no longer depends on it. The file refs/energies-19-04093.pdf is another paper (Cheng, Yan, Nan, Sun, Energies 2026) with one adaptive margin and no split of risk |

Check of our formula in the setup of SSRN 7371978: ssrn_check.py in this folder (300 own draws per case, exact gains agree with its tables within random variation). Formula 7 to 12% below the exact gain for Bernstein and CVaR, 1.5 to 1.8 times too large for Cantelli.

# Literature check: the unread papers and the novelty claims

17 December 2026. Theorems 1 to 9 are in dfl_when/theory_when.md, 10 to 14 in dfl_when/theory_general.md. Page numbers are PDF pages.

**Labels.** VERIFIED: I opened the source and the statement is there. ABSTRACT ONLY: I saw the abstract, not the paper. NOT OPENED: neither. "Not found" means not found by my searches. It does not prove that a result is new.

## 1. Verdict

| Claim | Verdict | Why |
|---|---|---|
| Thm 3(c): best split has price share = risk share | **Taken** (abstract and secondary source) | Structural design, 1960 and 1965, before Mitchell 1982 |
| Reading the split from the duals of an equal-split solve, as a method | **Taken** (ABSTRACT ONLY) | Zhang, Xu, He 2026 |
| Thm 11: one price of risk for all contexts | **Taken** (VERIFIED) | Wang, Fu, Zeng 2018, Thm 1; Kiyani et al. 2502.02561, Thm 3.2; Wang, Dobriban 2602.00989, Thm 3.3. The audit use was not found |
| Thm 10(a): a set can do what a rule can do | **Taken**, as the project says (VERIFIED) | 1704.04342, 2502.02561 |
| Thm 6: how much data | **Weaken** | Section 2.1. KL > A and 6(c) not found |
| Thm 4: gain splits into contexts and constraints | **Weaken** | KL chain rule. Common against context-dependent splits: T. Wang Thm 4, COLA Thm 6. Only the reading as decision cost with prices was not found |
| Thm 2: almost every cost | **Keep the claim, weaken the wording** | Two-constraint case is in the own LRO paper. General statement not found. SSRN 7371978 first |
| Thm 5(b): with power tails the loss stays | **Weaken** | Equal split only |
| "Trained sets cost 3.6% more" (2606.02081) | **Weaken** | Section 2.4 |
| Thm 12: four sources | **Survives** (not found) | The list of four conditions is in the own LRO paper |
| Thm 13: one case is enough | **Survives** (not found, few searches) | |
| Thm 14(a): gain at least W E[q log q] | **Survives** (not found) | Short corollary once the rule is known |
| Thm 9: NP-hardness | **Survives** (not found, few searches) | Modest. "Can this integer solution be improved?" is a familiar kind of hardness |

## 2. The attacks that matter

### 2.1 Theorem 6: sampling error of learned splits has been studied

The sentence "No theorem found that compares a trained with an estimated uncertainty set and counts the sampling error" is no longer safe.

- **T. Wang, arXiv 2604.25202 v3 (5 December 2026), VERIFIED.** Thm 1 (p. 6): sharp lower bound on length for every split chosen before calibration. Thms 2, 3 (pp. 8, 9): bounded number of tail observations. In a Pareto example with signed calibration, "minimizing population width gives infinite expected length. At equal marginal coverage, another allocation gives finite expected length" (p. 1). With few violations and heavy tails, the best split in the population can be a bad one to use. Theorem 6 avoids this only because it assumes exponential tails.
- **COLA, arXiv 2511.12065, VERIFIED.** Learns the error split over K conformal sets. Thm 2 (p. 9): expected size exceeds that of the best split by O_p(m L_q L_s sqrt(log K / n) + M sqrt(K log n / n)). Thm 6 (p. 16): the same for context-dependent splits. Upper bounds on set size only: no prices, no comparison with the equal split, no lower bound.
- **Gupta, Kallus, arXiv 1906.00255, VERIFIED.** Thm 2.1 (p. 10): pooling many small problems with a James-Stein type weight beats solving them separately. Thm 2.2 (p. 12): "Data-Pooling Does Not Always Offer Benefit". Nearest decision-making ancestor of 6(b).

**Still looks new:** the exact extra cost in dual prices, the switch at KL = A, the minimax bound over sets.

**Suggested sentence:** "Upper bounds on the excess size of a learned error split are known (COLA, Thm 2), and so is a lower bound on length for splits fixed before calibration (T. Wang, Thm 1). We found no result that says at which sample size a learned split starts to beat the equal one, or that no method can do much better."

### 2.2 Theorem 2

- Own LRO paper (2305.19225 v7, p. 12, VERIFIED): for two independent normal constraints the margins are unequal "unless c1 s1 = c2 s2, so the ETO set is strictly suboptimal" (s = standard deviation).
- **SSRN 7371978** (Jiang, Li, Dugundji, Zhao, 29 August 2026, ABSTRACT ONLY): "equal allocation can be inefficient when constraints differ in uncertainty or economic importance". "For Bernstein certificates, we derive an active-set marginal allocation rule". The value of an optimized split "grows with constraint heterogeneity, reaching 7.7% for Bernstein and 28.4% for Cantelli". Theorem or experiment: the abstract does not say.
- The proof is one observation: a smooth region has one normal at each point, a vertex with two tight uncertain limits needs more. Expect "short" from a referee. The statement was not found under "uniform risk allocation", "optimized Bonferroni", "equal service level" or "almost every cost".

### 2.3 Theorem 4

- The split is the KL chain rule. The Theil index has the same within/between decomposition (from memory, not opened).
- T. Wang, Thm 4(a) (p. 11, VERIFIED): the best common and best context-dependent split tie "if and only if a_L(X)/a_U(X) is almost surely constant".
- **Missing in the project: the best split common to all contexts.** Hand calculation, NOT CHECKED: if pi = pi_X x pi_L, then KL(q||pi) = KL(q_X||pi_X) + KL(q_L||pi_L) + I_q(X;L). The mutual information would be the gain from letting the split depend on the context. It separates what one fixed unequal split gives from what a trained predictor gives.

### 2.4 The 3.6% evidence does not show that trained sets lose

VERIFIED from Appendix B of arXiv 2606.02081 v2 (5-bus system). Script: scripts/check_3p6_claim.py, output: scripts/check_3p6_claim.out. Input: the paper's text from `pdftotext -layout`, passed as first argument.

- Average cost over six targets is 168.68 against 162.82: 3.60%.
- The trained sets were never calibrated: their thresholds "are omitted because" the size is "fixed during training" at 1 (p. 28). They reach 94.4% to 99.6% reliability for targets of 70% to 95%. The two-step set reaches 75.2% to 95.5%.
- At equal reliability the trained set costs 0.40% more on average over 30 two-step results, range -0.62% to +1.06%, dearer in 24, cheaper in 6. Against the two-step set with the same norm and transformation (4 results): 0.24% to 1.06% more.
- Limits: I chose this reading after seeing the tables. It interpolates and ignores test noise. The authors also kept the point forecast of the trained sets fixed.

**Suggested sentence:** "Their trained sets cost 3.6% more on average, but they were not calibrated and were far safer than required. At equal reliability the difference is about 0.4%." The lesson is calibration, not decision focus.

### 2.5 Theorem 5(b)

Thm 5.2 of 2504.07728 (p. 25) supports the project: the conservativeness of the Bonferroni split vanishes for light tails, not for heavy ones. But Prop. 5.1 (p. 26) says that scaling a CVaR-based solution by one number has "vanishing relative optimality gap", also for heavy tails. So 5(b) is about the equal split. Say so.

### 2.6 The rule is from 1960 to 1965

- **Switzky 1965**, ABSTRACT ONLY: "the over-all minimum weight is approached when the individual probabilities of failure of the components of the structure are made proportional to their weight."
- **Hilton, Feigen 1960**, NOT OPENED. A NASA report I opened says of it: "It was shown that the heavier structural members should be assigned relatively higher individual failure probabilities to achieve minimum weight" (Thomas, Hanagud, NASA TN D-7646, 1974, p. 32).
- Not found in the NASA reports I opened: a formula for the loss of equal failure probabilities.

### 2.7 Useful support

- **Why equal splits are the default.** Nemirovski, Shapiro 2006 (p. 9, VERIFIED): optimizing the split "destroys the convexity", and "the simplest way to resolve the issue" is alpha_i = alpha/m (2.16).
- **A real case with a large gain.** Klerk, TU Delft dissertation on flood defences (p. 75, VERIFIED): optimized instead of equal target reliability cuts the investment "from 213 M€ to 123 M€, a reduction of about 42%". Page 78 adds that practice already refines equal targets. Voortman's 1.5% (report T3) is the other end.
- **A nearby price formula.** Zhao, Jiang, Qi, 2609.23170, Thm 3 (p. 24, VERIFIED): marginal cost of reliability = shadow price / density. One radius, uncertain objective.
- **Citation check.** 2510.18215: Thm 4 (p. 8) gives the order SAA, IEO, ETO under severe misspecification. A sentence after it reverses the last two. Cite the theorem. The project's citations of 2304.06833, 2502.02561, 1704.04342, 1411.1973, 2604.05167 and 2608.03931 say what the project claims (VERIFIED).

## 3. Reading table

### The papers asked for

| Paper | Opened | Key statement | What it takes away |
|---|---|---|---|
| Zhang, Xu, He 2026, 10.1109/CICED71805.2026.11762935 | Abstract only | "A uniform pre-dispatch provides dual marginal values of PV lower-bound constraints ... A strictly convex allocator converts these quantities into stage-wise risks". Gain 73.78 kWh, interval [36.44, 109.02] | The method. No bound on the gain mentioned; NOT CHECKED in the paper. None of its 21 listed references is about KL or inventory |
| SSRN 7371978 | Abstract only | See 2.2 | Possibly part of Theorem 2 |
| Conformal Robustness Control, ICLR 2026 | Abstract only. OpenReview demands a browser check, no arXiv copy | Optimizes prediction sets "directly" under "explicit robustness constraints", with guarantees on "robustness and optimality" | Training for robustness instead of coverage. Opened, overlapping authors: 2609.24496 (p. 7); 2507.04716 (Prop. A.1, p. 32: for a normal portfolio, changing the size alone gives exact robustness) |
| Wang, Fu, Zeng 2018, PMC6051551 | **Full text** (official NCBI feed) | Thm 1, Sec. 3.2: D*(X) = sign(delta_Y(X) - lambda* delta_R(X)), one lambda* for all patients | One price of risk across contexts, for a yes/no treatment. Nothing on 2, 4, 6, 12 |
| Switzky 1965, 10.2514/3.43644 | Abstract only | See 2.6 | Rule of Thm 3(c) |
| Hilton, Feigen 1960, 10.2514/8.8702 | Not opened, secondary source | See 2.6 | Same |
| Ling, Wu 2026, 10.1109/TPWRS.2026.3673265 | Abstract only | One joint chance constraint through a "dimension-collapsing map" | Nothing seen |
| Liang et al. 2024, 10.1109/TPWRS.2024.3351435 | Abstract only | Method paper | Nothing seen |
| Lu et al. 2025, 10.1145/3679240.3734624 | Abstract only | Bilevel robust program, joint estimation and dispatch under joint chance constraints | Method only, by the abstract |
| C. Wu et al. 2025, 10.1016/j.epsr.2025.111573 | Abstract only. Wu's LSU dissertation has an open PDF I did not open | Joint constraints "replaced with individual chance constraints using optimized Bonferroni" | Method only, by the abstract |

### Neighbours and 2026 work (opened)

| Paper | Key statement | What it takes away |
|---|---|---|
| Wang, Ning, 2510.16376 | Decision-focused iterative risk split. Thm 5.3 convergence, Thm 5.4 total risk (p. 8) | Method. No bound on the loss of the uniform split |
| Schlembach et al., COPA 2025 | "Error-budget allocation problem" over several targets. Thm 1 (p. 6) is validity | Nothing on gain or data |
| Roeder, Wasserman, 1010.4637, Sec. 5 (p. 10) | Weights estimated on part of the data: "not better than simply using the full data set without weights" | Old warning in the spirit of Thm 6. Cite it |
| Wang, Dobriban, 2602.00989 | Thm 3.3 (p. 7): one beta* sets the coverage of every context | Thm 11 |
| Schutte et al., 2505.03953 (IJCAI 2026) | "Sufficient and necessary conditions for when deterministic decision proxies are suboptimal" | Nearest "when" paper. Point forecasts, no sets, no violation target |
| Liu, 2606.21773 | "Decision-Focused Learning: When and Why Traditional Prediction Models Fail" | **Title collides with ours.** Uncertain objectives only |
| 2612.02021 (15 December 2026) | Training through a portfolio's long-only constraint does not help; the interval just includes zero | Empirical, useful negative example |
| 2611.14030 | An equal-weight average of forecasts beats five decision-focused variants in battery trading | Empirical, uncertain objective |
| Chumpitaz-Flores et al., 2606.14648 | Thm 4.3: choosing which directions a set covers is NP-hard | Another set-design problem, not Thm 9 |
| Ziliaskopoulos et al., 2610.01980 | Regret is locally quadratic, curvature in closed form | Uncertain objective |

Abstract or theorem list only, no "when" theorem seen: 2606.05551, 2609.11524, 2611.11973, 2609.11073, 2606.17466, 2607.09820, 2605.08506, 2612.18873, 2609.33472, 2610.37537, 2611.19575.

## 4. To fetch through the library, most important first

| Paper | The one question |
|---|---|
| Zhang, Xu, He 2026 | What is the allocator formula, and does any statement bound the gain over the uniform split? If yes, drop "loss formula with dual prices not found" (Thm 3) |
| SSRN 7371978 (try a normal browser) | Is "equal allocation is inefficient" a theorem, and for which costs? If for generic costs, Theorem 2 is taken |
| Conformal Robustness Control (free, openreview.net/forum?id=bt4Ahpemmi) | Does the optimality bound compare with a calibrated pretrained set and contain the number of violations? If yes, Theorem 6 narrows again |
| Switzky 1965 | Does it give the weight penalty of equal failure probabilities? |
| Hilton, Feigen 1960 | Same question |
| Thonemann et al. 2002 (inventory, abstract only) | Is its approximation for the value of unequal service a theorem, and is it the small-difference form of our KL term? |
| Lu et al. 2025 | Does it state when joint training beats estimation first? |
| C. Wu et al. 2025 | Does it bound the gain of optimized over equal Bonferroni? |
| Ling, Wu 2026 | Does a theorem compare with an equal split? |
| Liang et al. 2024 | Same question |

## 5. Suggested wording for the related work

> Dividing an allowed failure probability over several constraints is an old problem. Structural engineers showed in the 1960s that a design of least weight gives each component a failure probability proportional to its weight (Hilton and Feigen 1960, Switzky 1965). Equivalent rules appear in inventory control (Mitchell 1982, Teunter et al. 2017), multiple testing (Roeder and Wasserman 2009) and chance-constrained control (Ono and Williams 2008). In robust optimization the equal split remains the default because optimizing the split destroys convexity (Nemirovski and Shapiro 2006). Recent work learns the split from data for conformal prediction sets (COLA 2025, Wang 2026) and for dispatch and control (Wang and Ning 2025, Zhang et al. 2026). We do not claim the optimality rule. We ask when ignoring it matters. We show that with two or more tight uncertain constraints a set chosen without the cost is suboptimal for almost every cost, even if the statistical model is correct, and we express the loss through the dual prices of one ordinary solve.

> For uncertain objectives it is known when decision-focused training beats estimation followed by optimization. Estimation is better if the model is correct, and the order reverses if it is not (Elmachtoub et al. 2023, Lan et al. 2025). Conditions are also known under which point forecasts are suboptimal (Schutte et al. 2026). These results do not cover a target on the probability of violation, where a correct model does not make the calibrated set optimal. Methods that train sets for decisions under such targets exist (Wang et al. 2023, Conformal Robustness Control 2026), as do error bounds for learned splits measured by set size (COLA 2025). We add the number of observed violations above which a learned split beats the equal one, and a lower bound showing that no method can do much better. Data pooling shows a similar trade-off between sharing and separating decisions (Gupta and Kallus 2022).

Before use, read Zhang et al., Switzky, Hilton and Feigen, and Conformal Robustness Control. I did not recheck Mitchell, Teunter et al. or Ono and Williams (from report T3 and the earlier plan), nor the journal years.

## 6. What is open

- **Not run:** most late Semantic Scholar queries failed (rate limit): four returned an error, and a last batch of five on optimal risk allocation, equal service levels and failure probability by weight never returned. General web searches on uniform risk allocation and on service levels found nothing.
- **Lightly searched:** Theorems 9 and 13.
- **Citing papers:** 2604.25202 and 2608.03931 had none in Semantic Scholar, 2504.07728 one, unrelated. I did not read the papers citing Switzky (about 33) or Hilton and Feigen (80). A loss formula for equal failure probabilities could be there.
- **Refused automated access, not worked around:** OpenReview, SSRN, ACM, ScienceDirect, RAND, DTIC.
- Only public titles and general mathematical terms were sent to outside services.
