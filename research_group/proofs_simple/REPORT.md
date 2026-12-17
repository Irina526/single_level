# Referee report on theory_when.md, Theorems 1 to 9

17 December 2026. AI referee. My view of Theorems 2 and 6(c) was written before I opened T4: own_view_before_T4.md. Full corrected statements and proofs: repaired.md. "T4" is dfl_when/reports/T4_math_review.md.

## 1. Verdict

| Theorem | Verdict | What to change |
|---|---|---|
| 2(a) | Correct with clearer hypotheses. Proof repaired | Quantifier: the costs with k(c) >= 2 and no gain form a null set. Uniqueness and "violation exactly eps" are not needed. Nondegeneracy is needed, but holds for almost every right-hand side b |
| 2, bold "any shape" sentence | **FALSE as written** | Omits nondegeneracy. One fixed box is optimal for every c >= 0.80 in the file's own example |
| 2(b) | Statement correct, gap in the proof | The open set needs that no smaller size meets the target for the *new* cost. Repaired |
| 2(c) | Correct, trivial | |
| 6(a), formulas | Correct | Exact finite-sample formulas rederived |
| 6(a), bold "decision focus pays if and only if KL > A" | **FALSE for decision focus as Section 0 defines it** | True for the full move only. Half a move pays if KL > A/3. The best move always pays |
| 6(b) | Correct to first order | The shift t was supported by simulation, not rederived |
| 6(c) | Correct in the limit. The file's proof is a sketch | Class, floor and order of limits fixed. Complete proof written. The 2.5 follows |
| 3 | Correct | Much shorter proof: the smallest cap is the saving after dropping the slack certain constraints |
| 4 | First part correct, second part **wrong if hazards differ inside a context** | Use the risk shares of the size calibrated in that context |
| 8 | (a) trivial and correct. (b) correct with uniformity conditions | |
| 9 | Correct | |
| 1 | Correct | |
| 5 | Correct | Needs the linear program to stay feasible as eps goes to 0 |
| 7(a) | Correct only if the target is the total risk | Last sentence: relative to the cost of protection, and with the Lagrangian dual, not any relaxation |
| 7(b) | Correct | |

**The two results the paper rests on, 2(a) and 6(c), survive.** Two of its bold sentences do not, and both are repeated in when_decision_focus_helps.md.

## 2. The most serious problem

**"Decision focus pays if and only if KL > A" is wrong, and the file contradicts it.** Section 0 defines decision focus as any set with any training. Theorem 6(a) compares only the full learned split with one size.
- A fixed move of a fraction a toward the learned split pays if and only if KL > A a/(2 - a). For a = 1/2 that is A/3. With the best a the gain is W KL^2/(KL + A), positive for every KL > 0.
- VERIFIED by simulation (thm6_partial.txt). L = 4, 240 violations, KL = 0.6 A: one size loses 5.84, half move 4.50, full move 8.38 (x W/1000). The half move breaks even at KL/A = 0.33, as predicted, in all four settings.
- The data-driven mix also beats one size below the threshold. The file's own output shows it: KL = 45.9, A = 50, one size 45.9, mix 36.0 (dfl_when/checks/training.txt, part C).
- The error grows with the number of parameters. The mix breaks even at 0.73, 0.51, 0.15 of A for 5, 10, 99 extra parameters. With contexts the rule is far too pessimistic.

To change: theory_when.md line 141. In when_decision_focus_helps.md the "net gain" line in Section 1, the "in words" sentence after it, and the "How much data?" row. Proposed line: **net gain of the best partial move ~ W KL^2/(KL + A).** The old line can stay as "for the full, unshrunk split".

**Second: "any set fixed before the cost is known is not optimal for almost every cost".** REFUTED (thm2_edges.txt, E1). Maximize z1 + c z2, limits z1 + xi_1 <= 10 and z2 + xi_2 <= 2.7, z2 <= 1, eps = 10%. The box with margins (1.5716, 1.7) has two tight uncertain limits for every c > 0 and is optimal for every c >= 0.7992. T4 called the sentence correct after a change of word order. A box built for one cost has all limits tight, so this is the typical case for designed sets. Fix: add the rank condition of repaired.md, or say "for almost every right-hand side and cost". To change: theory_when.md line 39 and the "When does it help?" row of when_decision_focus_helps.md.

## 3. Evidence

All scripts are mine, single core, in checks/. I compared with dfl_when/checks afterwards.

| Claim | Status | Numbers | File |
|---|---|---|---|
| 2(a) | VERIFIED: proof, and numerically | 216 random polyhedra (n = 2 to 4, L = 2 to 4; correlated normal, logistic, normal mixture), 324,000 cost draws. k >= 2 in 72,681 of them: no exact zero of the optimality residual, 157 of 157 tested had a gain above 1e-7. k = 1: no gain in 271 of 274. Smallest size confirmed on a plain grid of linear programs in 648 of 648 | thm2_random |
| Nondegeneracy needed for 2(a) | VERIFIED | b_2 = 1 + 1.6322: one size optimal for every c >= 1 | thm2_edges |
| Example (ii) | VERIFIED | threshold 0.7992, loss 11.3% at c = 0.1 | thm2_edges |
| 6(c) lower bound at finite n | VERIFIED numerically | Bayes loss of a hard prior, exact loss function, 200 and 1,000 violations, L = 2, 4, 6: never clearly below the formula (0.44 against 0.45 at KL = 0, where the level was cut off), and no method tested beats it. Better of the two rules / Bayes loss: at most 1.96 | thm6_finite |
| The 1.25 | VERIFIED numerically | 1.2466 | thm6_bounds |
| The 2.5 | VERIFIED as an upper limit | With the uniform prior on spheres the factor is 1.38 to 1.98 for L - 1 = 1 to 100 | thm6_bounds |
| Shift t in 6(b) | VERIFIED numerically for small KL | error of the expected risk at most 0.035/(n eps) for L = 4, 6 up to two standard units. For L = 10 it is 0.29 and 0.17 at two units (240 and 960 violations), and up to 0.9 at five units, where KL is no longer small | thm6_mix_t |
| 3(a), (c) | VERIFIED: proof, and 319 linear programs | value above cap: 0 | small_checks |
| LRO example | VERIFIED | true 6.59%, formula 5.76% | small_checks |
| Universal limit | VERIFIED | 21.5, 29.5, 44.5, 9.7% | small_checks |
| 4, second part | REFUTED for unequal hazards | 2.605 against the true 4.327 | thm4_check |
| 5(b), 7(b), 8(b) | VERIFIED | 8(b): ratio 0.991 to 0.998 at the smallest difference | small_checks |
| 7(a) with a joint target | REFUTED | cap -0.727, value 0 | small_checks |
| 9 | VERIFIED: proof, and 300 of 300 by enumeration | | small_checks |

Errors may be correlated in Theorem 2: only a positive log-concave joint density is needed. For k = 1 both answers occur on open sets.

**Comparison with T4.** Its three OPEN items are fixed in Draft 4: the proof of 3(c), the shift t, and p/(1 - p) in the last remark after Theorem 9. It missed the two false sentences, the gap in 2(b), and the unequal hazards in Theorem 4.

## 4. What has content

- **KKT or textbook:** 1, 2(c), 3 (sensitivity of a linear program), 5, 8(a), 8(b) (second-order expansion), 4 (chain rule of KL).
- **Short but not routine:** 2(a) is the multiplier rule plus a dimension count. The one idea is that only finitely many calibrated decisions exist, whatever the cost. It says nothing about the size of the gain, and nothing if costs have fixed zeros (epigraph or auxiliary variables). 7(b) is one line. 9 is a simple reduction.
- **Real content:** 6(c). The statistics is standard (normal limit, bounded normal mean). The reduction is specific to this problem: price out the target, use convexity above the floor, and note that the loss metric equals the information metric. The exact formulas in 6(a) are easy and useful.
- **For the paper:** 2 and 6 carry it. The shrinkage form W KL^2/(KL + A) is simpler and stronger than the threshold.

## 5. Steps where an error is most likely to hide

repaired.md, Section 6 has the full list. First: (1) Theorem 2, Step 1, rho(c) = min S_B. (2) Theorem 2(b), what happens at smaller sizes. (3) Theorem 6(d), Step 1: the bound needs the target to hold at every law of the hard family, and convexity down to the floor. (4) Step 6, cancellation of two terms of order sqrt(m). (5) Step 7, the loss metric equals the information metric.

## 6. Step 4 of the plan

Precise target and proof plan: repaired.md, Section 8.
- *Lower bound with contexts:* needs three local changes of the proof of 6(d). I see no obstacle, but have not written it out.
- *Main obstacle: a learned rule that attains W d/(2 n eps) in expectation.* The region where the tail shape is trusted is known only up to the unknown level, so the threshold is random. The loss is exponential in the error, so convergence in distribution is not enough. The expected total risk must be restored to precision o(1/(n eps)).
- Do not aim at "pays if and only if KL > A".

## 7. Not checked

- Propositions P6 and P8 only as far as Theorem 7(a) uses them: I read their proofs and found no error, without a full rederivation. P2 rederived (used in 3(b)). P4 is not used in Theorems 1 to 9.
- The literature column of Section 9, and the link of 5(b) to Caserta et al.
- The 1.25 theorem and van Trees in the original papers: I saw secondary descriptions only.
- The remark on quantile regression with contexts, the (n eps)^(-2/3) rate, and the tables of Section 3b.
- For one size with unequal tails the first-order loss in 6(a) is an expansion, not an exact statement. Simulation agrees within about 2%.

## 8. One incident

The first run of thm6_bounds.py was not limited to one thread. It used about 7 CPU hours in 15 minutes on della-stellato before I stopped it. All scripts now set the limit themselves. Nothing outside this folder was written, no jobs were submitted.
