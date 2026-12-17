# Referee report: new mathematics in theory_when.md, theory_general.md, step4_contexts/theorem.md

*Written by an AI agent on 17 December 2026. No person has checked it. Saved by the main session from the report the agent delivered, wording unchanged. Its points P1 to P4 and S4 were reproduced with separate code (../why/referee_check.txt), and its corrections are applied.*

**Result.** There is no error in any core identity. I found:
- one hypothesis that can be read wrongly and then makes bold sentences false (P1),
- two false sentences (P2, P5),
- one missing hypothesis (P3),
- one inexact sentence with a proof gap (P4),
- several small items (S1 to S9).

theory_when.md was edited while I worked (12:16). The verdicts are for that version. Its new paragraph "The target must be counted at the protections" fixes a problem I had found independently.

Scripts and outputs are in /scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/crosscheck_new/. **I did not write REPORT.md**, because my session rules forbid report files. Please save this text if you want it there.

## Verdicts

| Item | Verdict |
|---|---|
| Thm 16(a) | Fine. Needs W' > 0 (S1) |
| Thm 16(b) | Fine. Needs all old q_l > 0 (S1) |
| Thm 16(c), one context, total risk or joint violation | Fine |
| Thm 16(c), "also on average over contexts" | **True only if tails are convex at every protection compared. For normal tails without a floor the bold sentences are false (P1)** |
| Thm 16, counting at the protections | Enough for (a), (b) and (c). "One size" must use the same count (S2) |
| Thm 16, "What it means" | **One false sentence (P2)** |
| Thm 6(a') and B.2 | Fine, to first order. Simulation agrees |
| Thm 6(a), bracket on unequal hazards | **Missing hypothesis: pi close to q (P3)** |
| Thm 12(a), (a') | Fine, proofs complete |
| "Tight certain rows" | Fine. The proviso is not needed for the conclusion drawn (S3) |
| Thm 13(a), (a'), (b) | Fine. Say "finitely many" certain constraints |
| Thm 14(a)(i), (iv) | Fine |
| Thm 14(a)(ii) | Hazard hypothesis missing as worded. Small proof gap, filled (S4) |
| Thm 14(a)(iii) | Fine. "With equality" needs eta q <= cap (S5) |
| Lemma A (i), Step 1 with c_l(z0) > 0 | Fine |
| Lemma A, Remark 1 | Fine. Conditions must hold on each part (S6) |
| step4 Thm 3(d) | Fine, both halves |
| step4 Thm 4(b) | Bound and example numbers right. **"To first order, nowhere worse" is not exact, and Theorem 2 does not cover a jump (P4)** |
| step4 Corollary of Thm 5 | Fine. One small missing hypothesis. The "not proved" remark can be proved for L = 1 (S7) |
| step4 Thm 6(e) | **Bold "only if" is false: the condition is sufficient, not necessary (P5).** Small gap, filled (S8) |

## Problems

**P1. Theorem 16(c), average target.**
*Sentence:* "This holds for the total risk if the tails are convex, also on average over contexts".
*Why:* In one context with P < 1/2, every T_l(s_l) <= P forces s_l > 0, so normal tails are convex where needed. On average over contexts this fails. A rare context may have a negative protection, the normal tail is concave there, and S is not convex. Section 4 itself says that rules like to give up on contexts.
*Demonstration* (thm16.txt, A):
- One limit, normal tails, two contexts with weights 0.95 and 0.05, average violation 10%, fixed prices 1 and 1.2.
- Direction d = (0, -6). The full move ends at protections 1.62 and -4.38.
- G(0, 1/4, 1/2, 3/4, 1) = 0, -0.053, -0.124, -0.071, **+0.018**.

So the full move helps, and the moves by 1/4, 1/2 and 3/4 all hurt. Both "If the full earlier split helps, every partial move helps" and "Half a move keeps at least half of the gain" fail.
With all protections >= 0 there was no exception in 3,819 random cases.
*Replacement:* "This holds for the total risk if every tail is convex at all protections compared. For normal tails this means protections >= 0. In one context this is automatic for P < 1/2. On average over contexts it must be imposed in every context, for example by a cap of at most 50%. Without it a rule that gives up on a rare context can gain while half the move loses. For the joint violation it holds in one context if the errors have a log-concave density."

**P2. Section 6b, "What it means".**
*Sentence:* "Drift in the risks costs as much as drift in the prices."
*Why:* Multiply the old shares by the same factors v.
- If only prices move, the loss is W' KL(q' || q).
- If only risks move, the loss is W' KL(q || q'), with q' proportional to q v.

These agree only to second order. If both move by the same factors, r = q' and the loss is zero.
*Demonstration* (thm16.txt, C), loss / W':

| q | v | only prices move | only risks move | both |
|---|---|---|---|---|
| (0.5, 0.5) | (1, 9) | 0.368 | 0.511 | 0 |
| (0.2, 0.8) | (1, 9) | 0.136 | 0.244 | 0 |
| (0.5, 0.5) | (1, 1.2) | 0.0041 | 0.0041 | 0 |

*Replacement:* "A small drift in the risk shares costs as much as the same relative drift in the price shares. For large drifts the two costs differ. If both shares drift by the same factors nothing is lost, because only the ratio of price share to risk share matters."

**P3. Theorem 6(a), bracket.**
*Sentence:* "(With unequal hazards one size pays W v/(2 n eps) more, where v is the squared coefficient of variation of the hazards under q.)"
*Why:* Theorem 6(a) allows any KL. With E_q, E_pi the means under q and pi, the level error of one size costs

  W/(2 n eps) * E_q[lambda] E_pi[lambda^2] / E_pi[lambda]^3.

This is 1 + v only if pi is close to q. Derivation: let r be the error of the size. Then Var r = 1/(n eps E_pi[lambda]^2). Restoring the risk needs a mean shift Var r * E_pi[lambda^2] / (2 E_pi[lambda]). The cost per unit of size is W E_q[lambda].
*Demonstration* (thm6a.txt, B; hazards 1 and 3, pi = (0.5, 0.5), in units W/(2 n eps)):

| q | simulated | claimed 1 + v | formula above |
|---|---|---|---|
| (0.9, 0.1) | 0.753 | 1.250 | 0.750 |
| (0.1, 0.9) | 1.758 | 1.046 | 1.750 |
| (0.5, 0.5) | 1.254 | 1.250 | 1.250 |

In the first case one size pays *less*. The break-even rule is not affected, since pi is close to q there.
*Replacement:* "(With unequal hazards and pi close to q, one size pays W v/(2 n eps) more, where ... . In general the factor 1 + v is E_q[lambda] E_pi[lambda^2]/E_pi[lambda]^3.)"

**P4. step4 Theorem 4(b), test-first rule.**
*Sentence:* "A rule that tests first and moves only if the result is clear is, to first order, nowhere worse than one size".
*Why:*
- At a fixed threshold it is worse by a first-order amount. In the file's own example this is 0.13. It vanishes only as the threshold grows: largest excess 0.128, 0.010, 0.0008 at thresholds 40, 60, 80.
- Theorem 2 needs a continuous chi, so it does not cover a jump. With a jump at tau, div f misses the surface term 2 tau f(tau), where f is the density of |X|^2. At tau = 40 this is 0.35, 1.5, 2.2 parameter prices at 2 m KL = 12, 20, 40. The shift (1 + df)/m would miss the target by that much.

*Checked:* the numbers 0.13 and 22.6 are right (0.128 at 2 m KL = 12.0; 22.65 at 40, also by Monte Carlo).
*Fill:* use a ramp, chi(r) = 1 for r <= 40, (50 - r)/10 up to 50, then 0. Theorem 2 covers it, and it is better: largest excess 0.001, gain 20.2 at 2 m KL = 40 and 70.8 at 80.
*Replacement:* "A rule that moves only if the result is clear is, in the limit of a growing threshold, nowhere worse than one size and much better at large KL. Example in the normal model with d = 9: no move for |X|^2 <= 40, full move for |X|^2 >= 50, linear in between. It is never worse by more than 0.002 parameter prices, and better by 20.2 at 2 m KL = 40. Theorem 2 carries it over to the original problem. (With a jump at 40 the numbers are 0.13 and 22.6, but Theorem 2 does not cover a jump.)"

**P5. step4 Theorem 6(e).**
*Sentence:* "For a product pi one may replace KL(q||r_0) by I_q **only if every limit has its own slopes** in all context features."
*Why:* Own slopes are sufficient, to leading order, but not necessary. What is needed is that the context part of the best common split lies in V_0. To leading order that part is E_Q[theta'phi | x], the mean over the limits.
*Counterexample* (step4.txt): 6 limits, one context feature. Limits 1 and 2 share a slope, limits 3 and 4 share a slope, 5 and 6 have their own, so p = 3. V_0 = {a_l + b x}. The ratio KL(q||r_0)/I_q is 1.040, 1.0037, 1.0004, 1.0000 as the interactions shrink by 1, 0.3, 0.1, 0.03. With own slopes everywhere it is 1.032, 1.0028, 1.0003, 1.0000. Without a common slope in the span (only limits 1 to 3 have slopes) it stays at 1.27.
*Also missing:* "to leading order", and the design behind p = (L - 1) d_x.
*Replacement:* "With L limits, d_x context features, own intercept and slopes for every limit and V_0 = { a_l + b'x }, p = (L - 1) d_x. For a product pi one may replace KL(q||r_0) by I_q, to leading order, if V_0 contains for every context feature the same slope for all limits. Own slopes for every limit are enough. If such a common slope is missing from the features, KL(q||r_0) can stay larger than I_q (by a factor 1.39 in one test)."

## Small items

**S1. Theorem 16(a), (b).** Add "some new price is positive" (else q' is undefined), and in (b) "all old price shares q_l are positive". A limit that had slack in the old period has q_l = 0. Then log(q_l/pi_l) is minus infinity, and even a small move protects it infinitely. Also, (b) contains three formulas, not "both".

**S2. "Calibrated one size" in Theorem 16.** Section 0 calibrates by the decision. The step "t(0) = 0 by calibration" needs calibration at the protections. Write "Let s0 be the one size calibrated with the same count".
A clean example for the new paragraph (thm16.txt, B):
- Maximize z1 + 0.2 z2 with two normal limits and a certain limit that keeps the slack of limit 2 at least 1.8. Total risk 10%.
- Counted at the decision, one size is 1.5215. In the direction (0, 0.557), G(1/2) = 0 but G(1) = 0.055. Half a move keeps *nothing*.

In the new real-data paragraph, "which (c) allows" should be "which (c) does not exclude".

**S3. Tight certain rows.** The proviso "provided some rule in Z' has average risk below eta" can go if Assumption A holds for Z. If z0 is optimal over Z, Theorem 11 gives one kappa for which z0(x) minimizes h_x + kappa V_x over Z(x). Then it also does so over the smaller Z'(x), where V = V'. So (2) holds for Z' and V'. The same argument covers "hold whole numbers fixed" after Theorem 13.
For the target in every context (a'), the Mangasarian-Fromovitz condition must hold for V' and Z'. Redundant equations in G_l(z) = 0 must be removed first.

**S4. Theorem 14(a)(ii).** Add "If the hazard is nondecreasing and ...". Without it (ii) is false: t(3), spreads 1 and 3, eta = 0.1, cap 0.12 gives bound 0.158, best possible 0.154 (general.txt).
"Because log is strictly concave" is not a full reason. Fill: q/r* is 1/c where r* < K, and at least 1/c where r* = K, where r - r* <= 0. So E[ (q/r*)(r - r*) ] <= (1/c) E[r - r*] <= 0 for every allowed r. Hence r* maximizes E[q log r], uniquely. r = 1 is allowed and gives 0.

**S5. Theorem 14(a)(iii).** Write "(If eta q <= cap, both hold for exponential tails, with equality.)". With cap 0.12 in the same example and exponential tails, the best is 0.162 and W E[q log q] = 0.262.

**S6. Lemma A, Remark 1.** Add: "Conditions (i) to (iii) are needed on each part, after inserting u_i = 0." Two row boundaries can coincide on a part though they differ in the full space. The envelope carries over: the density of a part is at most the integral of pi( (|v|^2 + |w|^2)^{1/2} ) over w, which is bounded, decreasing in |v|, and has the required finite integral.
*Numerical check:* two correlated cut demands, a joint promise row and one order row. Part by part gives (0.346435, 0.377675, -0.266489), equal to finite differences in all digits shown. Leaving out the part u_1 = 0 gives (0.158, 0.247, -0.121).

**S7. Corollary of Theorem 5.** Add "and the spread of the floor, sup s_low - inf s_low, stays bounded". Theorem 5 needs pbar <= 1/(1 + ell).
The remark "expected, but not proved" can be settled for L = 1. Let the size be the k-th largest of the n errors, k = (n + 1) eps. Its marginal tail probability is Beta(k, n + 1 - k) for any number of features. So its loss is W [ KL + h(k) - h(n + 1) ] plus exponentially small terms while the size stays in the trusted region. That holds since sup |theta'phi| -> 0 under kappa F_S^2 -> 0. Simulated with 400 features and 200 violations: 31.3 (s.e. 0.3) against 31.0. For L > 1 I did not prove it.

**S8. step4 Theorem 6(e), gap.** Theorem 2 drops the conditions on chi at large r only if KL <= C/m. In (e) only KL(q||r_0) is of that order. This is enough: chi sees only P h, |P h|^2 = delta_I (1 + o(1)) is bounded, so only the first case of Step 5 occurs.

**S9. Theorem 6(a').** "For every KL > 0" should read "for every KL of order 1/(n eps), to first order". I looked for a counterexample at tiny KL and found none.

## What I derived and how it was tested

- **Theorem 16(a), (b):** both identities rederived, including unequal hazards in (a), the a lambda'/lambda remark and the sign test for small moves.
- **Theorem 16(c):** convexity of t(a), and that t(a) is finite. Joint violation in one context: 0 exceptions in 3,000 cases, also with negative protections. Averaged over contexts the joint version fails, and the file rightly does not claim it.
- **Theorem 6(a'):** formula and best a simulated in 5 designs. Loss in 1/1000 of W at KL = A: 25.19, 17.96, 15.54, 25.25 for a = 0, 1/4, 1/2, 1, against 25.17, 18.06, 15.67, 25.00. B.2 rederived line by line.
- **Theorem 14(a):** (i), (ii) with the explicit rule of the proof: 0 violations in 40,000 cases. (iv) rederived. In general.txt the margin -0.041 for (i), (ii) is an artifact of my first optimizer at caps above 50%. general2.txt resolves it.
- **Theorem 3(d):** the gap to the best linear move is at most 1.60, and the factor at most 2.60, for d = 3 to 99. So 2 and 3 also hold once the o(1) terms are small. The factor (1 + eta)/c for fixed c is right.
- **Theorems 12(a), (a'), 13, Lemma A Step 1:** by hand. I ran one small sanity check of (a') and none of Theorem 13.

## Not checked

- Theorem 12(b), Theorem 14(b), Corollaries 1 to 3, Lemma A Steps 2 to 5 beyond reading, Appendix A of both files, Theorem 6(b), (c).
- In step4: the proofs of Theorems 1, 2, 2b and Theorem 4(c), (d).
- The real-data numbers in Section 6b beyond comparing the half-move figures with thm16_check.txt (they agree). I did not check the rank correlations.
- All literature claims. Mityagin, Rockafellar-Wets 6.12 and van Trees were used from memory.

I edited no existing file, made no commit, and have no process left running.
