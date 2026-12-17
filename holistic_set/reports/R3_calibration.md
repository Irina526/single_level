# R3. Is the calibration claim (C3) already taken?

C3: one size rho, calibrated on how often the re-solved decision breaks any limit, with integer or nonconvex decisions and a finite-sample guarantee. Reading only, 16 December 2026.

## 1. Verdict

**C3: taken. Do not claim it as a theorem.**

- **Nonconvex decisions: taken outright.** Karg, Alamo, Lucia 2021, Thm 1, tests a list of back-off sizes on joint violation.
- **Integer decisions: taken in substance.** Closest is Stratigakos et al. 2026, Prop. 1: one size, many contexts, all limits together, re-solved decision. *Exact difference:* their problem is continuous and convex. But the proof (App. A) needs only exchangeable data, a grid fixed in advance, and a largest size that never violates. So it covers integers unchanged (my reading).
- **Violations that jump up and down as rho grows: solved.** The proposal's "pairwise rule" (Step 4) is Corollary 1 of conformal risk control ([2208.02814](https://arxiv.org/abs/2208.02814), Sec. 2.4). Learn-then-Test ([2110.01052](https://arxiv.org/abs/2110.01052), Thm 1) covers any finite list of sizes.

**Not found:** a paper that states or tests such a guarantee for the *returned integer* robust decision over new contexts. That is a corollary plus an experiment.

**"Trace the whole finite path, then calibrate": partly taken.** Lam and Qian do it for one problem, on a grid. Chassein and Goerigk compute the exact path for combinatorial problems with uncertain *costs*. Not found: the exact path for uncertain *constraints*, joined to calibration. An error bound of order sqrt(log B / n), with B the most jumps on any one path, follows from Balcan et al., Lemma 3.8 (my reading). Only a faster rate would be new.

## 2. Papers

**Average:** over new contexts and the calibration draw. **High prob.:** holds for, say, 95% of calibration draws, still averaged over contexts. All touch C3; other claims in brackets.

| Paper | What it does | Guarantee | Leaves open | Read |
|---|---|---|---|---|
| Stratigakos, Wen, Spyrou, Pinson 2026, [2606.02081](https://arxiv.org/abs/2606.02081) [C2] | See above | Average | Integers; high prob. | READ |
| Hu, Tan, Zou, Bao, Ren, ICLR 2026, [PDF](https://proceedings.iclr.cc/paper_files/paper/2026/file/a80188f9b1246d4b95d396165cf99207-Paper-Conference.pdf) [C1] | One radius, calibrated on how often the re-solved decision's loss exceeds its worst-case value. Jumps allowed | Average (Thm 4.1). The high prob. result (Thm 3.2) needs smoothly moving decisions | Integers; several fixed limits | READ |
| Karg, Alamo, Lucia 2021, [1910.13906](https://arxiv.org/abs/1910.13906) | See above. Nonconvex controller (neural approximation of the solver), random start states | High prob. | Integers | READ |
| Thind, Sun, Liang, Yang 2026, [2611.10050](https://arxiv.org/abs/2611.10050) | Tests margins on decisions a nonconvex solver returns for new instances | High prob. | Integers; random data in the limits | READ |
| Lan, Wang, Lam 2026, Pretrain-Then-Calibrate, [full text](https://opt-ml.org/papers/2026/paper142.pdf) | One number mixes a trained rule with a safe rule; no re-solve | Average or high prob. | Assumes convex decisions and one convex limit | READ |
| Bao, Min, Ren, Zou 2026, DISC, [2609.24496](https://arxiv.org/abs/2609.24496) | One number shrinks a decision set until *every* decision in it is safe. Discrete, contexts, joint | Average | Protecting only the chosen decision | PARTLY |
| Yang, Jiang, Lyu 2026, [2609.23739](https://arxiv.org/abs/2609.23739) [C2, C6] | Wasserstein model with contexts, joint limits, integers | High prob., **near one context** (Thm 5) | Radius not calibrated on violations | PARTLY |
| Bertling et al. 2026, QSLO, [2611.35987](https://arxiv.org/abs/2611.35987) [C5] | One quantile level tuned on infeasibility of re-solved integer decisions, contexts | None | The guarantee | PARTLY |
| Dumouchelle et al. 2026, ACCESS, [2610.19027](https://arxiv.org/abs/2610.19027) | Tests a list of binary decisions, joint limits | High prob., one problem | Contexts | READ |
| Lam, Qian 2019, [1909.06477](https://arxiv.org/abs/1909.06477) | Traces decisions as one number moves, picks one on fresh data, joint limits | High prob., one problem, constants not given | Contexts; integers never tested | READ |
| Garatti, Campi 2024, [doi](https://doi.org/10.1007/s10107-024-02074-3) | Scenario approach for any decision space. Trying M sizes costs M times the error probability (Sec. 4.1) | High prob., one problem | Contexts | READ |
| Chassein, Goerigk 2018, [1606.07380](https://arxiv.org/abs/1606.07380); Balcan et al. 2021, [1908.02894](https://arxiv.org/abs/1908.02894) | Exact path; tuning bound for step functions | None; high prob. | See Section 1 | PARTLY |

Also checked, mostly PARTLY:
- *Coverage of u, not violation; average:* Patel et al. ([2310.10003](https://arxiv.org/abs/2310.10003)), Sun, Liu, Li ([2305.15686](https://arxiv.org/abs/2305.15686)), Yeh et al. ([2409.20534](https://arxiv.org/abs/2409.20534)).
- *Decision loss, but monotone:* conformal decision theory, batch version ([2310.05921](https://arxiv.org/abs/2310.05921)); conformal risk training ([2510.08748](https://arxiv.org/abs/2510.08748)).
- *Non-monotone, but must change smoothly:* conformal policy control ([2603.02196](https://arxiv.org/abs/2603.02196)).
- *One number, one problem:* Hou, Roald ([2005.13428](https://arxiv.org/abs/2005.13428)), nonconvex; Yanikoglu, den Hertog 2013 ([doi](https://doi.org/10.1287/ijoc.1120.0529)), who already note the non-monotonicity.
- *Per context:* Liu et al. ([2602.07286](https://arxiv.org/abs/2602.07286), Thm 2), with separate limits.
- *Scenario sample sizes for integers, one problem:* De Loera et al. ([1504.00076](https://arxiv.org/abs/1504.00076)), Esfahani et al. ([1307.0345](https://arxiv.org/abs/1307.0345)), Luedtke, Ahmed 2008. Discarding (Campi, Garatti 2011) and support rank (Schildbach et al., [1205.2190](https://arxiv.org/abs/1205.2190)) are convex only.

Flags for other claims. **C1:** Hu et al. build their final set from the safe sets S(z) of re-solved decisions, for one limit. **C5:** Stratigakos et al. (Sec. 6.4) calibrate one size per group of limits, then use the largest. QSLO (Sec. 5) names context-dependent levels, and separate levels per group of limits, as future work.

## 3. Quotes

**Stratigakos et al.** Sec. 5.2: "Each observation contributes one violation if any reserve or transmission constraint is violated, irrespective of whether its forecast error lies inside the prediction set." And: "it also changes the optimal schedule and recourse policy, so the realized violation loss may not decrease monotonically."

**Hu et al.** Sec. 4: "tuning a single radius parameter". After Thm 4.1: "The finite-sample robustness relies solely on the exchangeability of data".

**Thind et al.** Sec. 1: "It applies whenever a fixed procedure depends on a learned model to reach a final output, and whether that output's feasibility can be checked for a sample of instances."

## 4. What a referee would say

1. **"This is conformal risk control on an integer program."** Agree, cite, and state a corollary.
2. **"Do jumps matter?"** QSLO, Sec. 4.6, finds average "infeasibility is monotone". But single pairs can still jump: in Stratigakos et al. the repair changed the chosen size in 20 of 24 cases on the larger system. *Test:* how often pairs jump, and what the repair costs.
3. **"A grid is enough."** *Test:* does the exact path change the chosen size or the cost? If not, drop it.
4. **"Where are the rivals?"** *Test* on the same data: coverage, DISC, Hu et al., pairwise rule, Learn-then-Test.
5. **"Averages hide bad contexts."** No violation-calibrated method here is per context. Calibrate and report by group.
6. **"Why not the scenario approach?"** Treat rho as the decision and (x, u) pairs as scenarios. Garatti and Campi then cover jumps without a grid (my inference).

**Possible opening (my derivation, not reviewed).** Hu et al.'s device can replace the repair. With n pairs, let k = floor(eps(n+1)). Take the smallest size with at most k-1 violations. For a new context, protect against every u that is harmless at that size's decision, or at the decision of any smaller size with exactly k violations. The average guarantee then holds despite jumps. Its cost is unknown.

## 5. Not checked

- **Longer version of Lan, Wang, Lam** (https://openreview.net/forum?id=00EdGSSJO6): abstract only; the site blocks automated reading. Someone should check whether it drops convexity.
- Campi, Garatti, Ramponi 2018: PDF refused. I know it only through Garatti, Campi 2024.
- Theory for jumps (2604.01502, 2602.20151): theorem statements only.
- Papers citing Karg, Stratigakos and Hu. The search quota ran out and some arXiv searches were rate-limited. "Not found" rests on about 35 searches.
- **Corrections to earlier notes:** the proposal lists Pretrain-Then-Calibrate as unavailable; it is linked above. G1 says Lam and Qian treat joint limits "via Bonferroni"; they test them directly.
