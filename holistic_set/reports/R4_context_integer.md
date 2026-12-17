# R4. Context, and the combination with integer variables (C2, C6)

Reading only, 16 December 2026. READ: relevant sections read. "My inference": found in no paper.

## 1. Verdict

**C2: TAKEN as worded, by the group's own paper** (2305.19225v7). Its set {A(x)v + b(x)} is trained across contexts on decision cost, while controlling the worst of several constraints. It already argues for uneven protection (quote 1). *Not found:* one explicit distance per constraint, learned as a function of context, under a joint violation target. In the group's paper, a polyhedral set's faces and distances are given, not learned (Appendix A).

**C6: PARTLY TAKEN. Full combination not found.** Closest paper I could read: Xie, Chen, Pinson (2411.03138). It has context, a polyhedron built from the problem's own constraints, binary decisions and a finite-sample guarantee. *Differences:*
- One size, no distance per constraint.
- The shape comes from one earlier solution of the same problem, not from learning across contexts.
- The guarantee is on coverage of the set, not on violation by the re-solved decision.

**Warning.** Two papers I could not open may be closer: Ling, Wu 2026 and Liang et al. 2024 (table). Both use sample-based sets for joint chance constraints in unit commitment. No other note of ours lists them. Read them before claiming C3 or C6.

**The other questions**
- *Learned buffers per constraint* exist, also with integers (Dias Garcia, Chen-Liu-Wu, Odece). None has a violation target.
- *Contextual chance constraints*, joint and with integers, exist: Yang-Jiang-Lyu, and Rahimian, Pagnoncelli (SIAM J. Optim. 2023, preprint READ). They use samples, not a set.
- *Tuned buffers with a joint certificate:* Mowbray et al. come closest. Each buffer depends on the state, times one constant multiplier per constraint (eq. 21), tuned on reward and on an exact binomial bound for joint satisfaction. No integers.
- *Everything together:* not found in about 28 web searches, 25 arXiv queries and citation traces of 23 papers.

**Exact comparison with one face distance per constraint (my inference).** D is the spread, W holds the face directions. The set adds to constraint l the buffer

    rho * min over y >= 0 of { s(x)'y + r * ||D a_l(z) - W'y||_1 }

- If only the limits b are uncertain, a_l does not depend on z. The buffer is one number per constraint. *Any* set gives that, so here the proposal equals learned buffers.
- If uncertain data multiply the decision, the buffer moves with z. It is at most rho*s_l at a decision with D a_l(z) = w_l. In a knapsack, swapping item j adds at most rho*r*d_j, with d_j its spread. So faces help near the anticipated decision. Only in this case does the set add something.

## 2. Papers

| Paper | What it does | Claim | Leaves open | Read |
|---|---|---|---|---|
| Wang, Van Parys, Stellato 2026, [2305.19225v7](https://arxiv.org/abs/2305.19225) | Contextual set trained on cost, joint constraints, size by bisection on validation violation | C2, C3, C5 | Faces tied to constraints; integers; guarantee "only qualitative" in its tests | READ |
| Xie, Chen, Pinson 2026, [2411.03138](https://arxiv.org/abs/2411.03138) | See above | C1, C6 | See above | READ |
| Yang, Jiang, Lyu 2026, [2609.23739](https://arxiv.org/abs/2609.23739) | Contextual joint chance constraint as exact integer model, with guarantee | C5, C6 | No set or cost training; only limits uncertain | READ |
| Bertling et al. (QSLO) 2026, [2611.35987](https://arxiv.org/abs/2611.35987) | One contextual quantile level for all uncertain data, tuned on validation; integers | C3, C6 | Level per constraint; certificate | READ |
| Mandi et al. (Odece) 2025, [2510.04951](https://arxiv.org/abs/2510.04951) | Predicts weights or capacities so integer decisions are feasible and cheap | C2, C6 | Violation target; set | READ |
| Dias Garcia et al. 2021, [2102.13273](https://arxiv.org/abs/2102.13273); Chen, Liu, Wu 2024, [2208.13065](https://arxiv.org/abs/2208.13065) | Reserves trained on cost: a function of context (eqs. 18-19); a multiplier on a forecast (eq. 7.2), with integers | C2, C6 | Violation target; set | READ |
| Mieth, Poor 2024, [2310.02957](https://arxiv.org/abs/2310.02957) | Contextual box trained on cost, joint constraints | C2 | Width per uncertain value, not per constraint; integers; certificate | READ |
| Bao et al. (DISC) 2026, [2609.24496](https://arxiv.org/abs/2609.24496) | Shape trained on cost, then one conformal size, joint constraints | C2, C3 | Same shape parameters in every context; certifies a whole decision set | READ |
| Mowbray et al. 2021, [2104.11706](https://arxiv.org/abs/2104.11706); Bradford et al. 2020, [1908.01786](https://arxiv.org/abs/1908.01786) | See above; Bradford uses one factor for all buffers | C2, C3, C5 | Multipliers ignore context; integers | READ |
| Stratigakos et al. 2026, [2606.02081](https://arxiv.org/abs/2606.02081); Yang, Weng, Chen 2026, [2606.17466](https://arxiv.org/abs/2606.17466) | Contextual sets, several constraints; the second has binaries | C2, C6 | Shape ignores cost and constraints | READ |
| Chenreddy, Delage 2024, [2403.04670](https://arxiv.org/abs/2403.04670); Yeh et al. 2024, [2409.20534](https://arxiv.org/abs/2409.20534) | Contextual sets trained on cost | C2 | Uncertain objective only; no integers | READ |
| Patel et al. 2023, [2310.10003](https://arxiv.org/abs/2310.10003); Sun et al. 2023, [2305.15686](https://arxiv.org/abs/2305.15686); Goerigk, Kurtz 2023, [2011.09769](https://arxiv.org/abs/2011.09769) | Data-driven sets | C2 | One uncertain objective or constraint; no cost training | PARTLY |
| Ma, Ning, Du 2024, [2406.16571](https://arxiv.org/abs/2406.16571) | Contextual ambiguity set trained on cost, mixed-integer | C6 | Uncertain objective only | PARTLY |
| Pourahmadi et al. 2026, [2611.10923](https://arxiv.org/abs/2611.10923) | Policy for binary decisions, trained on cost with chance constraints | C6 | Constraints one by one; no set | READ |
| Ling, Wu 2026, [doi](https://doi.org/10.1109/TPWRS.2026.3673265) | Joint chance constraint, "learning-calibrated" set, unit commitment | C3, C6 | Unknown | ABSTRACT ONLY |
| Liang et al. 2024, [doi](https://doi.org/10.1109/TPWRS.2024.3351435) | Joint chance-constrained unit commitment, sets from samples | C3, C6 | Unknown; no context mentioned | ABSTRACT ONLY |
| Bertsimas et al. 2025, [doi](https://doi.org/10.1109/TPWRS.2025.3530410) | Predicts set size from covariates, robust unit commitment | C2, C6 | Unknown; no cost training mentioned | ABSTRACT ONLY |

## 3. Quotes

1. **2305.19225v7, Sec. 2.4:** "An uncertainty set that reaches the jointly optimal decisions must protect the pieces unevenly, which a radius over Σ(x)^{1/2} cannot do, but a reshaped A(x) and shifted b(x) can."
2. **Xie, Chen, Pinson, Sec. III-C:** "the shape of the new uncertainty set is formed based on both the old solution and the UC problem, whereas the size β is determined by the evaluations on an independent dataset".
3. **Yang, Jiang, Lyu, Sec. 1.2:** with enough data their model can "allocate protection accordingly, making less conservative decisions when demand is low and providing greater protection when demand is high."

## 4. What a referee would say

*"Uneven, contextual protection is in your earlier paper. With uncertain limits, your distances are learned reserve requirements. A problem-shaped polyhedron with binaries and a guarantee is Xie-Chen-Pinson. Does learning the split even help?"*

The last doubt is fair:
- QSLO, with one common level, beats Odece on two of three problems.
- In Stratigakos et al., cost-trained benchmarks overshot (at least 94% satisfied, 70% asked). The cheaper one cost about 3.6% more than their set.
- A 2026 staffing [thesis](https://repositorio-aberto.up.pt/bitstream/10216/175448/2/786334.pdf) (PARTLY) found "no reliable improvement" on average from block-specific buffers.

What would answer it:
1. **Theorem.** From the formula: no gain over learned buffers when only limits are uncertain; strict gain when uncertain data multiply the decision.
2. **Experiment.** Integer problems with several uncertain coefficients per constraint, such as knapsacks. QSLO Sec. 3.2 says its quantile argument is not exact there.
3. **Baselines,** all with the same calibration of one number: learned buffers, QSLO's box, the group's ellipsoid, Xie's one-solve shape, equal distances. If equal distances do as well, drop C5.

Still claimable, unless the unread papers say otherwise: distances per constraint predicted from context, for integer problems where uncertain data multiply the decision, with a held-out certificate on joint violation. Others may follow: QSLO Sec. 5 lists "instance-specific quantiles" as further work.

## 5. Not checked

- Closed: the three ABSTRACT ONLY papers above (the search limit stopped my search for open copies); Lu et al. 2024, Zhu et al. 2025 (see R1). Lu et al. 2025 ([doi](https://doi.org/10.1145/3679240.3734624)), which picks the set for cost under joint constraints, is free in a browser but refused my tool.
- Abstract only: Rath et al. 2026 ([doi](https://doi.org/10.1287/opre.2023.0438)), robust staffing with calibration; Römer et al. 2023 ([doi](https://doi.org/10.1007/978-3-031-44505-7_18)), tuned quantile levels, integers; Zhang, Xu, He 2026 ([doi](https://doi.org/10.1109/CICED71805.2026.11762935)), unequal stage risks.
- No text found: "Pretrain-Then-Calibrate" (poster); SSRN 7585068, 5338354, 4890089.
