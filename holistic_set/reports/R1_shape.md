# R1. The shape (C1), and C6 where shape matters

Reading only, 16 December 2026. S(z) is the set of all u for which every constraint holds at decision z.

## 1. Verdict

**C1: taken as a shape. Only the learning of the faces looks open.**

- **Closest: Hong, Huang, Lam 2021.** Solve once to get z0. Then use the set where constraint l holds at z0 up to a slack s·k_l. That is one face per constraint, for joint constraints, with one calibrated number s. *Differences:* the k_l are set by hand (two rules tested). No context, no base box. s is calibrated on coverage. The introduction says "iterate", but the procedure rebuilds the set once.
- **Separate distances are taken too, one problem at a time.** Margellos, Goulart, Lygeros 2014 give each constraint its own interval and drop the face that costs most. Naumov, Ivanov 2011 move faces by dual prices at fixed joint probability. In both, face directions do not depend on the decision.
- **Not found:** directions and distances learned across contexts, from cost, for several uncertain constraints.

**C6, shape side: partly taken.** Closest: Xie, Chen, Pinson 2025, integer unit commitment. A box of all possible values is cut by the constraints at an earlier solution. The problem is then solved again, with a guarantee. *Differences:* one number, no separate distances. Faces come from a first solve for the same day, not from learning. The box is fixed, not scaled. Coverage, not violation.

**"The best set is S(z\*)" is old and clearly stated. Cite it.** Earliest I read: Kibzun, Naumov 1992, eq. (12), which credits a 1987 Russian book. Clearest: Hong et al., Sec. 2.4.1, and Xie et al., Lemma 1.

**2025–2026 preprints with learned faces for several constraints jointly: none found.** The search was cut short (Section 5).

## 2. Table

| Paper | What it does | Claim | Leaves open | Read |
|---|---|---|---|---|
| [Hong, Huang, Lam 2021](https://arxiv.org/abs/1704.04342) | See above | C1 | Learned faces, context, box | READ |
| [Xie, Chen, Pinson 2025](https://arxiv.org/abs/2411.03138) | See above | C1, C6 | Separate distances, learning | READ |
| [Margellos, Goulart, Lygeros 2014](https://doi.org/10.1109/TAC.2014.2303232) | See above; mixed-integer named | C1, C5, C6 | Faces that turn with the decision, context | READ |
| [Yanıkoğlu, den Hertog 2013](https://optimization-online.org/2015/01/4733/) | Grows a set and re-solves. Final set: support box cut by every constraint at the decision, sized on joint probability | C1, C3 | Higher dimension, context, integers | READ (draft, Sec. 3) |
| [Kibzun, Naumov 1992](https://backend.production.deepblue-documents.lib.umich.edu/server/api/core/bitstreams/2722096c-e16d-4cb5-afcf-ce70488f99f6/content) | One face per constraint at the re-solved decision; shrinks a ball while joint probability holds | C1, C3 | Gaussian, one problem | READ |
| [Naumov, Ivanov 2011](https://doi.org/10.1134/S0005117911020123) | See above | C1, C5 | Fixed directions, one problem | READ (Russian) |
| [Ivanov, Kibzun, Akmaeva 2023](https://doi.org/10.1134/S0005117923080039) | Same loop, faces turn with the decision; bounds the loss from one common size | C1, C3, C4 | Gaussian; integers only suggested | READ (Russian) |
| [Chen, Sim, Sun, Teo 2010](https://optimization-online.org/2007/01/1562/) | Re-weights constraints at the current solution and re-solves; cost never rises (Thm 8) | C5 | A moment bound, not one set | READ (2007 draft, Sec. 3) |
| [Chen, Zhou, Zhu 2026](https://arxiv.org/abs/2605.08506) | Faces learned from cost, then resized | C1 | Only the objective is uncertain; same shape in every context | READ |
| [Yin, Charitopoulos 2026](https://arxiv.org/abs/2606.22536) | Neural set trained to reproduce constraint values | C1 | Trained on accuracy, not cost; no context | READ (Secs. 2.3, 2.6) |
| [Mieth, Poor 2024](https://arxiv.org/abs/2310.02957) | Context sets a box, trained on cost or joint violation | C1, C2 | No faces, no final calibration | READ |
| [Wang et al. 2015](https://arxiv.org/abs/1510.03318) | Unit commitment; box bounds per farm and hour are decisions | C5, C6 | Limits expected loss, not violation; no learning | READ (Sec. II) |
| [Wedemeyer et al. 2026](https://arxiv.org/abs/2601.16028) | Largest context-dependent set a power schedule tolerates | C2 | Shape from data only; no violation target | PARTLY |
| [Shang, You 2018](https://arxiv.org/abs/1807.05146); [Gilani, Sahebi 2022](https://doi.org/10.1016/j.omega.2022.102637); [Cheramin et al.](https://arxiv.org/abs/2107.04977) | Support-vector polytope; box cut by planes fitted to data; principal components | C1 | Shape ignores the decision problem | READ; PARTLY; PARTLY |
| [Lu et al. 2023](https://doi.org/10.1109/TPWRS.2023.3267097); [Zhu et al. 2025](https://doi.org/10.1109/TSTE.2025.3575788) | "Constraint-specific" rebuilt sets, joint constraints | C1 | Unknown | ABSTRACT ONLY |

## 3. Exact quotes

**Hong, Huang, Lam**
- Sec. 2.4.1: "the uncertainty set U = {ξ : g(x∗; ξ) ∈ A}, where x∗ is an optimal solution to the CCP, satisfies both properties".
- Same section: "we set the uncertainty set as U = {A : Ax̂0 ≤ b + sk} where k = (ki)i=1,...,l ∈ R^l is some positive vector and s ∈ R."

**Xie, Chen, Pinson**
- Thm 2, eq. (19): U2 := {u ∈ U0 | min_{y∈Y(x0,u)} h(y) ≤ β}.
- After it: "the shape of the new uncertainty set is formed based on both the old solution and the UC problem, whereas the size β is determined by the evaluations on an independent dataset".

**Margellos, Goulart, Lygeros**
- Sec. IV-A: "we construct a hyper-rectangle Bq∗ that encloses the image of a collection of samples δ(k) under the function q(δ) = (q1(δ), . . . , qnm(δ))". Here q_j is the uncertain part of constraint j.
- Sec. V-B: "We then remove the one which results in the hyper-rectangle that leads to the highest reduction in the objective value of P3."

**On S(z\*).** Naumov, Ivanov, Sec. 4 (my translation), citing the 1987 book: "the optimal confidence set has the form {x : Φ(u_α, x) ≤ φ_α, Q(u_α, x) ≤ 0}, where (u_α, φ_α) is the unknown optimal solution".

## 4. What a referee would say

**"This is Hong et al. with k learned and a box added."**

The box does matter (my derivation, please check). Without it, a new decision passes only if each of its vectors a_l(z) is a nonnegative mix of z0's vectors. If every constraint has its own random coefficients, only rescaled copies of z0 pass. With binary decisions that is z0 itself. Hong et al. note the rescaling for one constraint (end of Sec. 2.4.2).

But Xie et al. already have a box. So compare these arms, all sized by the same violation rule:
1. box only;
2. box cut by S(z0) from a first solve at the same context, with both hand rules for k;
3. arm 2 with k tuned on training data;
4. learned faces, equal distances;
5. learned faces and distances.

Report cost at equal joint violation, and the number of solves. Arms 2 and 3 need two solves per context; 4 and 5 need one. If arm 5 does not beat arm 3, claim only speed.

**"This is just L safety margins."**
True for any set when a_l does not depend on z. Then only L numbers matter, the largest a_l'u over the set. Learned margins exist (see R2). Make problems where a_l depends on z the main case.

**"Where is the theory?"**
Aim for this: faces within δ of those of S(z\*(x)) cost at most a constant times δ above the optimum. Ivanov et al., Thm 4, is a model. Add an example where every common distance loses a fixed share.

**Alerts for other topics**
- **C4:** Ivanov et al., eq. (10), bound the loss from one common size, for Gaussian u. The optimal cost lies between the robust costs at two ball radii: the normal quantiles at 1−ε and at 1−ε/L.
- **C3:** their Example 1 shows joint satisfaction falling as the set grows. Their conclusion says the algorithm also works for discrete decisions.

## 5. Not checked

- **Read before claiming C1:** Lu, Liang, Yi, Wu 2025 ([doi](https://doi.org/10.1145/3679240.3734624)). By its abstract, it optimizes set and dispatch together under joint chance constraints. The site blocked me.
- **Abstract only, also close:** Zhang, Xu, Wu, Sun 2026 ([doi](https://doi.org/10.1109/TSG.2026.3760101)), "optimal uncertainty set learning". Zhu, Xu, Sun 2026 ([doi](https://doi.org/10.1109/TSG.2026.3676977)), a convex-network set that adapts to problem parameters, trained on profit. Gu, Yuan, Wu 2024 ([doi](https://doi.org/10.1109/LCSYS.2024.3408039)), learned set shape for dispatch.
- Kibzun, Malyshev 1984 and the 1987 book: references only. Bertsimas, Brown 2009 and Yuan, Li, Huang 2017: abstracts only.
- **The 2025–2026 search is incomplete.** The shared web search quota ran out. The paper index refused me after 200 of 1,414 records. "Not found" rests on about 30 searches and the papers citing Hong et al. It is weak evidence.
