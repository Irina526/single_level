# R2. Claim C5: unequal protection, learned from context

## 1. Verdict

**C5 as worded is taken for two-sided limits and partly taken for several constraints.**

- **Closest paper: Zhang, Wen, Wu 2023.** A neural policy reads the context and splits a fixed miss budget between a lower and an upper limit. It is trained on realized operating cost. Difference: one uncertain number, two limits, no calibration, no guarantee, no integers. Its coverage fell 11 points below the 95% target (Table I).
- **Closest with several constraints: Dias Garcia et al. 2024.** Up and down reserves per zone are learned functions of context, trained on cost. Difference: no violation budget, no calibration. Chen, Liu, Wu 2024 do something similar for integer unit commitment.
- **Closest with a guarantee: Paulson, Mesbah 2021.** Separate margins tuned on cost, with a finite-sample bound on any violation. Difference: the margins do not depend on context.
- **Your own paper** (2305.19225, Sec. 2.4) already says a learned set can "customize the violation budget".

**Not found:** context-dependent protection for several different constraints, plus one number calibrated on joint violation of the re-solved integer decision. Only this combination looks open.

**Question 1, splitting per problem: fully taken.** None of these learns across problems.

| Paper | One set for all constraints | Split optimized | Avoids union bound | Integers |
|---|---|---|---|---|
| Nemirovski, Shapiro 2006 | no | no, calls it "open" | no | no |
| Chen, Sim, Sun, Teo 2010 | one joint bound | yes | yes | no |
| Zymler, Kuhn, Rustem 2013 | yes | yes | yes | no |
| Bertsimas, Gupta, Kallus | no | yes | no | no |
| Ono, Williams 2008; Ono et al. 2013 | no | yes | no | yes (2013) |
| Xie, Ahmed, Jiang 2022 | no | yes, NP-hard in general | no | yes |

**Question 3, separate sizes plus one calibrated number: taken as a structure.** Bradford et al. 2020 scale all margins by one factor until the joint bound holds for the re-solved controller.

**Question 4, gains.** Reported gains over an equal split: about 7% (Ono) and about half (Wang, Ning, arXiv 2510.16376). Chen (8–12%) and Zymler (up to 25%) also gain by dropping the union bound. On *when*, two 2026 papers have sharp results (Caserta et al.; T. Wang). Neither covers constraints that share decisions. That part of C4 still looks open.

## 2. Table

| Paper | What it does | Claim | Leaves open | Read |
|---|---|---|---|---|
| [Zhang, Wen, Wu 2023](https://arxiv.org/abs/2210.04152) | Context picks the lower/upper split, trained on cost | C5 | Several constraints, calibration, integers | READ |
| [Dias Garcia et al. 2024](https://arxiv.org/abs/2102.13273) | Zonal reserves as functions of context, trained on cost | C2, C5 | Any violation probability | READ |
| [Chen, Liu, Wu 2024](https://arxiv.org/abs/2208.13065) | One learned multiplier per reserve type and hour, integer unit commitment (eq. 7.2) | C5, C6 | Violation probability, guarantee | READ |
| [Paulson, Mesbah 2021](https://arxiv.org/abs/2011.07445) | Tuned margin vector, nonconvex control, scenario guarantee | C3, C5 | Context, integers | READ |
| [Zuliani et al. 2025](https://arxiv.org/abs/2403.04655) | Margin per constraint and step, learned by gradients, with guarantee | C3, C5 | Context, integers | READ |
| [Mowbray et al. 2022](https://arxiv.org/abs/2104.11706) | Multiplier per constraint, chosen on cost and joint satisfaction | C5 | Multipliers fixed in context | READ |
| [Bradford et al. 2020](https://arxiv.org/abs/1908.01786) | One factor scales all margins (eqs. 32–33) | C3 | Cost-based split, integers | READ |
| [Cleaveland et al. 2024](https://arxiv.org/abs/2304.01075) | Weights from one data split, one conformal quantile from another (Thm 3) | C3 | Coverage only, no decision | READ |
| [Chernozhukov et al. 2021](https://arxiv.org/abs/1909.07889) | Split varies with context, one conformal number | C2, C5 | Minimizes width, not cost | PARTLY |
| [T. Wang 2026](https://arxiv.org/abs/2604.25202) | Proves when a context-dependent split helps (Thm 4) | C4, C5 | Two tails, width only | READ |
| [Caserta et al. 2026](https://arxiv.org/abs/2608.03931) | Exact loss factor of one common level for a fixed schedule (eq. 21); integer surgery scheduling | C4 | Learning, shared decisions | READ |
| [Ignatiadis, Huber 2021](https://arxiv.org/abs/1701.05179) | Test-error budget split by learned functions of covariates, finite-sample control | C5 analog | No decisions | PARTLY |
| [Bertling et al. 2026](https://arxiv.org/abs/2611.35987) | Names context-specific or per-group levels as future work | C5 race risk | Not done yet | READ |

## 3. Exact quotes

**Zhang, Wen, Wu.**
- Sec. IV: "the policy learning model maps the contextual information s_t to a optimal proportion α_{t+k}."
- Eq. (5) fixes the total: the upper level is α_{t+k} + 1 − β.
- Sec. VII: "the value-oriented multivariate PI forecasting is a challenging topic and deserves more investigation."

**Dias Garcia et al.**
- Sec. 6, eqs. (17)–(19): "The up- and down-reserve requirements represent a forecast of the system's resource availability (or security margins), defined per zone or node".
- Same section: "The forecasts are obtained from parametric functions that depend on explanatory variables, x_t".

**Paulson, Mesbah, Sec. V.**
- "the closed-loop system does not violate the safety constraints with probability at least 96.45% with confidence 1 − β ≈ 1."
- "Note that the lower bound backoff is considerably smaller than the upper bound backoff."

## 4. What a referee would say

**"Learned splits, learned reserve margins and guaranteed margin vectors all exist."**
Reword C5 to the combination above and cite these papers for the split. Then compare five arms, all with the same final calibration:
1. equal protection;
2. one fixed learned vector;
3. the context-dependent vector;
4. a simple price-times-spread rule;
5. a split re-optimized for every problem.

Report cost at matched joint violation, and solve time. If arm 3 does not beat arm 2, drop the context claim. Include problems where constraints share decisions: H_review found the price rule loses to one common size there.

**"Does the split need context at all?"**
T. Wang's Theorem 4(a) says no, to first order, for two heavy tails whose scale ratio is constant. A similar result seems within reach from your eq. (12). This is my own reasoning, for independent Gaussian constraints that each limit their own decision:
- If every context gets the same budget, one fixed vector is optimal exactly when the ratios of price times spread do not change with context.
- If the budget is shared across contexts, as with your calibration, price times spread itself must be constant.

Report how much these quantities vary in each benchmark.

**"Why not re-optimize each time?"**
- It is NP-hard in general (Xie et al., Thm 4), so report solve times.
- Do not claim that re-optimizing must lose the guarantee. Bertsimas et al. show the bias (Sec. 3.2) but repair it (Thm 3), for sets valid at every level at once and with a union bound.
- A split fixed before calibration keeps the calibration guarantee, because the calibration data did not choose it. Compare both with small samples.

**A helpful fact.** Zhang et al. lost 11 points of coverage. That is a good argument for your final calibration step.

**For the other topics.** Xie, Chen, Pinson ([2411.03138](https://arxiv.org/abs/2411.03138), Thm 2) reshape a polyhedral set from a first solution, for integer unit commitment, with a finite-sample guarantee. This threatens C1, C3 and C6.

## 5. Not checked

- The web search limit ran out near the end. I did not finish searching for multi-constraint follow-ups of Zhang et al., or for learned service levels by item.
- Abstract only: Zhao, Wan, Song 2022 (doi 10.1109/TPWRS.2021.3128567), which tunes the lower/upper split on cost; and a 2025 optimal power flow paper with decision-adjusted intervals (doi 10.1109/TSTE.2025.3595766).
- Not opened: a 2025 unit commitment paper with cost-based interval selection (doi 10.1109/ACCESS.2025.3545969). It has integers, so someone should read it.
- Ono's 7% is for a fixed versus optimized split in one path-planning test. Each gain comes from that paper's own test problems, so do not compare them with each other.
- "Not found" means not found in roughly 60 to 75 searches and the citation lists of three papers. It is not proof.
