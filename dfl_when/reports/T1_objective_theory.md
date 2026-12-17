# T1. When does decision-focused learning (DFL) beat two steps?

Two-step: fit the model, then optimize. DFL: fit the model by decision cost. Right model: the family contains the truth. I read every theorem in both tables myself.

## Uncertain objective only

|Paper|Theorem|Compared|Who wins, and when|
|---|---|---|---|
|[2304.06833v4](https://arxiv.org/abs/2304.06833v4) (newest)|Thm 2, 5, 8; Thm 3, 6, 9|two-step, DFL, no model|Large n. Right model: two-step. Wrong model: DFL at least as good. Constraints allowed only if known|
|[2510.18215v1](https://arxiv.org/abs/2510.18215v1)|Thm 1–2, 4, 6|same|Large n. Model error near 1/√n: two-step has less variance, DFL less bias, no fixed winner. Larger error: DFL. Smaller: two-step|
|[2503.00626v3](https://arxiv.org/abs/2503.00626v3)|Thm 2, 4, 5; Cor 1|two-step, DFL|Any n, unspecified constants. DFL never worse in the two leading terms. Nearly right model: two-step better in the 1/n term|
|[2011.03030v3](https://arxiv.org/abs/2011.03030v3)|Cor 3, 4|two-step, DFL|Linear cost, right model, margin exponent 1: regret bound n^(-1) for two-step, n^(-2/3) for DFL. Integers through the convex hull|
|[2106.10349v2](https://arxiv.org/abs/2106.10349v2)|Thm 3.4, 3.7, 3.8|two-step predicting means, DFL|Infinite data. Linear cost: tie. Nonlinear: DFL wins for some data, without limit. Integers included|
|[Directed Regression, 2009](https://papers.neurips.cc/paper_files/paper/2009/file/0c74b7f78409a4022a2c4c5a5ca3ee19-Paper.pdf)|Thm 2|least squares, DFL, mixtures|Exact for any N; quadratic cost, Gaussian data. Best mix gives DFL weight 1/(1+σw²/(Nσε²)); σε model error, σw noise|

## Uncertain constraints, with a violation target

|Paper|Theorem|Compared|Who wins, and when|
|---|---|---|---|
|[1704.04342v2](https://arxiv.org/abs/1704.04342v2)|Thm 3–4, Cor 1–2|set reshaped around a feasible decision, original set|Reshaped never worse, target kept|
|[2609.24496v1](https://arxiv.org/abs/2609.24496v1)|Prop 2.2; Thm 3.1–3.2|same set sized by constraint satisfaction, or by coverage|First never worse, finite n. Learning the shape costs at most about √(d/n)|
|[2305.19225v7](https://arxiv.org/abs/2305.19225v7)|Prop 2.1, Example 2.1|two-step set, best set|Truth known. One linear Gaussian constraint: tie. Two with a joint target: two-step loses unless c₁σ₁=c₂σ₂|
|[Xie–Ahmed–Jiang](https://optimization-online.org/2017/02/5860/)|Thm 1, Example 3|optimized or equal split of the violation budget|Optimized never worse; one constraint: tie; can be strict|

I found no theorem comparing a trained set with an estimated one while counting sampling cost.

Warning: [2606.02081v2](https://arxiv.org/abs/2606.02081v2) (read; experiments only) adapts the trained sets of 2305.19225. On a 5-bus test they overshoot every target, and the cheaper one costs about 3.6% more than a two-step set sized by violations.

## Gain against the cost of extra parameters

Not found for DFL. Statistics has it: [2608.01082](https://arxiv.org/abs/2608.01082), Sections 3.1–3.2 (read). With model error δ/√n, q extra parameters pay exactly when δᵀCδ > tr(QC); Q is their variance, C the importance weights. A smooth, objective-only version for DFL may therefore look like a corollary (my judgment).

## Still open for uncertain objectives

Smooth costs with continuous decisions and large n are largely settled. Open: linear or integer decisions with a wrong model; nearly right models with context or constraints; an explicit crossover n, or a check users can run; approaches with different parameter counts; small samples, where integrated rules can win even with a right model (operational statistics, which I saw only as restated in a later paper). With sampling error, I found no stated necessary and sufficient condition for DFL to win. Subtracting the limits in 2510.18215 Thm 2 gives one: the bias saving must exceed the extra variance. That step is mine, not the paper's.

## Not read

- Abstract only: 2607.21773 (PDF missing); Gupta–Rusmevichientong 2021.
- Third-party summary only: "Conformal Robustness Control", ICLR 2026 (PDF refused).
- Not opened: BIRS report 26w5614; Liyanage–Shanthikumar 2005; Chu et al. 2008; Feng–Shanthikumar 2023.
