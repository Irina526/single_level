# Lean check of Theorem 15(a), its appendix and Proposition `prop:onesizedata` (agent data_upper, 26 December)

Text checked: `paper/old/main_20261226_rewrite_v4.tex`. Everything in the task list is proved, without `sorry`, and only with the three standard axioms.

## Errors and gaps in the paper

**1. "Pays only if" is false for the learned split of Theorem 15(a) (Section 5.2 and after `prop:onesizedata`).**
The class F fixes the tails only above τ. Part (c) of the proposition is about the split raised to at least τ, but the text applies it to the learned split.
Below τ the tail can be flatter, and then the learned split saves more than the exponential formula says.
`plain_split_unbounded` (DataUpperCounter) proves the following. For all N, P, q, for all risks T_l(τ) in [P q_l, 1), so for every divergence and every margin η, and for every C, some law in F gives the learned split a loss of at most -C, while it meets the target exactly. By part (a) one size loses at least W KL ≥ 0.
The floor τ - 1/(2λP) does not repair this. This part is a simulation and not Lean, for 4 equal shares, P = 5%, m = 100, KL = 0 and T_l(τ) = P q_l. If the hazard below τ is half of λ, the split loses -0.050 W, with or without the floor. The formula (d+1)/(2m) gives +0.020 W.
The opposite direction, "it is sure to pay if", is correct for the learned split (`learned_beats_size`). The abstract and Section 1.1 say "for exponential tails", which is correct if the tails are exponential at all protections that occur.
- Section 5.2, replace "For the laws in $\mathcal F$, replacing one size by the learned split therefore pays only if" by
  "For the laws in $\mathcal F$, replacing one size by the learned split, with every protection below $\tau$ raised to $\tau$, therefore pays only if"
- Section 5.2, replace "It is sure to pay if the divergence exceeds" by
  "The learned split without this change is sure to pay if the divergence exceeds"
  and add after that sentence
  "Without this change there is no such necessary condition, because the tails can be flatter below $\tau$ and very small protections can then save much."
- After `prop:onesizedata`, replace "the learned split loses to one size if" by "the learned split in (c) loses to one size if", and in the next sentence replace "it has a smaller loss" by "the learned split of Theorem~\ref{thm:data}(a) has a smaller loss".

**2. The loss in Theorem 15(a) can be minus infinity.** Its assumptions allow a lower tail so heavy that ŝ_l has no mean. `loss_without_mean` gives an example with L = N = 1, P = 1/2 and the tail exp(1/s) for s < 0. The bound stays true, with values in [-∞, ∞). It is a statement about a finite number if every error has a mean, or if ŝ is raised to a floor. Add after the theorem
"The loss in (a) is finite if every error has a mean, and it can be $-\infty$ otherwise."

**3. The derivative at s⋆ need not exist in F.** If T_l(τ) = P q_l, which F allows, then s⋆_l = τ and log T_l can have a kink there, so part (a) as printed does not cover this law. A derivative from the right is enough (proved). Replace "has derivative $-\lambda_l$ at $s^\star_l$" by "has right derivative $-\lambda_l$ at $s^\star_l$" in the theorem and in its proof.

**4. "Other values of k_l" needs (N+1) P q_l ≤ N.** If k = N and f > 0 there is no (k+1)-th largest error. Replace "with an integer $k\ge1$ and $0\le f<1$" by "with an integer $k\ge1$ and $0\le f<1$, and let $(N+1)Pq_l\le N$". Values below one are not treated, so in Section 5.1 replace "treats other values by" by "treats other values of at least one by".

Not errors: k_l ≤ N needs no assumption, it follows from P < 1. ω(x) ≤ 1/x holds for all x > 0. Parts (a) and (c) of the proposition do not use independence.

## What is proved

"Assumed" lists only what goes beyond the printed text. F is `DL.ClassF` from DataLowerLaw.lean.

| Paper | Lean (`SL.`) | File | Assumed, or different from the printed text |
|---|---|---|---|
| `lem:omega` | `omegaFn_strictAntiOn`, `_convexOn`, `_lower`, `_upper`, `_le_inv` | DataUpperOmega | nothing. Proof by a series, the integral formula of the paper is not checked |
| `lem:omega`, beta law | `beta_mean`, `beta_integrable_log`, `beta_log_gap` | BetaFacts | nothing |
| `lem:chernoff` | `beta_upper_tail`, `beta_lower_tail`, `beta_mean_above_two` | BetaFacts | nothing. Change of variables instead of gamma variables |
| T_l(ŝ_l) has a beta law | `kthLargest_mem_iff`, `map_tail_kthLargest` | DataUpperOrder, DataUpperBeta | nothing. The k-th largest is defined by sorting |
| Thm 15(a), risk is exactly P | `learned_risk` | DataUpperLoss | nothing. Any dependence between the errors |
| Thm 15(a), loss | `learned_loss`, `learned_loss_majorant` | DataUpperLoss | first: errors have means. Second: no such assumption, the loss is at most a variable Y with finite mean, and the mean of Y obeys the bound. Right derivative |
| equality for exponential tails | `learned_loss_exponential` | DataUpperLoss | nothing |
| the assumptions can be met | `pricedSplit_exists`, `classF_pricedSplit` | DataUpperExample | proved for all P ≤ 1/20 and all q, and for every law in F |
| "Other values of k_l" | `random_risk`, `random_loss` | DataUpperOther | (N+1) P q_l ≤ N, gap 4. Loss as in the two versions above |
| "The floor" | `raised_risk`, `raised_loss`, `beta_excess` | DataUpperFloor | any floor c with B = λ_l(s⋆_l - c_l) > 0, which includes the floor of F. The raised split always has a mean |
| `prop:onesizedata`(a) | `oneSize_lower` | DataUpperOneSize | ρ̂ has a mean (otherwise its loss is +∞). Outside randomness allowed |
| `prop:onesizedata`(b) | `oneSize_learned` | DataUpperSizeB | nothing. t̄ may be any upper bound of the T_l(τ) |
| `prop:onesizedata`(c) | `learned_lower` | DataUpperOneSize | nothing |
| "smaller loss than every calibrated size if" | `learned_beats_size` | DataUpperSizeB | errors have means. The size satisfies ρ̂ ≥ τ, as in (a) |

DataUpperMoments and DataUpperCount hold the moments of M and the Chernoff bound used for (b).

## Not done in Lean

- The sentence after the proposition with (d - 2P)/(2m) "up to terms of order 1/m²". I checked it by hand from (b) and (c), it is correct for the split raised to τ.
- The paragraph "A margin", Section 5.2 "Partial moves" and "Contexts and features", and "Shrinkage and the Limits of the Formula". They were not in the task.
- That a vector s⋆ with T_l(s⋆_l) = P q_l exists if q is computed with the hazards at s⋆. The paper takes it as given, and so does Lean. For laws in F it is explicit.
