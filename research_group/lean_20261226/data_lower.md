# Lean check of Theorem 15(b), the lower bound for every method (agent data_lower, 26 December)

Text checked: `paper/old/main_20261226_rewrite_v4.tex` (the theorem is the same in the present `main.tex`). **All of part (b) is proved, Steps 1 to 5 and the limit superior.** No step of the proof fails. One hypothesis has to be stated (gap 1). The 19 files build, contain no `sorry`, and all 32 checked theorems use only the three standard axioms.

## Gaps in the paper

**1. The laws in F cannot be standardized.** Section 2 says that every ξ_l has mean zero and variance one, and Section 5.1 defines F as a set of "laws of ξ". Read literally, the hard laws of Step 1 are then not in F: the mean of ξ_l is strictly increasing in t_l, so at most one t_l gives mean zero (checked by hand, not in Lean). The theorem is proved for F without this normalization. I do not know whether it holds with it. After "so that $s^\star$ lies in the exponential region." add
"The laws in $\mathcal F$ need not have mean zero and variance one."

**2. The order of the choices.** The distribution depends on N and is chosen before the method. Replace "For every $\Delta>0$ there is" by "For every $N\ge1$ and every $\Delta>0$ there is".

**3. The range of the maximum in `eq:delta`.** The condition ε_l < 1 appears only in Step 4, and K is not defined without it. Replace "where $\nu$ and $\gamma$ range over the values allowed above." by
"where $\nu$ and $\gamma$ range over the values with $\alpha_l\ge1$, $t^+_l\le\frac12$, $\gamma_l>1$ and $\epsilon_l<1$ for all $l$, and the inner maximum is $0$ if there are no such values with $K(\nu,\gamma)\le\Delta$."

**4. Small points.** In Section 5.1 write "A \emph{method} is a measurable map from the data, and possibly an independent random number, to a protection vector $\hat s$." In Step 5 the existence of γ can be made explicit. Replace "Allowed values of $\gamma$ exist because $P\max_lq_l\le0.08$." by "The value $\gamma=3$ is allowed because $P\max_lq_l\le0.08$."

**Optional, a shorter proof of the limit** (the one proved in Lean, the printed one is also correct). It needs no root γ⋆. Replace the text from "For the limit let" to the end of the proof by
"For the limit let $\bar q=\max_lq_l$, $\gamma=1/(1-3P\bar q)$ and $\nu=\gamma L/(2\Delta)$.
Since $P\bar q\le0.08$ we have $\gamma<\frac32$, so $\gamma_l>1$ and $t^+_l\le\frac12$, and $\alpha_l\ge1$ for small $\Delta$.
By Lemma~\ref{lem:omega} we have $\sum_lq_l\omega(\alpha_l)=\frac L{2\nu}(1+O(1/\nu))$, and the other terms of $K$ decrease exponentially in $\nu$.
So $K(\nu,\gamma)\le\gamma L/(2\nu)=\Delta$ for small $\Delta$.
Since $\Delta\log m\to0$, the sum in~\eqref{eq:bound} is smaller than every power of $1/(m+\nu)$.
Since $\gamma m+\nu=\gamma(m+L/(2\Delta))$ and $\Delta\Delta_m/(\Delta+\Delta_m)=L/(2(m+L/(2\Delta)))$, the limit inferior of $1-\delta$ is at least $1/\gamma-2P/L\ge1-5P\bar q$, because $1/L\le\bar q$."

## What is proved

No step of the paper is assumed. Names are in `SL.DL`, files in `lean/SingleLevel/`.

| Paper | Lean | File (DataLower…) | Different from the printed text |
|---|---|---|---|
| set F, s⋆ | `ClassF`, `ClassF.eq_sStar` | Law | no normalization (gap 1). s⋆ is unique if P q_l < 1 |
| Step 1, log T_l concave, law in F | `hardTail_logconcave`, `hardLaw_Ioi`, `hardVec_classF` | Concave, Law | none |
| `eq:below` | `below` | Tail | none |
| M is sufficient, binomial | `dataLaw_hardVec`, `lintegral_cnt` | Model, Count | shown by factoring the density of the data |
| Step 2, `eq:steinloss` | `steinloss` | Stein | the mean loss is a number in (-∞, ∞], so an infinite mean loss is allowed |
| Step 3, `eq:posterior` | `bayes_step`, `model_lower`, `pbar_bounds` | Bayes, Count, Post | the random element may have any law on any space |
| first term, second term | `first_term`, `mrl`, `F_low`, `F_high` | One, MRL | mean residual life by a direct inequality for densities |
| `eq:bound` | `mean_loss_ge` | Main | none |
| Step 4, `eq:meankl` | `mean_kl_le` | KL | none |
| Step 5, maximum attained, δ | `bBest_attained`, `eq_delta`, `ok_three` | Attain, Theorem | gap 3 |
| **Theorem 15(b)**, bound | `thm_data_b` | Theorem | prices enter as g_l = Wλq_l with Σq_l = 1. The floor holds for all data |
| **Theorem 15(b)**, limit | `delta_limit`, `limsup_delta` | Limsup | any sequence or filter with m→∞, Δ→0, Δ log m→0 |
| the assumptions on a method can be met | `constant_method` | Theorem | a constant protection meets the target and the floor |

The facts on ω and the beta law (`lem:omega`, `lem:chernoff`) are those of data_upper, also proved.

## Not done in Lean

- The values 0.46, 0.78 and 0.90 of 1-δ after the theorem. A numerical maximization gives 0.463, 0.780 and 0.899, so they are correct.
- That the calibrated size loses W KL(q‖π) under a law in F. This is Theorem `thm:cost` and not part of (b).
