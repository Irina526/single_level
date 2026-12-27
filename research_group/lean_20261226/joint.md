# Lean report, joint violation, contexts, drift and moving prices (`joint`, 26 December 2026)

**No printed statement on the list is false, and no proof has a gap that breaks it. All of `prop:joint`, the remark on `U*`, `thm:contexts`, `thm:drift` and `prop:move` are proved in the printed form or a stronger one, and nothing is assumed.** Plackett's identity and the smoothness of the normal distribution function are proved, not hypotheses. One step of the proof of `prop:joint` (c) is not said (item 1). Text checked: v5. No `sorry`, only the three standard axioms, all 15 files `SingleLevel/Joint*.lean` are built and import together with every other file in the folder.

## What is proved

| Paper | Lean name | File | Assumed | Different from the printed text |
|---|---|---|---|---|
| `prop:joint` (a), `eq:gradjoint` | `Ell.hasGradientAt_jointV` | JointA | nothing | none. `λ_l p_l` uses the normal tail, `ϑ_l` is `theta`, `φ_lk` is `pair` |
| (a), `eq:sharesid` with `V` | `Ell.joint_shares_identity` | JointA | dual prices, as in `thm:shares` | Every real `κ` |
| Derivative in a correlation (Plackett) | `Gauss.plackett`, `Gauss.plackett_pair`, `Gauss.contDiffAt_cdf` | JointTurn, JointPair, JointCdf | nothing | Any number of constraints |
| `prop:joint` (b) | `Ell.joint_protection` | JointB | nothing | none |
| (c), the test fails | `Ell.joint_test_fails` | JointC | nothing | Stronger. No `κ` of any sign, every real `ε` |
| (c), a better decision | `Ell.joint_better` | JointC | nothing | Stronger. `V(z') < ε`, and `z'` again has positive spreads and a nonsingular correlation matrix |
| Proofs of `thm:generic`(a) and `cor:generic` for any risk function | `SmoothRisk.test_fails`, `SmoothRisk.ae_exists_better` | JointAbstract, JointValue, JointCor | the properties in the next paragraph | `V` has them, `Ell.smoothRisk_jointV` |
| Remark on `U*` | `Ell.ustar_optimal`, `ustar_prob`, `ustar_exists` | JointB | nothing | No condition on spreads or correlations. A solution exists if `Z` is bounded |
| `thm:contexts`, identity and average target | `Loss.contexts_average` | JointContexts | nothing | Prices fixed only at the best split |
| `thm:contexts`, target in every context | `Loss.contexts_every` | JointContexts | nothing | `W` and `q` are taken at the size calibrated in context `x`. For exponential tails and fixed prices they equal those of the common size |
| `thm:drift` (a) | `Loss.drift_saving` | JointContexts | nothing | none |
| `thm:drift` (b) | `Prob.partial_move_lp`, `Loss.drift_partial` | JointContexts | nothing | `C` may be infinite away from `s_0` |
| `prop:move` | `Loss.move_bounds` | JointContexts | nothing | `C(s_0)` finite. Symmetry of `M` is not used |

**Which properties the generic proofs use, and whether `V` has them.** They use an open set of decisions on which all spreads are positive, `R` twice continuously differentiable in `(z,b)` there, and `∂R/∂b_l < 0` for every `l`. `V` has all three where the correlation matrix is nonsingular, and it is even infinitely differentiable there. Chebyshev's inequality and the part on vanishing spreads are not needed, because (c) assumes positive spreads. Outside the open set only lower semicontinuity on the ball `K` is used, see item 1. The hypotheses of (c) hold for an open set of `(b,c)` in a two-product example (`Ell.exTwo_hyps`, JointLsc).

**The older Lean statements for the second list were weaker than the print.** `kl_chain` is the displayed identity only, without the claims on the losses. `partial_move` assumed a finite convex cost on all of `R^L`, while the optimal value of a linear program can be `+∞`. `moving_prices` had arbitrary functions in place of `Q_M` and an upper bound in place of the supremum. `saving_eq` had tails that are exponential everywhere and no cost function. The new statements replace them.

## Errors and gaps, with replacement text

1. **Proof of `prop:joint` (c), last sentence (line 2497), an unspoken step, not an error.** The proof of Corollary `cor:generic` needs the risk to be lower semicontinuous in `(z,b)` on a closed ball `K`, where a spread may vanish or the correlation matrix may be singular. For `V` this is true everywhere (`Ell.lowerSemicontinuous_jointV`, JointLsc). Suggested replacement of the sentence
   > The joint violation is lower semicontinuous in $(z,b)$ everywhere, because the set of $(z,b,u)$ at which some constraint fails is open.
   > So the proof of Corollary~\ref{cor:generic} applies in the same way and gives the second claim.
2. **Scope of (c), optional.** The correlation matrix is singular at every decision if there are more uncertain constraints than data. Part (c) then says nothing. If this should be said, add after the sentence "Under the conditions of part (c), one size almost always leaves something to gain under the joint violation as well." (line 2503)
   > These conditions exclude problems with more uncertain constraints than uncertain data, because the correlation matrix is then singular.
3. **No change needed.** In `thm:drift` (b) the case `θ = 0` with `C(s^{(1)}) = +∞` uses `0·∞ = 0`.

## Not done

Nothing on the list is open. Not on the list and not checked in Lean are Example `ex:jointcounter`, the random problems after it, and the numbers in Table `tab:move`.

For `SingleLevel.lean`, which I did not edit, add `JointAbstract, JointValue, JointCor, JointExp, JointGauss, JointCdf, JointSlice, JointC, JointB, JointPlackett, JointTurn, JointPair, JointA, JointLsc, JointContexts`.
