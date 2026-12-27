# Lean report, subsection "Convexity" (`convex`, 26 December 2026)

**Every statement on the list is proved and none is false. No gap in the printed proofs.** No `sorry`, only the three standard axioms, all ten files `SingleLevel/Convex*.lean` built as saved, and no name clash when all 82 modules are imported together. All statements use the shared definitions (`Ell`, `rowRisk`, `DP`, `ConvexRisks`, `val`, `Dual`) and are in the namespace `SL.Mult`. No unproved theorem is taken as a hypothesis.

| Paper | Lean name | File | Different from the printed text |
|---|---|---|---|
| Thm 41 `thm:convexrisk`(a) | `convexrisk_a`, `convexrisk_a_anti` | ConvexRisk | Convex means a convex epigraph over `(0,P]^L`, values `±∞` allowed. Elliptical data enter as `EllTail` |
| (b) | `convexrisk_b` | ConvexRisk | none |
| (c) | `convexrisk_c` | ConvexRisk | none |
| "A half move keeps half of the gain" | `half_move` | ConvexRisk | none |
| Prop 37 `prop:hess`, formula | `hess_formula`, `hasFDerivAt_gradient_rowRisk` | ConvexHess | True Hessian (derivative of the gradient, not only along lines). `s > 0` is not needed. Second name is for any twice differentiable tail |
| Prop 37, condition `eq:hesscond` | `hess_cond` | ConvexCond | none. `(MᵀM)⁻¹` is a true inverse (`gram_inverse`) |
| Prop 38 `prop:meanonly` | `mean_only`, `mean_only_normal`, `mean_only_not_convex` | ConvexMean | Density conditions only near the slack. A negative eigenvalue is shown to exist |
| Prop 39 `prop:portfolio` | `portfolio_iff`, `portfolio_convex` | ConvexPortfolio | Stated for `Σ = SᵀS` with injective `S`. `σ²_min` exists and is positive (`exists_minVar`), risk and variance are those of the normal law (`port_prob`, `port_var`) |
| Thm 40 `thm:threshold`(a), (b), including the origin | `threshold_a`, `threshold_b` (all constraints, ending in `ConvexRisks`), `threshold_a_row`, `threshold_b_row` (one constraint) | ConvexSegment, ConvexThreshold | The versions for one constraint need only `b_l ≠ 0` |
| (b) with nonnegative decisions and means | `threshold_b_nonneg` | ConvexThreshold | none |
| "The threshold of (a) cannot be lowered" | `threshold_sharp` | ConvexThreshold | For every single constraint with `b > 0`, injective `M`, `Z = ℝⁿ`, `n ≥ 1` |
| Section 6.6, "convex at small levels" | `convex_small_levels` | ConvexThreshold | Also shows that the conditions of (a) can be met |
| "need not be convex in the protections" | `cost_not_convex_in_protections` | ConvexProtect | `max z` with `uz ≤ 1` has `C(s) = -1/s`, strictly concave, with convex risks for `P ≤ T(√2)` |
| Example `ex:shutdown` | `shut_val`, `shut_one_size`, `shut_shares`, `shut_strict_local`, `shutdown_every_level`, `shut_not_convex` | ConvexShutdown, ConvexShutdownB | Every level `0 < P < 1/2`. The dual prices are unique. The better choice is given as a decision with one activity shut down and as a finite `s ≥ 0` with `R(s) = P` |

**Proof routes that differ.** `eq:hesscond` is proved without the basis, with the direction of least curvature written down. Threshold (a) uses `(A+sδ)² ≥ 1+2νδ-δ²` with `A = s(s-ν)-1 ≥ 1` and `δ = γ+ν` instead of the minimizer. I checked the printed steps of both by hand and they are correct.

## Suggested changes to the paper

1. **Two rounded levels are slightly too large.** The exact values are 7.865, 2.275 and 0.315 % for (a), and 7.865, 6.012 and 3.602 % for (b) with `γ_l = 0` (computed with 30 digits, not in Lean). A total risk of 7.9 % or 2.3 % is therefore just not allowed. Replace the two sentences by
   > Part (a) allows a total risk of about $7.9\%$ for $\nu_l=0$, of about $2.3\%$ for $\nu_l=1$ and of about $0.3\%$ for $\nu_l=2$.
   > Part (b) applies for example if decisions and mean coefficients are nonnegative, and with $\gamma_l=0$ it allows about $7.9$, $6.0$ and $3.6\%$.
2. **Optional, `b_l > 0` can be `b_l ≠ 0` in `thm:threshold`.** For `b_l < 0` the origin is not in `D_P`. For `b_l = 0` the result can fail, because the risk is constant along rays and jumps to zero at the origin. If wanted, write "let $b_l\ne0$ for all $l$" and replace the sentence "At the origin …" in the proof by
   > If $b_l<0$, the origin is not in $D_P$.
   > If $b_l>0$, the function $p_l$ is continuous at the origin and takes its minimum zero there.
3. **Optional, `ex:shutdown`.** "For every level of risk" means every total risk below one, since `ρ > 0` needs `P < 1`. Lean covers `P < 1/2`, the range used in Section 6.

## Not in Lean

The percentages in item 1 and the decimals of `ex:shutdown`. The latter are right (total risk 0.26998 %, gain 1.964 % of the cost of protection, better for `3 < k < 3.218`). Comparisons with the cited papers were not checked.

**For `SingleLevel.lean`**, which I did not edit, add `ConvexRisk, ConvexHess, ConvexCond, ConvexSegment, ConvexThreshold, ConvexMean, ConvexPortfolio, ConvexProtect, ConvexShutdown, ConvexShutdownB`.
