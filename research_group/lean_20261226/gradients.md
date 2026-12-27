# Lean report, `lem:gradV` and Appendix `app:nonlinear` (`gradients`, 26 December 2026)

Text checked: `paper/old/main_20261226_rewrite_v5.tex`, lines 2370 to 2652, which are the same in the current `paper/main.tex`. Namespace `SL.Grad`, files `lean/SingleLevel/Gradients*.lean`. No `sorry`, only the three standard axioms, all files built.

## Errors and gaps

**1. `prop:reduceNL` (b) is false for a singular shape.** "Any fixed shape" allows an ellipsoid that is flat in some direction. With $r(u)=|u_2|$, center zero and an ellipsoid that extends only along $u_1$, the largest value of $r$ is zero for every size, and no size has the feasible region of the target. Proved in Lean as `reduce_b_singular`, for any spherical law, so also for normal data. The proof uses the missing condition where it says that $\bar r$ tends to the supremum of $r$. Replace "which have a fixed center and any fixed shape" by
> which have a fixed center and any fixed positive definite shape

**2. `lem:gradNL`, proof, Step 1 (small omission, the lemma is right).** Steps 3 and 4 use that $\phi$ is bounded and $\psi$ is continuously differentiable on the charts, which Step 1 does not arrange. Replace "Finitely many such neighborhoods $B_j$ cover $\mathcal M$." by
> Finitely many such neighborhoods $B_j$ cover $\mathcal M$.
> We take them so small that $\phi$ is bounded on each $B_j$ and that $\psi$ is continuously differentiable near the closure of $\{z_0\}\times B_j$.

**3. `lem:gradV` (convention).** If $\omega_l=0$, the mean $u_l^{\mathrm{crit}}$ is not defined. Add "A constraint with $\omega_l=0$ does not enter the sum." Lean sets it to zero.

No other error found. I read every printed step of the proofs of `lem:gradV` and `lem:gradNL` by hand, and they are right apart from items 2 and 3.

## What is proved

| Paper | Lean name | File | Assumed, not proved | Difference from the print |
|---|---|---|---|---|
| `lem:gradV` | `gradV` | `GradientsVMain` | nothing | Same statement. Steps 3 and 4 are replaced by an exact telescoping sum over the constraints, so the overlap of two constraints is never estimated. |
| `lem:gradNL` | `gradNL`, `gradNL_crit` | `GradientsNL` | nothing | Same statement, "nonempty" not needed. The charts are graphs over the plane orthogonal to $\nabla_u\psi$, not $(u_{-i},\psi)$. |
| surface element in Step 4 | `surf_graph_measure` | `GradientsArea` | nothing | The paper takes it as known. Surface measure is the Hausdorff measure of dimension $d-1$. |
| `thm:oneNL`, `eq:oneNL` | `oneNL`, `oneNL_identity`, `oneNL_crit` | `GradientsOneNL`, `GradientsOneNLEx` | nothing beyond the conditions in the theorem | Uses `thm:test`(a) as proved in `TargetsTest.lean`. The test fails for every real $\kappa$, also a negative one. `oneNL_crit` takes the gradient from `lem:gradNL`. |
| `prop:reduceNL` (a) | `reduce_a` | `GradientsReduce` | nothing | Continuity of $T$ not needed once $T(\rho_\varepsilon)=\varepsilon$. |
| `prop:reduceNL` (b), last sentence, remark on coverage | `reduce_b`, `reduce_b_conservative`, `reduce_b_cover` | `GradientsReduce` | nothing | Nonsingular shape added. $\varepsilon<1$ is enough. |
| `ex:parabola` | `dec_optimal`, `worst_case`, `numbers`, `viol_hasFDerivAt`, `crit_gt`, `one_size_not_optimal` | `GradientsExample`, `GradientsExampleV` | nothing | See below. |

The conditions can hold. Normal data satisfy (iii) and the moment condition of `lem:gradV` (`gradVHyp_gauss`), the constraint $\|u\|^2\le z$ with normal data satisfies all conditions of `lem:gradNL` (`gradNLHyp_ball`), both in `GradientsNormal`, and `ex:parabola` satisfies all conditions of `thm:oneNL` (`parabola_instance`).

**`ex:parabola`.** Lean proves the decision of one size in closed form, with cost $\sqrt{\rho^2-1.5}$, for every $\rho^2>1.5$, the numbers $2.114$, $0.601$ and $1.663$ for $\rho$ between $2.0655$ and $2.0656$, $a^{\mathrm{wc}}=(-1,0.75)$, the gradient of the violation, and that one size is not optimal for every $\rho^2>3.75$.

## What is not in Lean

The numbers of `ex:parabola` that need numerical integration are checked only by quadrature in Python, and all agree with the print. These are the size $2.066$ for $5\%$ (found $2.0655$), $a^{\mathrm{crit}}=(-1,1.04)$, the best decision $(1.807,0.261)$ at cost $1.611$, the gain of $3.1\%$ and the coverage of $88\%$. In Lean the calibrated size enters only through $\rho^2>3.75$. The paragraphs after `prop:reduceNL` (which sets reach the best decision, how large the gain is) were not part of the task.

Modules to add to `SingleLevel.lean`: `GradientsVMain`, `GradientsReduceEx`, `GradientsOneNLEx`, `GradientsNormal`. They import all other `Gradients` files.
