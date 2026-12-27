# Lean report, Appendix `app:targets` (`targets`, 26 December 2026)

**Every statement on the list is proved, and no theorem, proposition, lemma or example on it is false. One sentence after Theorem `thm:test` is false as printed (item 1), and two passages need a condition or a wider hypothesis (items 2, 3).** Text checked: v5, lines 2102 to 2458 without `lem:gradV`. No `sorry`, only the three standard axioms, all 15 files `SingleLevel/Targets*.lean` are built and import together with `SingleLevel.lean` without name clashes. No standard theorem is assumed. The convexity theorem of Lyapunov, measurable projection and measurable selection are not in this Mathlib and are proved here.

## What is proved

All names are in the namespace `SL.Targets`.

| Paper | Lean name | File | Assumed | Different from the printed text |
|---|---|---|---|---|
| Lyapunov (finitely many integrable functions, a set with the fraction `w`), projection, selection | `lyapunov_fraction`, `measurableSet_proj`, `exists_measurable_selection` | TargetsLyapunov, TargetsProj, TargetsSelect | nothing | Selection for closed values in `R^n`, which is the case of the paper |
| `thm:price`, Step 1 | `Ctx.FinPol.mix`, `Ctx.val_convex` | TargetsPrice | nothing | Convexity of `φ` as "`φ(β₁)<y₁`, `φ(β₂)<y₂` give `φ(wβ₁+(1-w)β₂)<wy₁+(1-w)y₂`", which also covers infinite values |
| Step 2, `eq:pr1` | `Ctx.exists_multiplier`, `Ctx.iInf_lag_eq` | TargetsPrice | nothing | none |
| Step 3, `m_κ` measurable, `eq:pr2` | `Ctx.Regular.m_meas`, `Ctx.Rules.interchange` | TargetsPriceMain, TargetsPriceThm | nothing | `m_κ` may be `-∞`. `E m_κ` is written `E[h(z₀)+κV(z₀)] - E gap(κ)` with `gap` in `[0,∞]` |
| `thm:price`, minimum, attained, "if and only if" | `Ctx.price`, `Ctx.price_optimal_iff` | TargetsPriceThm | nothing | `ε < v̄ < 1` and `V ≥ 0` are not used. Lower semicontinuity only on `Z(x)` |
| Remark on atoms | `Ctx.price_le` | TargetsPriceThm | nothing | Not even measurability of `m_κ` is needed (upper integral). Also true if `φ(ε) = -∞` |
| `thm:test`(a), exact constraint qualification | `test_a` (`test_a_slack`, `test_a_tight`) | TargetsTest | nothing (first-order condition, Motzkin and the implicit curve are proved in TargetsCone) | none |
| `thm:test`(b), both directions | `Ctx.test_b`, `Ctx.test_b_convex` | TargetsTest | nothing | Sufficiency uses only Assumption `ass:rules`(iv) |
| `thm:test`(c) | `test_c` | TargetsTest | `eq:gradV`, `eq:kktgen`, as printed | none |
| "A failed test proves a gain" | `Ctx.gain_of_failed_test_avg`, `Ctx.gain_of_failed_test_every` | TargetsTest | nothing | The second needs a condition, item 2 |
| `prop:theil`, "for exponential tails no other change gains more" | `theil`, `theil_exp_greatest` | TargetsTheil, TargetsTheilB | nothing | `T` need not be strictly decreasing, item 3. Implicit in the paper, `z₀` is a finite policy and `σ₀` is measurable |
| `prop:avg`, set claim and best decision of the example after it | `avg_best`, `avg_gain_iff`, `avg_example`, `avg_example_best` | TargetsAvg | nothing | none |
| `ex:nonell`, mean, spread, `z = 0.5` for every size, violation, 1.151 and 0.864 | `Nonell.mean_spread`, `worst_cost`, `robust`, `violation`, `guaranteed`, `numbers` | TargetsNonell | nothing | none |
| `lem:news` | `news` | TargetsAvg | nothing | Decisions may also be negative |
| Remarks on the convex case | `convex_case`, `excess_convex`, `total_convex`, `total_convex_normal` | TargetsConvex | nothing | Item 1 |
| `rem:excess` | `mean_given_failure`, `gradient_excess`, `excess_fails` | TargetsExcess | nothing | One normal constraint, `γ = 0` |

The hypotheses can be satisfied. `rules_normal` (TargetsInstance) proves Assumption `ass:rules` for uniform contexts and one constraint with a normal error, and `theil_tail_normal` proves the tail conditions of `prop:theil` for normal errors. There is no worked instance in Lean for the qualification of part (a).

## Errors and gaps, with replacement text

1. **Line 2248 is false as printed** ("a tail that is convex at every slack that occurs in $\bar Z(x)$"). Counterexample in Lean (`convex_case_counterexample`, `passed_test_not_optimal`). Let $\xi$ be uniform on $[-1,0]$ with probability $0.7$ and on $[10,11]$ with probability $0.3$, with the constraints $\xi_1\le z$ and $\xi_2\le15-z$ and the cap $0.4$. The tail is convex near every slack that occurs, but $\bar Z$ contains $3$ and $12$ and not $7.5$. For the goal $z$ and the target $0.33$ the decision $z_0=10.9$ passes the test, and $z=0$ has a lower risk and a lower goal. The tail must also be convex between the slacks that occur. The normal case in the same sentence is right. Replace the sentence by
   > It holds for the total risk if $Z(x)$ and the goal are convex, the errors are on the right-hand side and each tail is convex on an interval that contains every slack of its constraint that occurs in $\bar Z(x)$, as for normal errors if the cap on the total risk is at most $1/2$.

   In the sentence before it (line 2247) the goal must be convex too. Replace it by
   > That case holds for the excess if $Z(x)$, the goal and the constraints are convex in $z$.
2. **Lines 2243 to 2245, target in every context.** A gain is defined by a policy, which is measurable and has a finite average. The conditions of part (a) hold context by context and give no such policy. Measurable selection closes the gap. Replace the sentence "Under a target in every context it is not optimal if ..." by
   > Under a target in every context let $z_0$ be finite and let Assumption~\ref{ass:rules}(i) hold, where atoms are allowed.
   > Then one size is not optimal if no $\kappa_x\ge0$ satisfies~\eqref{eq:testgen} on a set of contexts of positive probability in which the conditions of part (a) hold, because a better decision can be chosen measurably in these contexts.
3. **Proposition `prop:theil`, line 2306.** "Strictly decreasing" excludes exponential tails, which are equal to one to the left of their support, but line 2329 applies the proposition to them. Strictness is not needed. Replace "its tail $T$ is continuous and strictly decreasing with $T(\rho)=\varepsilon$" by "its tail $T$ is continuous with $T(\rho)=\varepsilon$", and "Let $-\log T$ be convex and differentiable at $\rho$" by "Let $-\log T$ be convex where $T>0$ and differentiable at $\rho$".
4. **No change needed.** In `thm:test`(a) the inequalities only have to be differentiable at $z_0$. In `prop:avg` neither continuity of $T$ nor $\rho>0$ is used. Policies with $\E\,h=-\infty$ are not "finite", but under Assumption `ass:rules` they cannot give a gain either (checked by hand with $z_N$ and $\kappa^\star$, not in Lean).

## Not done

Nothing on the list is open. Not in Lean are the formulas for $\omega_l$ and $u_l^{\mathrm{crit}}$ of the excess with several constraints (lines 2210 and 2213, only one normal constraint is done), the paragraph on constraints that are tight without uncertainty (lines 2261 to 2269), and the values 15.8% and 6.7% after `prop:avg`.

For `SingleLevel.lean`, which I did not edit, add `TargetsProj, TargetsSelect, TargetsLyapunov, TargetsPrice, TargetsPriceMain, TargetsPriceThm, TargetsCone, TargetsTest, TargetsTheil, TargetsTheilB, TargetsAvg, TargetsNonell, TargetsInstance, TargetsConvex, TargetsExcess`.
