# Machine-checked proofs (Lean 4, Mathlib)

State of 27 December 2026. Lean checks every step of a proof. It does not check that a statement says what we mean, so **a person should compare the statements below with the paper**. That is much less work than checking the proofs. Numbers are those of [../paper/main.tex](../paper/main.tex).

There is no `sorry`. The audit at the end of this file goes through every theorem in this folder (3,278 on 27 December, helper lemmas included) and finds only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

"Assumed" lists hypotheses that the paper does not state as assumptions of the theorem.

| Paper | Lean name (namespace `SL`) | File | Assumed |
|---|---|---|---|
| Proposition 5 | `one_constraint`, `one_constraint_opt`, `one_constraint_elliptical` | LossOne | nothing |
| Theorem 6(a) | `one_size_suboptimal`, `one_size_suboptimal_rank` | Theorem2Prob | `NiceLaw` |
| Theorem 6(b) | `one_size_suboptimal_ae_rhs` | Theorem2Main | `NiceLaw`, strict growth |
| Theorem 6(c) | `fixed_set_suboptimal` | Theorem2Main | `NiceLaw` |
| Theorem 6(d) | `no_tight_limit` | Theorem2C | nothing |
| Theorem 6(a), (b), independent normal errors | `one_size_suboptimal_normal`, `one_size_suboptimal_ae_rhs_normal` | Normal | **nothing** |
| Lemma 25 (i) to (iv), Lemma 27, Lemma 28, Lemma 29 | `IsSol.inner_nonneg`, `IsSol.mem_span`, `IsSol.transfer`, `exists_isSol`, `Prob.exists_better`, `Prob.beaten_of_better`, `Prob.size_or_tight` | Polyhedron, Theorem2, Theorem2Prob, Theorem2Main | nothing |
| Proposition 30 | `Prob.k1_cone`, `Prob.k1_open`, `Prob.gradient_viol` | LossK1, LossK1b | `NiceLaw` |
| Section 4.1, dual solutions are prices | `Prob.DualOpt.isPrice`, `Prob.robust_slack`, `Prob.fixed_prices` | LossLP, LossOne | nothing |
| Lemma 9, Theorem 10(a), (b), (c) | `Loss.saving`, `Loss.loss_le`, `Loss.split_saves`, `Loss.split_greatest`, `Loss.lighter_saves` | Loss | nothing |
| Theorem 10(d) | `Loss.one_size_best_iff_price`, for the linear program `Prob.one_size_best_lp` | LossBest, LossLP | nothing |
| Constraints with slack, Corollary 11 | `Loss.slack_interval`, `Loss.entropy_formula`, `Loss.entropy_greatest`, `Loss.entropy_least` | LossEqual | nothing |
| Theorem 13 | `Loss.contexts_average`, `Loss.contexts_every` | JointContexts | nothing |
| Theorem 14(a), (b) | `Loss.drift_saving`, `Prob.partial_move_lp` | JointContexts | nothing |
| Proposition 32 | `Loss.move_bounds` | JointContexts | nothing |
| Lemma 33, Lemma 34 | `omegaFn_*`, `beta_log_gap`, `beta_upper_tail`, `beta_lower_tail`, `beta_mean_above_two` | DataUpperOmega, BetaFacts | nothing |
| Theorem 15(a) | `learned_risk`, `learned_loss`, `learned_loss_majorant` | DataUpperLoss | nothing. The second needs errors with means, the third does not |
| Theorem 15(b), bound | `DL.thm_data_b` | DataLowerTheorem | nothing |
| Theorem 15(b), limit | `DL.limsup_delta`, `DL.delta_limit` | DataLowerLimsup | nothing |
| Proposition 35(a), (b), (c) | `oneSize_lower`, `oneSize_learned`, `learned_lower` | DataUpperOneSize, DataUpperSizeB | in (a), that the size has a mean |
| Section 5.2, "sure to pay" | `learned_beats_size` | DataUpperSizeB | errors have means |
| Section 5.2, no necessary condition for the unchanged split | `plain_split_unbounded` | DataUpperCounter | nothing |
| Lemma 16 | `Mult.failed_test` | MultiplyFailed | nothing |
| Theorem 17, Corollary 18, Proposition 37 | `Mult.shares_identity`, `Mult.shares_pass`, `Mult.shares_iff`, `Mult.dual_unique`, `Mult.equal_iff`, `Mult.slack_rows` | MultiplyShares | nothing |
| Theorem 19(a), (b), (c) | `Ell.generic_certain`, `Ell.generic_certain_shares`, `Ell.generic_uncertain`, `Ell.generic_given_rhs` | GenericA, GenericShares, GenericB, GenericC | nothing |
| Corollary 20 | `Ell.one_size_suboptimal`, `Ell.one_size_suboptimal_normal`, `Ell.one_size_suboptimal_uncertain` | GenericCor, GenericNormal, GenericCorB | `NiceTail`, proved for normal data |
| Proposition 21 | `Mult.gain_eq`, `Mult.gain_le` | MultiplyGain | nothing |
| Theorem 23(a), (b), (c) | `Mult.decide_a`, `Mult.decide_b`, `Mult.decide_c` | MultiplyGain | nothing |
| Theorem 24(a), (b) and Proposition 58, all in one statement | `Learn.Setup.Assumption1.theorem1abc` | LearnTrainOther | nothing. The cost of the learned set has to be a random variable, as the paper says |
| Theorem 24(c), and the form of `Γ'` for uncorrelated constraints | `Learn.Setup.Assumption1.theorem1d_rv`, for normal data `...theorem1d_normal` | LearnTrainOrder | nothing |
| Section 6.6, exponential tails, the second number in (17) with `ε` | `Learn.Setup.Assumption1.corollary2`, `...exists_chi` | LearnSplitCor | nothing |
| The assumptions of Theorem 24 can hold | `Learn.instN_ok`, `Learn.instN_limit`, `Learn.instE_ok` | LearnSplitInstLaw | nothing. In this example `Γ' = 0`, so no example with a strict gap is in Lean |
| Proposition 36 | `Mult.reduction_iff`, `Mult.reduction_inf`, `Mult.reduction_finite` | MultiplyReduction | nothing |
| The failure probability is `T(s_l(z))` | `Mult.prob_fail`, `Mult.Spherical.ellTail` | MultiplyLaw | nothing |
| Proposition 38 | `Mult.hess_formula`, `Mult.hess_cond` | ConvexHess, ConvexCond | nothing |
| Proposition 39, Proposition 40 | `Mult.mean_only`, `Mult.portfolio_iff`, `Mult.portfolio_convex` | ConvexMean, ConvexPortfolio | nothing |
| Theorem 41 | `Mult.threshold_a`, `Mult.threshold_b`, `Mult.threshold_sharp` | ConvexThreshold | nothing |
| Theorem 42 | `Mult.convexrisk_a`, `Mult.convexrisk_a_anti`, `Mult.convexrisk_b`, `Mult.convexrisk_c` | ConvexRisk | nothing |
| Example 43 | `Mult.shutdown_every_level` | ConvexShutdownB | nothing |
| Theorem 44 | `Targets.Ctx.price`, `Targets.Ctx.price_optimal_iff`, `Targets.Ctx.price_le` | TargetsPriceThm | nothing. The theorems of Lyapunov and on measurable selection are proved too |
| Theorem 45(a), (b), (c), a failed test proves a gain | `Targets.test_a`, `Targets.Ctx.test_b`, `Targets.Ctx.test_b_convex`, `Targets.test_c`, `Targets.Ctx.gain_of_failed_test_avg`, `Targets.Ctx.gain_of_failed_test_every` | TargetsTest | nothing |
| Proposition 46, Proposition 47 | `Targets.theil`, `Targets.theil_exp_greatest`, `Targets.avg_best`, `Targets.avg_gain_iff` | TargetsTheil, TargetsTheilB, TargetsAvg | nothing |
| Example 48, Remark 49, Lemma 51 | `Targets.Nonell.*`, `Targets.excess_fails`, `Targets.news` | TargetsNonell, TargetsExcess, TargetsAvg | nothing. Remark 49 for one normal constraint |
| Lemma 50 | `Grad.gradV` | GradientsVMain | nothing |
| Proposition 52(a), (b), (c) | `Ell.hasGradientAt_jointV`, `Ell.joint_shares_identity`, `Ell.joint_protection`, `Ell.joint_test_fails`, `Ell.joint_better` | JointA, JointB, JointC | nothing. The derivative of the normal distribution function in a correlation is proved too |
| Appendix E.1, the set built from the best decision | `Ell.ustar_optimal`, `Ell.ustar_prob`, `Ell.ustar_exists` | JointB | nothing |
| Lemma 54 | `Grad.gradNL`, `Grad.gradNL_crit` | GradientsNL | nothing |
| Theorem 55, Example 56 | `Grad.oneNL`, `Grad.oneNL_crit`, `Grad.one_size_not_optimal` | GradientsOneNL, GradientsOneNLEx, GradientsExampleV | nothing |
| Proposition 57(a), (b) | `Grad.reduce_a`, `Grad.reduce_b` | GradientsReduce | nothing |
| Training on cost equals a price-weighted regression at fixed prices ([../research_group/trained](../research_group/trained)) | `training_eq_regression` | Training | fixed prices that sum to one, equal spreads |

**Two assumptions on laws.** `NiceLaw` says that the joint distribution function is positive, log-concave and differentiable. This is Lemma 26. Log-concavity is Prékopa's theorem, which Mathlib does not have, and the rest is a short argument in the paper that is not in Lean either. `Independent.lean` and `Normal.lean` prove all of it for independent normal errors. **For dependent errors Theorem 6 and Proposition 30 therefore still rest on Lemma 26.** `NiceTail` collects what Corollary 20 asks of the tail and the inequality of Chebyshev, and `niceTail_normal` and `niceTail_of_law` (GenericNormal) prove it.

Some older theorems (`kl_chain`, `saving_eq`, `partial_move`, `moving_prices`, `one_size_best`) are weaker forms and are kept because other files use them.

The reports with every difference between a Lean statement and the printed one are in [../research_group/lean_20261226](../research_group/lean_20261226), and for Theorem 24 in `lean_split.md` and `lean_trained.md` in [../research_group/learnmult_theorem](../research_group/learnmult_theorem). The comments in the `Learn*` files use the numbers of the working note there. Its Theorem 1(a), (b), (c), (d) are Proposition 58(a), Proposition 58(b), Proposition 58(d) and Theorem 24(c), and existence is Proposition 58(c).

**For new files.** Do not build a long chain of imports on `LearnTrainOther`. The trace files of Lake roughly double with each level.

## What is not proved in Lean

| Statement | State |
|---|---|
| Lemma 26 for dependent errors | log-concavity is Prékopa's theorem, a standard result. The bound on the density and the derivative are proved in the paper only |
| The formula for the excess with several constraints, constraints that are tight without uncertainty (Appendix F.2) | not tried |
| Example 12, Example 8, Example 22, Example 7, Example 31, Example 53, the largest gains reported after Proposition 57, all random problems | numerical, not proved |
| The first bound in the display before "Rate" in Appendix I (a maximal inequality from van der Vaart 1998) and the equicontinuity of the counts | cited in the paper. Lean proves weaker forms that are enough for the theorem, so the theorem does not rest on the citations |
| Example 59 (dependent constraints, training is better) | numerical integration and simulation, `../research_group/learnmult_theorem/dependent_example.py` |
| The loss of one size to second order and its link to the divergence, repeated steps, shrinking after training (Section 6.6, Appendix I.2) | not tried |
| Numbers in examples and after theorems | recomputed, not proved |
| Partial moves (Section 5.2), a split that is linear in features, shrinkage and limits (Appendix D) | not tried |

## Build

```
export PATH=$HOME/.elan/bin:$PATH
export MATHLIB_CACHE_DIR=/scratch/gpfs/BSTELLATO/iywang/.mathlib_cache
cd single_level/lean
lake exe cache get     # once, downloads Mathlib
lake build 2>&1 | grep -v "module system"
lake env lean audit/Axioms.lean 2>&1 | grep -v "module system"
```

The `grep` hides one long style warning that is repeated for every file. The last line prints the number of theorems and every theorem that uses another axiom. Lean 4.37.0, Mathlib 4.37.0. `.lake/` is large and not tracked.
