# Lean report, Sections 3, 4 and 6 (`sec4and6`, 26 December 2026)

**Every statement on the list is proved. No printed statement on it is false.** One passage needs its conditions spelled out (item 1 below). No `sorry`. Final check after the restart: all 13 files build as saved, and `#print axioms` shows only the three standard axioms for all 58 theorems named here. No name clashes with the files of the others built so far. Numbers are those of `v4.pdf`.

## What is proved

| Paper | Lean name | File | Assumed, not proved | Different from the printed text |
|---|---|---|---|---|
| Lemma 16 `lem:failed`, all claims | `Mult.failed_test` | MultiplyFailed | nothing | Of the elliptical law only `T ≥ 0` and `T` nonincreasing are used |
| Remarks after Lemma 16 (when the risk can still be reduced) | `Mult.can_reduce_of_zero_mem`, `can_reduce_of_mean_direction` | MultiplyFailed | nothing | Any tail with `T' < 0`, not only normal data |
| Theorem 17 `thm:shares`, identity, (a), (b), unique prices | `Mult.shares_identity`, `shares_pass`, `shares_iff`, `dual_unique` | MultiplyShares | nothing, all gradients are computed (MultiplyBasics) | Identity for every real `κ` |
| Corollary 18 `cor:equal` | `Mult.equal_iff` | MultiplyShares | nothing | none |
| Proposition 36 `prop:slackrows` | `Mult.slack_rows` | MultiplyShares | nothing | none |
| Proposition 21 `prop:gain`, identity and inequality | `Mult.gain_eq`, `gain_le`, `corr_eq` | MultiplyGain, MultiplyLaw | nothing | Uses only `eq:kktrobust`, not that `z₀` is optimal |
| Theorem 23 `thm:decide` (a), (b), (c) | `Mult.decide_a`, `decide_a_shares`, `decide_b`, `decide_c` | MultiplyGain | nothing | (a) without `P < 1/2`, (b) without `s ≥ 0`, which follows |
| Proposition 35 `prop:reduction`, all claims | `Mult.reduction_iff`, `reduction_inf`, `reduction_finite` | MultiplyReduction | nothing | `A_lᵀz = 0` is written `Σ^{1/2}A_lᵀz = 0` |
| Elliptical law gives `T`, and `T(s_l(z))` is the failure probability | `Mult.Spherical.ellTail`, `prob_fail` | MultiplyLaw | nothing | |
| Proposition 5 `prop:one` | `one_constraint`, `one_constraint_opt`, `one_constraint_elliptical` | LossOne | nothing | Continuity of `T` is not needed |
| Lemma 9, Theorem 10 (a), (b), (c) `thm:cost` | `Loss.saving`, `loss_le`, `split_saves`, `split_greatest`, `lighter_saves` | Loss | nothing | (a) for exponential or heavier tails on the intervals. (c) also for tails with bounded support. `C` may be `+∞` |
| Theorem 10(d), both directions, any vector of prices | `Loss.one_size_best_iff_price`, for the linear program `Prob.one_size_best_lp` | LossBest, LossLP | nothing. Convexity of `C` is proved (`Prob.convex_epi`) | none |
| "One size is optimal exactly when …" for fixed positive prices | `Loss.one_size_best_iff_fixed` | LossBest | nothing | "Fixed" means fixed near `s₀` |
| Section 4.1, `C(s₀) = C(ρ1)`, `g_l = y_l σ_l` is a price, prices fixed if each constraint has its own variable | `Prob.robust_slack`, `DualOpt.isPrice`, `fixed_prices` | LossLP, LossOne | nothing | none |
| Interval for constraints with slack | `Loss.slack_diff`, `slack_interval` | LossEqual | nothing | Conditions added, item 1 |
| Corollary 11 `cor:entropy` | `Loss.entropy_formula`, `entropy_greatest`, `entropy_least` | LossEqual | nothing | none |
| Proposition 29 `prop:k1` (a), (b) | `Prob.k1_cone`, `k1_open`, `gradient_viol` | LossK1, LossK1b | `NiceLaw` (Prekopa), proved for independent normal errors in `Normal.lean` | (a) needs no calibrated pair. (b) needs no point with `V < ε` |

**Encoding of prices.** `IsPrice C s₀ g` is `eq:subgrad` with `g ≥ 0` for all `s ∈ R^L`, with `C` in the extended reals. "Zero or `q = π`" is the printed condition.
**The hypotheses can be satisfied.** Normal data meet the conditions of Theorem 17 (`good_normal`, `ellTail_normal`). Constant spreads with a normal tail have convex risks at every level below 1/2 (`convexRisks_of_const_spread`, `normalTail_convexOn`). Normal and exponential tails meet Section 4.1 (`tails_normal`, `normalTail_logConcave`, `tails_exp`). The domain in "convex at level P" is a convex set by itself (`convex_DP`). There is no worked instance in Lean for `eq:kktrobust` together with the independence condition of Theorem 17(b), nor for the conditions of Proposition 29.

## Gaps and suggested changes

1. **Section 4.2, constraints with slack. The conditions are missing.** The lower end needs a vector that lies in the intervals and at which prices are fixed. The vector `s⋆` of `eq:split` does not exist there, because `log 0` appears. Replace "For exponential tails and fixed prices the loss then lies between … and …, and the two differ by …" by
   > Let $\tilde s_l=s_{0,l}-\lambda_l^{-1}\log(q_l/\tilde\pi_l)$ on the constraints with a positive price and $\tilde s_l=s_{0,l}$ on the others.
   > If the tails are exponential on intervals that contain $s_{0,l}$ and $\tilde s_l$ and prices are fixed at $\tilde s$, this vector has total risk $P$ and saves $W\,\KL(q\,\|\,\tilde\pi)$.
   > The loss then lies between $W\,\KL(q\,\|\,\tilde\pi)$ and $W\,\KL(q\,\|\,\pi)$, and the two differ by $W\log(P/P_+)$.
2. **Proposition 5 and Table 1.** The proposition asks for $\sigma(z)>0$, but Table 1 claims the result for elliptical data without this condition. It is true. Add after the proof
   > For elliptical data that multiply the decision the statement also holds where the spread vanishes, because the constraint then fails with probability zero or one and $\varepsilon<1$.
3. **Lemma 16 has a shorter proof without the lemma of Farkas**, and it holds for every convex $Z$ (optional). Replace the first paragraph of the proof by
   > Let $v=\nabla\risk(z_0)$ and suppose that no $z\in Z$ has $c^\top(z-z_0)<0$ and $v^\top(z-z_0)<0$.
   > The pairs $(c^\top(z-z_0),v^\top(z-z_0))$ with $z\in Z$ form a convex set in the plane, and some pair has a negative second entry because $-v\notin N_Z(z_0)$.
   > A line through the origin therefore gives $\kappa\ge0$ with $(c+\kappa v)^\top(z-z_0)\ge0$ for all $z\in Z$, so $z_0$ passes the test, a contradiction.
   > A small step from $z_0$ toward a point $z\in Z$ with both products negative gives $z'$, which can be taken so close to $z_0$ that its spreads are positive.
4. **Conditions that are not used**, no change needed. Continuity of $T$ in Proposition 5, $P<1/2$ in Theorem 23(a), $s\ge0$ in Theorem 23(b), normal data in the remark after Lemma 16 ($T'<0$ is enough).
5. **"$C$ finite near $s_0$" in Theorem 10(d) must stay** (checked by hand, not in Lean). Minimize $z$ subject to $z+\xi_1\le b_1$ and $-z+\xi_2\le b_2$ with $\rho=(b_1+b_2)/2$ and equal, strictly convex tails. One size is then the only admissible vector, but all prices are $(k,1+k)$, so none is zero or has $q=\pi$. The proof uses the condition only for one point $s_0+\tau\ones$ with $\tau>0$.

## Not done

Nothing on the list is open. Not on the list and not checked are Theorem 41 (a) and (c) (part (b) is `ConvexRisks.convex_target`), Propositions 37 to 39, Theorem 40 and all numbers in the examples. "Prices are fixed locally whenever the optimal basis does not change" is not formalized.

**For `SingleLevel.lean`**, which I did not edit, add `MultiplyBasics, MultiplyFailed, MultiplyShares, MultiplyGain, MultiplyLaw, MultiplyReduction, Loss, LossBest, LossLP, LossEqual, LossOne, LossK1, LossK1b`. `Ell.lean` needs no correction. `NiceTail` is not used in these files.
