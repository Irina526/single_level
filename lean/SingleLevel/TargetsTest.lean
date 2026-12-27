import SingleLevel.TargetsCone
import SingleLevel.TargetsPriceThm

/-! Appendix `app:targets`, Section `app:test`. Theorem `thm:test` (first-order test). -/

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace SL.Targets

section pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Condition `eq:testgen` with the multiplier `κ`, `-∇h(z₀) - κ ∇V(z₀) ∈ N`, where `N` is the regular
normal cone of `Z` at `z₀`. -/
def Test (Z : Set E) (h V : E → ℝ) (κ : ℝ) (z₀ : E) : Prop :=
  -gradient h z₀ - κ • gradient V z₀ ∈ RegNormal Z z₀

/-- A function decreases to first order along a curve. -/
lemma eventually_lt_of_curve {f : E → ℝ} {z₀ d : E} (hf : DifferentiableAt ℝ f z₀)
    (hd : ⟪gradient f z₀, d⟫_ℝ < 0) {ψ : ℝ → E} (h0 : ψ 0 = z₀) (hψ : HasDerivAt ψ d 0) :
    ∀ᶠ τ in 𝓝[>] 0, f (ψ τ) < f z₀ := by
  have h1 : HasFDerivAt f (fderiv ℝ f z₀) (ψ 0) := by rw [h0]; exact hf.hasFDerivAt
  have h2 : HasDerivAt (f ∘ ψ) (fderiv ℝ f z₀ d) 0 := h1.comp_hasDerivAt 0 hψ
  have h3 : fderiv ℝ f z₀ d < 0 := by
    rwa [gradient, InnerProductSpace.toDual_symm_apply] at hd
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (gt_mem_nhds h3)
  have h5 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  filter_upwards [h5 h4, self_mem_nhdsWithin] with τ h6 h7
  rw [slope_def_field] at h6
  have h8 : (0 : ℝ) < τ := h7
  rw [sub_zero, div_neg_iff] at h6
  simp only [Function.comp, h0] at h6
  rcases h6 with h6 | h6
  · exact absurd h8 (not_lt.2 h6.2.le)
  · linarith [h6.1]

/-- **Theorem `thm:test`(a), slack target.** If `z₀` minimizes `h` over the decisions in `Z` with
`V ≤ ε` and `V(z₀) < ε`, the test holds with `κ = 0`. The representation of `Z` by equations and
inequalities is not needed, nor differentiability of `V` beyond continuity. -/
theorem test_a_slack {Z : Set E} {h V : E → ℝ} {ε : ℝ} {z₀ : E}
    (hh : DifferentiableAt ℝ h z₀) (hV : ContinuousAt V z₀)
    (hmin : ∀ z ∈ Z, V z ≤ ε → h z₀ ≤ h z) (hlt : V z₀ < ε) : Test Z h V 0 z₀ := by
  rw [Test, zero_smul, sub_zero]
  refine neg_gradient_mem_of_isLocalMinOn hh ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV.eventually (gt_mem_nhds hlt))]
    with z h1 h2
  exact hmin z h1 h2.le

/-- **Theorem `thm:test`(a), tight target**, with the constraint qualification of the paper. Near `z₀`
the set `Z` is given by finitely many continuously differentiable inequalities `β_j ≤ 0` and equations
`χ_k = 0`, the gradients of the equations are linearly independent at `z₀`, and some direction `w`
keeps the equations to first order and strictly decreases `V` and all active inequalities. -/
theorem test_a_tight [FiniteDimensional ℝ E] {Z : Set E} {h V : E → ℝ} {ε : ℝ} {z₀ : E} {J K : Type*}
    [Finite J] [Finite K] {β : J → E → ℝ} {χ : K → E → ℝ}
    (hh : DifferentiableAt ℝ h z₀) (hV : DifferentiableAt ℝ V z₀)
    (hβ : ∀ j, ContDiffAt ℝ 1 (β j) z₀) (hχ : ∀ k, ContDiffAt ℝ 1 (χ k) z₀) (hz₀ : z₀ ∈ Z)
    (hZ : ∀ᶠ z in 𝓝 z₀, z ∈ Z ↔ (∀ j, β j z ≤ 0) ∧ ∀ k, χ k z = 0)
    (hmin : ∀ z ∈ Z, V z ≤ ε → h z₀ ≤ h z) (heq : V z₀ = ε)
    (hli : LinearIndependent ℝ fun k => gradient (χ k) z₀)
    (hcq : ∃ w : E, (∀ k, ⟪gradient (χ k) z₀, w⟫_ℝ = 0) ∧ ⟪gradient V z₀, w⟫_ℝ < 0 ∧
      ∀ j, β j z₀ = 0 → ⟪gradient (β j) z₀, w⟫_ℝ < 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ Test Z h V κ z₀ := by
  classical
  have hβd : ∀ j, DifferentiableAt ℝ (β j) z₀ := fun j => (hβ j).differentiableAt (by norm_num)
  have hχd : ∀ k, DifferentiableAt ℝ (χ k) z₀ := fun k => (hχ k).differentiableAt (by norm_num)
  obtain ⟨hβ0, hχ0⟩ := hZ.self_of_nhds.1 hz₀
  let J' := {j // β j z₀ = 0}
  have := Fintype.ofFinite J'
  let a : Option (Option J') → E := fun i => i.elim (gradient h z₀)
    fun i => i.elim (gradient V z₀) fun j => gradient (β j.1) z₀
  -- no common direction of descent
  have hno : ¬ ∃ w, (∀ i, ⟪a i, w⟫_ℝ < 0) ∧ ∀ k, ⟪gradient (χ k) z₀, w⟫_ℝ = 0 := by
    rintro ⟨d, hd, hdχ⟩
    obtain ⟨ψ, hψ0, hψ, hψχ⟩ := exists_curve
      (χ := χ) (fun k => (hχ k).hasStrictFDerivAt (hχd k).hasFDerivAt (by norm_num)) hχ0 hli hdχ
    have hψc : Tendsto ψ (𝓝[>] 0) (𝓝 z₀) := by
      have := hψ.continuousAt.tendsto
      rw [hψ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ τ in 𝓝[>] 0, ∀ j, β j (ψ τ) ≤ 0 := by
      rw [eventually_all]
      intro j
      rcases (hβ0 j).eq_or_lt with hj | hj
      · have h2 := eventually_lt_of_curve (hβd j) (hd (some (some ⟨j, hj⟩))) hψ0 hψ
        filter_upwards [h2] with τ hτ
        rw [hj] at hτ; exact hτ.le
      · filter_upwards [hψc.eventually ((hβd j).continuousAt.eventually (gt_mem_nhds hj))] with τ hτ
        exact hτ.le
    obtain ⟨τ, h2, h3, h4, h5, h6⟩ := ((h1.and ((hψχ.filter_mono nhdsWithin_le_nhds).and
      ((hψc.eventually hZ).and ((eventually_lt_of_curve hh (hd none) hψ0 hψ).and
      (eventually_lt_of_curve hV (hd (some none)) hψ0 hψ)))))).exists
    exact absurd (hmin _ (h4.2 ⟨h2, h3⟩) (h6.le.trans heq.le)) (not_le.2 h5)
  obtain ⟨m, hm0, hm1, hmem⟩ := motzkin a (fun k => gradient (χ k) z₀) hno
  rw [Fintype.sum_option, Fintype.sum_option] at hm1 hmem
  simp only [a, Option.elim] at hmem
  -- normal vectors
  have hNβ : ∀ j : J', gradient (β j.1) z₀ ∈ RegNormal Z z₀ := fun j => by
    refine gradient_mem_of_le (hβd j.1) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hZ] with z h1 h2
    rw [j.2]; exact (h2.1 h1).1 j.1
  have hNχ : ∀ x ∈ Submodule.span ℝ (range fun k => gradient (χ k) z₀),
      x ∈ RegNormal Z z₀ ∧ -x ∈ RegNormal Z z₀ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have h1 : ∀ᶠ z in 𝓝[Z] z₀, χ k z = χ k z₀ := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hZ] with z h1 h2
        rw [hχ0 k]; exact (h2.1 h1).2 k
      exact ⟨gradient_mem_of_le (hχd k) (h1.mono fun z hz => hz.le),
        neg_gradient_mem_of_isLocalMinOn (hχd k) (h1.mono fun z hz => hz.ge)⟩
    | zero => rw [neg_zero]; exact ⟨RegNormal.zero _ _, RegNormal.zero _ _⟩
    | add x y _ _ hx hy =>
      rw [neg_add]; exact ⟨RegNormal.add hx.1 hy.1, RegNormal.add hx.2 hy.2⟩
    | smul t x _ hx =>
      rcases le_total 0 t with ht | ht
      · rw [← smul_neg]; exact ⟨RegNormal.smul hx.1 ht, RegNormal.smul hx.2 ht⟩
      · have h1 : t • x = (-t) • -x := by module
        have h2 : -(t • x) = (-t) • x := by module
        rw [h2, h1]
        exact ⟨RegNormal.smul hx.2 (neg_nonneg.2 ht), RegNormal.smul hx.1 (neg_nonneg.2 ht)⟩
  -- the multiplier of the goal is positive
  have hpos : 0 < m none := by
    refine lt_of_le_of_ne (hm0 none) fun h0 => ?_
    obtain ⟨w, hwχ, hwV, hwβ⟩ := hcq
    have h1 : ∀ x ∈ Submodule.span ℝ (range fun k => gradient (χ k) z₀), ⟪x, w⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hwχ k
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul t x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    have h2 := h1 _ hmem
    rw [← h0, zero_smul, zero_add, inner_add_left, real_inner_smul_left, sum_inner] at h2
    have h3 : m (some none) * ⟪gradient V z₀, w⟫_ℝ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hm0 _) hwV.le
    have h4 : ∀ j ∈ (Finset.univ : Finset J'),
        ⟪m (some (some j)) • gradient (β j.1) z₀, w⟫_ℝ ≤ 0 := fun j _ => by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (hm0 _) (hwβ j.1 j.2).le
    have h5 := Finset.sum_nonpos h4
    have h6 : m (some none) = 0 := by
      have h7 : m (some none) * ⟪gradient V z₀, w⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 h7).resolve_right hwV.ne
    have h8 : ∀ j : J', m (some (some j)) = 0 := fun j => by
      have h9 : ∑ j : J', ⟪m (some (some j)) • gradient (β j.1) z₀, w⟫_ℝ = 0 := by linarith
      have h10 := (Finset.sum_eq_zero_iff_of_nonpos h4).1 h9 j (Finset.mem_univ j)
      rw [real_inner_smul_left] at h10
      exact (mul_eq_zero.1 h10).resolve_right (hwβ j.1 j.2).ne
    rw [← h0, h6, Finset.sum_eq_zero fun j _ => h8 j] at hm1
    norm_num at hm1
  refine ⟨m (some none) / m none, div_nonneg (hm0 _) hpos.le, ?_⟩
  have h1 : ∑ j : J', m (some (some j)) • gradient (β j.1) z₀ ∈ RegNormal Z z₀ :=
    RegNormal.sum _ fun j _ => RegNormal.smul (hNβ j) (hm0 _)
  have h2 := RegNormal.smul (RegNormal.add h1 (hNχ _ hmem).2) (inv_nonneg.2 hpos.le)
  rw [Test]
  convert h2 using 1
  have h3 : (m none)⁻¹ • m none • gradient h z₀ = gradient h z₀ := by
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [div_eq_inv_mul, mul_smul]
  conv_lhs => rw [← h3]
  module

/-- The conditions of Theorem `thm:test`(a) at `z₀` in one context. Both functions are differentiable.
If the target is tight, `Z` is given near `z₀` by finitely many continuously differentiable equations
and inequalities, and the constraint qualification holds. -/
structure CondA (Z : Set E) (h V : E → ℝ) (ε : ℝ) (z₀ : E) : Prop where
  diff_h : DifferentiableAt ℝ h z₀
  diff_V : DifferentiableAt ℝ V z₀
  tight : V z₀ = ε → ∃ (p q : ℕ) (β : Fin p → E → ℝ) (χ : Fin q → E → ℝ),
    (∀ j, ContDiffAt ℝ 1 (β j) z₀) ∧ (∀ k, ContDiffAt ℝ 1 (χ k) z₀) ∧
    (∀ᶠ z in 𝓝 z₀, z ∈ Z ↔ (∀ j, β j z ≤ 0) ∧ ∀ k, χ k z = 0) ∧
    (LinearIndependent ℝ fun k => gradient (χ k) z₀) ∧
    ∃ w : E, (∀ k, ⟪gradient (χ k) z₀, w⟫_ℝ = 0) ∧ ⟪gradient V z₀, w⟫_ℝ < 0 ∧
      ∀ j, β j z₀ = 0 → ⟪gradient (β j) z₀, w⟫_ℝ < 0

/-- **Theorem `thm:test`(a).** Both cases together. -/
theorem test_a [FiniteDimensional ℝ E] {Z : Set E} {h V : E → ℝ} {ε : ℝ} {z₀ : E}
    (C : CondA Z h V ε z₀) (hz₀ : z₀ ∈ Z) (hV : V z₀ ≤ ε)
    (hmin : ∀ z ∈ Z, V z ≤ ε → h z₀ ≤ h z) :
    ∃ κ : ℝ, 0 ≤ κ ∧ Test Z h V κ z₀ ∧ (V z₀ < ε → κ = 0) := by
  rcases hV.lt_or_eq with hlt | heq
  · exact ⟨0, le_rfl, test_a_slack C.diff_h C.diff_V.continuousAt hmin hlt, fun _ => rfl⟩
  · obtain ⟨p, q, β, χ, hβ, hχ, hZ, hli, hcq⟩ := C.tight heq
    obtain ⟨κ, hκ, h⟩ := test_a_tight C.diff_h C.diff_V hβ hχ hz₀ hZ hmin heq hli hcq
    exact ⟨κ, hκ, h, fun h' => absurd heq h'.ne⟩

/-- Differentiability of the guaranteed cost plus the weighted average cost. -/
lemma gradient_goal {t F : E → ℝ} {γ : ℝ} {z₀ : E} (ht : DifferentiableAt ℝ t z₀)
    (hF : DifferentiableAt ℝ F z₀) :
    gradient (fun z => t z + γ * F z) z₀ = gradient t z₀ + γ • gradient F z₀ := by
  have h1 : fderiv ℝ (fun z => t z + γ * F z) z₀ = fderiv ℝ t z₀ + γ • fderiv ℝ F z₀ :=
    (ht.hasFDerivAt.add (hF.hasFDerivAt.const_mul γ)).fderiv
  rw [gradient, h1, map_add, map_smul]
  rfl

/-- **Theorem `thm:test`(c), four sources.** `gwc l` stands for `∇_z ψ_l(z₀, u_l^wc, x)` and `gcr l` for
`∇_z ψ_l(z₀, u_l^crit, x)`, `F(z) = E[f(z, u, x) | x]` and `h = t + γ F`. The hypotheses are
`eq:gradV` and `eq:kktgen`. No sign of the numbers is used, and `ζ` may be any vector. -/
theorem test_c {L : Type*} [Fintype L] {t F V : E → ℝ} {γ : ℝ} {z₀ ζ : E} {ω y : L → ℝ}
    {gwc gcr : L → E} (ht : DifferentiableAt ℝ t z₀) (hF : DifferentiableAt ℝ F z₀)
    (hgradV : gradient V z₀ = ∑ l, ω l • gcr l)
    (hkkt : -gradient t z₀ = ∑ l, y l • gwc l + ζ) (κ κx : ℝ) :
    -gradient (fun z => t z + γ * F z) z₀ - κ • gradient V z₀ =
      ζ + (-(γ • gradient F z₀) + ∑ l, (y l - κx * ω l) • gwc l +
        (κx - κ) • ∑ l, ω l • gwc l + κ • ∑ l, ω l • (gwc l - gcr l)) := by
  have h1 : ∑ l, (y l - κx * ω l) • gwc l = ∑ l, y l • gwc l - κx • ∑ l, ω l • gwc l := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sub_smul, mul_smul]
  have h2 : ∑ l, ω l • (gwc l - gcr l) = ∑ l, ω l • gwc l - ∑ l, ω l • gcr l := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => smul_sub _ _ _
  rw [gradient_goal ht hF, h1, h2, hgradV, neg_add, hkkt]
  module

end pointwise

namespace Ctx
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Ctx Ω (EuclideanSpace ℝ (Fin n))}
  {μ : Measure Ω} {ε : ℝ} {z₀ : Ω → EuclideanSpace ℝ (Fin n)}

lemma gradient_lag {κ : ℝ} {x : Ω} {z : EuclideanSpace ℝ (Fin n)}
    (hh : DifferentiableAt ℝ (P.h x) z) (hV : DifferentiableAt ℝ (P.V x) z) :
    DifferentiableAt ℝ (P.lag κ x) z ∧
      -gradient (P.lag κ x) z = -gradient (P.h x) z - κ • gradient (P.V x) z := by
  refine ⟨hh.add (hV.const_mul κ), ?_⟩
  have h1 : gradient (P.lag κ x) z = _ := gradient_goal (γ := κ) hh hV
  rw [h1]; module

/-- **Theorem `thm:test`(b), necessity.** Under Assumption `ass:rules`, if `z₀` is optimal, one number
`κ ≥ 0` passes the test in almost every context in which `h_x` and `V_x` are differentiable at `z₀(x)`
and the cap is not reached. -/
theorem test_b [IsProbabilityMeasure μ] (R : P.Rules μ ε z₀) (hopt : P.Optimal μ ε z₀) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᵐ x ∂μ, DifferentiableAt ℝ (P.h x) (z₀ x) →
      DifferentiableAt ℝ (P.V x) (z₀ x) → P.V x (z₀ x) < P.vbar →
      Test (P.Z x) (P.h x) (P.V x) κ (z₀ x) := by
  obtain ⟨κ, hκ, h⟩ := (price_optimal_iff R).1 hopt
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h] with x hx hh hV hcap
  obtain ⟨h1, h2⟩ := gradient_lag (κ := κ) hh hV
  rw [Test, ← h2]
  refine neg_gradient_mem_of_isLocalMinOn h1 ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hV.continuousAt.eventually (gt_mem_nhds hcap))] with z h3 h4
  exact hx z ⟨h3, h4.le⟩

/-- **Theorem `thm:test`(b), sufficiency.** If `Z̄(x)` is convex, `h_x + κ V_x` is convex on it, both
functions are differentiable at `z₀(x)` and the test holds with one `κ ≥ 0` in almost every context,
then `z₀` is optimal. Of Assumption `ass:rules` only part (iv) is used. -/
theorem test_b_convex (h₀ : P.FinPol μ z₀) (hε : P.EV μ z₀ = ε) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ᵐ x ∂μ, ConvexOn ℝ (P.Zb x) (P.lag κ x) ∧ DifferentiableAt ℝ (P.h x) (z₀ x) ∧
      DifferentiableAt ℝ (P.V x) (z₀ x) ∧ Test (P.Z x) (P.h x) (P.V x) κ (z₀ x)) :
    P.Optimal μ ε z₀ := by
  refine optimal_of_multiplier h₀ hε hκ ?_
  filter_upwards [h] with x ⟨hc, hh, hV, ht⟩
  obtain ⟨h1, h2⟩ := gradient_lag (κ := κ) hh hV
  rw [Test, ← h2] at ht
  exact isMinOn_of_neg_gradient_mem (h₀.mem x) hc h1 (RegNormal.anti (show P.Zb x ⊆ P.Z x from fun z hz => hz.1) _ ht)

/-- **A failed test proves a gain, average target.** If no single `κ ≥ 0` passes the test in almost
every context in which both functions are differentiable and the cap is not reached, some finite
policy that meets the target has a lower average goal. -/
theorem gain_of_failed_test_avg [IsProbabilityMeasure μ] (R : P.Rules μ ε z₀)
    (hfail : ∀ κ : ℝ, 0 ≤ κ → ¬ ∀ᵐ x ∂μ, DifferentiableAt ℝ (P.h x) (z₀ x) →
      DifferentiableAt ℝ (P.V x) (z₀ x) → P.V x (z₀ x) < P.vbar →
      Test (P.Z x) (P.h x) (P.V x) κ (z₀ x)) :
    ∃ z, P.FinPol μ z ∧ P.EV μ z ≤ ε ∧ P.Eh μ z < P.Eh μ z₀ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨κ, hκ, h⟩ := test_b R hcon
  exact hfail κ hκ h

/-- **From policies to contexts, target in every context.** Let the cap be the target, so that a policy
is a measurable `z(x) ∈ Z(x)` with `V_x(z(x)) ≤ ε`. If `z₀` has the lowest average goal of all finite
policies, `z₀(x)` minimizes `h_x` over the decisions in `Z(x)` with `V_x(z) ≤ ε` in almost every
context. This is what links part (a) to a gain as defined in the paper. It uses the measurable
selection theorem and the measurability conditions of Assumption `ass:rules`(i), but not that the
contexts have no atoms. -/
theorem ae_min_of_optimal_every [IsProbabilityMeasure μ] (R : P.Regular μ z₀)
    (hopt : ∀ z, P.FinPol μ z → P.Eh μ z₀ ≤ P.Eh μ z) :
    ∀ᵐ x ∂μ, ∀ z ∈ P.Z x, P.V x z ≤ P.vbar → P.h x (z₀ x) ≤ P.h x z := by
  have h1 := R.lintegral_gap_le le_rfl (a := P.Eh μ z₀) fun z hz => by
    rw [hz.integral_lag, zero_mul, add_zero]; exact hopt z hz
  rw [R.base.integral_lag, zero_mul, add_zero, sub_self, ENNReal.ofReal_zero,
    nonpos_iff_eq_zero, lintegral_eq_zero_iff (R.gap_meas 0)] at h1
  filter_upwards [h1] with x hx z hz hV
  have h2 := gap_eq_zero_iff.1 hx z ⟨hz, hV⟩
  simpa [lag] using h2

/-- **A failed test proves a gain, target in every context.** The cap is the target `ε`. If the
contexts in which the conditions of part (a) hold and no `κ ≥ 0` passes the test are not a null set,
some finite policy with `V_x(z(x)) ≤ ε` in every context has a lower average goal. -/
theorem gain_of_failed_test_every [IsProbabilityMeasure μ] (R : P.Regular μ z₀)
    (hfail : ¬ ∀ᵐ x ∂μ, ¬ (CondA (P.Z x) (P.h x) (P.V x) P.vbar (z₀ x) ∧
      ∀ κ : ℝ, 0 ≤ κ → ¬ Test (P.Z x) (P.h x) (P.V x) κ (z₀ x))) :
    ∃ z, P.FinPol μ z ∧ P.Eh μ z < P.Eh μ z₀ := by
  by_contra hcon
  push Not at hcon
  refine hfail ?_
  filter_upwards [ae_min_of_optimal_every R hcon] with x hx
  rintro ⟨hC, hno⟩
  obtain ⟨κ, hκ, h, -⟩ := test_a hC (R.base.mem x).1 (R.base.mem x).2 hx
  exact hno κ hκ h

end Ctx
end SL.Targets

#print axioms SL.Targets.test_a
#print axioms SL.Targets.Ctx.gain_of_failed_test_every

#print axioms SL.Targets.test_a_slack
#print axioms SL.Targets.test_a_tight
#print axioms SL.Targets.test_c
#print axioms SL.Targets.Ctx.test_b
#print axioms SL.Targets.Ctx.test_b_convex
#print axioms SL.Targets.Ctx.gain_of_failed_test_avg
#print axioms SL.Targets.Ctx.ae_min_of_optimal_every
