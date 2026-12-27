import SingleLevel.GradientsTerm

/-! Lemma `lem:gradV`, the gradient of the joint violation of linear constraints. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-! ### The boundaries of two constraints meet in a set without surface measure (Step 3) -/

/-- If constraint `k` is not tight on the whole hyperplane, then it is not tight at almost every point
of it, in the form used in Step 3. -/
lemma ae_ne_zero {a a' : Z → E} {b b' : Z → ℝ} {z₀ : Z} (hd : a z₀ ≠ 0)
    (h' : (a' z₀ ≠ 0 ∧ Hyp a' b' z₀ ≠ Hyp a b z₀) ∨ (a' z₀ = 0 ∧ b' z₀ ≠ 0)) :
    ∀ᵐ v ∂((surf E).restrict (Hyp a b z₀)), lin a' b' z₀ v ≠ 0 := by
  have hmp := mp_Hyp (b := b) hd
  rw [← hmp.map_eq, (emb_Hyp _).ae_map_iff]
  rcases h' with ⟨hd', hH⟩ | ⟨h1, h2⟩
  swap
  · exact Eventually.of_forall fun w => by simp [lin, h1, h2]
  set n := nrm a z₀ with hn
  set o := off a b z₀ with ho
  -- the points where constraint `k` is tight form an affine subspace of `nᗮ`
  let A : (ℝ ∙ n)ᗮ →ᵃ[ℝ] ℝ :=
    ((innerSL ℝ (a' z₀)).toLinearMap ∘ₗ (ℝ ∙ n)ᗮ.subtype).toAffineMap
      + AffineMap.const ℝ _ (⟪a' z₀, o • n⟫_ℝ + b' z₀)
  have hA : ∀ w : (ℝ ∙ n)ᗮ, A w = lin a' b' z₀ ((w : E) + o • n) := by
    intro w
    simp only [A, lin, inner_add_right, AffineMap.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
      LinearMap.comp_apply, Submodule.subtype_apply, AffineMap.const_apply]
    simp [add_assoc]
  let s : AffineSubspace ℝ (ℝ ∙ n)ᗮ := (affineSpan ℝ {(0 : ℝ)}).comap A
  have hs : ∀ w, w ∈ s ↔ lin a' b' z₀ ((w : E) + o • n) = 0 := by
    intro w
    rw [AffineSubspace.mem_comap, ← SetLike.mem_coe, AffineSubspace.coe_affineSpan_singleton,
      mem_singleton_iff, hA]
  have hst : s ≠ ⊤ := by
    intro htop
    have hall : ∀ w : (ℝ ∙ n)ᗮ, lin a' b' z₀ ((w : E) + o • n) = 0 := fun w =>
      (hs w).1 (by rw [htop]; exact AffineSubspace.mem_top _ _ _)
    have h0 : ⟪a' z₀, o • n⟫_ℝ + b' z₀ = 0 := by simpa [lin] using hall 0
    have hperp : ∀ w : (ℝ ∙ n)ᗮ, ⟪a' z₀, (w : E)⟫_ℝ = 0 := by
      intro w
      have := hall w
      rw [lin, inner_add_right] at this; linarith
    have hmem : a' z₀ ∈ (ℝ ∙ n)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw; rw [real_inner_comm]; exact hperp ⟨w, hw⟩
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have ht0 : t ≠ 0 := by rintro rfl; exact hd' (by rw [← ht, zero_smul])
    apply hH
    rw [Hyp_eq hd]
    ext u
    simp only [Hyp, lin, mem_ofPred_eq]
    rw [← ht, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_nrm hd] at h0
    rw [← ht, inner_smul_left]
    simp only [RCLike.conj_to_real] at h0 ⊢
    constructor
    · intro h1
      have : t * ⟪n, u⟫_ℝ = t * o := by linarith
      exact mul_left_cancel₀ ht0 this
    · intro h1; rw [← hn, ← ho] at h1; rw [h1]; linarith
  have hnull := Measure.addHaar_affineSubspace (volume : Measure (ℝ ∙ n)ᗮ) s hst
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro w hw
  simp only [mem_ofPred_eq, not_not] at hw
  exact (hs w).2 hw

lemma ind_continuousAt {x : ℝ} (hx : x ≠ 0) : ContinuousAt ind x := by
  rcases lt_or_gt_of_ne hx with h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy using by simp [ind, not_lt.2 hy.le]
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [lt_mem_nhds h] with y hy using by simp [ind, hy]

/-! ### Constraints that are deterministic at `z₀` (Step 1) -/

lemma det_term {a : Z → E} {b : Z → ℝ} {z₀ : Z} (hd : a z₀ = 0) (hb0 : b z₀ ≠ 0)
    (ha : DifferentiableAt ℝ a z₀) (hb : DifferentiableAt ℝ b z₀) {φ : E → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : Integrable (fun u => (1 + ‖u‖) * φ u)) {δ : ℕ → Z}
    (hδ : ∀ k, δ k ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0)) {c : ℕ → E → ℝ} (hcm : ∀ k, Measurable (c k))
    (hc1 : ∀ k u, |c k u| ≤ 1) :
    Tendsto (fun k => ‖δ k‖⁻¹ * ∫ u, (ind (lin a b (z₀ + δ k) u) - ind (lin a b z₀ u)) * c k u * φ u)
      atTop (𝓝 0) := by
  have hτ : ∀ k, 0 < ‖δ k‖ := fun k => norm_pos_iff.2 (hδ k)
  have hτ0 : Tendsto (fun k => ‖δ k‖) atTop (𝓝 0) := by simpa using hδ0.norm
  obtain ⟨M, hM, hchange⟩ := lin_change ha hb
  have hbp : 0 < |b z₀| := abs_pos.2 hb0
  simp only [← integral_const_mul]
  rw [← integral_zero E ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => M / |b z₀| * ((1 + ‖u‖) * φ u))
    (Eventually.of_forall fun k => ?_) ?_ (hφ1.const_mul _) (Eventually.of_forall fun u => ?_)
  · exact ((((measurable_ind.comp (measurable_lin a b _)).sub
      (measurable_ind.comp (measurable_lin a b _))).mul (hcm k)).mul hφm).const_mul _
      |>.aestronglyMeasurable
  · filter_upwards [hδ0.eventually hchange] with k hk
    refine Eventually.of_forall fun u => ?_
    have hnn : 0 ≤ M / |b z₀| * ((1 + ‖u‖) * φ u) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (hφ0 u))
    by_cases hst : ind (lin a b (z₀ + δ k) u) = ind (lin a b z₀ u)
    · simpa [hst] using hnn
    · have h3 := (abs_le_of_ind_ne hst).trans (hk u)
      have h4 : lin a b z₀ u = b z₀ := by simp [lin, hd]
      rw [h4] at h3
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 (hτ k)),
        abs_of_nonneg (hφ0 u)]
      have h5 : ‖δ k‖⁻¹ ≤ M / |b z₀| * (1 + ‖u‖) := by
        rw [inv_le_iff_one_le_mul₀ (hτ k), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hbp]
        linarith
      calc _ ≤ ‖δ k‖⁻¹ * (1 * 1 * φ u) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (hτ k)).le
            exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_ind_sub_le _ _) (hc1 k u)
              (abs_nonneg _) zero_le_one) (hφ0 u)
        _ ≤ (M / |b z₀| * (1 + ‖u‖)) * φ u := by
            rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_right h5 (hφ0 u)
        _ = _ := by ring
  · refine tendsto_nhds_of_eventually_eq ?_
    have h6 : Tendsto (fun k => M * ‖δ k‖ * (1 + ‖u‖)) atTop (𝓝 0) := by
      simpa using (hτ0.const_mul M).mul_const (1 + ‖u‖)
    filter_upwards [hδ0.eventually hchange, h6.eventually (gt_mem_nhds hbp)] with k hk hk'
    have hst : ind (lin a b (z₀ + δ k) u) = ind (lin a b z₀ u) := by
      by_contra hst
      have h3 := (abs_le_of_ind_ne hst).trans (hk u)
      have h4 : lin a b z₀ u = b z₀ := by simp [lin, hd]
      rw [h4] at h3; linarith
    simp [hst]

/-! ### The gradient of a linear constraint is affine in the data -/

lemma inner_gradient_lin {a : Z → E} {b : Z → ℝ} {z₀ : Z} (ha : DifferentiableAt ℝ a z₀)
    (hb : DifferentiableAt ℝ b z₀) (u : E) (e : Z) :
    ⟪gradient (fun z => lin a b z u) z₀, e⟫_ℝ = ⟪fderiv ℝ a z₀ e, u⟫_ℝ + fderiv ℝ b z₀ e := by
  have h : HasFDerivAt (fun z => lin a b z u)
      ((innerSL ℝ u).comp (fderiv ℝ a z₀) + fderiv ℝ b z₀) z₀ := by
    have h1 := ((innerSL ℝ u).hasFDerivAt (x := a z₀)).comp z₀ ha.hasFDerivAt
    refine (h1.add hb.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [lin, real_inner_comm]
  rw [gradient, InnerProductSpace.toDual_symm_apply, h.fderiv]
  simp [real_inner_comm]

end SL.Grad
