import SingleLevel.MultiplyGain
import SingleLevel.Normal

/-! Elliptical data. `u = Σ^{1/2} v` with a spherical `v` that has a density. This file derives from the
law of `v` what Section 6 uses of the tail `T`, proves that `rowRisk` is the probability that a
constraint fails, and checks that normal data satisfy every condition. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*}

/-- The law of `v` is spherical, that is invariant under every linear isometry, and gives no mass to
hyperplanes, as is the case if `v` has a density (`Spherical.of_density`). -/
structure Spherical (μ : Measure (V m)) : Prop where
  rot : ∀ R : (V m) ≃ₗᵢ[ℝ] (V m), μ.map R = μ
  hyper : ∀ e : V m, e ≠ 0 → ∀ x : ℝ, μ {v | ⟪v, e⟫_ℝ = x} = 0

/-- A spherical law with a density satisfies `Spherical`. -/
lemma Spherical.of_density {μ : Measure (V m)} (hrot : ∀ R : (V m) ≃ₗᵢ[ℝ] (V m), μ.map R = μ)
    (hac : μ ≪ volume) : Spherical μ := by
  refine ⟨hrot, fun e he x => hac ?_⟩
  -- a hyperplane has volume zero, because the nonzero functional has a fiber of measure zero
  by_cases hne : ({v : V m | ⟪v, e⟫_ℝ = x}).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀ : ⟪v₀, e⟫_ℝ = x := hv₀
    have h1 : {v : V m | ⟪v, e⟫_ℝ = x} = (fun v => v + -v₀) ⁻¹' ((ℝ ∙ e)ᗮ : Submodule ℝ (V m)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left, inner_neg_left, hv₀]
      constructor <;> intro h <;> linarith
    rw [h1, measure_preimage_add_right]
    refine Measure.addHaar_submodule _ _ fun htop => he ?_
    have : e ∈ (ℝ ∙ e)ᗮ := htop ▸ Submodule.mem_top
    exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal_singleton_iff_inner_left).1 this)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]

/-- `T` is the tail of `⟪v, e⟫` for every unit vector `e`. -/
def IsTail (μ : Measure (V m)) (T : ℝ → ℝ) : Prop :=
  ∀ e : V m, ‖e‖ = 1 → ∀ x, T x = μ.real {v | x < ⟪v, e⟫_ℝ}

/-- For a spherical law the tail of `⟪v, e⟫` is the same for all unit vectors, so that of any one of
them, for instance the first entry of `v`, is a tail in the sense of `IsTail`. -/
lemma Spherical.isTail {μ : Measure (V m)} (h : Spherical μ) {e₀ : V m} (he₀ : ‖e₀‖ = 1) :
    IsTail μ fun x => μ.real {v | x < ⟪v, e₀⟫_ℝ} := by
  intro e he x
  let R := (ℝ ∙ (e₀ - e))ᗮ.reflection
  have hR : R e₀ = e := Submodule.reflection_sub (he₀.trans he.symm)
  have h1 := h.rot R
  have hmeas : MeasurableSet {v : V m | x < ⟪v, e⟫_ℝ} :=
    measurableSet_lt measurable_const (by fun_prop)
  change μ.real _ = μ.real _
  conv_rhs => rw [← h1, map_measureReal_apply R.continuous.measurable hmeas]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  rw [← hR, R.inner_map_map]

/-- What Section 6 uses of the tail of an elliptical law. -/
structure EllTail (T : ℝ → ℝ) : Prop where
  anti : Antitone T
  nonneg : ∀ x, 0 ≤ T x
  symm : ∀ x, T (-x) = 1 - T x
  cont : Continuous T
  lim : Tendsto T atTop (𝓝 0)

lemma EllTail.half {T : ℝ → ℝ} (h : EllTail T) : T 0 = 1 / 2 := by
  have := h.symm 0; rw [neg_zero] at this; linarith

/-- The tail of a spherical law has all these properties. -/
theorem Spherical.ellTail [NeZero m] {μ : Measure (V m)} [IsProbabilityMeasure μ]
    (h : Spherical μ) {T : ℝ → ℝ} (hT : IsTail μ T) : EllTail T := by
  let e : V m := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := fun h0 => by rw [h0, norm_zero] at he; norm_num at he
  let ν : Measure ℝ := μ.map fun v => ⟪v, e⟫_ℝ
  have hmeas : Measurable fun v : V m => ⟪v, e⟫_ℝ := by fun_prop
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  have hcdf : ∀ x, T x = 1 - cdf ν x := fun x => by
    rw [hT e he x, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
      ← probReal_compl_eq_one_sub (hmeas measurableSet_Iic)]
    congr 1
    ext v; simp
  have hna : ∀ x, ν {x} = 0 := fun x => by
    rw [Measure.map_apply hmeas (measurableSet_singleton x)]
    exact h.hyper e he0 x
  have hTf : T = fun x => 1 - cdf ν x := funext hcdf
  refine ⟨?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · rw [hTf]; exact fun x y hxy => sub_le_sub_left (monotone_cdf ν hxy) 1
  · rw [hT e he x]; exact measureReal_nonneg
  · have h1 : T (-x) = μ.real {v | -x < ⟪v, -e⟫_ℝ} := hT (-e) (by rw [norm_neg, he]) (-x)
    have h2 : μ.real {v | ⟪v, e⟫_ℝ < x} = μ.real {v | ⟪v, e⟫_ℝ ≤ x} := by
      refine measureReal_congr ?_
      have : ∀ᵐ v ∂μ, ⟪v, e⟫_ℝ ≠ x := measure_eq_zero_iff_ae_notMem.1 (h.hyper e he0 x)
      filter_upwards [this] with v hv
      exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hv⟩
    have h3 : {v : V m | -x < ⟪v, -e⟫_ℝ} = {v | ⟪v, e⟫_ℝ < x} := by
      ext v; simp [inner_neg_right]
    rw [h1, h3, h2, hcdf, sub_sub_cancel, cdf_eq_real,
      map_measureReal_apply hmeas measurableSet_Iic]
    rfl
  · rw [hTf]
    refine continuous_const.sub (continuous_iff_continuousAt.2 fun x => ?_)
    have h1 : Function.leftLim (cdf ν) x = cdf ν x := by
      have h2 := (cdf ν).measure_singleton x
      rw [measure_cdf, hna x] at h2
      have h3 := ENNReal.ofReal_eq_zero.1 h2.symm
      have h4 := (cdf ν).mono.leftLim_le (le_refl x)
      linarith
    exact (cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim.2
      (by rw [h1, (cdf ν).rightLim_eq])
  · rw [hTf]
    simpa using (tendsto_cdf_atTop ν).const_sub 1

variable (P : Ell n m J L)

/-- **`rowRisk` is the probability that the constraint fails.** Here
`(ā_l + A_l u)ᵀ z = ⟪ā_l, z⟫ + ⟪v, B_l z⟫` with `u = Σ^{1/2} v` and `B_l = Σ^{1/2} A_lᵀ`. -/
theorem prob_fail {μ : Measure (V m)} [IsProbabilityMeasure μ] {T : ℝ → ℝ} (hT : IsTail μ T)
    (b : L → ℝ) (l : L) (z : V n) :
    μ.real {v | b l < ⟪P.a l, z⟫_ℝ + ⟪v, P.B l z⟫_ℝ} = P.rowRisk T b l z := by
  rcases (spread_nn P l z).eq_or_lt with h0 | h0
  · have h1 : P.B l z = 0 := norm_eq_zero.1 h0.symm
    rw [Ell.rowRisk, ite_eq_left h0.symm]
    simp only [h1, inner_zero_right, add_zero]
    split_ifs with h
    · simp [not_lt.2 h]
    · simp [not_le.1 h]
  · rw [rowRisk_pos_spread P T b h0, hT ((P.spread l z)⁻¹ • P.B l z) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]; exact inv_mul_cancel₀ h0.ne')]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, inner_smul_right, Ell.slack]
    rw [inv_mul_eq_div, div_lt_div_iff_of_pos_right h0]
    constructor <;> intro h <;> linarith

/-- The number `corr` of `prop:gain` is the correlation of the two errors if `v` has covariance `I`. -/
theorem corr_eq {μ : Measure (V m)}
    (hcov : ∀ x y : V m, cov[fun v => ⟪v, x⟫_ℝ, fun v => ⟪v, y⟫_ℝ; μ] = ⟪x, y⟫_ℝ) (l : L)
    (z z₀ : V n) : cov[fun v => ⟪v, P.B l z⟫_ℝ, fun v => ⟪v, P.B l z₀⟫_ℝ; μ] /
      (√(Var[fun v => ⟪v, P.B l z⟫_ℝ; μ]) * √(Var[fun v => ⟪v, P.B l z₀⟫_ℝ; μ])) =
        corr P l z z₀ := by
  have hv : ∀ x : V m, √(Var[fun v => ⟪v, x⟫_ℝ; μ]) = ‖x‖ := fun x => by
    rw [← covariance_self (by fun_prop), hcov, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hcov, hv, hv]; rfl

/-! Normal data. -/

/-- The tail of the standard normal law. -/
noncomputable def normalTail (x : ℝ) : ℝ := 1 - Phi x

/-- A standard normal vector is spherical. -/
theorem spherical_stdGaussian : Spherical (stdGaussian (V m)) := by
  refine ⟨fun R => stdGaussian_map R, fun e he x => ?_⟩
  have hmeas : Measurable fun v : V m => ⟪v, e⟫_ℝ := by fun_prop
  have h1 : (stdGaussian (V m)).map (fun v => ⟪v, e⟫_ℝ) = gaussianReal 0 (‖e‖ ^ 2).toNNReal := by
    have h2 : (fun v : V m => ⟪v, e⟫_ℝ) = innerSL ℝ e := by
      funext v; rw [innerSL_apply_apply, real_inner_comm]
    rw [h2, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
  have h3 : (‖e‖ ^ 2).toNNReal ≠ 0 := by
    have := norm_pos_iff.2 he
    exact (Real.toNNReal_pos.2 (by positivity)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) h3
  have h4 : {v : V m | ⟪v, e⟫_ℝ = x} = (fun v : V m => ⟪v, e⟫_ℝ) ⁻¹' {x} := rfl
  rw [h4, ← Measure.map_apply hmeas (measurableSet_singleton x), h1, measure_singleton]

/-- Its tail is `1 - Φ`. -/
theorem isTail_normal : IsTail (stdGaussian (V m)) normalTail := by
  intro e he x
  have hmeas : Measurable fun v : V m => ⟪v, e⟫_ℝ := by fun_prop
  have h1 : (stdGaussian (V m)).map (fun v => ⟪v, e⟫_ℝ) = gaussianReal 0 1 := by
    have h2 : (fun v : V m => ⟪v, e⟫_ℝ) = innerSL ℝ e := by
      funext v; rw [innerSL_apply_apply, real_inner_comm]
    rw [h2, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp
  rw [normalTail, Phi, ← h1, ← probReal_compl_eq_one_sub measurableSet_Iic,
    map_measureReal_apply hmeas measurableSet_Iic.compl]
  congr 1
  ext v; simp

lemma normalTail_hasDeriv (x : ℝ) : HasDerivAt normalTail (-phi x) x := (Phi_hasDeriv x).const_sub 1

lemma normalTail_pos (x : ℝ) : 0 < normalTail x := by
  have h : StrictAnti normalTail := strictAnti_of_deriv_neg fun x => by
    rw [(normalTail_hasDeriv x).deriv]; exact neg_neg_of_pos (phi_pos x)
  have h1 : 0 ≤ normalTail (x + 1) := by
    rw [normalTail, sub_nonneg, Phi]; exact measureReal_le_one
  linarith [h (lt_add_one x)]

/-- **Normal data satisfy the conditions of Theorem 17** at every decision with positive spreads. -/
theorem good_normal {b : L → ℝ} {z₀ : V n} (h : ∀ l, 0 < P.spread l z₀) :
    Good P normalTail b z₀ :=
  ⟨h, fun _ => (normalTail_hasDeriv _).differentiableAt, fun _ => normalTail_pos _, fun _ => by
    rw [(normalTail_hasDeriv _).deriv]; exact neg_neg_of_pos (phi_pos _)⟩

/-- **The normal tail is a tail in the sense of `EllTail`.** -/
theorem ellTail_normal : EllTail normalTail :=
  (spherical_stdGaussian (m := 1)).ellTail isTail_normal

end Mult
end SL

#print axioms SL.Mult.Spherical.ellTail
#print axioms SL.Mult.prob_fail
#print axioms SL.Mult.corr_eq
#print axioms SL.Mult.good_normal
#print axioms SL.Mult.ellTail_normal
