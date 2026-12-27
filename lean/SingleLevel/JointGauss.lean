import SingleLevel.JointExp

/-! The distribution function `F w t = P(⟪w_k, v⟫ ≤ t_k for all k)` of a standard normal vector `v` is
smooth in `(w, t)` where the vectors `w_k` are linearly independent. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ}

/-- The unnormalized normal density. -/
noncomputable def bell (x : Rn m) : ℝ := Real.exp (-(‖x‖ ^ 2 / 2))

lemma continuous_bell : Continuous (bell (m := m)) := by unfold bell; fun_prop

lemma bell_pos (x : Rn m) : 0 < bell x := Real.exp_pos _

lemma integrable_quad {a : ℝ} (ha : 0 < a) : Integrable fun x : Rn m => Real.exp (-(a * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rn m) (b := (a : ℂ))
    (by simpa using ha) 0 0).norm
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp]
  norm_cast
  simp

lemma integrable_bell : Integrable (bell (m := m)) := by
  have := integrable_quad (m := m) (a := 1 / 2) (by norm_num)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [bell]; ring_nf

/-- The normalizing constant. -/
noncomputable def cst (m : ℕ) : ℝ := (∫ x : Rn m, bell x)⁻¹

lemma integral_bell_pos : 0 < ∫ x : Rn m, bell x :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) continuous_bell integrable_bell
    (fun x => (bell_pos x).le) (bell_pos 0).ne'

lemma cst_pos : 0 < cst m := inv_pos.2 integral_bell_pos

/-- The density of the standard normal law. -/
lemma std_eq : stdGaussian (Rn m) = volume.withDensity fun x => ENNReal.ofReal (cst m * bell x) := by
  have hint : Integrable fun x : Rn m => cst m * bell x := integrable_bell.const_mul _
  have hnn : ∀ x : Rn m, 0 ≤ cst m * bell x := fun x => (mul_pos cst_pos (bell_pos x)).le
  have hfin : IsFiniteMeasure (volume.withDensity fun x : Rn m => ENNReal.ofReal (cst m * bell x)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (by have := continuous_bell (m := m); fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hb : 0 < ((1 / 2 : ℂ)).re := by norm_num
  have h0 := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Rn m) hb
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Rn m) hb Complex.I t
  have h2 : ((∫ x : Rn m, bell x : ℝ) : ℂ) = ∫ v : Rn m, Complex.exp (-(1 / 2) * ‖v‖ ^ 2) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [bell]; push_cast; ring_nf
  have h3 : ∀ x : Rn m, (ENNReal.ofReal (cst m * bell x)).toReal • Complex.exp (⟪x, t⟫_ℝ * Complex.I) =
      (cst m : ℂ) * Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫_ℝ) := by
    intro x
    rw [ENNReal.toReal_ofReal (hnn x), Complex.real_smul, Complex.exp_add, real_inner_comm t x]
    simp only [bell]; push_cast; ring_nf
  simp_rw [h3]
  rw [integral_const_mul, h1, ← h0, ← h2, cst]
  have h4 : ((∫ x : Rn m, bell x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast integral_bell_pos.ne'
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ h4, one_mul]
  congr 1
  rw [Complex.I_sq]; ring

lemma real_eq {S : Set (Rn m)} (hS : MeasurableSet S) :
    (stdGaussian (Rn m)).real S = cst m * ∫ x in S, bell x := by
  rw [std_eq, measureReal_def, withDensity_apply _ hS, ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (mul_pos cst_pos (bell_pos x)).le)
      (by have := continuous_bell (m := m); fun_prop)]

/-- An open nonempty set has positive probability. -/
lemma real_pos_of_isOpen {S : Set (Rn m)} (hS : IsOpen S) (hne : S.Nonempty) :
    0 < (stdGaussian (Rn m)).real S := by
  rw [real_eq hS.measurableSet]
  refine mul_pos cst_pos ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (bell_pos x).le)
    integrable_bell.integrableOn]
  have : Function.support (bell (m := m)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (bell_pos x).ne'
  rw [this, Set.univ_inter]
  exact hS.measure_pos _ hne

/-! ### The quadratic exponential family -/

/-- The parameters, a linear map `A` and a vector `η`. -/
abbrev Par (m : ℕ) : Type := ((Rn m) →L[ℝ] (Rn m)) × (Rn m)

/-- The statistic `-⟪x, A x⟫/2 - ⟪x, η⟫`. -/
noncomputable def stat (x : Rn m) : Par m →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • ((innerSL ℝ x).comp ((ContinuousLinearMap.apply ℝ (Rn m) x).comp
    (ContinuousLinearMap.fst ℝ _ _))) - (innerSL ℝ x).comp (ContinuousLinearMap.snd ℝ _ _)

lemma stat_apply (x : Rn m) (A : (Rn m) →L[ℝ] (Rn m)) (η : Rn m) :
    stat x (A, η) = -(1 / 2) * ⟪x, A x⟫_ℝ - ⟪x, η⟫_ℝ := by simp [stat]

lemma norm_stat_le (x : Rn m) : ‖stat x‖ ≤ ‖x‖ ^ 2 + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  obtain ⟨A, η⟩ := p
  rw [stat_apply, Real.norm_eq_abs]
  have h1 : |⟪x, A x⟫_ℝ| ≤ ‖x‖ ^ 2 * ‖(A, η)‖ := by
    calc |⟪x, A x⟫_ℝ| ≤ ‖x‖ * ‖A x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
      _ = ‖x‖ ^ 2 * ‖A‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have h2 : |⟪x, η⟫_ℝ| ≤ ‖x‖ * ‖(A, η)‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact le_max_right _ _)
  have h3 : 2 * ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have h4 := norm_nonneg ((A, η) : Par m)
  have h5 := abs_sub (-(1 / 2) * ⟪x, A x⟫_ℝ) ⟪x, η⟫_ℝ
  have h6 : |-(1 / 2) * ⟪x, A x⟫_ℝ| = 1 / 2 * |⟪x, A x⟫_ℝ| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]

set_option synthInstance.maxHeartbeats 400000 in
lemma continuous_stat : Continuous (stat (m := m)) := by
  refine continuous_clm_apply.2 fun p => ?_
  obtain ⟨A, η⟩ := p
  simp only [stat_apply]
  fun_prop

/-- At the identity the exponential family is integrable, over every set. -/
lemma good_id (C : Set (Rn m)) (η : Rn m) :
    ExpFam.Good (volume.restrict C) stat ((ContinuousLinearMap.id ℝ (Rn m), η) : Par m) := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  refine (((integrable_quad (m := m) (a := 1 / 4) (by norm_num)).const_mul
    (Real.exp (2 * ‖η‖ ^ 2 + 1 / 8))).restrict (s := C)).mono' ?_ (ae_of_all _ fun x => ?_)
  · have h1 : Continuous fun x : Rn m => stat x (ContinuousLinearMap.id ℝ (Rn m), η) :=
      continuous_stat.clm_apply continuous_const
    exact (Real.continuous_exp.comp (h1.add
      (continuous_const.mul continuous_stat.norm))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [stat_apply]
    have h1 := norm_stat_le x
    have h2 : -⟪x, η⟫_ℝ ≤ ‖x‖ * ‖η‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (‖x‖ - 4 * ‖η‖)]

/-- The exponential integral over a set `C`. -/
noncomputable def GG (C : Set (Rn m)) (p : Par m) : ℝ :=
  ExpFam.G (volume.restrict C) stat (fun _ => (1 : ℝ)) p

set_option synthInstance.maxHeartbeats 400000 in
lemma contDiffAt_GG (C : Set (Rn m)) (η : Rn m) (n : ℕ) :
    ContDiffAt ℝ n (GG C) ((ContinuousLinearMap.id ℝ (Rn m), η) : Par m) :=
  ExpFam.contDiffAt continuous_stat.aestronglyMeasurable n aestronglyMeasurable_const
    (ExpFam.slow_const _) (good_id C η)

lemma GG_univ_pos : 0 < GG Set.univ ((ContinuousLinearMap.id ℝ (Rn m), 0) : Par m) := by
  have : GG Set.univ ((ContinuousLinearMap.id ℝ (Rn m), 0) : Par m) = ∫ x : Rn m, bell x := by
    rw [GG, ExpFam.G, Measure.restrict_univ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [stat_apply, bell, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
      inner_zero_right, smul_eq_mul, mul_one]
    ring_nf
  rw [this]; exact integral_bell_pos

end SL.Gauss

#print axioms SL.Gauss.std_eq
#print axioms SL.Gauss.contDiffAt_GG
