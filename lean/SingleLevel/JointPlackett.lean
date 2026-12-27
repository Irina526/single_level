import SingleLevel.JointSlice

/-! The classical identity (Plackett) behind `prop:joint` (a). Turning the vector `w_l` of constraint `l`
in the direction `δ` changes the normal distribution function at the same rate as the second derivative
in the limits, once in limit `l` and once along `(⟪w_k, δ⟫)_k`. Both derivatives are the same integral. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {L : Type}

/-- Integrals against the normal law on a set. -/
lemma setIntegral_std {C : Set (Rn m)} (hC : MeasurableSet C) (f : (Rn m) → ℝ) :
    ∫ y in C, f y ∂(stdGaussian (Rn m)) = cst m * ∫ y in C, bell y * f y := by
  have hnn : ∀ x : Rn m, 0 ≤ cst m * bell x := fun x => (mul_pos cst_pos (bell_pos x)).le
  rw [std_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (by have := continuous_bell (m := m); fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top) _ hC,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hnn x)]; ring

/-- An exponential with exponent at most `‖y‖²/4 + c` is integrable under the normal law. -/
lemma integrable_std_exp {q : (Rn m) → ℝ} (hq : Continuous q) (c : ℝ)
    (h : ∀ y, q y ≤ 1 / 4 * ‖y‖ ^ 2 + c) (C : Set (Rn m)) :
    Integrable (fun y => Real.exp (q y)) ((stdGaussian (Rn m)).restrict C) := by
  refine Integrable.restrict ?_
  have hnn : ∀ x : Rn m, 0 ≤ cst m * bell x := fun x => (mul_pos cst_pos (bell_pos x)).le
  rw [std_eq, integrable_withDensity_iff (by have := continuous_bell (m := m); fun_prop)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine ((integrable_quad (m := m) (a := 1 / 4) (by norm_num)).const_mul
    (cst m * Real.exp c)).mono' ?_ (ae_of_all _ fun y => ?_)
  · have := continuous_bell (m := m)
    exact (by fun_prop : Measurable fun x : Rn m => Real.exp (q x) *
      (ENNReal.ofReal (cst m * bell x)).toReal).aestronglyMeasurable
  · rw [ENNReal.toReal_ofReal (hnn y), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnn y))]
    calc Real.exp (q y) * (cst m * bell y) ≤ Real.exp (1 / 4 * ‖y‖ ^ 2 + c) * (cst m * bell y) := by
          gcongr
          · exact hnn y
          · exact h y
      _ = cst m * Real.exp c * Real.exp (-(1 / 4 * ‖y‖ ^ 2)) := by
          have h1 : Real.exp (1 / 4 * ‖y‖ ^ 2 + c) * bell y =
              Real.exp c * Real.exp (-(1 / 4 * ‖y‖ ^ 2)) := by
            rw [bell, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination cst m * h1

/-! ### Shifting the limits -/

/-- The statistic of a shift, `a ↦ -⟪y, a⟫`. -/
noncomputable def shiftStat (y : Rn m) : (Rn m) →L[ℝ] ℝ := -innerSL ℝ y

lemma shiftStat_apply (y a : Rn m) : shiftStat y a = -⟪y, a⟫ := by simp [shiftStat]

lemma continuous_shiftStat : Continuous (shiftStat (m := m)) := by
  refine continuous_clm_apply.2 fun a => ?_
  simp only [shiftStat_apply]; fun_prop

lemma norm_shiftStat (y : Rn m) : ‖shiftStat y‖ = ‖y‖ := by rw [shiftStat, norm_neg, innerSL_apply_norm]

lemma good_shift (C : Set (Rn m)) (a : Rn m) :
    ExpFam.Good ((stdGaussian (Rn m)).restrict C) shiftStat a := by
  refine ⟨1, one_pos, integrable_std_exp ?_ ((‖a‖ + 1) ^ 2) (fun y => ?_) C⟩
  · exact (continuous_shiftStat.clm_apply continuous_const).add
      (continuous_const.mul continuous_shiftStat.norm)
  · rw [shiftStat_apply, norm_shiftStat]
    have h1 : -⟪y, a⟫ ≤ ‖y‖ * ‖a‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖y‖ / 2 - (‖a‖ + 1))]

lemma measurable_event' [Finite L] (w : L → Rn m) (t : L → ℝ) :
    MeasurableSet {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

/-- The distribution function with limits shifted by `(⟪w_k, a⟫)_k`. -/
lemma cdf_shift [Finite L] (w : L → Rn m) (t : L → ℝ) (a : Rn m) :
    cdf w (fun k => t k + ⟪w k, a⟫) = Real.exp (-(‖a‖ ^ 2 / 2)) *
      ExpFam.G ((stdGaussian (Rn m)).restrict {v | ∀ k, ⟪w k, v⟫ ≤ t k}) shiftStat (fun _ => (1 : ℝ)) a := by
  have hC := measurable_event' w t
  have h1 : {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k + ⟪w k, a⟫} =
      (fun y => (ContinuousLinearEquiv.refl ℝ (Rn m)) (y + a)) '' {v | ∀ k, ⟪w k, v⟫ ≤ t k} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, ContinuousLinearEquiv.coe_refl', id]
    constructor
    · exact fun h => ⟨v - a, fun k => by rw [inner_sub_right]; linarith [h k], by simp⟩
    · rintro ⟨y, hy, rfl⟩ k
      rw [inner_add_right]; linarith [hy k]
  have hdet : |((ContinuousLinearEquiv.refl ℝ (Rn m) : (Rn m) ≃L[ℝ] (Rn m)) :
      (Rn m) →L[ℝ] (Rn m)).det| = 1 := by
    rw [ContinuousLinearEquiv.coe_refl]; simp [ContinuousLinearMap.det]
  rw [cdf, real_eq (measurable_event' w _), h1, image_integral _ hC a bell, hdet, one_mul, ExpFam.G,
    setIntegral_std hC, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 : bell (y + a) = Real.exp (-(‖a‖ ^ 2 / 2)) * (bell y * Real.exp (shiftStat y a)) := by
    rw [bell, bell, shiftStat_apply, ← Real.exp_add, ← Real.exp_add, norm_add_sq_real]
    congr 1; ring
  simp only [ContinuousLinearEquiv.coe_refl', id, smul_eq_mul, mul_one]
  rw [h2]; ring

/-- The derivative of the distribution function in limit `l`. -/
noncomputable def dl (w : L → Rn m) (l : L) (t : L → ℝ) : ℝ :=
  phi (t l / ‖w l‖) * others w t l (t l / ‖w l‖) / ‖w l‖

lemma slow_inner (e : Rn m) : ExpFam.Slow (shiftStat (m := m)) fun y => -⟪y, e⟫ := by
  have h : (fun y : Rn m => -⟪y, e⟫) = fun y => shiftStat y e := by funext y; rw [shiftStat_apply]
  intro r hr
  obtain ⟨C, hC⟩ := (ExpFam.slow_const (X := Rn m) (T := shiftStat (m := m)) (1 : ℝ)).next r hr
  refine ⟨C * ‖e‖, fun y => ?_⟩
  have h1 := hC y
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, mul_one] at h1
  calc ‖-⟪y, e⟫‖ = ‖shiftStat y e‖ := by rw [shiftStat_apply]
    _ ≤ ‖shiftStat y‖ * ‖e‖ := (shiftStat y).le_opNorm e
    _ ≤ C * Real.exp (r * ‖shiftStat y‖) * ‖e‖ := by gcongr
    _ = _ := by ring

/-- **The second derivative in the limits as an integral.** -/
lemma hasDerivAt_dl [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t : L → ℝ) (l : L) {e : Rn m} (he : ∀ k, ⟪w k, e⟫ = if k = l then 1 else 0) (δ : Rn m) :
    HasDerivAt (fun α : ℝ => dl w l fun k => t k + α * ⟪w k, δ⟫)
      ((∫ y in {v | ∀ k, ⟪w k, v⟫ ≤ t k}, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m))) -
        ⟪δ, e⟫ * cdf w t) 0 := by
  set C := {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k} with hCdef
  set μ := (stdGaussian (Rn m)).restrict C with hμ
  have hmeas : AEStronglyMeasurable (shiftStat (m := m)) μ :=
    continuous_shiftStat.aestronglyMeasurable
  let G0 : (Rn m) → ℝ := ExpFam.G μ shiftStat fun _ => (1 : ℝ)
  let G1 : (Rn m) → ℝ := ExpFam.G μ shiftStat fun y => -⟪y, e⟫
  have hG0 : ∀ a, HasFDerivAt G0 _ a := fun a =>
    ExpFam.hasFDerivAt hmeas aestronglyMeasurable_const (ExpFam.slow_const (1 : ℝ)) (good_shift C a)
  have hm1 : AEStronglyMeasurable (fun y : Rn m => -⟪y, e⟫) μ := by
    have : Continuous fun y : Rn m => -⟪y, e⟫ := by fun_prop
    exact this.aestronglyMeasurable
  have hG1 : ∀ a, HasFDerivAt G1 _ a := fun a =>
    ExpFam.hasFDerivAt hmeas hm1 (slow_inner e) (good_shift C a)
  -- evaluation of the derivatives
  have hG0' : ∀ a, ExpFam.G μ shiftStat (fun y => (shiftStat y).smulRight (1 : ℝ)) a e = G1 a := by
    intro a
    rw [ExpFam.G, ContinuousLinearMap.integral_apply (ExpFam.integrable hmeas
      (ExpFam.meas_next hmeas aestronglyMeasurable_const) (ExpFam.slow_const (1 : ℝ)).next
      (good_shift C a))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [shiftStat_apply]
  have hG1' : ExpFam.G μ shiftStat (fun y => (shiftStat y).smulRight (-⟪y, e⟫)) 0 δ =
      ∫ y in C, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m)) := by
    rw [ExpFam.G, ContinuousLinearMap.integral_apply (ExpFam.integrable hmeas
      (ExpFam.meas_next hmeas hm1) (slow_inner e).next (good_shift C 0))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [shiftStat_apply]; ring
  -- the first derivative in limit `l` at the shifted limits
  have h1 : ∀ a : Rn m, dl w l (fun k => t k + ⟪w k, a⟫) =
      Real.exp (-(‖a‖ ^ 2 / 2)) * (G1 a - ⟪a, e⟫ * G0 a) := by
    intro a
    have hc : HasDerivAt (fun β : ℝ => a + β • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add a
    have ha0 : a + (0 : ℝ) • e = a := by simp
    have h2 : HasDerivAt (fun β : ℝ => G0 (a + β • e)) (G1 a) 0 := by
      have := (hG0 a).comp_hasDerivAt_of_eq (0 : ℝ) hc ha0.symm
      rwa [hG0' a] at this
    have h3 : HasDerivAt (fun β : ℝ => Real.exp (-(‖a + β • e‖ ^ 2 / 2)))
        (Real.exp (-(‖a‖ ^ 2 / 2)) * -⟪a, e⟫) 0 := by
      have h4 := ((hc.norm_sq).div_const 2).fun_neg.exp
      rw [ha0] at h4
      convert h4 using 1; ring
    have h5 := h3.mul h2
    rw [ha0] at h5
    have h6 : (fun x => cdf w (Function.update (fun k => t k + ⟪w k, a⟫) l x)) ∘
        (fun β : ℝ => t l + ⟪w l, a⟫ + β) =
        (fun β : ℝ => Real.exp (-(‖a + β • e‖ ^ 2 / 2))) * fun β : ℝ => G0 (a + β • e) := by
      funext β
      simp only [Function.comp, Pi.mul_apply, G0, hμ, hCdef]
      rw [← cdf_shift]
      congr 1
      funext k
      by_cases hk : k = l
      · subst hk; rw [Function.update_self, inner_add_right, inner_smul_right, he]; simp; ring
      · rw [Function.update_of_ne hk, inner_add_right, inner_smul_right, he]; simp [hk]
    have h7 := (hasDerivAt_cdf hw (fun k => t k + ⟪w k, a⟫) l).comp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add (t l + ⟪w l, a⟫)) (by simp)
    have h8 : HasDerivAt ((fun x => cdf w (Function.update (fun k => t k + ⟪w k, a⟫) l x)) ∘
        (fun β : ℝ => t l + ⟪w l, a⟫ + β)) _ 0 := h7
    rw [h6] at h8
    have h9 := h8.unique h5
    rw [mul_one] at h9
    rw [dl, h9]; ring
  have hc : HasDerivAt (fun α : ℝ => α • δ) δ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const δ
  have h2 : HasDerivAt (fun α : ℝ => G1 (α • δ))
      (∫ y in C, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m))) 0 := by
    have := (hG1 0).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    rwa [hG1'] at this
  have h3 : HasDerivAt (fun α : ℝ => G0 (α • δ)) _ 0 := (hG0 0).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have h4 : HasDerivAt (fun α : ℝ => ⟪α • δ, e⟫) ⟪δ, e⟫ 0 := by
    simpa using hc.inner ℝ (hasDerivAt_const (0 : ℝ) e)
  have h5 : HasDerivAt (fun α : ℝ => Real.exp (-(‖α • δ‖ ^ 2 / 2))) 0 0 := by
    have h4 := ((hc.norm_sq).div_const 2).fun_neg.exp
    simpa using h4
  have h6 := h5.mul (h2.sub (h4.mul h3))
  have hG00 : G0 0 = cdf w t := by
    have := cdf_shift w t 0
    simp only [inner_zero_right, add_zero, norm_zero] at this
    rw [this]; simp [G0, hμ, hCdef]
  have h7 : (fun α : ℝ => dl w l fun k => t k + α * ⟪w k, δ⟫) =
      (fun α : ℝ => Real.exp (-(‖α • δ‖ ^ 2 / 2))) *
        ((fun α : ℝ => G1 (α • δ)) - (fun α : ℝ => ⟪α • δ, e⟫) * fun α : ℝ => G0 (α • δ)) := by
    funext α
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [← h1]
    simp only [inner_smul_right]
  rw [h7]
  convert h6 using 1
  simp [hG00]
  rfl

end SL.Gauss

#print axioms SL.Gauss.hasDerivAt_dl
