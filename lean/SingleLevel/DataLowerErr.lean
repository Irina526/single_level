import SingleLevel.DataLowerMRL

/-! Theorem 15(b), Step 3, second term: what the beta prior does outside the box.
`B` is the beta law with parameters `α` and `N₀ - α`, `N₀ = α / (γ P q)`, whose mean is `γ P q`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

/-- `N₀ - α_l`, the second parameter of the beta prior, with `N₀ = α_l / (γ P q_l)`. -/
noncomputable def beta2 (γ p α : ℝ) : ℝ := α / (γ * p) - α

variable {γ p α : ℝ}

lemma Ok.gp_pos (h : Ok γ p) : 0 < γ * p := mul_pos (by linarith [h.hγ]) h.hp
lemma Ok.gp_le (h : Ok γ p) : γ * p ≤ 1 / 4 := by have := h.htp; unfold tp at this; linarith
/-- `N₀ - α ≥ 3 α`. -/
lemma beta2_ge (h : Ok γ p) (hα : 0 < α) : 3 * α ≤ beta2 γ p α := by
  have h1 : α * 4 ≤ α / (γ * p) := by
    rw [le_div_iff₀ h.gp_pos]; nlinarith [h.gp_le]
  unfold beta2; linarith
lemma beta2_pos (h : Ok γ p) (hα : 0 < α) : 0 < beta2 γ p α := by
  linarith [beta2_ge h hα]
/-- The mean of the prior is `γ P q`. -/
lemma beta2_mean (h : Ok γ p) (hα : 0 < α) : α / (α + beta2 γ p α) = γ * p := by
  have := h.gp_pos
  unfold beta2
  rw [add_sub_cancel, div_div_cancel₀ hα.ne']

lemma gl_pos (h : Ok γ p) : 0 < gl γ p := by linarith [h.hgl]

/-- `Π(t < t⁻) ≤ e^{-α φ(1/γ_l)}`. -/
lemma low_mass (h : Ok γ p) (hα : 0 < α) :
    (betaMeasure α (beta2 γ p α)).real (Iio (tm γ p)) ≤ Real.exp (-α * phiFn (1 / gl γ p)) := by
  have hβ := beta2_pos h hα
  have := isProbabilityMeasureBeta hα hβ
  have hg := gl_pos h
  refine le_trans (measureReal_mono ?_) (beta_lower_tail hα hβ (v := 1 / gl γ p) (by positivity)
    ((div_le_one hg).2 h.hgl.le))
  intro s hs
  simp only [mem_Iio] at hs
  change s / _ ≤ _
  rw [beta2_mean h hα, div_le_div_iff₀ h.gp_pos hg, ← h.tm_mul_gl]
  nlinarith

/-- `Π(t > t⁺) ≤ e^{-α φ(2)}`. -/
lemma high_mass (h : Ok γ p) (hα : 0 < α) :
    (betaMeasure α (beta2 γ p α)).real (Ioi (tp γ p)) ≤ Real.exp (-α * phiFn 2) := by
  have hβ := beta2_pos h hα
  have := isProbabilityMeasureBeta hα hβ
  refine le_trans (measureReal_mono ?_) (beta_upper_tail hα hβ (v := 2) (by norm_num))
  intro s hs
  simp only [mem_Ioi, tp] at hs
  change _ ≤ s / _
  rw [beta2_mean h hα, le_div_iff₀ h.gp_pos]
  linarith

/-- `E[t; t > t⁺] ≤ γ P q · 2 e^{-α φ(2)}`. -/
lemma high_mean (h : Ok γ p) (hα : 1 ≤ α) :
    ∫ s in Ioi (tp γ p), s ∂(betaMeasure α (beta2 γ p α))
      ≤ γ * p * (2 * Real.exp (-α * phiFn 2)) := by
  have hα0 : 0 < α := by linarith
  have h1 := beta_mean_above_two hα (beta2_pos h hα0)
  rw [beta2_mean h hα0] at h1
  have hset : {x : ℝ | 2 < x / (γ * p)} = Ioi (tp γ p) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi, tp]
    rw [lt_div_iff₀ h.gp_pos, mul_assoc]
  rw [hset, integral_div, div_le_iff₀ h.gp_pos] at h1
  linarith

/-- `E[log(t⁻/t); t < t⁻] ≤ γ_l e^{-α φ(1/γ_l)} / (α (γ_l - 1))`. -/
lemma low_log (h : Ok γ p) (hα : 0 < α) :
    ∫ s in Iio (tm γ p), Real.log (tm γ p / s) ∂(betaMeasure α (beta2 γ p α))
      ≤ gl γ p / (α * (gl γ p - 1)) * Real.exp (-α * phiFn (1 / gl γ p)) := by
  have hβ := beta2_pos h hα
  have hprob := isProbabilityMeasureBeta hα hβ
  have hg := gl_pos h
  have hg1 : 0 < gl γ p - 1 := by linarith [h.hgl]
  have htm := h.tm_pos
  set B := betaMeasure α (beta2 γ p α) with hB
  set f : ℝ → ℝ := (Iio (tm γ p)).indicator fun s => Real.log (tm γ p / s) with hf
  have hlog : Integrable (fun s => Real.log (tm γ p / s)) B := by
    have h1 : (fun s => Real.log (tm γ p / s)) =ᵐ[B] fun s => Real.log (tm γ p) - Real.log s := by
      filter_upwards [beta_ae_mem] with s hs
      rw [Real.log_div htm.ne' hs.1.ne']
    rw [integrable_congr h1]
    exact (integrable_const _).sub (beta_integrable_log hα hβ)
  have hfi : Integrable f B := hlog.indicator measurableSet_Iio
  have hf0 : 0 ≤ᵐ[B] f := by
    filter_upwards [beta_ae_mem] with s hs
    change 0 ≤ (Iio (tm γ p)).indicator (fun s => Real.log (tm γ p / s)) s
    by_cases h1 : s ∈ Iio (tm γ p)
    · rw [indicator_of_mem h1]
      exact Real.log_nonneg ((one_le_div hs.1).2 (mem_Iio.1 h1).le)
    · rw [indicator_of_notMem h1]
  rw [← integral_indicator measurableSet_Iio]
  change ∫ s, f s ∂B ≤ _
  rw [hfi.integral_eq_integral_meas_lt hf0]
  set c := α * (1 - 1 / gl γ p) with hc
  have hinv : 1 / gl γ p < 1 := (div_lt_one hg).2 h.hgl
  have hc0 : 0 < c := mul_pos hα (by linarith)
  have hbound : ∀ r ∈ Ioi (0 : ℝ), B.real {s | r < f s}
      ≤ Real.exp (-α * phiFn (1 / gl γ p)) * Real.exp (-c * r) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hv : 0 < Real.exp (-r) / gl γ p := by positivity
    have hv1 : Real.exp (-r) / gl γ p ≤ 1 := by
      rw [div_le_one hg]
      have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have h1 : B.real {s | r < f s}
        ≤ B.real {s | s / (α / (α + beta2 γ p α)) ≤ Real.exp (-r) / gl γ p} := by
      have hae : ∀ᵐ s ∂B, s ∈ {s | r < f s} →
          s ∈ {s | s / (α / (α + beta2 γ p α)) ≤ Real.exp (-r) / gl γ p} := by
        filter_upwards [beta_ae_mem] with s hs hs2
        change r < f s at hs2
        by_cases h1 : s ∈ Iio (tm γ p)
        · rw [hf, indicator_of_mem h1, Real.lt_log_iff_exp_lt (div_pos htm hs.1),
            lt_div_iff₀ hs.1] at hs2
          rw [beta2_mean h hα, div_le_div_iff₀ h.gp_pos hg, ← h.tm_mul_gl, Real.exp_neg]
          have h3 : s ≤ (Real.exp r)⁻¹ * tm γ p := by
            rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos r)]; linarith
          calc s * gl γ p ≤ (Real.exp r)⁻¹ * tm γ p * gl γ p :=
                mul_le_mul_of_nonneg_right h3 hg.le
            _ = _ := by ring
        · rw [hf, indicator_of_notMem h1] at hs2
          exact absurd hs2 (not_lt.2 hr0.le)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)
    refine h1.trans ((beta_lower_tail hα hβ hv hv1).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    -- `φ(e^{-r}/γ_l) ≥ φ(1/γ_l) + r (1 - 1/γ_l)`
    have h4 : phiFn (1 / gl γ p) + r * (1 - 1 / gl γ p) ≤ phiFn (Real.exp (-r) / gl γ p) := by
      unfold phiFn
      rw [Real.log_div (Real.exp_pos _).ne' hg.ne', Real.log_div one_ne_zero hg.ne', Real.log_exp,
        Real.log_one]
      have h5 : (1 - r) / gl γ p ≤ Real.exp (-r) / gl γ p := by
        gcongr; linarith [Real.add_one_le_exp (-r)]
      have h6 : (1 - r) / gl γ p = 1 / gl γ p - r * (1 / gl γ p) := by ring
      linarith
    rw [hc]
    nlinarith
  have hint : IntegrableOn (fun r => Real.exp (-α * phiFn (1 / gl γ p)) * Real.exp (-c * r))
      (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hc0).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun r => measureReal_nonneg) hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hbound))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -c < 0)]
  apply le_of_eq
  rw [mul_zero, Real.exp_zero, hc]
  have h7 : 1 - 1 / gl γ p = (gl γ p - 1) / gl γ p := by field_simp
  rw [h7]
  field_simp

end SL.DL

#print axioms SL.DL.low_log
#print axioms SL.DL.high_mean
