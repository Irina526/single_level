import SingleLevel.DataLowerOne
import SingleLevel.DataLowerCount

/-! Theorem 15(b), Step 3, end: `eq:bound`. Under the prior `Π'` on the box, every method that meets
the target on `𝓕` and respects the floor has mean loss at least `W b(ν, γ)`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

section one
variable {γ p α : ℝ}

/-- The error terms of one constraint in `eq:bound`. -/
noncomputable def errOne (γ p α : ℝ) : ℝ :=
  gl γ p * ((1 + 1 / (α * (gl γ p - 1))) * Real.exp (-α * phiFn (1 / gl γ p))
    + 2 * Real.exp (-α * phiFn 2))

/-- `E_Π[φ(t/t̄); G] ≥ 1/(2(α + N γ P q)) - 1/(N₀ + N) - errOne`. -/
theorem one_lower (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) :
    1 / (2 * (α + N * (γ * p))) - 1 / (α / (γ * p) + N) - errOne γ p α
      ≤ ∫ s in Icc (tm γ p) (tp γ p), F γ p α N s ∂(prior γ p α) := by
  have hα0 : 0 < α := by linarith
  have hβ := beta2_pos h hα0
  have hprob' := isProbabilityMeasureBeta hα0 hβ
  have hprob : IsProbabilityMeasure (prior γ p α) := hprob'
  have hg := gl_pos h
  have htm := h.tm_pos
  have hF := integrable_F h hα N
  have hsplit : ∫ s, F γ p α N s ∂(prior γ p α)
      = ∫ s in Iio (tm γ p), F γ p α N s ∂(prior γ p α)
        + ∫ s in Icc (tm γ p) (tp γ p), F γ p α N s ∂(prior γ p α)
        + ∫ s in Ioi (tp γ p), F γ p α N s ∂(prior γ p α) := by
    have e1 : Iio (tm γ p) ∪ Icc (tm γ p) (tp γ p) = Iic (tp γ p) :=
      Iio_union_Icc_eq_Iic h.tm_lt_tp.le
    have d1 : Disjoint (Iio (tm γ p)) (Icc (tm γ p) (tp γ p)) :=
      disjoint_left.2 fun x hx hx2 => absurd hx2.1 (not_le.2 hx)
    rw [← setIntegral_union d1 measurableSet_Icc hF.integrableOn hF.integrableOn, e1,
      ← compl_Iic, integral_add_compl measurableSet_Iic hF]
  have hlow : ∫ s in Iio (tm γ p), F γ p α N s ∂(prior γ p α)
      ≤ gl γ p * Real.exp (-α * phiFn (1 / gl γ p))
        + gl γ p / (α * (gl γ p - 1)) * Real.exp (-α * phiFn (1 / gl γ p)) := by
    have hlog : Integrable (fun s => Real.log (tm γ p / s)) (prior γ p α) := by
      have h1 : (fun s => Real.log (tm γ p / s)) =ᵐ[prior γ p α]
          fun s => Real.log (tm γ p) - Real.log s := by
        filter_upwards [beta_ae_mem] with s hs
        rw [Real.log_div htm.ne' hs.1.ne']
      rw [integrable_congr h1]
      exact (integrable_const _).sub (beta_integrable_log hα0 hβ)
    have h1 : ∫ s in Iio (tm γ p), F γ p α N s ∂(prior γ p α)
        ≤ ∫ s in Iio (tm γ p), (gl γ p + Real.log (tm γ p / s)) ∂(prior γ p α) := by
      refine setIntegral_mono_ae_restrict hF.integrableOn
        ((integrable_const _).add hlog).integrableOn ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Iio]
      filter_upwards [beta_ae_mem] with s hs hs2
      exact F_low h hα N hs.1 hs2
    rw [integral_add (integrable_const _) hlog.integrableOn] at h1
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
      smul_eq_mul] at h1
    have h2 := low_mass h hα0
    have h3 := low_log h hα0
    have h4 := mul_le_mul_of_nonneg_right h2 hg.le
    change _ ≤ (prior γ p α).real (Iio (tm γ p)) * gl γ p + _ at h1
    unfold prior at h1 ⊢
    linarith
  have hhigh : ∫ s in Ioi (tp γ p), F γ p α N s ∂(prior γ p α)
      ≤ gl γ p * (2 * Real.exp (-α * phiFn 2)) := by
    have h1 : ∫ s in Ioi (tp γ p), F γ p α N s ∂(prior γ p α)
        ≤ ∫ s in Ioi (tp γ p), s / tm γ p ∂(prior γ p α) := by
      refine setIntegral_mono_ae_restrict hF.integrableOn
        ((beta_integrable_id hα0 hβ).div_const _).integrableOn ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [beta_ae_mem] with s hs hs2
      exact F_high h hα N hs2 hs.2.le
    rw [integral_div] at h1
    have h2 := high_mean h hα
    have h3 : γ * p * (2 * Real.exp (-α * phiFn 2)) / tm γ p
        = gl γ p * (2 * Real.exp (-α * phiFn 2)) := by
      rw [← h.tm_mul_gl]; field_simp
    refine h1.trans ?_
    rw [← h3]
    exact div_le_div_of_nonneg_right h2 htm.le
  have h1 := first_term h hα N
  have e : errOne γ p α = gl γ p * Real.exp (-α * phiFn (1 / gl γ p))
        + gl γ p / (α * (gl γ p - 1)) * Real.exp (-α * phiFn (1 / gl γ p))
        + gl γ p * (2 * Real.exp (-α * phiFn 2)) := by unfold errOne; ring
  rw [e]
  linarith

/-- The prior of one `t_l`, conditioned on the box. -/
noncomputable def priorBox (γ p α : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (prior γ p α) (Icc (tm γ p) (tp γ p))

lemma prior_box_pos (h : Ok γ p) (hα : 0 < α) :
    0 < (prior γ p α).real (Icc (tm γ p) (tp γ p)) :=
  beta_Icc_pos hα (beta2_pos h hα) h.tm_pos h.tm_lt_tp (by linarith [h.htp])

lemma prior_prob (h : Ok γ p) (hα : 0 < α) : IsProbabilityMeasure (prior γ p α) :=
  isProbabilityMeasureBeta hα (beta2_pos h hα)

lemma priorBox_prob (h : Ok γ p) (hα : 0 < α) : IsProbabilityMeasure (priorBox γ p α) := by
  have := prior_prob h hα
  refine cond_isProbabilityMeasure ?_
  intro h0
  have h1 := prior_box_pos h hα
  rw [measureReal_def, h0] at h1
  simp at h1

lemma priorBox_mem (γ p α : ℝ) : ∀ᵐ s ∂(priorBox γ p α), s ∈ Icc (tm γ p) (tp γ p) :=
  ae_cond_mem measurableSet_Icc

lemma integral_priorBox (f : ℝ → ℝ) :
    ∫ s, f s ∂(priorBox γ p α)
      = (∫ s in Icc (tm γ p) (tp γ p), f s ∂(prior γ p α))
        / (prior γ p α).real (Icc (tm γ p) (tp γ p)) := by
  unfold priorBox ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def, inv_mul_eq_div]

lemma pmean_priorBox (h : Ok γ p) (hα : 0 < α) (N k : ℕ) :
    pmean (priorBox γ p α) N k = pbar γ p α N k := by
  have h1 := prior_box_pos h hα
  unfold pbar pmean
  rw [integral_priorBox, integral_priorBox, div_div_div_cancel_right₀ h1.ne']

/-- The bound for one constraint under the prior on the box. -/
theorem one_lower_box (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) :
    ENNReal.ofReal (1 / (2 * (α + N * (γ * p))) - 1 / (α / (γ * p) + N) - errOne γ p α)
      ≤ ∫⁻ s, ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (N.choose k * lik N k s)
        * ENNReal.ofReal (phiFn (s / pmean (priorBox γ p α) N k)) ∂(priorBox γ p α) := by
  have hα0 : 0 < α := by linarith
  have := prior_prob h hα0
  have hbp := priorBox_prob h hα0
  have hpos := prior_box_pos h hα0
  have hs01 : ∀ s ∈ Icc (tm γ p) (tp γ p), 0 < s ∧ s ≤ 1 := fun s hs =>
    ⟨h.tm_pos.trans_le hs.1, by linarith [hs.2, h.htp]⟩
  have e1 : ∫⁻ s, ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (N.choose k * lik N k s)
        * ENNReal.ofReal (phiFn (s / pmean (priorBox γ p α) N k)) ∂(priorBox γ p α)
      = ∫⁻ s, ENNReal.ofReal (F γ p α N s) ∂(priorBox γ p α) := by
    refine lintegral_congr_ae ((priorBox_mem γ p α).mono fun s hs => ?_)
    obtain ⟨h0, h1⟩ := hs01 s hs
    simp only
    unfold F
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk => mul_nonneg (bw_nonneg h0.le h1)
      (phiFn_nonneg (div_pos h0 (pbar_pos h hα (Finset.mem_range_succ_iff.1 hk))))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pmean_priorBox h hα0, ENNReal.ofReal_mul (bw_nonneg h0.le h1)]
    rfl
  have hFi : Integrable (F γ p α N) (priorBox γ p α) := by
    unfold priorBox ProbabilityTheory.cond
    refine ((integrable_F h hα N).restrict).smul_measure ?_
    rw [Ne, ENNReal.inv_eq_top]
    intro h0
    rw [measureReal_def, h0] at hpos
    simp at hpos
  have hF0 : 0 ≤ᵐ[priorBox γ p α] F γ p α N := (priorBox_mem γ p α).mono fun s hs =>
    F_nonneg h hα N (hs01 s hs).1 (hs01 s hs).2
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal hFi hF0]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_priorBox]
  refine (one_lower h hα N).trans ?_
  rw [le_div_iff₀ hpos]
  refine mul_le_of_le_one_right ?_ measureReal_le_one
  exact setIntegral_nonneg measurableSet_Icc fun s hs => F_nonneg h hα N (hs01 s hs).1 (hs01 s hs).2

end one

end SL.DL

#print axioms SL.DL.one_lower
#print axioms SL.DL.one_lower_box
