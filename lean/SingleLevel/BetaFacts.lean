import SingleLevel.DataUpperOmega

/-! Two facts on beta laws, Lemmas `lem:omega` (last claim) and `lem:chernoff` of the paper.
The facts on `ω` alone are in `DataUpperOmega.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SL

section beta

/-- The integral of a nonnegative function under the beta law, as an integral over `(0,1)`. -/
theorem lintegral_betaMeasure {α β : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂betaMeasure α β = ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)) * f x := by
  have hm : Measurable (betaPDF α β) := (measurable_betaPDFReal α β).ennreal_ofReal
  rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hf]
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, Pi.mul_apply, betaPDF_of_pos_lt_one hx.1 hx.2]
  · rw [indicator_of_notMem hx, Pi.mul_apply]
    have : betaPDF α β x = 0 := by
      by_cases h0 : x ≤ 0
      · exact betaPDF_eq_zero_of_nonpos h0
      · exact betaPDF_eq_zero_of_one_le (by
          by_contra h1; exact hx ⟨not_le.1 h0, not_le.1 h1⟩)
    rw [this, zero_mul]

theorem beta_ae_mem {α β : ℝ} : ∀ᵐ x ∂betaMeasure α β, x ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change betaMeasure α β (Ioo (0 : ℝ) 1)ᶜ = 0
  rw [← lintegral_indicator_one measurableSet_Ioo.compl,
    lintegral_betaMeasure (measurable_one.indicator measurableSet_Ioo.compl)]
  rw [setLIntegral_eq_zero measurableSet_Ioo]
  intro x hx
  simp [hx]

/-- Raising `x` to a power changes the first parameter. -/
theorem lintegral_rpow_beta {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < α + t) :
    ∫⁻ x, ENNReal.ofReal (x ^ t) ∂betaMeasure α β = ENNReal.ofReal (beta (α + t) β / beta α β) := by
  have hb := beta_pos hα hβ
  have hb' := beta_pos ht hβ
  rw [lintegral_betaMeasure (by fun_prop)]
  have h1 := lintegral_betaPDF_eq_one ht hβ
  rw [lintegral_betaPDF] at h1
  calc _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (beta (α + t) β / beta α β) *
        ENNReal.ofReal (1 / beta (α + t) β * x ^ (α + t - 1) * (1 - x) ^ (β - 1)) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        rw [← ENNReal.ofReal_mul (by have := hx.1; positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show α + t - 1 = (α - 1) + t by ring, Real.rpow_add hx.1]
        field_simp
    _ = _ := by rw [lintegral_const_mul _ (by fun_prop), h1, mul_one]

theorem integrable_rpow_beta {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < α + t) :
    Integrable (fun x => x ^ t) (betaMeasure α β) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [beta_ae_mem] with x hx using Real.rpow_nonneg hx.1.le t),
    lintegral_rpow_beta hα hβ ht]
  exact ENNReal.ofReal_lt_top

theorem integral_rpow_beta {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < α + t) :
    ∫ x, x ^ t ∂betaMeasure α β = beta (α + t) β / beta α β := by
  rw [integral_eq_lintegral_of_nonneg_ae (by
    filter_upwards [beta_ae_mem] with x hx using Real.rpow_nonneg hx.1.le t) (by fun_prop),
    lintegral_rpow_beta hα hβ ht,
    ENNReal.toReal_ofReal (div_pos (beta_pos ht hβ) (beta_pos hα hβ)).le]

theorem beta_integrable_id {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x => x) (betaMeasure α β) := by
  simpa using integrable_rpow_beta (t := 1) hα hβ (by linarith)

theorem beta_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, x ∂betaMeasure α β = α / (α + β) := by
  have h := integral_rpow_beta (t := 1) hα hβ (by linarith)
  simp only [Real.rpow_one] at h
  rw [h, beta, beta, show α + 1 + β = (α + β) + 1 by ring, Real.Gamma_add_one hα.ne',
    Real.Gamma_add_one (by positivity)]
  have := Real.Gamma_pos_of_pos hα
  have := Real.Gamma_pos_of_pos hβ
  have := Real.Gamma_pos_of_pos (add_pos hα hβ)
  field_simp

theorem exp_mul_log_ae {α β t : ℝ} :
    (fun x => Real.exp (t * Real.log x)) =ᵐ[betaMeasure α β] fun x => x ^ t := by
  filter_upwards [beta_ae_mem] with x hx
  rw [Real.rpow_def_of_pos hx.1, mul_comm]

theorem zero_mem_interior_log {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (0 : ℝ) ∈ interior (integrableExpSet Real.log (betaMeasure α β)) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Ioi_mem_nhds (show -α < 0 by linarith)] with t ht
  exact (integrable_rpow_beta hα hβ (by have : -α < t := ht; linarith)).congr exp_mul_log_ae.symm

theorem beta_integrable_log {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable Real.log (betaMeasure α β) :=
  integrable_of_mem_interior_integrableExpSet (zero_mem_interior_log hα hβ)

theorem beta_mean_log {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, Real.log x ∂betaMeasure α β
      = logDeriv Real.Gamma α - logDeriv Real.Gamma (α + β) := by
  have h1 := hasDerivAt_mgf (zero_mem_interior_log hα hβ)
  have hd : ∀ {x : ℝ}, 0 < x → HasDerivAt Real.Gamma (deriv Real.Gamma x) x := fun {x} hx =>
    ((Real.differentiableOn_Gamma_Ioi x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hαβ : 0 < α + β := by linarith
  have g1 := (Real.Gamma_pos_of_pos hα).ne'
  have g2 := (Real.Gamma_pos_of_pos hβ).ne'
  have g3 := (Real.Gamma_pos_of_pos hαβ).ne'
  have h2 : HasDerivAt (fun t : ℝ => beta (α + t) β / beta α β)
      (logDeriv Real.Gamma α - logDeriv Real.Gamma (α + β)) 0 := by
    have e1 : HasDerivAt (fun t : ℝ => Real.Gamma (α + t)) (deriv Real.Gamma α) 0 :=
      HasDerivAt.comp_const_add α 0 (by simpa using hd hα)
    have e2 : HasDerivAt (fun t : ℝ => Real.Gamma (α + t + β)) (deriv Real.Gamma (α + β)) 0 := by
      have : HasDerivAt (fun t : ℝ => Real.Gamma ((α + β) + t)) (deriv Real.Gamma (α + β)) 0 :=
        HasDerivAt.comp_const_add (α + β) 0 (by simpa using hd hαβ)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only; congr 1; ring
    have e3 := ((e1.mul_const (Real.Gamma β)).div e2 (by simpa using g3)).div_const (beta α β)
    refine e3.congr_deriv ?_
    simp only [logDeriv_apply, beta, add_zero]
    field_simp
  have h3 : mgf Real.log (betaMeasure α β) =ᶠ[𝓝 0] fun t : ℝ => beta (α + t) β / beta α β := by
    filter_upwards [Ioi_mem_nhds (show -α < 0 by linarith)] with t ht
    rw [mgf, integral_congr_ae exp_mul_log_ae]
    exact integral_rpow_beta hα hβ (by have : -α < t := ht; linarith)
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  simpa using h4
end beta


section gap
/-- **Lemma `lem:omega`, last claim.** `log E[X] - E[log X] = ω(α) - ω(α+β)` for a beta variable. The
mean of `log X` exists by `beta_integrable_log`. -/
theorem beta_log_gap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.log (∫ x, x ∂betaMeasure α β) - ∫ x, Real.log x ∂betaMeasure α β
      = omegaFn α - omegaFn (α + β) := by
  rw [beta_mean hα hβ, beta_mean_log hα hβ, Real.log_div hα.ne' (by positivity)]
  unfold omegaFn; ring
end gap

section chernoff

theorem one_sub_mul_pos {θ x : ℝ} (hθ : θ < 1) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - θ * x := by
  nlinarith [mul_pos hx.1 (sub_pos.2 hθ), hx.2]

/-- The change of variables `u = x (1-θ) / (1-θx)` of the unit interval. -/
theorem image_mobius {θ : ℝ} (hθ : θ < 1) :
    (fun x : ℝ => x * (1 - θ) / (1 - θ * x)) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  have h1 : 0 < 1 - θ := by linarith
  ext u; constructor
  · rintro ⟨x, hx, rfl⟩
    have h := one_sub_mul_pos hθ hx
    refine ⟨div_pos (mul_pos hx.1 h1) h, (div_lt_one h).2 (by nlinarith [hx.2])⟩
  · intro hu
    have h : 0 < 1 - θ + θ * u := by nlinarith [mul_pos hu.1 h1, hu.2, mul_pos (sub_pos.2 hu.2) h1]
    refine ⟨u / (1 - θ + θ * u), ⟨div_pos hu.1 h, (div_lt_one h).2 ?_⟩, ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hu.2) h1]
    · have e : 1 - θ * (u / (1 - θ + θ * u)) = (1 - θ) / (1 - θ + θ * u) := by
        field_simp; ring
      have h' : 1 - θ + u * θ ≠ 0 := by rw [mul_comm u]; exact h.ne'
      simp only
      rw [e]; field_simp

theorem injOn_mobius {θ : ℝ} (hθ : θ < 1) :
    InjOn (fun x : ℝ => x * (1 - θ) / (1 - θ * x)) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - θ := by linarith
  simp only at hxy
  rw [div_eq_div_iff (one_sub_mul_pos hθ hx).ne' (one_sub_mul_pos hθ hy).ne'] at hxy
  have : (x - y) * (1 - θ) = 0 := by linear_combination hxy
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- `E[(1 - θX)^(-(α+β))] = (1-θ)^(-α)` for a beta variable `X`. This is the mean of `exp (θ G)` for
the gamma variable `G` of the paper's proof, computed without gamma variables. -/
theorem lintegral_one_sub_rpow {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ < 1) :
    ∫⁻ x, ENNReal.ofReal ((1 - θ * x) ^ (-(α + β))) ∂betaMeasure α β
      = ENNReal.ofReal ((1 - θ) ^ (-α)) := by
  have h1 : 0 < 1 - θ := by linarith
  have hb := beta_pos hα hβ
  have key := lintegral_betaPDF_eq_one hα hβ
  rw [lintegral_betaPDF] at key
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
    (f := fun x : ℝ => x * (1 - θ) / (1 - θ * x)) (f' := fun x => (1 - θ) / (1 - θ * x) ^ 2)
    measurableSet_Ioo (fun x hx => by
      have h := one_sub_mul_pos hθ hx
      refine HasDerivAt.hasDerivWithinAt ?_
      have := ((hasDerivAt_id x).mul_const (1 - θ)).div
        (((hasDerivAt_id x).const_mul θ).const_sub 1) h.ne'
      refine this.congr_deriv ?_
      simp only [id]; ring) (injOn_mobius hθ)
    (fun x => ENNReal.ofReal (1 / beta α β * x ^ (α - 1) * (1 - x) ^ (β - 1)))
  rw [image_mobius hθ, key] at hcv
  rw [lintegral_betaMeasure (by fun_prop)]
  calc _ = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - θ) ^ (-α)) *
        (ENNReal.ofReal |(1 - θ) / (1 - θ * x) ^ 2| * ENNReal.ofReal (1 / beta α β *
          (x * (1 - θ) / (1 - θ * x)) ^ (α - 1) * (1 - x * (1 - θ) / (1 - θ * x)) ^ (β - 1))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        have h := one_sub_mul_pos hθ hx
        have h' : 1 - x * θ ≠ 0 := by rw [mul_comm]; exact h.ne'
        have hx0 := hx.1
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        have e : 1 - x * (1 - θ) / (1 - θ * x) = (1 - x) / (1 - θ * x) := by field_simp; ring
        rw [e, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow (by positivity) h.le, Real.div_rpow hx1.le h.le,
          Real.mul_rpow hx0.le h1.le, neg_add, Real.rpow_add h, Real.rpow_neg h.le,
          Real.rpow_neg h.le, Real.rpow_neg h1.le, Real.rpow_sub_one h1.ne', Real.rpow_sub_one h.ne',
          Real.rpow_sub_one h.ne']
        have a1 := Real.rpow_pos_of_pos h α
        have a2 := Real.rpow_pos_of_pos h β
        have a3 := Real.rpow_pos_of_pos h1 α
        field_simp
    _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), ← hcv, mul_one]

theorem integrable_one_sub_rpow {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ < 1) :
    Integrable (fun x => (1 - θ * x) ^ (-(α + β))) (betaMeasure α β) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by
    filter_upwards [beta_ae_mem] with x hx using Real.rpow_nonneg (one_sub_mul_pos hθ hx).le _),
    lintegral_one_sub_rpow hα hβ hθ]
  exact ENNReal.ofReal_lt_top

theorem exp_le_one_sub_rpow {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ < 1) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.exp (θ * α * (x / (α / (α + β)))) ≤ (1 - θ * x) ^ (-(α + β)) := by
  have h := one_sub_mul_pos hθ hx
  have h2 := Real.add_one_le_exp (-(θ * x))
  have e : Real.exp (θ * α * (x / (α / (α + β)))) = Real.exp (-(θ * x)) ^ (-(α + β)) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos h (by linarith) (by linarith)

theorem beta_integrable_exp {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ < 1) :
    Integrable (fun x => Real.exp (θ * α * (x / (α / (α + β))))) (betaMeasure α β) := by
  refine (integrable_one_sub_rpow hα hβ hθ).mono' (by fun_prop) ?_
  filter_upwards [beta_ae_mem] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_le_one_sub_rpow hα hβ hθ hx

/-- `V = X / E[X]` has a smaller moment generating function than the gamma variable `G / α`. -/
theorem beta_mgf_le {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : θ < 1) :
    ∫ x, Real.exp (θ * α * (x / (α / (α + β)))) ∂betaMeasure α β ≤ (1 - θ) ^ (-α) := by
  have h1 : 0 < 1 - θ := by linarith
  have h := integral_mono_ae (beta_integrable_exp hα hβ hθ) (integrable_one_sub_rpow hα hβ hθ) (by
    filter_upwards [beta_ae_mem] with x hx using exp_le_one_sub_rpow hα hβ hθ hx)
  refine h.trans_eq ?_
  rw [integral_eq_lintegral_of_nonneg_ae (by
    filter_upwards [beta_ae_mem] with x hx using Real.rpow_nonneg (one_sub_mul_pos hθ hx).le _)
    (Measurable.aestronglyMeasurable (by fun_prop)), lintegral_one_sub_rpow hα hβ hθ, ENNReal.toReal_ofReal (by positivity)]

/-- Markov's inequality with `θ = 1 - 1/v`, for both tails. -/
theorem beta_markov {α β v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) :
    (betaMeasure α β).real
      {x | (1 - 1 / v) * α * v ≤ (1 - 1 / v) * α * (x / (α / (α + β)))}
      ≤ Real.exp (-α * phiFn v) := by
  have := isProbabilityMeasureBeta hα hβ
  have hθ : 1 - 1 / v < 1 := by have := one_div_pos.2 hv; linarith
  have h := mul_meas_ge_le_integral_of_nonneg (μ := betaMeasure α β)
    (ae_of_all _ fun x => (Real.exp_pos ((1 - 1 / v) * α * (x / (α / (α + β))))).le)
    (beta_integrable_exp hα hβ hθ) (Real.exp ((1 - 1 / v) * α * v))
  have h2 := h.trans (beta_mgf_le hα hβ hθ)
  simp only [Real.exp_le_exp] at h2
  have e : (1 - (1 - 1 / v)) ^ (-α) = Real.exp ((1 - 1 / v) * α * v) * Real.exp (-α * phiFn v) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos (by have := one_div_pos.2 hv; linarith)]
    congr 1
    rw [show 1 - (1 - 1 / v) = v⁻¹ by ring, Real.log_inv]
    unfold phiFn; field_simp; ring
  rw [e] at h2
  exact le_of_mul_le_mul_left h2 (Real.exp_pos _)

/-- **Lemma `lem:chernoff`, upper tail.** `V = X / E[X]`, `E[X] = α/(α+β)` by `beta_mean`. -/
theorem beta_upper_tail {α β v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hv : 1 ≤ v) :
    (betaMeasure α β).real {x | v ≤ x / (α / (α + β))} ≤ Real.exp (-α * phiFn v) := by
  have := isProbabilityMeasureBeta hα hβ
  have hv0 : 0 < v := by linarith
  refine le_trans (measureReal_mono fun x hx => ?_) (beta_markov hα hβ hv0)
  have : 0 ≤ 1 - 1 / v := by rw [sub_nonneg, div_le_one hv0]; exact hv
  have hx' : v ≤ x / (α / (α + β)) := hx
  exact mul_le_mul_of_nonneg_left hx' (by positivity)

/-- **Lemma `lem:chernoff`, lower tail.** -/
theorem beta_lower_tail {α β v : ℝ} (hα : 0 < α) (hβ : 0 < β) (hv : 0 < v) (hv1 : v ≤ 1) :
    (betaMeasure α β).real {x | x / (α / (α + β)) ≤ v} ≤ Real.exp (-α * phiFn v) := by
  have := isProbabilityMeasureBeta hα hβ
  refine le_trans (measureReal_mono fun x hx => ?_) (beta_markov hα hβ hv)
  have : 1 - 1 / v ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hv]; linarith
  have hx' : x / (α / (α + β)) ≤ v := hx
  exact mul_le_mul_of_nonpos_left hx' (mul_nonpos_of_nonpos_of_nonneg this hα.le)

/-- **Lemma `lem:chernoff`, last claim.** `E[V; V > 2] ≤ 2 exp(-α φ(2))` for `α ≥ 1`. -/
theorem beta_mean_above_two {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 < β) :
    ∫ x in {x | 2 < x / (α / (α + β))}, x / (α / (α + β)) ∂betaMeasure α β
      ≤ 2 * Real.exp (-α * phiFn 2) := by
  have hα0 : 0 < α := by linarith
  have := isProbabilityMeasureBeta hα0 hβ
  have hI := (beta_integrable_exp hα0 hβ (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul
    (2 * Real.exp (-α))
  have hms : MeasurableSet {x : ℝ | 2 < x / (α / (α + β))} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h1 : ∫ x in {x | 2 < x / (α / (α + β))}, x / (α / (α + β)) ∂betaMeasure α β
      ≤ ∫ x in {x | 2 < x / (α / (α + β))},
        2 * Real.exp (-α) * Real.exp (1 / 2 * α * (x / (α / (α + β)))) ∂betaMeasure α β := by
    refine setIntegral_mono_on ((beta_integrable_id hα0 hβ).div_const _).integrableOn
      hI.integrableOn hms fun x hx => ?_
    have hx' : 2 < x / (α / (α + β)) := hx
    set V := x / (α / (α + β))
    rw [mul_assoc, ← Real.exp_add]
    have h2 := Real.add_one_le_exp (V / 2 - 1)
    have h3 : Real.exp (V / 2 - 1) ≤ Real.exp (-α + 1 / 2 * α * V) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  refine h1.trans ((setIntegral_le_integral hI (ae_of_all _ fun x => by positivity)).trans ?_)
  rw [integral_const_mul]
  have h4 := beta_mgf_le hα0 hβ (show (1 / 2 : ℝ) < 1 by norm_num)
  calc _ ≤ 2 * Real.exp (-α) * (1 - 1 / 2) ^ (-α) := by gcongr
    _ = _ := by
      rw [mul_assoc, Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
      congr 2
      rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
      unfold phiFn; ring
end chernoff

end SL

#print axioms SL.beta_mean
#print axioms SL.beta_mean_log
#print axioms SL.beta_log_gap
#print axioms SL.beta_upper_tail
#print axioms SL.beta_lower_tail
#print axioms SL.beta_mean_above_two
