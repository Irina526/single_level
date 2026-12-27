import SingleLevel.DataUpperLoss

/-! Appendix "Proof of Theorem `thm:data`(a)", paragraph "The floor". Raising the learned split to a
floor `c` keeps the target and adds at most `q_l exp(-k_l φ(e^B)) / (k_l (e^B - 1))` per constraint to
the bound on the loss, where `B = λ_l (s⋆_l - c_l) > 0`. For the floor `c = τ - 1/(2λP)` of `𝓕` this is
`B = λ (s⋆_l - τ) + 1/(2P) ≥ 1/(2P)`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

/-- `φ` lies above its tangent line at `e^B`, in the variable `t`. -/
theorem phiFn_exp_add (B t : ℝ) :
    phiFn (Real.exp B) + t * (Real.exp B - 1) ≤ phiFn (Real.exp (B + t)) := by
  unfold phiFn
  rw [Real.log_exp, Real.log_exp, Real.exp_add]
  have h1 := Real.add_one_le_exp t
  have h2 : 0 < Real.exp B := Real.exp_pos B
  nlinarith

/-- `E[max(log V - B, 0)] ≤ exp(-α φ(e^B)) / (α (e^B - 1))` for `V = X / E[X]`, `X` a beta variable. -/
theorem beta_excess {α β B : ℝ} (hα : 0 < α) (hβ : 0 < β) (hB : 0 < B) :
    Integrable (fun x => max (Real.log (x / (α / (α + β))) - B) 0) (betaMeasure α β) ∧
    ∫ x, max (Real.log (x / (α / (α + β))) - B) 0 ∂betaMeasure α β
      ≤ Real.exp (-α * phiFn (Real.exp B)) / (α * (Real.exp B - 1)) := by
  have := isProbabilityMeasureBeta hα hβ
  have hm : 0 < α / (α + β) := by positivity
  have hE : 0 < Real.exp B - 1 := by linarith [Real.add_one_lt_exp hB.ne']
  have hint : Integrable (fun x => max (Real.log (x / (α / (α + β))) - B) 0) (betaMeasure α β) := by
    have h1 : Integrable (fun x => Real.log (x / (α / (α + β))) - B) (betaMeasure α β) := by
      refine (((beta_integrable_log hα hβ).sub
        (integrable_const (Real.log (α / (α + β))))).sub (integrable_const B)).congr ?_
      filter_upwards [beta_ae_mem] with x hx
      simp only [Pi.sub_apply]
      rw [Real.log_div hx.1.ne' hm.ne']
    exact h1.sup (integrable_const 0)
  refine ⟨hint, ?_⟩
  rw [hint.integral_eq_integral_meas_lt (ae_of_all _ fun x => le_max_right _ _)]
  have ha : -α * (Real.exp B - 1) < 0 := by nlinarith [mul_pos hα hE]
  have hg : IntegrableOn (fun t => Real.exp (-α * phiFn (Real.exp B)) *
      Real.exp (-α * (Real.exp B - 1) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => measureReal_nonneg) hg ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
    have h1 : (betaMeasure α β).real {x | t < max (Real.log (x / (α / (α + β))) - B) 0}
        ≤ (betaMeasure α β).real {x | Real.exp (B + t) ≤ x / (α / (α + β))} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [beta_ae_mem] with x hx hx2
      have hV : 0 < x / (α / (α + β)) := div_pos hx.1 hm
      have h3 : t < Real.log (x / (α / (α + β))) - B := by
        rcases lt_max_iff.1 hx2 with h | h
        · exact h
        · exact absurd h (not_lt.2 ht.le)
      exact ((Real.lt_log_iff_exp_lt hV).1 (by linarith)).le
    refine h1.trans ((beta_upper_tail hα hβ (Real.one_le_exp (by linarith))).trans ?_)
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (phiFn_exp_add B t) hα.le
    linarith
  · rw [integral_const_mul, integral_exp_mul_Ioi ha 0]
    refine le_of_eq ?_
    rw [mul_zero, Real.exp_zero]
    field_simp

variable {L : Type*} [Fintype L] {N : ℕ} {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ]
  {P W : ℝ} {g lam sstar q c : L → ℝ} {k : L → ℕ}

/-- The learned split raised to the floor `c`. -/
noncomputable def raisedSplit (c : L → ℝ) (k : L → ℕ) (D : Fin N → L → ℝ) (l : L) : ℝ :=
  max (learnedSplit k D l) (c l)

/-- **"The floor", first sentence.** Raising the protections does not increase the risk, so the raised
split meets the target. This holds for every floor. -/
theorem raised_risk (hc : ∀ l, Continuous (errTail μ l)) (hP : 0 < P) (hP1 : P < 1)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    Integrable (fun D => totRisk μ (raisedSplit c k D)) (dataLaw μ N) ∧
    ∫ D, totRisk μ (raisedSplit c k D) ∂dataLaw μ N ≤ P := by
  obtain ⟨hi, he⟩ := learned_risk hc hP hP1 hq hq1 h1 hk
  have hint : Integrable (fun D => totRisk μ (raisedSplit c k D)) (dataLaw μ N) := by
    refine integrable_finsetSum _ fun l _ => ?_
    refine Integrable.of_bound ((hc l).measurable.comp
      ((measurable_learnedSplit l).max measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun D => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (errTail_nonneg l _)]; exact errTail_le_one l _
  refine ⟨hint, (integral_mono hint hi fun D => ?_).trans_eq he⟩
  exact Finset.sum_le_sum fun l _ => errTail_antitone l (le_max_left _ _)

variable [Nonempty L]

/-- **"The floor", the loss.** The raised split always has a mean (no assumption on the means of the
errors), and its loss is at most the bound `eq:learnedloss` plus the excess of the floor. -/
theorem raised_loss (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) {B : L → ℝ} (hB : ∀ l, B l = lam l * (sstar l - c l))
    (hB0 : ∀ l, 0 < B l) :
    Integrable (fun D => ∑ l, g l * (raisedSplit c k D l - sstar l)) (dataLaw μ N) ∧
    ∫ D, ∑ l, g l * (raisedSplit c k D l - sstar l) ∂dataLaw μ N
      ≤ W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1)
        + ∑ l, q l * (Real.exp (-(k l : ℝ) * phiFn (Real.exp (B l)))
          / (k l * (Real.exp (B l) - 1)))) := by
  have hN := h.le_N hk
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let e : L → (Fin N → L → ℝ) → ℝ := fun l D =>
    max (Real.log (errTail μ l (learnedSplit k D l) / (P * q l)) - B l) 0
  have hPq : ∀ l, (k l : ℝ) / (k l + (N + 1 - k l)) = P * q l := fun l => by
    rw [show (k l : ℝ) + (N + 1 - k l) = N + 1 by ring, hk l]; field_simp
  have he : ∀ l, Integrable (e l) (dataLaw μ N) ∧ ∫ D, e l D ∂dataLaw μ N
      ≤ Real.exp (-(k l : ℝ) * phiFn (Real.exp (B l))) / (k l * (Real.exp (B l) - 1)) := fun l => by
    obtain ⟨ha, hb⟩ := natParam (h1 l) (hN l)
    have h2 := beta_excess ha hb (hB0 l)
    rw [← map_errTail_learned l (h.cont l) (h1 l) (hN l), hPq l] at h2
    have hm := (measurable_errTail_learned (N := N) (k := k) l (h.cont l)).aemeasurable
      (μ := dataLaw μ N)
    refine ⟨h2.1.comp_aemeasurable hm, ?_⟩
    have h3 := h2.2
    rwa [integral_map hm (Measurable.aestronglyMeasurable (by fun_prop))] at h3
  let Y : (Fin N → L → ℝ) → ℝ := fun D =>
    lossMajorant μ P W q (learnedSplit k D) + W * ∑ l, q l * e l D
  have hei : ∀ l ∈ Finset.univ, Integrable (fun D => q l * e l D) (dataLaw μ N) :=
    fun l _ => (he l).1.const_mul _
  have hYm := integrable_majorant (P := P) (W := W) (q := q) h.cont h1 hN
  have hYe : Integrable (fun D => W * ∑ l, q l * e l D) (dataLaw μ N) :=
    (integrable_finsetSum _ hei).const_mul _
  have hle : ∀ᵐ D ∂dataLaw μ N, ∑ l, g l * (raisedSplit c k D l - sstar l) ≤ Y D := by
    have hpos : ∀ᵐ D ∂dataLaw μ N, ∀ l, 0 < errTail μ l (learnedSplit k D l) :=
      ae_all_iff.2 fun l => errTail_learned_pos l (h.cont l) (h1 l) (hN l)
    filter_upwards [hpos] with D hD
    simp only [Y, lossMajorant]
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have hw := (mul_pos h.W_pos (h.q_pos l)).le
    have key : lam l * (raisedSplit c k D l - sstar l)
        ≤ Real.log (P * q l) - Real.log (errTail μ l (learnedSplit k D l)) + e l D := by
      have ht := h.tangent l (hD l)
      have e0 : 0 ≤ e l D := le_max_right _ _
      have e1 : Real.log (errTail μ l (learnedSplit k D l) / (P * q l)) - B l ≤ e l D :=
        le_max_left _ _
      rw [Real.log_div (hD l).ne' (mul_pos h.P_pos (h.q_pos l)).ne', hB l] at e1
      unfold raisedSplit
      rcases max_cases (learnedSplit k D l) (c l) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> linarith
    rw [h.g_eq l]
    have := mul_le_mul_of_nonneg_left key hw
    linarith
  have hlow : ∀ D : Fin N → L → ℝ,
      ∑ l, g l * (c l - sstar l) ≤ ∑ l, g l * (raisedSplit c k D l - sstar l) :=
    fun D => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (le_max_right _ _) _) (h.g_pos l).le
  have hmeas : Measurable fun D : Fin N → L → ℝ => ∑ l, g l * (raisedSplit c k D l - sstar l) :=
    Finset.measurable_sum _ fun l _ =>
      (((measurable_learnedSplit l).max measurable_const).sub measurable_const).const_mul _
  have hY : Integrable Y (dataLaw μ N) := hYm.add hYe
  have hint : Integrable (fun D => ∑ l, g l * (raisedSplit c k D l - sstar l)) (dataLaw μ N) :=
    integrable_of_le_of_le hmeas.aestronglyMeasurable (ae_of_all _ hlow) hle
      (integrable_const _) hY
  refine ⟨hint, (integral_mono_ae hint hY hle).trans ?_⟩
  simp only [Y]
  rw [integral_add hYm hYe, mean_majorant h h1 hk, integral_const_mul, integral_finsetSum _ hei,
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ h.W_pos.le
  refine add_le_add_right (Finset.sum_le_sum fun l _ => ?_) _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (he l).2 (h.q_pos l).le
end SL

#print axioms SL.beta_excess
#print axioms SL.raised_risk
#print axioms SL.raised_loss
