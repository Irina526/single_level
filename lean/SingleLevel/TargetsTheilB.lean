import SingleLevel.TargetsTheil
import SingleLevel.LossOne
import SingleLevel.GenericNormal

/-! Appendix `app:targets`, Section `app:one`. Remarks on Proposition `prop:theil`. For exponential
tails no other change of the guaranteed costs gains more, and normal errors satisfy the hypotheses of
the proposition. -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SL.Targets

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- **"For exponential tails no other change of the guaranteed costs gains more."** The tail is
`ε exp(-λ(s - ρ))` where it is less than one. The decisions `y₀` stay, and `t₁` is any guaranteed cost
that meets the target on average. Then the average gain is at most `W E[q log q]`. -/
theorem theil_exp_greatest {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ}
    {Z' : Ω → Set Y} {fbar σ : Ω → Y → ℝ} {vbar ε ρ lam : ℝ} {y₀ : Ω → Y} (hε : 0 < ε)
    (hv1 : vbar < 1) (hlam : 0 < lam)
    (hexp : ∀ s, tail ν s < 1 → tail ν s = ε * Real.exp (-lam * (s - ρ)))
    (h₀ : (costCtx Z' fbar σ ν vbar).FinPol μ
      fun x => (y₀ x, fbar x (y₀ x) + ρ * σ x (y₀ x)))
    (hσi : Integrable (fun x => σ x (y₀ x)) μ) (hσ0 : ∀ᵐ x ∂μ, 0 < σ x (y₀ x))
    (hent : Integrable (fun x => σ x (y₀ x) / (∫ x, σ x (y₀ x) ∂μ) *
      Real.log (σ x (y₀ x) / ∫ x, σ x (y₀ x) ∂μ)) μ)
    {t₁ : Ω → ℝ} (h₁ : (costCtx Z' fbar σ ν vbar).FinPol μ fun x => (y₀ x, t₁ x))
    (hV : (costCtx Z' fbar σ ν vbar).EV μ (fun x => (y₀ x, t₁ x)) ≤ ε) :
    ∫ x, (fbar x (y₀ x) + ρ * σ x (y₀ x)) ∂μ - ∫ x, t₁ x ∂μ ≤
      (∫ x, σ x (y₀ x) ∂μ) / lam * ∫ x, σ x (y₀ x) / (∫ x, σ x (y₀ x) ∂μ) *
        Real.log (σ x (y₀ x) / ∫ x, σ x (y₀ x) ∂μ) ∂μ := by
  set P := costCtx Z' fbar σ ν vbar with hP
  set s₀ : Ω → ℝ := fun x => σ x (y₀ x) with hs₀
  set m : ℝ := ∫ x, s₀ x ∂μ with hm
  have hm0 : 0 < m := by
    rw [hm, integral_pos_iff_support_of_nonneg_ae (hσ0.mono fun x hx => hx.le) hσi]
    have h1 : (Function.support s₀) =ᵐ[μ] univ := by
      rw [eventuallyEqSet_univ]
      filter_upwards [hσ0] with x hx using hx.ne'
    rw [measure_congr h1]; simp
  set q : Ω → ℝ := fun x => s₀ x / m with hq
  have hqi : Integrable q μ := hσi.div_const m
  have hq1 : ∫ x, q x ∂μ = 1 := by
    simp only [hq]; rw [integral_div]; exact div_self hm0.ne'
  have ht₀ : Integrable (fun x => fbar x (y₀ x) + ρ * σ x (y₀ x)) μ := h₀.int_h
  have ht₁ : Integrable t₁ μ := h₁.int_h
  have hVi : Integrable (fun x => P.V x (y₀ x, t₁ x)) μ := h₁.int_V
  rw [← integral_sub ht₀ ht₁]
  -- the bound in one context
  have key : ∀ᵐ x ∂μ, fbar x (y₀ x) + ρ * σ x (y₀ x) - t₁ x ≤
      m / lam * (q x * Real.log (q x) + (P.V x (y₀ x, t₁ x) / ε - q x)) := by
    filter_upwards [hσ0] with x hx
    have hx : 0 < s₀ x := hx
    have hqx : 0 < q x := div_pos hx hm0
    set s : ℝ := (t₁ x - fbar x (y₀ x)) / s₀ x with hs
    have h1 : t₁ x = fbar x (y₀ x) + s * σ x (y₀ x) := by
      change _ = _ + s * s₀ x
      rw [hs, div_mul_cancel₀ _ hx.ne']; ring
    have h2 : P.V x (y₀ x, t₁ x) = tail ν s := by rw [h1, hP, costCtx_V hx]
    have h3 : tail ν s < 1 := by rw [← h2]; exact (h₁.mem x).2.trans_lt hv1
    have h4 := hexp s h3
    have h5 : P.V x (y₀ x, t₁ x) / ε = Real.exp (-lam * (s - ρ)) := by
      rw [h2, h4]; field_simp
    have h6 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-lam * (s - ρ))) hqx)
    rw [Real.log_div (Real.exp_pos _).ne' hqx.ne', Real.log_exp] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hqx.le
    have h8 : q x * (Real.exp (-lam * (s - ρ)) / q x - 1) = Real.exp (-lam * (s - ρ)) - q x := by
      field_simp
    rw [h8] at h7
    rw [h5]
    have h9 : fbar x (y₀ x) + ρ * σ x (y₀ x) - t₁ x = m / lam * (q x * (-lam * (s - ρ))) := by
      have h10 : σ x (y₀ x) = m * q x := by
        change s₀ x = m * (s₀ x / m); field_simp
      rw [h1, h10]; field_simp; ring
    rw [h9]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos hm0 hlam).le
    linarith
  have hi : Integrable (fun x => P.V x (y₀ x, t₁ x) / ε - q x) μ := (hVi.div_const ε).sub hqi
  refine (integral_mono_ae (ht₀.sub ht₁) ((hent.add hi).const_mul (m / lam)) key).trans ?_
  have h1 : ∫ x, (q x * Real.log (q x) + (P.V x (y₀ x, t₁ x) / ε - q x)) ∂μ ≤
      ∫ x, q x * Real.log (q x) ∂μ := by
    rw [integral_add hent hi, integral_sub (hVi.div_const ε) hqi, integral_div, hq1]
    have h2 : (∫ x, P.V x (y₀ x, t₁ x) ∂μ) / ε ≤ 1 := (div_le_one hε).2 hV
    linarith
  calc _ = m / lam * ∫ x, (q x * Real.log (q x) + (P.V x (y₀ x, t₁ x) / ε - q x)) ∂μ :=
        integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_pos hm0 hlam).le

/-- Normal errors satisfy the hypotheses of Proposition `prop:theil` on the tail, at every size `ρ`. -/
theorem theil_tail_normal (ρ : ℝ) : Continuous (tail (gaussianReal 0 1)) ∧
    ConvexOn ℝ {s | 0 < tail (gaussianReal 0 1) s} (fun s => -Real.log (tail (gaussianReal 0 1) s)) ∧
    HasDerivAt (fun s => -Real.log (tail (gaussianReal 0 1) s)) (phi ρ / normalTail ρ) ρ ∧
    0 < phi ρ / normalTail ρ := by
  have h1 : tail (gaussianReal 0 1) = normalTail := funext fun s => (normalTail_eq s).symm
  have h2 : normalTail = Mult.normalTail := rfl
  have hpos : 0 < normalTail ρ := Mult.normalTail_pos ρ
  rw [h1]
  refine ⟨continuous_iff_continuousAt.2 fun x => (normalTail_hasDeriv x).continuousAt, ?_, ?_,
    div_pos (phi_pos ρ) hpos⟩
  · rw [h2]; exact Loss.normalTail_logConcave.neg
  · have := ((normalTail_hasDeriv ρ).log hpos.ne').neg
    rwa [neg_div, neg_neg] at this

end SL.Targets

#print axioms SL.Targets.theil_exp_greatest
#print axioms SL.Targets.theil_tail_normal
