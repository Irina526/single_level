import SingleLevel.TargetsPriceMain

/-! Appendix `app:targets`, Section `app:price`. Step 4 of the proof of Theorem `thm:price`, the
theorem, and the remark after the proof (contexts with atoms). -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace SL.Targets
namespace Ctx

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Ctx Ω (EuclideanSpace ℝ (Fin n))}
  {μ : Measure Ω}

/-! ### Step 4 -/

/-- The easy direction of Step 3 for one policy. Nothing is assumed about atoms or measurability. -/
theorem FinPol.ofReal_le_lintegral_gap {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Ctx Ω E} {μ : Measure Ω} {z z₀ : Ω → E} (hz : P.FinPol μ z) (h₀ : P.FinPol μ z₀) (κ : ℝ) :
    ENNReal.ofReal (∫ x, P.lag κ x (z₀ x) ∂μ - ∫ x, P.lag κ x (z x) ∂μ) ≤
      ∫⁻ x, P.gap z₀ κ x ∂μ := by
  rw [← integral_sub (h₀.int_lag κ) (hz.int_lag κ)]
  set f : Ω → ℝ := fun x => P.lag κ x (z₀ x) - P.lag κ x (z x) with hf
  have hfi : Integrable f μ := (h₀.int_lag κ).sub (hz.int_lag κ)
  have h1 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ :=
    integral_mono hfi hfi.pos_part fun x => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hfi.pos_part (Eventually.of_forall fun x => le_max_right _ _)]
  refine lintegral_mono fun x => ?_
  have h2 : ENNReal.ofReal (max (f x) 0) = ENNReal.ofReal (f x) := by
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  rw [h2]
  exact le_gap (hz.mem x)

/-- **Theorem `thm:price`, the inequality of Step 4 and the remark after the proof.** For every
`κ ≥ 0`, `E h(z₀) - φ(ε) ≤ E gap(κ)`. Only Assumption `ass:rules`(iv) is used. Contexts may have
atoms, the space need not be complete and no function need be lower semicontinuous. Even the
measurability of `m_κ` is not used, because `∫⁻` is then an upper integral. The value `φ(ε)` may be
`-∞`, and then `E gap(κ) = ∞`. -/
theorem price_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Ctx Ω E}
    {μ : Measure Ω} {z₀ : Ω → E} (h₀ : P.FinPol μ z₀) {ε : ℝ} (hε : P.EV μ z₀ = ε) {κ : ℝ}
    (hκ : 0 ≤ κ) : (P.Eh μ z₀ : EReal) - P.val μ ε ≤ ((∫⁻ x, P.gap z₀ κ x ∂μ : ℝ≥0∞) : EReal) := by
  by_cases htop : ∫⁻ x, P.gap z₀ κ x ∂μ = ⊤
  · rw [htop]; exact le_top
  set G : ℝ := (∫⁻ x, P.gap z₀ κ x ∂μ).toReal with hG
  have h1 : ((P.Eh μ z₀ - G : ℝ) : EReal) ≤ P.val μ ε := by
    refine le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_
    have h2 := hz.1.ofReal_le_lintegral_gap h₀ κ
    rw [h₀.integral_lag, hz.1.integral_lag, hε] at h2
    have h3 := (ENNReal.ofReal_le_iff_le_toReal htop).1 h2
    have h4 := mul_le_mul_of_nonneg_left hz.2 hκ
    rw [← hG] at h3
    linarith
  have h2 : ((∫⁻ x, P.gap z₀ κ x ∂μ : ℝ≥0∞) : EReal) = (G : EReal) := by
    rw [← ENNReal.ofReal_toReal htop, EReal.coe_ennreal_ofReal, ← hG,
      max_eq_left ENNReal.toReal_nonneg]
  rw [h2]
  refine (EReal.sub_le_sub le_rfl h1).trans ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

section
variable {ε : ℝ} {z₀ : Ω → EuclideanSpace ℝ (Fin n)}

/-- **Step 3, equation `eq:pr2`.** For every `κ ≥ 0` the infimum of `E[h + κ V]` over the finite
policies is `E m_κ`. The average of `m_κ` is written `E[h(z₀) + κ V(z₀)] - E gap(κ)`, which has a
meaning in `[-∞, ∞)` because `m_κ` lies below the integrable function `h(z₀) + κ V(z₀)`. -/
theorem Rules.interchange [IsProbabilityMeasure μ] (R : P.Rules μ ε z₀) {κ : ℝ} (hκ : 0 ≤ κ) :
    ⨅ z, ⨅ _ : P.FinPol μ z, ((∫ x, P.lag κ x (z x) ∂μ : ℝ) : EReal) =
      ((∫ x, P.lag κ x (z₀ x) ∂μ : ℝ) : EReal) - ((∫⁻ x, P.gap z₀ κ x ∂μ : ℝ≥0∞) : EReal) := by
  set c : ℝ := ∫ x, P.lag κ x (z₀ x) ∂μ with hc
  set G := ∫⁻ x, P.gap z₀ κ x ∂μ with hG
  have h0 : ∀ a : ℝ, (a : EReal) ≤ ⨅ z, ⨅ _ : P.FinPol μ z,
      ((∫ x, P.lag κ x (z x) ∂μ : ℝ) : EReal) → a ≤ c ∧ G ≤ ENNReal.ofReal (c - a) := by
    intro a ha
    have h1 : ∀ z, P.FinPol μ z → a ≤ ∫ x, P.lag κ x (z x) ∂μ := fun z hz =>
      EReal.coe_le_coe_iff.1 (ha.trans (iInf₂_le z hz))
    exact ⟨h1 z₀ R.base, R.toRegular.lintegral_gap_le hκ h1⟩
  by_cases hGt : G = ⊤
  · have h1 : ((⊤ : ℝ≥0∞) : EReal) = ⊤ := rfl
    rw [hGt, h1, EReal.sub_top, EReal.eq_bot_iff_forall_lt]
    intro y
    by_contra hcon
    have := (h0 y (not_lt.1 hcon)).2
    rw [hGt] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.1 this)
  have h2 : (G : EReal) = (G.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hGt, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg]
  rw [h2, ← EReal.coe_sub]
  refine le_antisymm ?_ (le_iInf₂ fun z hz => ?_)
  · by_contra hcon
    obtain ⟨a, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcon)
    obtain ⟨h5, h6⟩ := h0 a h4.le
    have h7 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h6
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 h5)] at h7
    have h8 := EReal.coe_lt_coe_iff.1 h3
    linarith
  · have h1 := (ENNReal.ofReal_le_iff_le_toReal hGt).1 (hz.ofReal_le_lintegral_gap R.base κ)
    rw [EReal.coe_le_coe_iff]
    linarith

/-- **Theorem `thm:price` (one multiplier).** Under Assumption `ass:rules`, the least value of
`E gap(κ)` over `κ ≥ 0` is `E h(z₀) - φ(ε)` and it is attained. The average of the gap is a number in
`[0, ∞]`, and the right side is a nonnegative real number (second claim). -/
theorem price [IsProbabilityMeasure μ] (R : P.Rules μ ε z₀) :
    IsLeast ((fun κ => ∫⁻ x, P.gap z₀ κ x ∂μ) '' Ici 0)
        (ENNReal.ofReal (P.Eh μ z₀ - (P.val μ ε).toReal)) ∧
      (P.val μ ε).toReal ≤ P.Eh μ z₀ := by
  have := R.noAtoms
  have hv : P.val μ ε = ((P.val μ ε).toReal : EReal) :=
    (EReal.coe_toReal R.finite.2 R.finite.1).symm
  have h0 : (P.val μ ε).toReal ≤ P.Eh μ z₀ := by
    have := val_le R.base R.base_eq.le
    rw [hv] at this; exact_mod_cast this
  have h1 : ∀ κ : ℝ, 0 ≤ κ →
      ENNReal.ofReal (P.Eh μ z₀ - (P.val μ ε).toReal) ≤ ∫⁻ x, P.gap z₀ κ x ∂μ := by
    intro κ hκ
    have h2 := price_le R.base R.base_eq hκ
    rw [hv, ← EReal.coe_sub] at h2
    rw [← EReal.real_coe_toENNReal, ← EReal.toENNReal_coe (x := ∫⁻ x, P.gap z₀ κ x ∂μ)]
    exact EReal.toENNReal_le_toENNReal h2
  refine ⟨⟨?_, ?_⟩, h0⟩
  · obtain ⟨κ, hκ, h⟩ := exists_multiplier R.slater R.finite.1 R.finite.2
    refine ⟨κ, hκ, le_antisymm ?_ (h1 κ hκ)⟩
    have h2 := R.toRegular.lintegral_gap_le hκ (a := (P.val μ ε).toReal + κ * ε) fun z hz => by
      rw [hz.integral_lag]
      have := h z hz
      linarith
    rw [R.base.integral_lag, R.base_eq] at h2
    convert h2 using 2
    ring
  · rintro _ ⟨κ, hκ, rfl⟩
    exact h1 κ hκ

/-- `z₀` is optimal, no finite policy that meets the target on average has a lower average goal. -/
def Optimal {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Ctx Ω E) (μ : Measure Ω)
    (ε : ℝ) (z₀ : Ω → E) : Prop :=
  ∀ z, P.FinPol μ z → P.EV μ z ≤ ε → P.Eh μ z₀ ≤ P.Eh μ z

/-- One multiplier proves optimality. Contexts may have atoms, and only Assumption `ass:rules`(iv) is
used. -/
theorem optimal_of_multiplier {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Ctx Ω E}
    {μ : Measure Ω} {z₀ : Ω → E} (h₀ : P.FinPol μ z₀) {ε : ℝ} (hε : P.EV μ z₀ = ε) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ᵐ x ∂μ, ∀ z ∈ P.Zb x, P.lag κ x (z₀ x) ≤ P.lag κ x z) :
    P.Optimal μ ε z₀ := by
  intro z hz hV
  have h1 := hz.ofReal_le_lintegral_gap h₀ κ
  rw [lintegral_congr_ae (g := fun _ => 0) (by
    filter_upwards [h] with x hx using gap_eq_zero_iff.2 hx), lintegral_zero,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, h₀.integral_lag, hz.integral_lag, hε] at h1
  have h2 := mul_le_mul_of_nonneg_left hV hκ
  linarith

/-- **Theorem `thm:price`, second statement.** `z₀` is optimal if and only if one single multiplier
`κ ≥ 0` makes `z₀(x)` a minimizer of `h_x + κ V_x` over `Z̄(x)` in almost every context. -/
theorem price_optimal_iff [IsProbabilityMeasure μ] (R : P.Rules μ ε z₀) :
    P.Optimal μ ε z₀ ↔
      ∃ κ : ℝ, 0 ≤ κ ∧ ∀ᵐ x ∂μ, ∀ z ∈ P.Zb x, P.lag κ x (z₀ x) ≤ P.lag κ x z := by
  constructor
  · intro h
    obtain ⟨⟨⟨κ, hκ, h1⟩, -⟩, h2⟩ := price R
    have h3 : (P.Eh μ z₀ : EReal) ≤ P.val μ ε :=
      le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 (h z hz.1 hz.2)
    rw [← EReal.coe_toReal R.finite.2 R.finite.1, EReal.coe_le_coe_iff] at h3
    have h4 : ∫⁻ x, P.gap z₀ κ x ∂μ = 0 := by
      refine (show _ = _ from h1).trans ?_
      rw [ENNReal.ofReal_eq_zero]; linarith
    rw [lintegral_eq_zero_iff (R.toRegular.gap_meas κ)] at h4
    exact ⟨κ, hκ, by filter_upwards [h4] with x hx using gap_eq_zero_iff.1 hx⟩
  · rintro ⟨κ, hκ, h⟩
    exact optimal_of_multiplier R.base R.base_eq hκ h

end

end Ctx
end SL.Targets

#print axioms SL.Targets.Ctx.val_convex
#print axioms SL.Targets.Ctx.iInf_lag_eq
#print axioms SL.Targets.Ctx.price_le
#print axioms SL.Targets.Ctx.Rules.interchange
#print axioms SL.Targets.Ctx.price
#print axioms SL.Targets.Ctx.price_optimal_iff
