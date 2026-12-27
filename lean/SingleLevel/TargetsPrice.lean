import SingleLevel.TargetsSelect
import SingleLevel.TargetsLyapunov

/-! Appendix `app:targets`, Section `app:price`. Definitions and Steps 1 to 3 of the proof of Theorem
`thm:price` (one multiplier for all contexts). The theorem itself is in `TargetsPriceThm.lean`. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace SL.Targets

/-- The data of Appendix `app:targets`, seen from the contexts. `Z x` is the set `Z(x)`, `h x z` the
goal `h_x(z)`, `V x z` the risk `V_x(z)` and `vbar` the cap. -/
structure Ctx (Ω E : Type*) where
  Z : Ω → Set E
  h : Ω → E → ℝ
  V : Ω → E → ℝ
  vbar : ℝ

namespace Ctx
variable {Ω E : Type*} (P : Ctx Ω E)

/-- `Z̄(x) = {z ∈ Z(x) | V_x(z) ≤ v̄}`. -/
def Zb (x : Ω) : Set E := {z | z ∈ P.Z x ∧ P.V x z ≤ P.vbar}

/-- `h_x(z) + κ V_x(z)`. -/
def lag (κ : ℝ) (x : Ω) (z : E) : ℝ := P.h x z + κ * P.V x z

/-- `m_κ(x)`, the infimum of `h_x + κ V_x` over `Z̄(x)`. It may be `-∞`. -/
noncomputable def m (κ : ℝ) (x : Ω) : EReal := ⨅ z ∈ P.Zb x, (P.lag κ x z : EReal)

/-- `gap_x(κ) = h_x(z₀(x)) + κ V_x(z₀(x)) - m_κ(x)`, a number in `[0, ∞]`. -/
noncomputable def gap (z₀ : Ω → E) (κ : ℝ) (x : Ω) : ℝ≥0∞ :=
  ((P.lag κ x (z₀ x) : EReal) - P.m κ x).toENNReal

variable [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure Ω)

/-- A finite policy, a measurable choice `z(x) ∈ Z̄(x)` with finite averages. -/
structure FinPol (z : Ω → E) : Prop where
  meas : Measurable z
  mem : ∀ x, z x ∈ P.Zb x
  int_h : Integrable (fun x => P.h x (z x)) μ
  int_V : Integrable (fun x => P.V x (z x)) μ

/-- `E h(z)`. -/
noncomputable def Eh (z : Ω → E) : ℝ := ∫ x, P.h x (z x) ∂μ
/-- `E V(z)`. -/
noncomputable def EV (z : Ω → E) : ℝ := ∫ x, P.V x (z x) ∂μ

/-- `φ(β)`, the infimum of `E h` over the finite policies with `E V ≤ β`. -/
noncomputable def val (β : ℝ) : EReal := ⨅ z, ⨅ _ : P.FinPol μ z ∧ P.EV μ z ≤ β, (P.Eh μ z : EReal)

/-- The measurability part of Assumption `ass:rules`(i), without the condition on atoms, and a finite
policy `z₀`. Lower semicontinuity is asked on `Z(x)` only. -/
structure Regular [TopologicalSpace E] (z₀ : Ω → E) : Prop where
  complete : μ.IsComplete
  closed : ∀ x, IsClosed (P.Z x)
  graph : MeasurableSet {p : Ω × E | p.2 ∈ P.Z p.1}
  h_meas : Measurable fun p : Ω × E => P.h p.1 p.2
  V_meas : Measurable fun p : Ω × E => P.V p.1 p.2
  h_lsc : ∀ x, LowerSemicontinuousOn (P.h x) (P.Z x)
  V_lsc : ∀ x, LowerSemicontinuousOn (P.V x) (P.Z x)
  base : P.FinPol μ z₀

/-- **Assumption `ass:rules`.** The paper also asks `ε < v̄ < 1`, which is not needed. -/
structure Rules [TopologicalSpace E] (ε : ℝ) (z₀ : Ω → E) : Prop extends P.Regular μ z₀ where
  noAtoms : NoAtoms μ
  slater : ∃ z, P.FinPol μ z ∧ P.EV μ z < ε
  finite : P.val μ ε ≠ ⊥ ∧ P.val μ ε ≠ ⊤
  base_eq : P.EV μ z₀ = ε

variable {P μ}

lemma FinPol.int_lag {z : Ω → E} (hz : P.FinPol μ z) (κ : ℝ) :
    Integrable (fun x => P.lag κ x (z x)) μ := hz.int_h.add (hz.int_V.const_mul κ)

lemma FinPol.integral_lag {z : Ω → E} (hz : P.FinPol μ z) (κ : ℝ) :
    ∫ x, P.lag κ x (z x) ∂μ = P.Eh μ z + κ * P.EV μ z := by
  simp only [lag, Eh, EV]
  rw [integral_add hz.int_h (hz.int_V.const_mul κ), integral_const_mul]

/-! ### Step 1 -/

/-- **Step 1, mixing.** Without atoms two finite policies can be mixed so that both averages are the
weighted averages. -/
lemma FinPol.mix [IsFiniteMeasure μ] [NoAtoms μ] {z₁ z₂ : Ω → E} (h₁ : P.FinPol μ z₁)
    (h₂ : P.FinPol μ z₂) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ∃ z, P.FinPol μ z ∧ P.Eh μ z = w * P.Eh μ z₁ + (1 - w) * P.Eh μ z₂ ∧
      P.EV μ z = w * P.EV μ z₁ + (1 - w) * P.EV μ z₂ := by
  classical
  obtain ⟨A, hA, h⟩ := lyapunov_fraction (μ := μ) (ι := Bool)
    (f := fun i x => bif i then P.h x (z₁ x) - P.h x (z₂ x) else P.V x (z₁ x) - P.V x (z₂ x))
    (fun i => by cases i; exacts [h₁.int_V.sub h₂.int_V, h₁.int_h.sub h₂.int_h]) h0 h1
  have key : ∀ F : Ω → E → ℝ, Integrable (fun x => F x (z₁ x)) μ →
      Integrable (fun x => F x (z₂ x)) μ →
      ∫ x in A, (F x (z₁ x) - F x (z₂ x)) ∂μ = w * ∫ x, (F x (z₁ x) - F x (z₂ x)) ∂μ →
      Integrable (fun x => F x (A.piecewise z₁ z₂ x)) μ ∧ ∫ x, F x (A.piecewise z₁ z₂ x) ∂μ =
        w * ∫ x, F x (z₁ x) ∂μ + (1 - w) * ∫ x, F x (z₂ x) ∂μ := by
    intro F i₁ i₂ h3
    have h4 : (fun x => F x (A.piecewise z₁ z₂ x)) =
        fun x => A.indicator (fun x => F x (z₁ x) - F x (z₂ x)) x + F x (z₂ x) := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    have i₃ : Integrable (A.indicator fun x => F x (z₁ x) - F x (z₂ x)) μ :=
      (i₁.sub i₂).indicator hA
    rw [h4]
    refine ⟨i₃.add i₂, ?_⟩
    rw [integral_add i₃ i₂, integral_indicator hA, h3, integral_sub i₁ i₂]
    ring
  obtain ⟨a1, a2⟩ := key P.h h₁.int_h h₂.int_h (h true)
  obtain ⟨b1, b2⟩ := key P.V h₁.int_V h₂.int_V (h false)
  refine ⟨A.piecewise z₁ z₂, ⟨h₁.meas.piecewise hA h₂.meas, fun x => ?_, a1, b1⟩, a2, b2⟩
  by_cases hx : x ∈ A
  · simpa [hx] using h₁.mem x
  · simpa [hx] using h₂.mem x

lemma val_le {z : Ω → E} (hz : P.FinPol μ z) {β : ℝ} (hβ : P.EV μ z ≤ β) :
    P.val μ β ≤ P.Eh μ z := iInf₂_le z ⟨hz, hβ⟩

lemma val_lt_iff {β y : ℝ} :
    P.val μ β < y ↔ ∃ z, P.FinPol μ z ∧ P.EV μ z ≤ β ∧ P.Eh μ z < y := by
  simp only [val, iInf_lt_iff, EReal.coe_lt_coe_iff, exists_prop, and_assoc]

/-- **Step 1, `φ` is convex.** This is the inequality `φ(wβ₁ + (1-w)β₂) ≤ w φ(β₁) + (1-w) φ(β₂)` in
the form that also has a meaning for infinite values. -/
theorem val_convex [IsFiniteMeasure μ] [NoAtoms μ] {β₁ β₂ y₁ y₂ w : ℝ} (h0 : 0 < w) (h1 : w < 1)
    (h₁ : P.val μ β₁ < y₁) (h₂ : P.val μ β₂ < y₂) :
    P.val μ (w * β₁ + (1 - w) * β₂) < (w * y₁ + (1 - w) * y₂ : ℝ) := by
  obtain ⟨z₁, hz₁, hV₁, hh₁⟩ := val_lt_iff.1 h₁
  obtain ⟨z₂, hz₂, hV₂, hh₂⟩ := val_lt_iff.1 h₂
  obtain ⟨z, hz, h3, h4⟩ := hz₁.mix hz₂ h0.le h1.le
  have h5 : 0 < 1 - w := by linarith
  refine val_lt_iff.2 ⟨z, hz, ?_, ?_⟩
  · rw [h4]; gcongr
  · rw [h3]; gcongr

/-! ### Step 2 -/

/-- **Step 2, a multiplier.** `-κ` is a subgradient of `φ` at `ε`, in the form
`φ(ε) ≤ E h + κ (E V - ε)` for all finite policies. -/
theorem exists_multiplier [IsFiniteMeasure μ] [NoAtoms μ] {ε : ℝ}
    (hs : ∃ z, P.FinPol μ z ∧ P.EV μ z < ε) (hbot : P.val μ ε ≠ ⊥) (htop : P.val μ ε ≠ ⊤) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z, P.FinPol μ z → (P.val μ ε).toReal ≤ P.Eh μ z + κ * (P.EV μ z - ε) := by
  set f : ℝ := (P.val μ ε).toReal with hf
  have hfv : P.val μ ε = (f : EReal) := (EReal.coe_toReal htop hbot).symm
  have h1 : ∀ z, P.FinPol μ z → P.EV μ z ≤ ε → f ≤ P.Eh μ z := fun z hz h => by
    have := val_le hz h
    rw [hfv] at this; exact_mod_cast this
  -- the slopes to the left of `ε`
  set S : Set ℝ := {t | ∃ z, P.FinPol μ z ∧ P.EV μ z < ε ∧ t = (P.Eh μ z - f) / (ε - P.EV μ z)} with hS
  have hSn : S.Nonempty := by
    obtain ⟨z, hz, h⟩ := hs
    exact ⟨_, z, hz, h, rfl⟩
  have hS0 : ∀ t ∈ S, 0 ≤ t := by
    rintro _ ⟨z, hz, h, rfl⟩
    exact div_nonneg (sub_nonneg.2 (h1 z hz h.le)) (sub_nonneg.2 h.le)
  refine ⟨sInf S, le_csInf hSn hS0, fun z hz => ?_⟩
  rcases lt_trichotomy (P.EV μ z) ε with h | h | h
  · have h2 : sInf S ≤ (P.Eh μ z - f) / (ε - P.EV μ z) := csInf_le ⟨0, hS0⟩ ⟨z, hz, h, rfl⟩
    rw [le_div_iff₀ (sub_pos.2 h)] at h2
    linarith
  · rw [h, sub_self, mul_zero, add_zero]; exact h1 z hz h.le
  · have h2 : (f - P.Eh μ z) / (P.EV μ z - ε) ≤ sInf S := by
      refine le_csInf hSn ?_
      rintro _ ⟨z', hz', h', rfl⟩
      have h3 : 0 < P.EV μ z - ε := sub_pos.2 h
      have h4 : 0 < ε - P.EV μ z' := sub_pos.2 h'
      have h5 : 0 < P.EV μ z - P.EV μ z' := by linarith
      rw [div_le_div_iff₀ h3 h4]
      -- mix so that the average risk is `ε`
      obtain ⟨y, hy, hy1, hy2⟩ := hz'.mix hz (w := (P.EV μ z - ε) / (P.EV μ z - P.EV μ z'))
        (div_nonneg h3.le h5.le) ((div_le_one h5).2 (by linarith))
      have h6 : P.EV μ y = ε := by rw [hy2]; field_simp; ring
      have h7 := h1 y hy h6.le
      rw [hy1] at h7
      have h8 : f * (P.EV μ z - P.EV μ z') ≤
          (P.EV μ z - ε) * P.Eh μ z' + (ε - P.EV μ z') * P.Eh μ z := by
        have h9 := mul_le_mul_of_nonneg_right h7 h5.le
        have h10 : ((P.EV μ z - ε) / (P.EV μ z - P.EV μ z') * P.Eh μ z' +
            (1 - (P.EV μ z - ε) / (P.EV μ z - P.EV μ z')) * P.Eh μ z) * (P.EV μ z - P.EV μ z') =
            (P.EV μ z - ε) * P.Eh μ z' + (ε - P.EV μ z') * P.Eh μ z := by
          field_simp; ring
        rwa [h10] at h9
      nlinarith
    rw [div_le_iff₀ (sub_pos.2 h)] at h2
    linarith

/-- **Step 2, equation `eq:pr1`.** The infimum of `E[h + κ V]` over the finite policies is
`φ(ε) + κ ε`. -/
theorem iInf_lag_eq {ε κ : ℝ} (hκ : 0 ≤ κ) (hbot : P.val μ ε ≠ ⊥) (htop : P.val μ ε ≠ ⊤)
    (h : ∀ z, P.FinPol μ z → (P.val μ ε).toReal ≤ P.Eh μ z + κ * (P.EV μ z - ε)) :
    ⨅ z, ⨅ _ : P.FinPol μ z, ((∫ x, P.lag κ x (z x) ∂μ : ℝ) : EReal) =
      (((P.val μ ε).toReal + κ * ε : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun z hz => ?_)
  · refine le_of_forall_gt fun c hc => ?_
    induction c with
    | bot => exact absurd hc not_lt_bot
    | top =>
      obtain ⟨z, hz⟩ : ∃ z, P.FinPol μ z := by
        by_contra hcon
        push Not at hcon
        refine htop ?_
        simp only [val, iInf_eq_top]
        exact fun z hz => absurd hz.1 (hcon z)
      exact (iInf₂_le z hz).trans_lt (EReal.coe_lt_top _)
    | coe c =>
      have h1 : P.val μ ε < ((c - κ * ε : ℝ) : EReal) := by
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
        have := EReal.coe_lt_coe_iff.1 hc
        linarith
      obtain ⟨z, hz, hV, hh⟩ := val_lt_iff.1 h1
      refine (iInf₂_le z hz).trans_lt ?_
      rw [hz.integral_lag, EReal.coe_lt_coe_iff]
      have := mul_le_mul_of_nonneg_left hV hκ
      linarith
  · rw [hz.integral_lag, EReal.coe_le_coe_iff]
    have := h z hz
    linarith

end Ctx
end SL.Targets
