import SingleLevel.LearnSplitOrder

/-! Part (d) of Theorem 1 of `research_group/learnmult_theorem/theorem.tex` (version 2, part (c) in version
1): the limit law of trained sets is stochastically at least as large as that of the price split, and the
means differ by `½ tr(𝒜_B⁻¹ Γ'_B 𝒜_B⁻¹ ℋ_B)`. `LearnSplitOrder.lean` states this for the two normal laws, here
it is stated for random variables with the laws in `theorem1abc`, and for normal data. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
/-- Two constraints without correlation give an orthonormal pair, so part (d) is not empty. -/
lemma Uncorr.exists_pair [Nontrivial L] (hU : S.Uncorr) (hpos : ∀ l, 0 < S.P.spread l (S.z S.s₀)) :
    ∃ e₁ e₂ : V m, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₂, e₁⟫_ℝ = 0 := by
  obtain ⟨l, k, hlk⟩ := exists_pair_ne L
  refine ⟨S.dirz l (S.z S.s₀), S.dirz k (S.z S.s₀), S.norm_dirz (hpos l), S.norm_dirz (hpos k), ?_⟩
  simp only [dirz, real_inner_smul_left, real_inner_smul_right, hU k l hlk.symm, mul_zero]

/-- Comparison of the limits for `Γ^tr = Γ + Γ'` with any `Γ' ⪰ 0`. -/
lemma compare_covX (h : S.Assumption1) (hS : S.Law) {G' : Matrix L L ℝ} (hG' : G'.PosSemidef)
    (hG : S.GamTr = S.Gam + G')
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Pr₁ : Measure Ω₁} {Pr₂ : Measure Ω₂}
    {X : Ω₁ → V d} {Xtr : Ω₂ → V d} (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr₁)
    (hXtr : HasLaw Xtr (multivariateGaussian 0 (S.covX S.GamTr)) Pr₂) :
    (∀ t, Pr₂.real {ω | S.half (Xtr ω) ≤ t} ≤ Pr₁.real {ω | S.half (X ω) ≤ t}) ∧
      ∫ ω, S.half (Xtr ω) ∂Pr₂ = ∫ ω, S.half (X ω) ∂Pr₁ +
        1 / 2 * ((S.restr S.A)⁻¹ * S.restr G' * (S.restr S.A)⁻¹ * S.restr S.H).trace ∧
      0 ≤ ((S.restr S.A)⁻¹ * S.restr G' * (S.restr S.A)⁻¹ * S.restr S.H).trace ∧
      (((S.restr S.A)⁻¹ * S.restr G' * (S.restr S.A)⁻¹ * S.restr S.H).trace = 0 ↔ S.restr G' = 0) := by
  have h1 := compare_laws h.posDef_A h.posDef_H (restr_posSemidef (S := S) hS.gam_posSemidef)
    (restr_posSemidef (S := S) hG')
  have hr : S.restr S.GamTr = S.restr S.Gam + S.restr G' := by
    rw [hG]; simp only [restr, Matrix.mul_add, Matrix.add_mul]
  rw [← hr] at h1
  have hm : Measurable S.half := S.continuous_half.measurable
  have e1 : ∀ t, Pr₂.real {ω | S.half (Xtr ω) ≤ t} =
      (multivariateGaussian (0 : V d) (S.covX S.GamTr)).real {x | S.half x ≤ t} := fun t => by
    rw [← hXtr.map_eq, map_measureReal_apply_of_aemeasurable hXtr.aemeasurable
      (measurableSet_le hm measurable_const)]
    rfl
  have e2 : ∀ t, Pr₁.real {ω | S.half (X ω) ≤ t} =
      (multivariateGaussian (0 : V d) (S.covX S.Gam)).real {x | S.half x ≤ t} := fun t => by
    rw [← hX.map_eq, map_measureReal_apply_of_aemeasurable hX.aemeasurable
      (measurableSet_le hm measurable_const)]
    rfl
  have e3 := hXtr.integral_comp (f := S.half) S.continuous_half.aestronglyMeasurable
  have e4 := hX.integral_comp (f := S.half) S.continuous_half.aestronglyMeasurable
  change ∫ ω, S.half (Xtr ω) ∂Pr₂ = _ at e3
  change ∫ ω, S.half (X ω) ∂Pr₁ = _ at e4
  refine ⟨fun t => ?_, ?_, h1.2.2.1, h1.2.2.2⟩
  · rw [e1, e2]; exact h1.1 t
  · rw [e3, e4]; exact h1.2.1

/-- **Theorem 1(d) of the note (part (c) in version 1), for elliptical data.** Let `A_l Σ A_kᵀ = 0` for
`k ≠ l`. Then `Γ^tr = Γ + Γ'` with `Γ' = ∑_l (g_l² / p_l) τ_l Yᵀ Ψ_l Y ⪰ 0`. If `X` and `X^tr` have the laws of
parts (a) and (b), `½ (X^tr)ᵀ ℋ_B X^tr` is stochastically at least as large as `½ Xᵀ ℋ_B X`, the mean is larger
by `½ tr(𝒜_B⁻¹ Γ'_B 𝒜_B⁻¹ ℋ_B) ≥ 0`, and this number is zero only if `Γ'_B = 0`. The factor `τ_l` is written
with an orthonormal pair `(e₁, e₂)`, any pair gives the same value, and `Uncorr.exists_pair` gives one if there
are two constraints. The last sentence of part (d), on correlated constraints, is not covered. -/
theorem Assumption1.theorem1d_rv (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (hU : S.Uncorr)
    {e₁ e₂ : V m} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₂, e₁⟫_ℝ = 0)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Pr₁ : Measure Ω₁} {Pr₂ : Measure Ω₂}
    {X : Ω₁ → V d} {Xtr : Ω₂ → V d} (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr₁)
    (hXtr : HasLaw Xtr (multivariateGaussian 0 (S.covX S.GamTr)) Pr₂) :
    S.GamTr = S.Gam + S.GamExtra (S.tau e₁ e₂) ∧ (S.GamExtra (S.tau e₁ e₂)).PosSemidef ∧
      (∀ t, Pr₂.real {ω | S.half (Xtr ω) ≤ t} ≤ Pr₁.real {ω | S.half (X ω) ≤ t}) ∧
      ∫ ω, S.half (Xtr ω) ∂Pr₂ = ∫ ω, S.half (X ω) ∂Pr₁ + 1 / 2 * ((S.restr S.A)⁻¹ *
        S.restr (S.GamExtra (S.tau e₁ e₂)) * (S.restr S.A)⁻¹ * S.restr S.H).trace ∧
      0 ≤ ((S.restr S.A)⁻¹ * S.restr (S.GamExtra (S.tau e₁ e₂)) * (S.restr S.A)⁻¹ *
        S.restr S.H).trace ∧
      (((S.restr S.A)⁻¹ * S.restr (S.GamExtra (S.tau e₁ e₂)) * (S.restr S.A)⁻¹ *
        S.restr S.H).trace = 0 ↔ S.restr (S.GamExtra (S.tau e₁ e₂)) = 0) := by
  have h1 := h.gamTr_eq hS hM.memLp hU he₁ he₂ h12
  have h2 := h.gamExtra_posSemidef (hS.p_pos h) (tau_nonneg (S := S) (hS.p_pos h) e₁ e₂)
  exact ⟨h1, h2, compare_covX h hS h2 h1 hX hXtr⟩

/-- **Theorem 1(d) of the note for normal data**, where `τ_l = 1`. -/
theorem Assumption1.theorem1d_normal [Nontrivial L] (h : S.Assumption1) (hS : S.Law)
    (hμ : S.μ = stdGaussian (V m)) (hU : S.Uncorr)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Pr₁ : Measure Ω₁} {Pr₂ : Measure Ω₂}
    {X : Ω₁ → V d} {Xtr : Ω₂ → V d} (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr₁)
    (hXtr : HasLaw Xtr (multivariateGaussian 0 (S.covX S.GamTr)) Pr₂) :
    S.GamTr = S.Gam + S.GamExtra (fun _ => 1) ∧ (S.GamExtra fun _ => 1).PosSemidef ∧
      (∀ t, Pr₂.real {ω | S.half (Xtr ω) ≤ t} ≤ Pr₁.real {ω | S.half (X ω) ≤ t}) ∧
      ∫ ω, S.half (Xtr ω) ∂Pr₂ = ∫ ω, S.half (X ω) ∂Pr₁ + 1 / 2 * ((S.restr S.A)⁻¹ *
        S.restr (S.GamExtra fun _ => 1) * (S.restr S.A)⁻¹ * S.restr S.H).trace ∧
      0 ≤ ((S.restr S.A)⁻¹ * S.restr (S.GamExtra fun _ => 1) * (S.restr S.A)⁻¹ * S.restr S.H).trace ∧
      (((S.restr S.A)⁻¹ * S.restr (S.GamExtra fun _ => 1) * (S.restr S.A)⁻¹ * S.restr S.H).trace = 0 ↔
        S.restr (S.GamExtra fun _ => 1) = 0) := by
  have h1 := h.gamTr_eq_normal hS hμ hU
  have h2 := h.gamExtra_posSemidef (hS.p_pos h) (τ := fun _ => 1) fun _ => zero_le_one
  exact ⟨h1, h2, compare_covX h hS h2 h1 hX hXtr⟩

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.theorem1d_rv
#print axioms SL.Learn.Setup.Assumption1.theorem1d_normal
