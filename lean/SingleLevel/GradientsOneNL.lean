import SingleLevel.TargetsTest

/-! Theorem `thm:oneNL`, one constraint that is not linear in the data. The first-order test
`thm:test`(a) that its proof uses is `SL.Targets.test_a`, proved in `TargetsTest.lean`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory SL.Targets

namespace SL.Grad

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient of the constraint at the worst-case points, averaged with the measure `μ`. -/
noncomputable def awc [MeasurableSpace U] (ψ : E → U → ℝ) (z₀ : E) (μ : Measure U) [CompleteSpace E] : E :=
  ∫ u, gradient (fun z => ψ z u) z₀ ∂μ

/-- **Theorem `thm:oneNL`, equation `eq:oneNL`.** It holds for every real `κ` and all vectors. -/
theorem oneNL_identity {gt gV aw ac ζ : E} {y ω : ℝ} (hV : gV = ω • ac) (hkkt : -gt = y • aw + ζ) (κ : ℝ) :
    -gt - κ • gV = ζ + (y - κ * ω) • aw + (κ * ω) • (aw - ac) := by
  rw [hkkt, hV]; module

variable [FiniteDimensional ℝ E]

/-- **Theorem `thm:oneNL`, the test fails.** No real `κ`, of either sign, passes the test. -/
theorem oneNL_test_fails {Z : Set E} {t V : E → ℝ} {z₀ ζ aw ac : E} {y ω : ℝ}
    (hV : gradient V z₀ = ω • ac) (hkkt : -gradient t z₀ = y • aw + ζ) (hζ : ζ ∈ RegNormal Z z₀)
    (hy : 0 < y) {N : Submodule ℝ E} (hN : (N : Set E) = RegNormal Z z₀)
    (hind : ∀ α β : ℝ, α • aw + β • ac ∈ N → α = 0 ∧ β = 0) (κ : ℝ) :
    ¬ Test Z t V κ z₀ := by
  intro h
  rw [Test, ← hN, hV, hkkt] at h
  rw [← hN] at hζ
  have h1 : y • aw + (-(κ * ω)) • ac ∈ N := by
    have := N.sub_mem h hζ
    convert this using 1; module
  exact hy.ne' (hind _ _ h1).1

/-- **Theorem `thm:oneNL`, the calibrated size is not optimal.** `t` is the guaranteed cost, which is the
goal because the average cost has no weight. `CondA` collects the differentiability and regularity
conditions of `thm:test`(a). -/
theorem oneNL {Z : Set E} [MeasurableSpace U] {ψ : E → U → ℝ} {μ : Measure U}
    {t V : E → ℝ} {ε : ℝ} {z₀ ζ ac : E} {y ω : ℝ}
    (C : CondA Z t V ε z₀) (hz₀ : z₀ ∈ Z) (hε : V z₀ ≤ ε)
    (hV : gradient V z₀ = ω • ac) (hkkt : -gradient t z₀ = y • awc ψ z₀ μ + ζ)
    (hζ : ζ ∈ RegNormal Z z₀) (hy : 0 < y) {N : Submodule ℝ E} (hN : (N : Set E) = RegNormal Z z₀)
    (hind : ∀ α β : ℝ, α • awc ψ z₀ μ + β • ac ∈ N → α = 0 ∧ β = 0) :
    ∃ z ∈ Z, V z ≤ ε ∧ t z < t z₀ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨κ, -, h, -⟩ := test_a C hz₀ hε hcon
  exact oneNL_test_fails hV hkkt hζ hy hN hind κ h

#print axioms oneNL_identity
#print axioms oneNL_test_fails
#print axioms oneNL

end SL.Grad
