import Mathlib

/-! Training a set on cost with a CVaR constraint, at fixed prices, is a price-weighted regression:
the two problems have the same value and the same best shapes, up to a common shift. -/

open MeasureTheory

namespace SL

variable {V Ω : Type*} [AddCommGroup V] [Module ℝ V] [MeasurableSpace Ω] {μ : Measure Ω}

/-- `CVaR_η` of the worst violation is at most zero, in the form used in training:
`α + E(worst - α)₊ / η ≤ 0` for some threshold `α`. -/
def CVaRFeas (μ : Measure Ω) (worst : Ω → V → ℝ) (η : ℝ) (s : V) : Prop :=
  ∃ α : ℝ, α + 1 / η * ∫ ω, max (worst ω s - α) 0 ∂μ ≤ 0

/-- Cost plus `1/η` times the mean worst violation. With the sum over the limits in place of the
worst one this is the price-weighted quantile regression at level `η`. -/
noncomputable def regression (μ : Measure Ω) (cost : V →ₗ[ℝ] ℝ) (worst : Ω → V → ℝ) (η : ℝ) (s : V) :
    ℝ := cost s + 1 / η * ∫ ω, max (worst ω s) 0 ∂μ

variable {one : V} {cost : V →ₗ[ℝ] ℝ} {worst : Ω → V → ℝ} {η : ℝ}

/-- `one` adds the same protection to every limit in every context. It costs `1` per unit (prices sum
to one) and lowers every violation by the same amount. -/
theorem feasible_to_regression (h1 : cost one = 1)
    (hw : ∀ ω s (u : ℝ), worst ω (s + u • one) = worst ω s - u) {s : V}
    (hs : CVaRFeas μ worst η s) : ∃ u : ℝ, regression μ cost worst η (s + u • one) ≤ cost s := by
  obtain ⟨α, hα⟩ := hs
  refine ⟨α, ?_⟩
  simp only [regression, hw, map_add, map_smul, h1, smul_eq_mul, mul_one]
  linarith

theorem regression_to_feasible (h1 : cost one = 1)
    (hw : ∀ ω s (u : ℝ), worst ω (s + u • one) = worst ω s - u) (s : V) :
    ∃ u : ℝ, CVaRFeas μ worst η (s + u • one) ∧ cost (s + u • one) = regression μ cost worst η s := by
  refine ⟨1 / η * ∫ ω, max (worst ω s) 0 ∂μ, ⟨-(1 / η * ∫ ω, max (worst ω s) 0 ∂μ), ?_⟩, ?_⟩
  · simp only [hw, sub_neg_eq_add, sub_add_cancel]; linarith
  · simp only [regression, map_add, map_smul, h1, smul_eq_mul, mul_one]

/-- **Training = regression.** Let `S` be a class of rules that is closed under common shifts. A
number is a lower bound for the cost of trained rules exactly if it is one for the regression. So the
two best values agree, and by the two lemmas above a best rule of one problem becomes a best rule of
the other by a common shift. -/
theorem training_eq_regression (h1 : cost one = 1)
    (hw : ∀ ω s (u : ℝ), worst ω (s + u • one) = worst ω s - u) {S : Set V}
    (hS : ∀ s ∈ S, ∀ u : ℝ, s + u • one ∈ S) (v : ℝ) :
    (∀ s ∈ S, CVaRFeas μ worst η s → v ≤ cost s) ↔ ∀ s ∈ S, v ≤ regression μ cost worst η s := by
  constructor
  · intro h s hs
    obtain ⟨u, hf, hc⟩ := regression_to_feasible (μ := μ) (η := η) h1 hw s
    exact hc ▸ h _ (hS s hs u) hf
  · intro h s hs hf
    obtain ⟨u, hu⟩ := feasible_to_regression h1 hw hf
    exact (h _ (hS s hs u)).trans hu

end SL

#print axioms SL.training_eq_regression
