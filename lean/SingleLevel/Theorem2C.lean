import SingleLevel.Normal

/-! Theorem 2(c): no tight uncertain limit, nothing to gain. -/

open scoped InnerProductSpace

namespace SL
namespace Prob
variable {n : ℕ} {J L : Type*} (P : Prob n J L)
local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2(c).** If no uncertain limit is tight at a robust decision (for any protections `s`),
it is the cheapest of all decisions that satisfy the certain constraints. So no set helps. -/
theorem no_tight_limit [Finite J] [Finite L] {s : L → ℝ} {c z : V n} (h : P.Robust s c z)
    (hno : ∀ l, ⟪P.a l, z⟫_ℝ ≠ P.b l - s l * P.σ l) {w : V n} (hw : P.InZ w) :
    ⟪c, z⟫_ℝ ≤ ⟪c, w⟫_ℝ := by
  have h1 : 0 ≤ ⟪c, w - z⟫_ℝ := by
    refine IsSol.inner_nonneg h fun i hi => ?_
    rcases i with j | l
    · have hz : ⟪P.d j, z⟫_ℝ = P.δ j := hi
      change ⟪P.d j, w - z⟫_ℝ ≤ 0
      rw [inner_sub_right, hz]; linarith [hw j]
    · exact absurd hi (hno l)
  rw [inner_sub_right] at h1
  linarith
end Prob
end SL

#print axioms SL.Prob.no_tight_limit
