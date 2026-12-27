import SingleLevel.ConvexThreshold

/-! Text before `thm:convexrisk`. "If the data multiply the decision, the cost need not be a convex function
of the protections", also when the risks are convex. The example is `max z` subject to `u z ≤ 1` with one
standard normal `u`. Here `C(s) = -1/s`, which is strictly concave, and the risks are convex at every level
up to `T(√2)`. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult

/-- One constraint `u z ≤ b` with a standard normal `u`, and `Z = ℝ`. -/
noncomputable def exOne : Ell 1 1 Empty Unit where
  d := nofun
  δ := nofun
  a := fun _ => 0
  B := fun _ => ContinuousLinearMap.id ℝ _

/-- `max z`. -/
noncomputable def cOne : V 1 := !₂[-1]

lemma one_c (z : V 1) : ⟪cOne, z⟫_ℝ = -z 0 := by simp [cOne, PiLp.inner_apply]

lemma one_spread (z : V 1) : exOne.spread () z = |z 0| := by
  simp [exOne, Ell.spread, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

lemma one_feas {s : ℝ} (z : V 1) :
    exOne.RCFeas (fun _ => s) (fun _ => 1) z ↔ s * |z 0| ≤ 1 := by
  have hZ : z ∈ exOne.Z := fun j => j.elim
  have h : ∀ l : Unit, ⟪exOne.a l, z⟫_ℝ + s * exOne.spread l z ≤ 1 ↔ s * |z 0| ≤ 1 := fun l => by
    rw [one_spread, show exOne.a l = 0 from rfl, inner_zero_left, zero_add]
  exact ⟨fun h1 => (h ()).1 (h1.2 ()), fun h1 => ⟨hZ, fun l => (h l).2 h1⟩⟩

/-- `C(s) = -1/s`. -/
lemma one_val {s : ℝ} (hs : 0 < s) :
    val exOne (fun _ => s) (fun _ => 1) cOne = ((-(1 / s) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_)
  · have hf : exOne.RCFeas (fun _ => s) (fun _ => 1) (!₂[1 / s] : V 1) := by
      rw [one_feas]; simp [abs_of_pos hs, hs.ne']
    refine (val_le exOne hf).trans (le_of_eq ?_)
    rw [one_c]; simp
  · have hz : exOne.RCFeas (fun _ => s) (fun _ => 1) z := hz
    rw [one_feas] at hz
    rw [one_c, neg_le_neg_iff, le_div_iff₀ hs]
    nlinarith [le_abs_self (z 0)]

lemma one_nu2 (l : Unit) : nu2 exOne l = 0 := by
  rw [nu2, show exOne.a l = 0 from rfl, inner_zero_left]

/-- The risks are convex at every level `0 < P ≤ T(√2)`, and the cost is a strictly concave function of
the protection, not a convex one. -/
theorem cost_not_convex_in_protections :
    (∀ p, 0 < p → p ≤ normalTail √2 → ConvexRisks exOne normalTail (fun _ => 1) p) ∧
    (∀ s, 0 < s → val exOne (fun _ => s) (fun _ => 1) cOne = ((-(1 / s) : ℝ) : EReal)) ∧
    ∀ s t : ℝ, 0 < s → 0 < t → s ≠ t → (-(1 / s) + -(1 / t)) / 2 < -(1 / ((s + t) / 2)) := by
  refine ⟨fun p h0 h1 => ?_, fun s => one_val, fun s t hs ht hne => ?_⟩
  · have h2 : 0 < √(2 : ℝ) := by positivity
    have hp : p < 1 / 2 := h1.trans_lt (by
      rw [← ellTail_normal.half]; exact normalTail_strictAnti h2)
    refine threshold_a h0 hp (fun _ => one_pos) (fun _ => Function.injective_id) fun l => ?_
    have h3 : thrA (nu2 exOne l) = √2 := by
      rw [one_nu2, thrA, Real.sqrt_zero, zero_add, zero_add,
        show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    rw [h3]
    rw [← (tinv_spec ellTail_normal h0 hp.le).2] at h1
    exact normalTail_strictAnti.le_iff_ge.1 h1
  · have h1 : 0 < (s - t) ^ 2 := by have := sub_ne_zero.2 hne; positivity
    have h2 : -(1 / ((s + t) / 2)) - (-(1 / s) + -(1 / t)) / 2 =
        (s - t) ^ 2 / (2 * s * t * (s + t)) := by
      have := hs.ne'; have := ht.ne'; have := (add_pos hs ht).ne'
      field_simp; ring
    have h3 : 0 < (s - t) ^ 2 / (2 * s * t * (s + t)) := by positivity
    linarith

end Mult
end SL

#print axioms SL.Mult.cost_not_convex_in_protections
