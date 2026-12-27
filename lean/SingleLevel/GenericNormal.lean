import SingleLevel.GenericCorB
import SingleLevel.GenericC
import SingleLevel.Normal

/-! The standard normal tail satisfies all assumptions of Theorem 19 and Corollary 20. -/

open scoped InnerProductSpace ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- **`NiceTail` is no extra assumption.** The tail of a law with mean zero and variance one satisfies
the two Chebyshev bounds and lies in `[0, 1]`. So `NiceTail` only asks for the two properties that
Theorem 19 and Corollary 20 state, two continuous derivatives and `T' < 0`. -/
theorem niceTail_of_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : variance id μ = 1)
    (hs : ContDiff ℝ 2 fun x => μ.real (Set.Ioi x))
    (hd : ∀ x, deriv (fun x => μ.real (Set.Ioi x)) x < 0) :
    NiceTail fun x => μ.real (Set.Ioi x) := by
  have cheb : ∀ x : ℝ, 0 < x → μ.real {y | x ≤ |y|} ≤ 1 / x ^ 2 := by
    intro x hx
    have h3 := meas_ge_le_variance_div_sq h2 hx
    simp only [id, h0, sub_zero] at h3
    rw [h1] at h3
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  refine ⟨hs, hd, fun x => measureReal_nonneg, fun x => measureReal_le_one, fun x hx => ?_,
    fun x hx => ?_⟩
  · refine (measureReal_mono fun y hy => ?_).trans (cheb x hx)
    exact (le_of_lt hy).trans (le_abs_self y)
  · rw [← probReal_compl_eq_one_sub measurableSet_Ioi, Set.compl_Ioi]
    have h := cheb _ (neg_pos.2 hx)
    rw [neg_sq] at h
    refine (measureReal_mono fun y hy => ?_).trans h
    have hy : y ≤ x := hy
    exact (neg_le_neg hy).trans (neg_le_abs y)

/-- The tail of the standard normal law. -/
noncomputable def normalTail (x : ℝ) : ℝ := 1 - Phi x

lemma normalTail_hasDeriv (x : ℝ) : HasDerivAt normalTail (-phi x) x := (Phi_hasDeriv x).const_sub 1

lemma normalTail_eq (x : ℝ) : normalTail x = (gaussianReal 0 1).real (Set.Ioi x) := by
  have := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Iic (a := x))
  rw [normalTail, Phi, ← this, Set.compl_Iic]

/-- **The assumptions `NiceTail` hold for the standard normal tail.** -/
theorem niceTail_normal : NiceTail normalTail := by
  have hT : normalTail = fun x => (gaussianReal 0 1).real (Set.Ioi x) := funext normalTail_eq
  have hd : deriv normalTail = fun x => -phi x := funext fun x => (normalTail_hasDeriv x).deriv
  have h1 := niceTail_of_law (gaussianReal 0 1) (memLp_id_gaussianReal 2) integral_id_gaussianReal
    (by simp [variance_id_gaussianReal]) (by
      rw [← hT, show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun x => (normalTail_hasDeriv x).differentiableAt, by simp, ?_⟩
      rw [hd]
      have : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
      rw [this]; fun_prop) (fun x => by
      rw [← hT, hd]; exact neg_neg_of_pos (phi_pos x))
  rwa [← hT] at h1

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- **Corollary 20 for normal data**, certain cost. Nothing is assumed about the law. -/
theorem one_size_suboptimal_normal [Fintype L] [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (z₀ : V n), P.RCSol (fun _ => ρ) p.1 p.2 z₀ →
      P.risk normalTail p.1 z₀ ≤ ε →
      (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z₀ ∧ P.Tight ρ p.1 k z₀) →
      (∀ l, P.Tight ρ p.1 l z₀ → 0 < P.spread l z₀) →
      ∃ z' ∈ P.Z, ∃ s' : L → ℝ, ⟪p.2, z'⟫_ℝ < ⟪p.2, z₀⟫_ℝ ∧ P.RCFeas s' p.1 z' ∧
        (∀ z'', P.RCFeas s' p.1 z'' → P.risk normalTail p.1 z'' ≤ ε) ∧
        (Bornology.IsBounded P.Z → (∃ z, P.RCSol s' p.1 p.2 z) ∧ ∀ z, P.RCSol s' p.1 p.2 z →
          ⟪p.2, z⟫_ℝ < ⟪p.2, z₀⟫_ℝ ∧ P.risk normalTail p.1 z ≤ ε) :=
  P.one_size_suboptimal niceTail_normal ε

end Ell
end SL

#print axioms SL.niceTail_of_law
#print axioms SL.niceTail_normal
#print axioms SL.Ell.one_size_suboptimal_normal
