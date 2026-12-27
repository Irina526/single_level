import SingleLevel.GradientsReduce

/-! Proposition `prop:reduceNL` (b) is false for a singular shape. The paper allows "any fixed shape". -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Set

namespace SL.Grad

/-- The singular shape that keeps only the first entry. -/
noncomputable def flat : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)

lemma flat_one (v : EuclideanSpace ℝ (Fin 2)) : flat v 1 = 0 := by simp [flat]

/-- **Counterexample to `prop:reduceNL` (b) with a singular shape.** The statistic is `r(u) = |u₂|`, the
constraint is `r(u) ≤ z` with a number `z` as decision, the data have any spherical law with a tail `T`, for
instance the normal law, and the ellipsoids have center zero and are flat in the second entry. All
other conditions of (b) hold, and no size has the feasible region of the chance constraint. -/
theorem reduce_b_singular {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hμ : Mult.Spherical μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T) {ε q : ℝ} (h0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hq : IsQuantile μ (fun u => |u 1|) ε q) :
    (∃ u : EuclideanSpace ℝ (Fin 2), q < |u 1|) ∧ |(0 : EuclideanSpace ℝ (Fin 2)) 1| ≤ q ∧
      ∀ ρ : ℝ, {z : ℝ | ∀ u ∈ Ellipsoid 0 flat ρ, |u 1| - z ≤ 0}
        ≠ {z : ℝ | μ.real {u | 0 < |u 1| - z} ≤ ε} := by
  have hq0 : 0 < q := by
    by_contra hcon
    push Not at hcon
    have h1 := hT (EuclideanSpace.single 1 1) (by simp) 0
    rw [(hμ.ellTail hT).half] at h1
    have h2 : μ.real {v | 0 < ⟪v, EuclideanSpace.single 1 (1 : ℝ)⟫_ℝ} ≤ μ.real {u | q < |u 1|} :=
      measureReal_mono fun v hv => by
        have hv : 0 < v 1 := by simpa [EuclideanSpace.inner_single_right] using hv
        exact lt_of_le_of_lt hcon (abs_pos.2 hv.ne')
    have h3 : μ.real {u | q < |u 1|} ≤ ε := hq.1
    linarith
  refine ⟨⟨EuclideanSpace.single 1 (q + 1), ?_⟩, by simpa using hq0.le, fun ρ h => ?_⟩
  · have h1 : (EuclideanSpace.single 1 (q + 1) : EuclideanSpace ℝ (Fin 2)) 1 = q + 1 := by simp
    rw [h1]
    exact lt_of_lt_of_le (lt_add_one q) (le_abs_self _)
  · have h1 : (0 : ℝ) ∈ {z : ℝ | ∀ u ∈ Ellipsoid 0 flat ρ, |u 1| - z ≤ 0} := by
      rintro u ⟨v, -, rfl⟩
      simp [flat_one]
    rw [h] at h1
    have h2 := (chance_iff (χ := fun z w : ℝ => w - z) (by linarith) h0 hq (z := 0)
      (fun a b hab => sub_le_sub_right hab _) (fun w => by fun_prop)).1 h1
    simp only [sub_zero] at h2
    linarith

#print axioms reduce_b_singular

end SL.Grad
