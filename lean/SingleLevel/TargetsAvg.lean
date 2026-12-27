import SingleLevel.TargetsTheil

/-! Appendix `app:targets`. Proposition `prop:avg` (the average cost counts), the example after it, and
Lemma `lem:news` (newsvendor). -/

open Set MeasureTheory Filter Topology ProbabilityTheory

namespace SL.Targets

section avg
variable {Y : Type*} (Z : Set Y) (fbar σ : Y → ℝ) (ν : Measure ℝ) (ε γ : ℝ)

/-- A decision `y ∈ Z` and a guaranteed cost `t` that meet the target. -/
def Meets (y : Y) (t : ℝ) : Prop := y ∈ Z ∧ ν.real {e | t < fbar y + σ y * e} ≤ ε

/-- The goal `t + γ E f`. -/
noncomputable def goal (y : Y) (t : ℝ) : ℝ := t + γ * ∫ e, (fbar y + σ y * e) ∂ν

variable {Z fbar σ ν ε γ}

/-- Proposition `prop:one` for the constraint `f̄(z) - t + σ(z) ξ ≤ 0`. -/
lemma meets_iff (hanti : StrictAnti (tail ν)) {ρ : ℝ} (hρ : tail ν ρ = ε)
    (hσ : ∀ y ∈ Z, 0 < σ y) {y : Y} {t : ℝ} : Meets Z fbar σ ν ε y t ↔ y ∈ Z ∧ fbar y + ρ * σ y ≤ t := by
  refine and_congr_right fun hy => ?_
  have h0 := hσ y hy
  have h1 : {e | t < fbar y + σ y * e} = Ioi ((t - fbar y) / σ y) := by
    ext e
    simp only [mem_ofPred_eq, mem_Ioi]
    rw [div_lt_iff₀ h0]
    constructor <;> intro h <;> linarith
  rw [h1, ← tail, ← hρ, hanti.le_iff_ge, le_div_iff₀ h0]
  constructor <;> intro h <;> linarith

lemma goal_eq [IsProbabilityMeasure ν] (hi : Integrable (fun e => e) ν) (h0 : ∫ e, e ∂ν = 0)
    (y : Y) (t : ℝ) : goal fbar σ ν γ y t = t + γ * fbar y := by
  rw [goal, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul, h0]
  simp

/-- **Proposition `prop:avg`, first claim.** The lowest guaranteed cost of `y` is `f̄(y) + ρ σ(y)`, and a
decision with a guaranteed cost has the lowest goal among all that meet the target exactly if `y`
minimizes `f̄ + ρ/(1+γ) σ` over `Z` and the guaranteed cost is `f̄(y) + ρ σ(y)`. `Z` is any set.
Continuity of the tail and `ρ > 0` are not needed. -/
theorem avg_best [IsProbabilityMeasure ν] (hanti : StrictAnti (tail ν)) {ρ : ℝ}
    (hρ : tail ν ρ = ε) (hσ : ∀ y ∈ Z, 0 < σ y) (hi : Integrable (fun e => e) ν)
    (h0 : ∫ e, e ∂ν = 0) (hγ : 0 < γ) :
    (∀ y ∈ Z, IsLeast {t | Meets Z fbar σ ν ε y t} (fbar y + ρ * σ y)) ∧
    ∀ y t, (Meets Z fbar σ ν ε y t ∧
        ∀ y' t', Meets Z fbar σ ν ε y' t' → goal fbar σ ν γ y t ≤ goal fbar σ ν γ y' t') ↔
      (y ∈ Z ∧ (∀ y' ∈ Z, fbar y + ρ / (1 + γ) * σ y ≤ fbar y' + ρ / (1 + γ) * σ y') ∧
        t = fbar y + ρ * σ y) := by
  have hg : 0 < 1 + γ := by linarith
  have hsm : ∀ y, (1 + γ) * (fbar y + ρ / (1 + γ) * σ y) = (fbar y + ρ * σ y) + γ * fbar y := by
    intro y; field_simp; ring
  simp only [meets_iff hanti hρ hσ, goal_eq hi h0]
  refine ⟨fun y hy => ⟨⟨hy, le_rfl⟩, fun t ht => ht.2⟩, fun y t => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hy, ht⟩, hmin⟩
    have h1 : t = fbar y + ρ * σ y := le_antisymm (by have := hmin y _ ⟨hy, le_rfl⟩; linarith) ht
    refine ⟨hy, fun y' hy' => ?_, h1⟩
    have h2 := hmin y' _ ⟨hy', le_rfl⟩
    refine le_of_mul_le_mul_left ?_ hg
    rw [hsm, hsm]; linarith
  · rintro ⟨hy, hmin, rfl⟩
    refine ⟨⟨hy, le_rfl⟩, fun y' t' h => ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (hmin y' h.1) hg.le
    rw [hsm, hsm] at h2
    linarith [h.2]

/-- **Proposition `prop:avg`, second claim.** Let `y₀` solve the robust problem of the calibrated size
`ρ`. There is a gain over one size if and only if `y₀` does not also minimize the robust cost of the
smaller size `ρ/(1+γ)`. -/
theorem avg_gain_iff [IsProbabilityMeasure ν] (hanti : StrictAnti (tail ν)) {ρ : ℝ}
    (hρ : tail ν ρ = ε) (hσ : ∀ y ∈ Z, 0 < σ y) (hi : Integrable (fun e => e) ν)
    (h0 : ∫ e, e ∂ν = 0) (hγ : 0 < γ) {y₀ : Y} (hy₀ : y₀ ∈ Z) :
    (∃ y t, Meets Z fbar σ ν ε y t ∧
        goal fbar σ ν γ y t < goal fbar σ ν γ y₀ (fbar y₀ + ρ * σ y₀)) ↔
      ¬ ∀ y ∈ Z, fbar y₀ + ρ / (1 + γ) * σ y₀ ≤ fbar y + ρ / (1 + γ) * σ y := by
  have h1 := (avg_best (fbar := fbar) hanti hρ hσ hi h0 hγ).2 y₀ (fbar y₀ + ρ * σ y₀)
  have h2 : Meets Z fbar σ ν ε y₀ (fbar y₀ + ρ * σ y₀) := (meets_iff hanti hρ hσ).2 ⟨hy₀, le_rfl⟩
  constructor
  · rintro ⟨y, t, hm, hlt⟩ hmin
    exact absurd ((h1.2 ⟨hy₀, hmin, rfl⟩).2 y t hm) (not_le.2 hlt)
  · intro h
    by_contra hcon
    push Not at hcon
    exact h (h1.1 ⟨h2, hcon⟩).2.1

/-- **The example after Proposition `prop:avg`.** The cost is `-u z` with `z ∈ [0, 1]`. If `z = 1` is a
robust decision of a set `U`, the guaranteed cost `sup_{u ∈ U} (-u)` is at most zero. `w z` stands for
the worst cost of `z` over `U`. -/
theorem avg_example {U : Set ℝ} {w : ℝ → ℝ}
    (hw : ∀ z ∈ Icc (0 : ℝ) 1, IsLUB ((fun u => -u * z) '' U) (w z))
    (hopt : ∀ z ∈ Icc (0 : ℝ) 1, w 1 ≤ w z) : w 1 ≤ 0 := by
  refine (hopt 0 ⟨le_rfl, zero_le_one⟩).trans ?_
  refine (hw 0 ⟨le_rfl, zero_le_one⟩).2 ?_
  rintro _ ⟨u, _, rfl⟩
  simp

/-- The best decision of the example, `ρ = 1.5`, `γ = 1`, `f̄(z) = -z`, `σ(z) = z`. It is `z = 1` with
the guaranteed cost `0.5`. -/
theorem avg_example_best : (∀ z ∈ Icc (0 : ℝ) 1,
      -(1 : ℝ) + 1.5 / (1 + 1) * 1 ≤ -z + 1.5 / (1 + 1) * z) ∧ -(1 : ℝ) + 1.5 * 1 = 0.5 := by
  refine ⟨fun z hz => ?_, by norm_num⟩
  have := hz.2
  norm_num
  linarith

end avg

/-! ### The newsvendor -/

/-- The cost `kᵀz - pᵀ min(z, u)`. -/
def newsCost {n : ℕ} (k p : Fin n → ℝ) (z u : Fin n → ℝ) : ℝ :=
  ∑ i, k i * z i - ∑ i, p i * min (z i) (u i)

/-- **Lemma `lem:news` (newsvendor).** `ℓ_i` is the lowest demand for product `i` in `U`. The worst cost
of `z = ℓ` is `-νᵀℓ`, attained at every `u ∈ U`, and every other decision has a worst cost that is
strictly larger, attained at some `u ∈ U`. So `z = ℓ` is the only solution, whether decisions are
restricted to `z ≥ 0` or not. That demands are nonnegative is used only for `ℓ ≥ 0`. -/
theorem news {n : ℕ} {k p : Fin n → ℝ} (hk : ∀ i, 0 < k i) (hp : ∀ i, k i < p i)
    (hb : ∑ i, (p i - k i) / p i < 1) {U : Set (Fin n → ℝ)} (hU : IsCompact U) (hne : U.Nonempty)
    (hpos : ∀ u ∈ U, ∀ i, 0 ≤ u i) :
    ∃ ℓ : Fin n → ℝ, (∀ i, IsLeast ((fun u => u i) '' U) (ℓ i)) ∧ (∀ i, 0 ≤ ℓ i) ∧
      (∀ u ∈ U, newsCost k p ℓ u = -∑ i, (p i - k i) * ℓ i) ∧
      ∀ z, z ≠ ℓ → ∃ u ∈ U, -∑ i, (p i - k i) * ℓ i < newsCost k p z u := by
  have h1 : ∀ i, ∃ u ∈ U, IsLeast ((fun u => u i) '' U) (u i) := fun i => by
    obtain ⟨u, hu, h⟩ := hU.exists_isMinOn hne (continuous_apply i).continuousOn
    exact ⟨u, hu, ⟨u, hu, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact h hv⟩
  choose m hm hmin using h1
  set ℓ : Fin n → ℝ := fun i => m i i with hℓ
  have hle : ∀ u ∈ U, ∀ i, ℓ i ≤ u i := fun u hu i => (hmin i).2 ⟨u, hu, rfl⟩
  have hp0 : ∀ i, 0 < p i := fun i => (hk i).trans (hp i)
  -- `cost = -νᵀz + Σ pᵢ (zᵢ - uᵢ)⁺`
  have hcost : ∀ z u : Fin n → ℝ, newsCost k p z u =
      -∑ i, (p i - k i) * z i + ∑ i, p i * max (z i - u i) 0 := by
    intro z u
    rw [newsCost, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (z i) (u i) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨ℓ, hmin, fun i => hpos _ (hm i) i, fun u hu => ?_, fun z hz => ?_⟩
  · have h2 : ∑ i, p i * max (ℓ i - u i) 0 = 0 := Finset.sum_eq_zero fun i _ => by
      rw [max_eq_right (by linarith [hle u hu i]), mul_zero]
    rw [hcost, h2, add_zero]
  · by_cases hδ : ∀ i, z i ≤ ℓ i
    · -- `δ = 0` and `z ≠ ℓ`
      obtain ⟨j, hj⟩ : ∃ j, z j ≠ ℓ j := by
        by_contra hcon; push Not at hcon; exact hz (funext hcon)
      obtain ⟨u, hu⟩ := hne
      refine ⟨u, hu, ?_⟩
      rw [hcost]
      have h2 : ∑ i, (p i - k i) * z i < ∑ i, (p i - k i) * ℓ i :=
        Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hδ i) (sub_pos.2 (hp i)).le)
          ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hδ j) hj) (sub_pos.2 (hp j))⟩
      have h3 : 0 ≤ ∑ i, p i * max (z i - u i) 0 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i).le (le_max_right _ _)
      linarith
    · push Not at hδ
      obtain ⟨i₀, hi₀⟩ := hδ
      set δ : Fin n → ℝ := fun i => max (z i - ℓ i) 0 with hδd
      have hδ0 : ∀ i, 0 ≤ δ i := fun i => le_max_right _ _
      obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => p i * δ i) ⟨i₀, Finset.mem_univ i₀⟩
      have hM : 0 < p j * δ j :=
        (mul_pos (hp0 i₀) (lt_max_of_lt_left (sub_pos.2 hi₀))).trans_le (hj i₀ (Finset.mem_univ i₀))
      refine ⟨m j, hm j, ?_⟩
      rw [hcost]
      have h2 : p j * δ j ≤ ∑ i, p i * max (z i - m j i) 0 :=
        Finset.single_le_sum (f := fun i => p i * max (z i - m j i) 0)
          (fun i _ => mul_nonneg (hp0 i).le (le_max_right _ _)) (Finset.mem_univ j)
      have h3 : ∑ i, (p i - k i) * z i ≤
          ∑ i, (p i - k i) * ℓ i + (∑ i, (p i - k i) / p i) * (p j * δ j) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have h4 : (p i - k i) * (z i - ℓ i) ≤ (p i - k i) * δ i :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_pos.2 (hp i)).le
        have h5 : (p i - k i) * δ i = (p i - k i) / p i * (p i * δ i) := by
          have := (hp0 i).ne'; field_simp
        have h6 : (p i - k i) / p i * (p i * δ i) ≤ (p i - k i) / p i * (p j * δ j) :=
          mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i))
            (div_pos (sub_pos.2 (hp i)) (hp0 i)).le
        linarith
      have h7 : (∑ i, (p i - k i) / p i) * (p j * δ j) < 1 * (p j * δ j) :=
        mul_lt_mul_of_pos_right hb hM
      linarith

end SL.Targets

#print axioms SL.Targets.avg_best
#print axioms SL.Targets.avg_gain_iff
#print axioms SL.Targets.avg_example
#print axioms SL.Targets.news
