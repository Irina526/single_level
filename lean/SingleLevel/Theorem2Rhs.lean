import SingleLevel.Theorem2Prob

/-! Theorem 2(a') and (d): for almost every right-hand side no nondegeneracy has to be assumed. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

variable {n : ℕ} {J L : Type*}

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A measurable set that meets every line of one direction at most once is null. -/
lemma null_of_lines [Fintype L] {S : Set (L → ℝ)} (hS : MeasurableSet S) (v : L → ℝ)
    (h : ∀ b, {u : ℝ | b + u • v ∈ S}.Subsingleton) : volume S = 0 := by
  have := ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (L → ℝ) v) volume volume
    hS.compl (fun b => by
      have h0 : volume {u : ℝ | b + u • v ∈ S} = 0 := (h b).measure_zero _
      rw [ae_iff]
      simpa using h0)
  exact measure_eq_zero_iff_ae_notMem.2 this

/-- If some rows have rank at least `n - 1`, all points where they are tight lie on one line. -/
lemma exists_line (D : Submodule ℝ (V n)) (hD : n ≤ Module.finrank ℝ D + 1) :
    ∃ w : V n, ∀ x, (∀ k ∈ D, ⟪k, x⟫_ℝ = 0) → ∃ t : ℝ, x = t • w := by
  have h1 : Module.finrank ℝ Dᗮ ≤ 1 := by
    have := Submodule.finrank_add_finrank_orthogonal D
    rw [finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h1
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨t, ht⟩ := hw ⟨x, (Submodule.mem_orthogonal D x).2 hx⟩
  exact ⟨t, by simpa using (congrArg Subtype.val ht).symm⟩

namespace Prob

variable (P : Prob n J L)

/-- The same problem with another right-hand side. -/
def withB (b : L → ℝ) : Prob n J L := { P with b := b }

/-- The right-hand sides for which the rows `T` (rank at least `n-1`) and the limits `l₁, l₂` can
be tight together at a decision that has size `r₀` or violation exactly `ε`. -/
def Bad (G : (L → ℝ) → ℝ) (ε r₀ : ℝ) (T : Set J) (l₁ l₂ : L) : Set (L → ℝ) :=
  {b | ∃ (ρ : ℝ) (z : V n), (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
    ⟪P.a l₁, z⟫_ℝ = b l₁ - ρ * P.σ l₁ ∧ ⟪P.a l₂, z⟫_ℝ = b l₂ - ρ * P.σ l₂ ∧
    (ρ = r₀ ∨ G ((P.withB b).slack z) = 1 - ε)}

lemma bad_null [Fintype L] [DecidableEq L] {G : (L → ℝ) → ℝ} (hG : StrictMono G)
    (hGc : Continuous G) (ε r₀ : ℝ) {T : Set J}
    (hT : n ≤ Module.finrank ℝ (Submodule.span ℝ (P.d '' T)) + 1) {l₁ l₂ : L} (hl : l₁ ≠ l₂) :
    volume (P.Bad G ε r₀ T l₁ l₂) = 0 := by
  by_cases hne : ∃ z₀ : V n, ∀ j ∈ T, ⟪P.d j, z₀⟫_ℝ = P.δ j
  swap
  · have : P.Bad G ε r₀ T l₁ l₂ = ∅ := by
      ext b
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, z, hz, _⟩
      exact hne ⟨z, hz⟩
    rw [this, measure_empty]
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨w, hw⟩ := exists_line _ hT
  have hline : ∀ z : V n, (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) → ∃ t : ℝ, z = z₀ + t • w := by
    intro z hz
    obtain ⟨t, ht⟩ := hw (z - z₀) fun k hk => by
      induction hk using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        rw [inner_sub_right, hz j hj, hz₀ j hj, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact ⟨t, by rw [← ht]; abel⟩
  set α₁ := ⟪P.a l₁, z₀⟫_ℝ with hα₁
  set α₂ := ⟪P.a l₂, z₀⟫_ℝ with hα₂
  set β₁ := ⟪P.a l₁, w⟫_ℝ with hβ₁
  set β₂ := ⟪P.a l₂, w⟫_ℝ with hβ₂
  have s1 := P.σ_pos l₁
  have s2 := P.σ_pos l₂
  set D := β₁ * P.σ l₂ - β₂ * P.σ l₁ with hD
  by_cases hdet : D = 0
  · -- the two equations are dependent: `b` lies in a hyperplane
    have hsub : P.Bad G ε r₀ T l₁ l₂ ⊆
        {b | P.σ l₂ * b l₁ - P.σ l₁ * b l₂ = P.σ l₂ * α₁ - P.σ l₁ * α₂} := by
      rintro b ⟨ρ, z, hz, h1, h2, _⟩
      obtain ⟨t, rfl⟩ := hline z hz
      rw [inner_add_right, inner_smul_right] at h1 h2
      change P.σ l₂ * b l₁ - P.σ l₁ * b l₂ = P.σ l₂ * α₁ - P.σ l₁ * α₂
      linear_combination (-P.σ l₂) * h1 + P.σ l₁ * h2 + t * hdet
    refine measure_mono_null hsub (null_of_lines ?_ (Pi.single l₁ 1) fun b u hu u' hu' => ?_)
    · exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hl.symm, smul_eq_mul, mul_one, mul_zero, add_zero] at hu hu'
      have : P.σ l₂ * (u - u') = 0 := by linear_combination hu - hu'
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h s2.ne'
      · linarith
  · -- otherwise size and position are functions of `b`
    let τ : (L → ℝ) → ℝ := fun b =>
      (P.σ l₂ * (b l₁ - α₁) - P.σ l₁ * (b l₂ - α₂)) / D
    let ϱ : (L → ℝ) → ℝ := fun b => (β₁ * (b l₂ - α₂) - β₂ * (b l₁ - α₁)) / D
    let sl : (L → ℝ) → L → ℝ := fun b => (P.withB b).slack (z₀ + τ b • w)
    have hτc : Continuous τ := by fun_prop
    have hϱc : Continuous ϱ := by fun_prop
    have hslc : Continuous sl := by
      refine continuous_pi fun l => ?_
      have h0 : Continuous fun b : L → ℝ => ⟪P.a l, z₀ + τ b • w⟫_ℝ :=
        continuous_const.inner (continuous_const.add (hτc.smul continuous_const))
      exact ((continuous_apply l).sub h0).div_const _
    have hsub : P.Bad G ε r₀ T l₁ l₂ ⊆ {b | ϱ b = r₀} ∪ {b | G (sl b) = 1 - ε} := by
      rintro b ⟨ρ, z, hz, h1, h2, h3⟩
      obtain ⟨t, rfl⟩ := hline z hz
      rw [inner_add_right, inner_smul_right] at h1 h2
      have ht : τ b = t := by
        simp only [τ]; rw [div_eq_iff hdet]
        linear_combination (-P.σ l₂) * h1 + P.σ l₁ * h2
      have hρ : ϱ b = ρ := by
        simp only [ϱ]; rw [div_eq_iff hdet]
        linear_combination β₂ * h1 - β₁ * h2
      rcases h3 with h3 | h3
      · exact Or.inl (hρ.trans h3)
      · refine Or.inr ?_
        change G ((P.withB b).slack (z₀ + τ b • w)) = 1 - ε
        rw [ht]; exact h3
    -- moving `b` along `σ` changes the size, not the decision
    have hτσ : ∀ b (u : ℝ), τ (b + u • P.σ) = τ b := fun b u => by
      simp only [τ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; congr 1; ring
    have hϱσ : ∀ b (u : ℝ), ϱ (b + u • P.σ) = ϱ b + u := fun b u => by
      simp only [ϱ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_add' _ _ _ hdet]; congr 1; rw [hD]; ring
    have hslσ : ∀ b (u : ℝ), sl (b + u • P.σ) = fun l => sl b l + u := fun b u => by
      funext l
      have := (P.σ_pos l).ne'
      simp only [sl, slack, withB, hτσ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp; ring
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · refine null_of_lines (isClosed_eq hϱc continuous_const).measurableSet P.σ
        fun b u hu u' hu' => ?_
      simp only [Set.mem_ofPred_eq, hϱσ] at hu hu'
      linarith
    · refine null_of_lines (isClosed_eq (hGc.comp hslc) continuous_const).measurableSet P.σ
        fun b u hu u' hu' => ?_
      simp only [Set.mem_ofPred_eq, hslσ] at hu hu'
      by_contra hne
      have aux : ∀ x y : ℝ, x < y → G (fun l => sl b l + x) < G (fun l => sl b l + y) :=
        fun x y hxy => hG (Pi.lt_def.2
          ⟨fun l => by simpa using hxy.le, l₁, by simpa using hxy⟩)
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd (hu.trans hu'.symm) (aux _ _ h).ne
      · exact absurd (hu'.trans hu.symm) (aux _ _ h).ne

end Prob
end SL
