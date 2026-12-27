import Mathlib

/-! Linear programs over a polyhedron `{z | ⟪r i, z⟫ ≤ β i}`, by directions only, without duality. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- `z` satisfies all rows. -/
def Feas (r : ι → E) (β : ι → ℝ) (z : E) : Prop := ∀ i, ⟪r i, z⟫_ℝ ≤ β i

/-- `z` minimises `⟪c, ·⟫` over the polyhedron. -/
def IsSol (r : ι → E) (β : ι → ℝ) (c z : E) : Prop :=
  Feas r β z ∧ ∀ z', Feas r β z' → ⟪c, z⟫_ℝ ≤ ⟪c, z'⟫_ℝ

/-- The normals of the rows that are tight at `z`. -/
def tightSet (r : ι → E) (β : ι → ℝ) (z : E) : Set ι := {i | ⟪r i, z⟫_ℝ = β i}

/-- A vector outside a subspace has a descent direction orthogonal to it. -/
lemma exists_descent [FiniteDimensional ℝ E] (K : Submodule ℝ E) {c : E} (hc : c ∉ K) :
    ∃ w, (∀ k ∈ K, ⟪k, w⟫_ℝ = 0) ∧ ⟪c, w⟫_ℝ < 0 := by
  let p : E := K.starProjection c
  have hp : p ∈ K := Submodule.starProjection_apply_mem K c
  have horth : ∀ k ∈ K, ⟪k, c - p⟫_ℝ = 0 := fun k hk =>
    (Submodule.mem_orthogonal K _).1 (Submodule.sub_starProjection_mem_orthogonal (K := K) c) k hk
  refine ⟨-(c - p), fun k hk => by rw [inner_neg_right, horth k hk, neg_zero], ?_⟩
  have h1 : ⟪c, c - p⟫_ℝ = ⟪c - p, c - p⟫_ℝ := by
    conv_rhs => rw [inner_sub_left]
    rw [horth p hp, sub_zero]
  rw [inner_neg_right, h1, real_inner_self_eq_norm_sq]
  have : c - p ≠ 0 := fun h => hc (by rw [sub_eq_zero.1 h]; exact hp)
  have : 0 < ‖c - p‖ := norm_pos_iff.2 this
  nlinarith

/-- Moving a little in a direction that does not violate the tight rows keeps all rows. -/
lemma eventually_feas [Finite ι] {r : ι → E} {β : ι → ℝ} {z w : E} (hz : Feas r β z)
    (hw : ∀ i ∈ tightSet r β z, ⟪r i, w⟫_ℝ ≤ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Feas r β (z + t • w) := by
  rw [show (∀ᶠ t : ℝ in 𝓝[>] 0, Feas r β (z + t • w)) ↔
    ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪r i, z + t • w⟫_ℝ ≤ β i from eventually_all]
  intro i
  by_cases hi : i ∈ tightSet r β z
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have : ⟪r i, z⟫_ℝ = β i := hi
    rw [inner_add_right, inner_smul_right, this]
    nlinarith [hw i hi]
  · have hlt : ⟪r i, z⟫_ℝ < β i := lt_of_le_of_ne (hz i) hi
    have hcont : Tendsto (fun t : ℝ => ⟪r i, z + t • w⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪r i, z⟫_ℝ) := by
      have : Continuous (fun t : ℝ => ⟪r i, z + t • w⟫_ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hcont.eventually (eventually_lt_nhds hlt)).mono fun t h => h.le

/-- At a solution no direction that respects the tight rows lowers the cost. -/
lemma IsSol.inner_nonneg [Finite ι] {r : ι → E} {β : ι → ℝ} {c z w : E} (h : IsSol r β c z)
    (hw : ∀ i ∈ tightSet r β z, ⟪r i, w⟫_ℝ ≤ 0) : 0 ≤ ⟪c, w⟫_ℝ := by
  obtain ⟨t, hf, ht⟩ := ((eventually_feas h.1 hw).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  have := h.2 _ hf
  rw [inner_add_right, inner_smul_right] at this
  by_contra hneg
  push Not at hneg
  nlinarith [mul_neg_of_pos_of_neg ht hneg]

/-- The cost lies in the span of the rows that are tight at a solution. -/
lemma IsSol.mem_span [Finite ι] [FiniteDimensional ℝ E] {r : ι → E} {β : ι → ℝ} {c z : E}
    (h : IsSol r β c z) : c ∈ Submodule.span ℝ (r '' tightSet r β z) := by
  by_contra hc
  obtain ⟨w, hw, hcw⟩ := exists_descent _ hc
  have := h.inner_nonneg (w := w) fun i hi =>
    (hw _ (Submodule.subset_span ⟨i, hi, rfl⟩)).le
  linarith

/-- If all rows that are tight at a solution for one right-hand side are tight at a feasible point
for another right-hand side, that point is a solution there. -/
lemma IsSol.transfer [Finite ι] {r : ι → E} {β β' : ι → ℝ} {c z z' : E} (h : IsSol r β c z)
    (hf : Feas r β' z') (ht : ∀ i ∈ tightSet r β z, ⟪r i, z'⟫_ℝ = β' i) : IsSol r β' c z' := by
  refine ⟨hf, fun z'' hz'' => ?_⟩
  have := h.inner_nonneg (w := z'' - z') fun i hi => by
    rw [inner_sub_right, ht i hi]; linarith [hz'' i]
  rw [inner_sub_right] at this
  linarith

/-- Attainment: if no recession direction lowers the cost, a nonempty polyhedron has a minimiser. -/
theorem exists_isSol [Finite ι] [FiniteDimensional ℝ E] {r : ι → E} {β : ι → ℝ} {c : E}
    (hrec : ∀ w, (∀ i, ⟪r i, w⟫_ℝ ≤ 0) → 0 ≤ ⟪c, w⟫_ℝ) {z₀ : E} (hz₀ : Feas r β z₀) :
    ∃ z, IsSol r β c z := by
  classical
  have := Fintype.ofFinite ι
  -- from any feasible point walk to one whose tight rows span the cost
  have walk : ∀ k : ℕ, ∀ z, Feas r β z → (tightSet r β z)ᶜ.ncard = k →
      ∃ z', Feas r β z' ∧ ⟪c, z'⟫_ℝ ≤ ⟪c, z⟫_ℝ ∧
        c ∈ Submodule.span ℝ (r '' tightSet r β z') := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro z hz hk
      by_cases hc : c ∈ Submodule.span ℝ (r '' tightSet r β z)
      · exact ⟨z, hz, le_rfl, hc⟩
      obtain ⟨w, hw, hcw⟩ := exists_descent _ hc
      have hw' : ∀ i ∈ tightSet r β z, ⟪r i, w⟫_ℝ = 0 := fun i hi =>
        hw _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      let P : Finset ι := Finset.univ.filter fun i => 0 < ⟪r i, w⟫_ℝ
      have hP : P.Nonempty := by
        by_contra hP
        have hall : ∀ i, ⟪r i, w⟫_ℝ ≤ 0 := by
          intro i; by_contra h; push Not at h
          exact hP ⟨i, by simp [P, h]⟩
        linarith [hrec w hall]
      obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image P
        (fun i => (β i - ⟪r i, z⟫_ℝ) / ⟪r i, w⟫_ℝ) hP
      have hpos : 0 < ⟪r i₀, w⟫_ℝ := by simpa [P] using hi₀
      set t : ℝ := (β i₀ - ⟪r i₀, z⟫_ℝ) / ⟪r i₀, w⟫_ℝ with htdef
      have ht : 0 ≤ t := div_nonneg (by linarith [hz i₀]) hpos.le
      have hf : Feas r β (z + t • w) := fun i => by
        rw [inner_add_right, inner_smul_right]
        by_cases hi : 0 < ⟪r i, w⟫_ℝ
        · have := hmin i (by simp [P, hi])
          have := (le_div_iff₀ hi).1 this
          linarith
        · push Not at hi
          nlinarith [hz i, mul_nonneg ht (neg_nonneg.2 hi)]
      have hi₀t : i₀ ∈ tightSet r β (z + t • w) := by
        change ⟪r i₀, z + t • w⟫_ℝ = β i₀
        rw [inner_add_right, inner_smul_right, htdef, div_mul_cancel₀ _ hpos.ne']; ring
      have hsub : tightSet r β z ⊆ tightSet r β (z + t • w) := fun i hi => by
        have h : ⟪r i, z⟫_ℝ = β i := hi
        change ⟪r i, z + t • w⟫_ℝ = β i
        rw [inner_add_right, inner_smul_right, hw' i hi, h]; ring
      have hnot : i₀ ∉ tightSet r β z := fun h => hpos.ne' (hw' i₀ h)
      have hlt : (tightSet r β (z + t • w))ᶜ.ncard < k := by
        rw [← hk]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        exact ⟨Set.compl_subset_compl.2 hsub, fun h => h hnot hi₀t⟩
      obtain ⟨z', h1, h2, h3⟩ := ih _ hlt _ hf rfl
      refine ⟨z', h1, h2.trans ?_, h3⟩
      rw [inner_add_right, inner_smul_right]
      nlinarith [mul_nonneg ht (neg_nonneg.2 hcw.le)]
  -- the end points have finitely many costs
  let Good : Set E := {z | Feas r β z ∧ c ∈ Submodule.span ℝ (r '' tightSet r β z)}
  have hfin : ((fun z => ⟪c, z⟫_ℝ) '' Good).Finite := by
    have hcov : (fun z => ⟪c, z⟫_ℝ) '' Good ⊆ ⋃ S : Set ι,
        (fun z => ⟪c, z⟫_ℝ) '' {z | z ∈ Good ∧ tightSet r β z = S} := by
      rintro _ ⟨z, hz, rfl⟩
      exact Set.mem_iUnion.2 ⟨tightSet r β z, z, ⟨hz, rfl⟩, rfl⟩
    refine (Set.finite_iUnion fun S => Set.Subsingleton.finite ?_).subset hcov
    rintro _ ⟨z, ⟨hz, hS⟩, rfl⟩ _ ⟨z', ⟨hz', hS'⟩, rfl⟩
    have key : ∀ x ∈ Submodule.span ℝ (r '' S), ⟪x, z - z'⟫_ℝ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        have h1 : ⟪r i, z⟫_ℝ = β i := by have : i ∈ tightSet r β z := hS ▸ hi
                                         exact this
        have h2 : ⟪r i, z'⟫_ℝ = β i := by have : i ∈ tightSet r β z' := hS' ▸ hi
                                          exact this
        rw [inner_sub_right, h1, h2, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have := key c (hS ▸ hz.2)
    rw [inner_sub_right] at this
    change ⟪c, z⟫_ℝ = ⟪c, z'⟫_ℝ
    linarith
  obtain ⟨z₁, h1, _, h3⟩ := walk _ z₀ hz₀ rfl
  obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ := hfin.exists_minimalFor id _ ⟨_, z₁, ⟨h1, h3⟩, rfl⟩
  refine ⟨z, hz.1, fun z' hz' => ?_⟩
  obtain ⟨z₂, g1, g2, g3⟩ := walk _ z' hz' rfl
  have hg : ⟪c, z₂⟫_ℝ ∈ (fun z => ⟪c, z⟫_ℝ) '' Good := ⟨z₂, ⟨g1, g3⟩, rfl⟩
  rcases le_total ⟪c, z⟫_ℝ ⟪c, z₂⟫_ℝ with h | h
  · exact h.trans g2
  · exact (hv hg h).trans g2

end SL
