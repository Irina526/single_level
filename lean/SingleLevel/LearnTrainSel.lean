import Mathlib

/-! A measurable choice of minimizers over random compact sets, without completeness of the probability
space. `MM B K` says that the sets `K ω` are compact, not empty, contained in the closed set `B`, and that
they hit every closed set on a measurable event. Minimizing a continuous function keeps these properties, and
after all coordinates are minimized one point is left. -/

open Set MeasureTheory Filter Topology

namespace SL.Train

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event that a random function, continuous on the compact set `K`, has a value at most `c` on `K`. -/
lemma measurableSet_exists_le {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    {K : Set E} (hK : IsCompact K) {F : Ω → E → ℝ} {c : Ω → ℝ}
    (hF : ∀ x ∈ K, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) K) (hcm : Measurable c) :
    MeasurableSet {ω | ∃ x ∈ K, F ω x ≤ c ω} := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense K
  have h1 : {ω | ∃ x ∈ K, F ω x ≤ c ω} =
      ⋂ n : ℕ, ⋃ d ∈ D, {ω | F ω (d : E) < c ω + 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxc⟩ n
      have ho : IsOpen {y : K | F ω y < c ω + 1 / ((n : ℝ) + 1)} :=
        isOpen_lt (continuousOn_iff_continuous_domRestrict.1 (hc ω)) continuous_const
      have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : F ω x < c ω + 1 / ((n : ℝ) + 1) := lt_of_le_of_lt hxc (lt_add_of_pos_right _ hp)
      obtain ⟨y, hyD, hy⟩ := hDd.exists_mem_open ho ⟨⟨x, hx⟩, h2⟩
      exact ⟨y, hyD, hy⟩
    · intro h
      obtain ⟨d₀, -, -⟩ := h 0
      obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨d₀, d₀.2⟩ (hc ω)
      refine ⟨x, hx, le_of_forall_pos_le_add fun ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨d, -, hd⟩ := h n
      have h2 : F ω x ≤ F ω d := hmin d.2
      linarith
  rw [h1]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hD fun d _ =>
    measurableSet_lt (hF d d.2) (hcm.add_const _)

/-- Random compact sets that hit every closed set on a measurable event. -/
structure MM {E : Type*} [TopologicalSpace E] (B : Set E) (K : Ω → Set E) : Prop where
  sub : ∀ ω, K ω ⊆ B
  cpt : ∀ ω, IsCompact (K ω)
  ne : ∀ ω, (K ω).Nonempty
  meas : ∀ C, IsClosed C → MeasurableSet {ω | (K ω ∩ C).Nonempty}

/-- One minimization step. -/
lemma MM.step {E : Type*} [TopologicalSpace E] {B : Set E} (hB : IsClosed B) {K : Ω → Set E}
    (h : MM B K) {g : E → ℝ} (hg : ContinuousOn g B) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ ω, ∀ x ∈ K ω, r ω ≤ g x) ∧ MM B fun ω => K ω ∩ {x | g x = r ω} := by
  have h1 : ∀ ω, ∃ x ∈ K ω, ∀ y ∈ K ω, g x ≤ g y := fun ω =>
    (h.cpt ω).exists_isMinOn (h.ne ω) (hg.mono (h.sub ω))
  choose x hx hmin using h1
  have hcl : ∀ (C : Set E) (t : ℝ), IsClosed C → IsClosed (C ∩ (B ∩ g ⁻¹' Iic t)) := fun C t hC =>
    hC.inter (hg.preimage_isClosed_of_isClosed hB isClosed_Iic)
  have hle : ∀ ω (C : Set E), IsClosed C → (K ω ∩ C).Nonempty →
      ∃ y ∈ K ω ∩ C, ∀ z ∈ K ω ∩ C, g y ≤ g z := fun ω C hC hne =>
    ((h.cpt ω).inter_right hC).exists_isMinOn hne (hg.mono (inter_subset_left.trans (h.sub ω)))
  have hr : Measurable fun ω => g (x ω) := by
    refine measurable_of_Iic fun t => ?_
    have h2 : (fun ω => g (x ω)) ⁻¹' Iic t = {ω | (K ω ∩ (univ ∩ (B ∩ g ⁻¹' Iic t))).Nonempty} := by
      ext ω
      constructor
      · intro hω
        exact ⟨x ω, hx ω, mem_univ _, h.sub ω (hx ω), hω⟩
      · rintro ⟨y, hy, -, -, hyt⟩
        exact (hmin ω y hy).trans hyt
    rw [h2]
    exact h.meas _ (hcl _ _ isClosed_univ)
  refine ⟨fun ω => g (x ω), hr, hmin, ⟨fun ω => inter_subset_left.trans (h.sub ω), fun ω => ?_,
    fun ω => ⟨x ω, hx ω, rfl⟩, fun C hC => ?_⟩⟩
  · have h2 : K ω ∩ {y | g y = g (x ω)} = K ω ∩ (univ ∩ (B ∩ g ⁻¹' Iic (g (x ω)))) := by
      ext y
      constructor
      · rintro ⟨hy, hyx⟩
        exact ⟨hy, mem_univ _, h.sub ω hy, le_of_eq hyx⟩
      · rintro ⟨hy, -, -, hyt⟩
        exact ⟨hy, le_antisymm hyt (hmin ω y hy)⟩
    rw [h2]
    exact (h.cpt ω).inter_right (hcl _ _ isClosed_univ)
  · -- the event is `⋃ q, {r > q}ᶜ …`, written with rational levels
    have h2 : {ω | (K ω ∩ {y | g y = g (x ω)} ∩ C).Nonempty} =
        {ω | (K ω ∩ C).Nonempty} ∩ ⋂ q : ℚ, ({ω | (q : ℝ) < g (x ω)} ∪
          {ω | (K ω ∩ (C ∩ (B ∩ g ⁻¹' Iic (q : ℝ)))).Nonempty}) := by
      ext ω
      simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hy, hyx⟩, hyC⟩
        refine ⟨⟨y, hy, hyC⟩, fun q => ?_⟩
        by_cases hq : (q : ℝ) < g (x ω)
        · exact Or.inl hq
        · exact Or.inr ⟨y, hy, hyC, h.sub ω hy, le_of_eq_of_le hyx (not_lt.1 hq)⟩
      · rintro ⟨hne, hq⟩
        obtain ⟨y, ⟨hy, hyC⟩, hymin⟩ := hle ω C hC hne
        refine ⟨y, ⟨hy, le_antisymm ?_ (hmin ω y hy)⟩, hyC⟩
        by_contra hcon
        push Not at hcon
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon
        rcases hq q with h3 | ⟨z, hz, hzC, -, hzq⟩
        · exact absurd h3 (not_lt.2 hq1.le)
        · exact absurd (hymin z ⟨hz, hzC⟩) (not_le.2 (lt_of_le_of_lt hzq hq2))
    rw [h2]
    exact (h.meas C hC).inter (MeasurableSet.iInter fun q =>
      (measurableSet_lt measurable_const hr).union (h.meas _ (hcl _ _ hC)))

/-- **Measurable selection** from random compact sets of vectors. -/
theorem MM.select {ι : Type*} [Finite ι] {B : Set (ι → ℝ)} (hB : IsClosed B) {K : Ω → Set (ι → ℝ)}
    (h : MM B K) : ∃ s : Ω → ι → ℝ, Measurable s ∧ ∀ ω, s ω ∈ K ω := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ t : Finset ι, ∃ K' : Ω → Set (ι → ℝ), MM B K' ∧ (∀ ω, K' ω ⊆ K ω) ∧
      ∀ l ∈ t, ∀ ω, ∀ x ∈ K' ω, ∀ y ∈ K' ω, x l = y l := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨K, h, fun _ => le_rfl, by simp⟩
    | insert l t _ ih =>
      obtain ⟨K', hK', hsub, heq⟩ := ih
      obtain ⟨r, -, -, hM⟩ := hK'.step hB (g := fun x => x l) (continuous_apply l).continuousOn
      refine ⟨_, hM, fun ω => inter_subset_left.trans (hsub ω), fun k hk ω x hx y hy => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hx.2.trans hy.2.symm
      · exact heq k hk ω x hx.1 y hy.1
  obtain ⟨K', hK', hsub, heq⟩ := h1 Finset.univ
  choose s hs using hK'.ne
  refine ⟨s, measurable_pi_iff.2 fun l => measurable_of_Iic fun t => ?_, fun ω => hsub ω (hs ω)⟩
  have h2 : (fun ω => s ω l) ⁻¹' Iic t = {ω | (K' ω ∩ {x | x l ≤ t}).Nonempty} := by
    ext ω
    constructor
    · intro hω; exact ⟨s ω, hs ω, hω⟩
    · rintro ⟨y, hy, hyt⟩
      exact le_of_eq_of_le (heq l (Finset.mem_univ _) ω _ (hs ω) y hy) hyt
  rw [h2]
  exact hK'.meas _ (isClosed_le (continuous_apply l) continuous_const)

/-- **Minimizers over random level sets.** `f` is continuous on the compact set `B`, `F ω` is a random
continuous function on `B` and `c` a random level. There is a measurable choice of minimizers of `f` over
`{x ∈ B | F ω x ≤ c ω}`, on the event that this set is not empty. -/
theorem exists_min_select {ι : Type*} [Finite ι] {B : Set (ι → ℝ)} (hB : IsCompact B) (hne : B.Nonempty)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f B) {F : Ω → (ι → ℝ) → ℝ} {c : Ω → ℝ}
    (hF : ∀ x ∈ B, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) B) (hcm : Measurable c) :
    ∃ s : Ω → ι → ℝ, Measurable s ∧ (∀ ω, s ω ∈ B) ∧ (Measurable fun ω => f (s ω)) ∧
      ∀ ω, (∃ x ∈ B, F ω x ≤ c ω) →
        F ω (s ω) ≤ c ω ∧ ∀ x ∈ B, F ω x ≤ c ω → f (s ω) ≤ f x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := hne
  let G : Set Ω := {ω | ∃ x ∈ B, F ω x ≤ c ω}
  have hG : MeasurableSet G := measurableSet_exists_le hB hF hc hcm
  let K : Ω → Set (ι → ℝ) := fun ω => if ω ∈ G then B ∩ F ω ⁻¹' Iic (c ω) else {x₀}
  have hK1 : ∀ ω ∈ G, K ω = B ∩ F ω ⁻¹' Iic (c ω) := fun ω hω => ite_eq_left hω
  have hK2 : ∀ ω ∉ G, K ω = {x₀} := fun ω hω => ite_eq_right hω
  have hM : MM B K := by
    refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_, fun C hC => ?_⟩
    · by_cases hω : ω ∈ G
      · rw [hK1 ω hω]; exact inter_subset_left
      · rw [hK2 ω hω]; exact singleton_subset_iff.2 hx₀
    · by_cases hω : ω ∈ G
      · rw [hK1 ω hω]
        exact hB.of_isClosed_subset ((hc ω).preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic)
          inter_subset_left
      · rw [hK2 ω hω]; exact isCompact_singleton
    · by_cases hω : ω ∈ G
      · rw [hK1 ω hω]; obtain ⟨x, hx, hxc⟩ := hω; exact ⟨x, hx, hxc⟩
      · rw [hK2 ω hω]; exact singleton_nonempty _
    · have h1 : {ω | (K ω ∩ C).Nonempty} =
          (G ∩ {ω | ∃ x ∈ B ∩ C, F ω x ≤ c ω}) ∪ (Gᶜ ∩ {_ω | x₀ ∈ C}) := by
        ext ω
        by_cases hω : ω ∈ G
        · simp only [mem_ofPred_eq, hK1 ω hω, mem_union, mem_inter_iff, hω, true_and, mem_compl_iff,
            not_true_eq_false, false_and, or_false]
          constructor
          · rintro ⟨x, ⟨hx, hxc⟩, hxC⟩; exact ⟨x, ⟨hx, hxC⟩, hxc⟩
          · rintro ⟨x, ⟨hx, hxC⟩, hxc⟩; exact ⟨x, ⟨hx, hxc⟩, hxC⟩
        · simp only [mem_ofPred_eq, hK2 ω hω, mem_union, mem_inter_iff, hω, false_and, mem_compl_iff,
            not_false_eq_true, true_and, false_or, singleton_inter_nonempty]
      rw [h1]
      exact (hG.inter (measurableSet_exists_le (hB.inter_right hC) (fun x hx => hF x hx.1)
        (fun ω => (hc ω).mono inter_subset_left) hcm)).union (hG.compl.inter (MeasurableSet.const _))
  obtain ⟨r, hr, hrle, hM'⟩ := hM.step hB.isClosed hf
  obtain ⟨s, hs, hsK⟩ := hM'.select hB.isClosed
  refine ⟨s, hs, fun ω => hM'.sub ω (hsK ω), ?_, fun ω hω => ?_⟩
  · have h1 : (fun ω => f (s ω)) = r := funext fun ω => (hsK ω).2
    rw [h1]; exact hr
  · have h1 := hsK ω
    have h2 : s ω ∈ K ω := h1.1
    rw [hK1 ω hω] at h2
    refine ⟨h2.2, fun x hx hxc => ?_⟩
    have h3 : f (s ω) = r ω := h1.2
    rw [h3]
    exact hrle ω x (by rw [hK1 ω hω]; exact ⟨hx, hxc⟩)

end SL.Train

#print axioms SL.Train.exists_min_select
