import SingleLevel.TargetsProj

/-! Measurable selection from closed sets with a measurable graph over a complete finite measure
space. Mathlib has no measurable selection theorem. The proof takes the point of least norm and
breaks ties coordinate by coordinate. Every step is an infimum, which is measurable by projection. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace SL.Targets

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Compact nonempty sections and a measurable graph. -/
structure CompactGraph {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (G : Set (Ω × E)) :
    Prop where
  meas : MeasurableSet G
  comp : ∀ x, IsCompact {z | (x, z) ∈ G}
  ne : ∀ x, ∃ z, (x, z) ∈ G

/-- One minimization step. The minimum of a continuous function over the sections is measurable. -/
lemma CompactGraph.step {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E]
    [StandardBorelSpace E] [OpensMeasurableSpace E] (μ : Measure Ω) [IsFiniteMeasure μ]
    [μ.IsComplete] {G : Set (Ω × E)} (hG : CompactGraph G) {g : E → ℝ} (hg : Continuous g) :
    ∃ r : Ω → ℝ, Measurable r ∧ CompactGraph (G ∩ {p | g p.2 = r p.1}) := by
  have h1 : ∀ x, ∃ z, (x, z) ∈ G ∧ ∀ z', (x, z') ∈ G → g z ≤ g z' := fun x => by
    obtain ⟨z, hz, h⟩ := (hG.comp x).exists_isMinOn (hG.ne x) hg.continuousOn
    exact ⟨z, hz, fun z' hz' => h hz'⟩
  choose z hz hmin using h1
  have hr : Measurable fun x => g (z x) := by
    refine measurable_of_Iio fun c => ?_
    have h2 : (fun x => g (z x)) ⁻¹' Iio c = {x | ∃ y, (x, y) ∈ G ∩ {p | g p.2 < c}} := by
      ext x
      constructor
      · intro h; exact ⟨z x, hz x, h⟩
      · rintro ⟨y, hy, h⟩; exact (hmin x y hy).trans_lt h
    rw [h2]
    exact measurableSet_proj μ (hG.meas.inter
      (measurableSet_lt (hg.measurable.comp measurable_snd) measurable_const))
  refine ⟨_, hr, hG.meas.inter (measurableSet_eq_fun (hg.measurable.comp measurable_snd)
    (hr.comp measurable_fst)), fun x => ?_, fun x => ⟨z x, hz x, rfl⟩⟩
  have h3 : IsClosed {y | g y = g (z x)} := isClosed_eq hg continuous_const
  exact (hG.comp x).inter_right h3

/-- **Measurable selection.** Closed nonempty sections with a measurable graph over a complete finite
measure space have a measurable selection. -/
theorem exists_measurable_selection {n : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ] [μ.IsComplete]
    {G : Set (Ω × EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G)
    (hcl : ∀ x, IsClosed {z | (x, z) ∈ G}) (hne : ∀ x, ∃ z, (x, z) ∈ G) :
    ∃ z : Ω → EuclideanSpace ℝ (Fin n), Measurable z ∧ ∀ x, (x, z x) ∈ G := by
  -- the points of least norm
  have h1 : ∀ x, ∃ z, (x, z) ∈ G ∧ ∀ z', (x, z') ∈ G → ‖z‖ ≤ ‖z'‖ := fun x => by
    obtain ⟨z, hz, h⟩ := (hcl x).exists_infDist_eq_dist (hne x) 0
    refine ⟨z, hz, fun z' hz' => ?_⟩
    have := Metric.infDist_le_dist_of_mem (s := {z | (x, z) ∈ G}) (x := 0) hz'
    rw [h] at this
    simpa using this
  choose z hz hmin using h1
  have hr : Measurable fun x => ‖z x‖ := by
    refine measurable_of_Iio fun c => ?_
    have h2 : (fun x => ‖z x‖) ⁻¹' Iio c = {x | ∃ y, (x, y) ∈ G ∩ {p | ‖p.2‖ < c}} := by
      ext x
      constructor
      · intro h; exact ⟨z x, hz x, h⟩
      · rintro ⟨y, hy, h⟩; exact (hmin x y hy).trans_lt h
    rw [h2]
    exact measurableSet_proj μ (hG.inter
      (measurableSet_lt (measurable_norm.comp measurable_snd) measurable_const))
  have h3 : CompactGraph (G ∩ {p | ‖p.2‖ = ‖z p.1‖}) := by
    refine ⟨hG.inter (measurableSet_eq_fun (measurable_norm.comp measurable_snd)
      (hr.comp measurable_fst)), fun x => ?_, fun x => ⟨z x, hz x, rfl⟩⟩
    have h4 : IsClosed {y : EuclideanSpace ℝ (Fin n) | ‖y‖ = ‖z x‖} :=
      isClosed_eq continuous_norm continuous_const
    have h5 := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖z x‖).inter_right
      (hcl x)).inter_right h4
    convert h5 using 1
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
    exact ⟨fun h => ⟨⟨h.2.le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  -- the coordinates
  have h4 : ∀ s : Finset (Fin n), ∃ G' ⊆ G, CompactGraph G' ∧
      ∀ i ∈ s, ∃ r : Ω → ℝ, Measurable r ∧ ∀ p ∈ G', p.2 i = r p.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, inter_subset_left, h3, by simp⟩
    | insert i s _ ih =>
      obtain ⟨G', hsub, hG', hs⟩ := ih
      obtain ⟨r, hrm, h⟩ := hG'.step μ (g := fun y => y i) (by fun_prop)
      refine ⟨_, inter_subset_left.trans hsub, h, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨r, hrm, fun p hp => hp.2⟩
      · obtain ⟨r', hr', h'⟩ := hs j hj
        exact ⟨r', hr', fun p hp => h' p hp.1⟩
  obtain ⟨G', hsub, hG', h⟩ := h4 Finset.univ
  choose y hy using hG'.ne
  refine ⟨y, ?_, fun x => hsub (hy x)⟩
  have h5 : ∀ i, Measurable fun x => y x i := fun i => by
    obtain ⟨r, hr, h'⟩ := h i (Finset.mem_univ i)
    have : (fun x => y x i) = r := funext fun x => h' _ (hy x)
    rwa [this]
  have h6 : Measurable fun x => (WithLp.toLp 2 fun i => y x i : EuclideanSpace ℝ (Fin n)) :=
    (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval h5)
  exact h6

end SL.Targets

#print axioms SL.Targets.exists_measurable_selection
