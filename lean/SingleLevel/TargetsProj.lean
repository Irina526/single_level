import Mathlib

/-! Measurable projection theorem, which Mathlib does not have. It is what Step 3 of the proof of
Theorem `thm:price` needs. The proof goes through analytic sets. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace SL.Targets

/-- Inner approximation of a continuous image of the Baire space by compact sets, for an arbitrary
finite measure (seen as an outer measure on the range). -/
lemma exists_isCompact_range {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} (hf : Continuous f) {c : ℝ≥0∞}
    (hc : c < μ (range f)) : ∃ K, IsCompact K ∧ K ⊆ range f ∧ c ≤ μ K := by
  have step : ∀ (T : Set (ℕ → ℕ)) (i : ℕ), c < μ (f '' T) →
      ∃ m, c < μ (f '' (T ∩ {s | s i ≤ m})) := by
    intro T i hT
    have h1 : f '' T = ⋃ m, f '' (T ∩ {s | s i ≤ m}) := by
      rw [← image_iUnion, ← inter_iUnion]
      congr 1
      refine (inter_eq_left.2 fun s _ => mem_iUnion.2 ⟨s i, le_refl (s i)⟩).symm
    have h2 : Monotone fun m => f '' (T ∩ {s | s i ≤ m}) := fun m m' h =>
      image_mono (inter_subset_inter_right _ fun s (hs : s i ≤ m) => hs.trans h)
    rw [h1, h2.measure_iUnion] at hT
    exact lt_iSup_iff.1 hT
  choose! m hm using step
  let T : ℕ → Set (ℕ → ℕ) := fun k => Nat.rec univ (fun k T => T ∩ {s | s k ≤ m T k}) k
  have hTs : ∀ k, T (k + 1) = T k ∩ {s | s k ≤ m (T k) k} := fun k => rfl
  have hT : ∀ k, c < μ (f '' T k) := by
    intro k
    induction k with
    | zero => change c < μ (f '' univ); rwa [image_univ]
    | succ k ih => rw [hTs]; exact hm _ _ ih
  set b : ℕ → ℕ := fun k => m (T k) k with hb
  have hTb : ∀ k, ∀ s ∈ T k, ∀ i < k, s i ≤ b i := by
    intro k
    induction k with
    | zero => intro s _ i hi; omega
    | succ k ih =>
      intro s hs i hi
      rw [hTs] at hs
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact ih s hs.1 i h
      · subst h; exact hs.2
  have hTanti : Antitone T := antitone_nat_of_succ_le fun k => by rw [hTs]; exact inter_subset_left
  have hKc : IsCompact (Set.pi univ fun i => Iic (b i)) :=
    isCompact_univ_pi fun i => (finite_Iic (b i)).isCompact
  refine ⟨f '' (Set.pi univ fun i => Iic (b i)), hKc.image hf, image_subset_range _ _, ?_⟩
  have h3 : ⋂ k, closure (f '' T k) ⊆ f '' (Set.pi univ fun i => Iic (b i)) := by
    intro y hy
    have h4 : ∀ k : ℕ, ∃ s ∈ T k, dist (f s) y < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hy k)
        (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨s, hs, by rwa [dist_comm]⟩
    choose s hs hsy using h4
    let t : ℕ → ℕ → ℕ := fun k i => min (s k i) (b i)
    obtain ⟨t₀, ht₀, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := t) fun k i _ =>
      show t k i ≤ b i from min_le_right _ _
    refine ⟨t₀, ht₀, ?_⟩
    have h5 : Tendsto (fun k => s (φ k)) atTop (𝓝 t₀) := by
      rw [tendsto_pi_nhds] at hlim ⊢
      intro i
      refine (hlim i).congr' ?_
      filter_upwards [eventually_gt_atTop i] with k hk
      exact min_eq_left (hTb _ _ (hs (φ k)) i (hk.trans_le (hφ.id_le k)))
    have h6 : Tendsto (fun k => f (s (φ k))) atTop (𝓝 (f t₀)) := (hf.tendsto t₀).comp h5
    have h7 : Tendsto (fun k => f (s k)) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hsy k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_nhds_unique h6 (h7.comp hφ.tendsto_atTop)
  refine le_trans ?_ (measure_mono h3)
  rw [Antitone.measure_iInter (fun i j h => closure_mono (image_mono (hTanti h)))
    (fun k => isClosed_closure.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun k => (hT k).le.trans (measure_mono subset_closure)

/-- An analytic set is measurable for the completion of every finite Borel measure. -/
theorem _root_.MeasureTheory.AnalyticSet.nullMeasurableSet' {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] {S : Set X}
    (hS : AnalyticSet S) (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet S μ := by
  let := TopologicalSpace.metrizableSpaceMetric X
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty.nullMeasurableSet
  obtain ⟨f, hf, rfl⟩ : ∃ f : (ℕ → ℕ) → X, Continuous f ∧ range f = S := by
    rw [AnalyticSet] at hS
    exact hS.resolve_left hne.ne_empty
  rcases eq_or_ne (μ (range f)) 0 with h0 | h0
  · exact NullMeasurableSet.of_null h0
  have h1 : ∀ n : ℕ, ∃ K, IsCompact K ∧ K ⊆ range f ∧ μ (range f) - 1 / ((n : ℝ≥0∞) + 1) ≤ μ K :=
    fun n => exists_isCompact_range μ hf
      (ENNReal.sub_lt_self (measure_ne_top _ _) h0 (by simp))
  choose K hK hKs hKm using h1
  have h2 : (⋃ n, K n) =ᵐ[μ] range f := by
    refine ae_eq_of_subset_of_measure_ge (iUnion_subset hKs) ?_
      (MeasurableSet.iUnion fun n => (hK n).measurableSet).nullMeasurableSet (measure_ne_top _ _)
    have h3 : Tendsto (fun n : ℕ => μ (range f) - 1 / ((n : ℝ≥0∞) + 1)) atTop
        (𝓝 (μ (range f) - 0)) := by
      refine ENNReal.Tendsto.sub tendsto_const_nhds ?_ (Or.inl (measure_ne_top _ _))
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
      simpa using this
    rw [tsub_zero] at h3
    exact le_of_tendsto' h3 fun n => (hKm n).trans (measure_mono (subset_iUnion K n))
  exact (MeasurableSet.iUnion fun n => (hK n).measurableSet).nullMeasurableSet.congr h2

/-- A measurable set of a product comes from a Borel set over the Cantor space. -/
lemma exists_factor {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {B : Set (Ω × Y)}
    (hB : MeasurableSet B) : ∃ (φ : Ω → ℕ → Bool) (B' : Set ((ℕ → Bool) × Y)), Measurable φ ∧
      MeasurableSet B' ∧ B = (fun p => (φ p.1, p.2)) ⁻¹' B' := by
  classical
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => ∃ (φ : Ω → ℕ → Bool) (B' : Set ((ℕ → Bool) × Y)), Measurable φ ∧
      MeasurableSet B' ∧ B = (fun p => (φ p.1, p.2)) ⁻¹' B')
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ B hB
  · exact ⟨fun _ _ => true, ∅, measurable_const, MeasurableSet.empty, by simp⟩
  · rintro _ ⟨A, hA, C, hC, rfl⟩
    refine ⟨fun x _ => decide (x ∈ A), {s | s 0 = true} ×ˢ C, ?_, ?_, ?_⟩
    · exact Measurable.of_eval fun _ => measurable_to_bool (by
        have : (fun x => decide (x ∈ A)) ⁻¹' {true} = A := by ext x; simp
        rw [this]; exact hA)
    · have : MeasurableSet {s : ℕ → Bool | s 0 = true} :=
        measurable_pi_apply (X := fun _ : ℕ => Bool) 0 (measurableSet_singleton true)
      exact this.prod hC
    · ext ⟨x, y⟩; simp
  · rintro B _ ⟨φ, B', hφ, hB', rfl⟩
    exact ⟨φ, B'ᶜ, hφ, hB'.compl, rfl⟩
  · intro f _ _ h
    choose φ B' hφ hB' h using h
    refine ⟨fun x k => φ k.unpair.1 x k.unpair.2,
      ⋃ n, (fun p : (ℕ → Bool) × Y => ((fun j => p.1 (Nat.pair n j)), p.2)) ⁻¹' B' n, ?_, ?_, ?_⟩
    · exact Measurable.of_eval fun k => (measurable_pi_apply _).comp (hφ _)
    · refine MeasurableSet.iUnion fun n => ?_
      have : Measurable fun p : (ℕ → Bool) × Y => ((fun j => p.1 (Nat.pair n j)), p.2) := by
        fun_prop
      exact this (hB' n)
    · ext ⟨x, y⟩
      simp only [mem_iUnion, mem_preimage, Nat.unpair_pair]
      refine exists_congr fun n => ?_
      conv_lhs => rw [h n]
      rfl

/-- **Measurable projection theorem.** -/
theorem nullMeasurableSet_proj {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    {B : Set (Ω × Y)} (hB : MeasurableSet B) : NullMeasurableSet {x | ∃ y, (x, y) ∈ B} μ := by
  obtain ⟨φ, B', hφ, hB', rfl⟩ := exists_factor hB
  have h1 : AnalyticSet (Prod.fst '' B') := hB'.analyticSet_image measurable_fst
  have h2 := (h1.nullMeasurableSet' (μ.map φ)).preimage (hφ.quasiMeasurePreserving μ)
  convert h2 using 1
  ext x
  simp

/-- The projection is measurable if the space is complete. -/
theorem measurableSet_proj {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsFiniteMeasure μ]
    [μ.IsComplete] {B : Set (Ω × Y)} (hB : MeasurableSet B) :
    MeasurableSet {x | ∃ y, (x, y) ∈ B} :=
  (nullMeasurableSet_proj μ hB).measurable_of_complete

end SL.Targets

#print axioms SL.Targets.measurableSet_proj
