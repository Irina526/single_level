import SingleLevel.TargetsTest
import SingleLevel.GenericNormal
import SingleLevel.MultiplyLaw

/-! The hypotheses of Theorem `thm:price` can be satisfied. The contexts are uniform on `[0, 1]` with
the completed Lebesgue measure, and one constraint has a standard normal error on its right-hand
side. -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SL.Targets

/-- A finite measure on the line without point masses has no atoms. -/
theorem noAtoms_of_singletons {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ x, μ {x} = 0) :
    NoAtoms μ := by
  refine ⟨fun s hs => ?_⟩
  have hdich : ∀ r, μ (s ∩ Iic r) = 0 ∨ μ (s ∩ Iic r) = μ s := fun r =>
    hs.measure_eq_zero_or_eq inter_subset_left
  have hmono : Monotone fun r => s ∩ Iic r := fun a b hab =>
    inter_subset_inter_right _ (Iic_subset_Iic.2 hab)
  have hU : ⋃ n : ℕ, s ∩ Iic (n : ℝ) = s := by
    rw [← inter_iUnion, inter_eq_left]
    intro x _
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact mem_iUnion.2 ⟨n, hn⟩
  have hI : ⋂ n : ℕ, s ∩ Iic (-(n : ℝ)) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    have : x ≤ -(n : ℝ) := (mem_iInter.1 hx n).2
    linarith
  -- the set of levels below the jump
  set A : Set ℝ := {r | μ (s ∩ Iic r) = 0} with hA
  have hAn : A.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have h1 : ∀ r, μ (s ∩ Iic r) = μ s := fun r => (hdich r).resolve_left fun h2 => by
      have : r ∈ A := h2
      rw [hcon] at this; exact this
    have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => s ∩ Iic (-(n : ℝ)))
      (fun n => (hs.measurableSet.inter measurableSet_Iic).nullMeasurableSet)
      (fun a b hab => hmono (neg_le_neg (by exact_mod_cast hab))) ⟨0, measure_ne_top _ _⟩
    rw [hI, measure_empty] at h2
    simp only [Function.comp_def, h1] at h2
    exact hs.measure_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
  have hAb : BddAbove A := by
    by_contra hcon
    have h1 : ∀ n : ℕ, μ (s ∩ Iic (n : ℝ)) = 0 := fun n => by
      obtain ⟨r, hr, hn⟩ := not_bddAbove_iff.1 hcon n
      exact measure_mono_null (hmono hn.le) hr
    have h2 := measure_iUnion_null h1
    rw [hU] at h2
    exact hs.measure_ne_zero h2
  set r₀ := sSup A with hr₀
  have h1 : μ (s ∩ Iio r₀) = 0 := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto r₀
    have h2 : s ∩ Iio r₀ ⊆ ⋃ n, s ∩ Iic (u n) := fun x hx => by
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hx.2)).exists
      exact mem_iUnion.2 ⟨n, hx.1, le_of_lt hn⟩
    refine measure_mono_null h2 (measure_iUnion_null fun n => ?_)
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_lt_csSup hAn (hu n)
    exact measure_mono_null (hmono hlt.le) ha
  have h2 : μ (s ∩ Ioi r₀) = 0 := by
    obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictAnti_tendsto r₀
    have h3 : s ∩ Ioi r₀ ⊆ ⋃ n, s \ Iic (u n) := fun x hx => by
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hx.2)).exists
      exact mem_iUnion.2 ⟨n, hx.1, not_le.2 hn⟩
    refine measure_mono_null h3 (measure_iUnion_null fun n => ?_)
    have h4 : μ (s ∩ Iic (u n)) = μ s := (hdich _).resolve_left fun h5 =>
      absurd (le_csSup hAb h5) (not_le.2 (hu n))
    have h5 := measure_inter_add_sdiff (μ := μ) s (measurableSet_Iic (a := u n))
    rw [h4] at h5
    exact (ENNReal.add_right_inj (measure_ne_top μ s)).1 (h5.trans (add_zero _).symm)
  refine hs.measure_ne_zero (measure_mono_null (t := (s ∩ Iio r₀) ∪ ({r₀} ∪ (s ∩ Ioi r₀)))
    (fun x hx => ?_) (measure_union_null h1 (measure_union_null (h r₀) h2)))
  rcases lt_trichotomy x r₀ with h3 | h3 | h3
  · exact Or.inl ⟨hx, h3⟩
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr ⟨hx, h3⟩)

/-- Completion keeps a measure free of atoms. -/
theorem noAtoms_completion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NoAtoms μ] :
    NoAtoms μ.completion := by
  rw [noAtoms_iff_forall_exists]
  intro s hs hpos
  obtain ⟨t, hts, ht, h1, h2⟩ := NoAtoms.exists_measurable_subset_lt₀ (μ := μ) hs hpos
  exact ⟨t, hts, ht.nullMeasurableSet, h1, h2⟩

/-- Uniform contexts on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
instance : IsProbabilityMeasure unif.completion := ⟨by
  change unif univ = 1; exact measure_univ⟩
instance : NoAtoms unif := noAtoms_of_singletons fun x => by
  rw [unif, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (by simp)

/-- Minimize `z ≥ 0` with one constraint `ξ ≤ z` and a standard normal `ξ`. The cap is `1/2`. -/
noncomputable def normalCtx : Ctx (NullMeasurableSpace ℝ unif) (EuclideanSpace ℝ (Fin 1)) where
  Z _ := {z | 0 ≤ z 0}
  h _ z := z 0
  V _ z := normalTail (z 0)
  vbar := 1 / 2

/-- **Assumption `ass:rules` holds** for this problem, the size `ρ = 1` and the target `T(1)`. -/
theorem rules_normal : normalCtx.Rules unif.completion (normalTail 1)
    fun _ => EuclideanSpace.single 0 1 := by
  have hcont : Continuous normalTail :=
    continuous_iff_continuousAt.2 fun x => (normalTail_hasDeriv x).continuousAt
  have hanti : StrictAnti normalTail := strictAnti_of_deriv_neg niceTail_normal.deriv_neg
  have hhalf : normalTail 0 = 1 / 2 := Mult.ellTail_normal.half
  have hpol : ∀ c : ℝ, 0 ≤ c →
      normalCtx.FinPol unif.completion fun _ => EuclideanSpace.single 0 c := fun c hc => by
    refine ⟨measurable_const, fun x => ⟨?_, ?_⟩, integrable_const _, integrable_const _⟩
    · simpa [normalCtx] using hc
    · have : normalTail c ≤ 1 / 2 := by rw [← hhalf]; exact hanti.antitone hc
      simpa [normalCtx] using this
  have hEV : ∀ c : ℝ, normalCtx.EV unif.completion (fun _ => EuclideanSpace.single 0 c) =
      normalTail c := fun c => by simp [Ctx.EV, normalCtx]
  have hslater : ∃ z, normalCtx.FinPol unif.completion z ∧
      normalCtx.EV unif.completion z < normalTail 1 :=
    ⟨_, hpol 2 (by norm_num), by rw [hEV]; exact hanti (by norm_num)⟩
  refine { complete := inferInstance, closed := fun x => ?_, graph := ?_, h_meas := ?_, V_meas := ?_,
           h_lsc := fun x => ?_, V_lsc := fun x => ?_, base := hpol 1 zero_le_one,
           noAtoms := noAtoms_completion, slater := hslater, finite := ⟨?_, ?_⟩, base_eq := hEV 1 }
  · exact isClosed_le continuous_const (by fun_prop)
  · have h1 : Measurable fun p : NullMeasurableSpace ℝ unif × EuclideanSpace ℝ (Fin 1) => p.2 0 :=
      (show Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 by fun_prop).measurable.comp
        measurable_snd
    exact measurableSet_le measurable_const h1
  · exact (show Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 by fun_prop).measurable.comp
      measurable_snd
  · exact (hcont.comp (show Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 by
      fun_prop)).measurable.comp measurable_snd
  · exact (show Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 by
      fun_prop).lowerSemicontinuous.lowerSemicontinuousOn _
  · exact (hcont.comp (show Continuous fun z : EuclideanSpace ℝ (Fin 1) => z 0 by
      fun_prop)).lowerSemicontinuous.lowerSemicontinuousOn _
  · have h1 : ((0 : ℝ) : EReal) ≤ normalCtx.val unif.completion (normalTail 1) :=
      le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 (integral_nonneg fun x => (hz.1.mem x).1)
    exact fun h2 => absurd (h2 ▸ h1) (not_le.2 (EReal.bot_lt_coe 0))
  · obtain ⟨z, hz, h⟩ := hslater
    exact ((Ctx.val_le hz h.le).trans_lt (EReal.coe_lt_top _)).ne

end SL.Targets

#print axioms SL.Targets.rules_normal
