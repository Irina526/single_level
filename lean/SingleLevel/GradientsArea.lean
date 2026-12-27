import SingleLevel.GradientsGraph

/-! Surface measure on a graph, continued. From the local comparison with tangent planes to the formula
`dS = √(1 + ‖h'(w)‖²) dw`. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

/-- An inequality between two measures may be checked near each point. -/
lemma le_of_local {W : Type*} [TopologicalSpace W] [SecondCountableTopology W] [MeasurableSpace W]
    [OpensMeasurableSpace W] {U : Set W} {ν₁ ν₂ : Measure W}
    (hloc : ∀ x ∈ U, ∃ O ∈ 𝓝 x, ∀ A ⊆ O ∩ U, MeasurableSet A → ν₁ A ≤ ν₂ A) {A : Set W} (hA : A ⊆ U)
    (hAm : MeasurableSet A) : ν₁ A ≤ ν₂ A := by
  classical
  choose! O hO hle using hloc
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := U) (f := fun x => interior (O x)) fun x hx =>
      mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hO x hx))
  have htne : t.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov (hA ha)); exact ⟨x, hx⟩
  obtain ⟨g, hg⟩ := htc.exists_eq_range htne
  let s : ℕ → Set W := fun i => A ∩ disjointed (fun i => interior (O (g i))) i
  have hsd : Pairwise (Function.onFun Disjoint s) := fun i j hij =>
    ((disjoint_disjointed _ hij).mono inter_subset_right inter_subset_right)
  have hsm : ∀ i, MeasurableSet (s i) := fun i =>
    hAm.inter (MeasurableSet.disjointed (fun i => isOpen_interior.measurableSet) i)
  have hsU : ∀ i, s i ⊆ U := fun i => inter_subset_left.trans hA
  have hAs : A = ⋃ i, s i := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.2 fun x hx => ?_).symm
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (hA hx))
    rw [hg] at hy; obtain ⟨i, rfl⟩ := hy
    exact mem_iUnion.2 ⟨i, hxy⟩
  rw [hAs, measure_iUnion hsd hsm, measure_iUnion hsd hsm]
  refine tsum_le_tsum fun i => ?_
  have hgi : g i ∈ U := htU (by rw [hg]; exact mem_range_self i)
  exact hle _ hgi _ (subset_inter ((inter_subset_right.trans (disjointed_subset _ _)).trans
    interior_subset) (hsU i)) (hsm i)

/-- If `a ≤ (1 + c)^k b` for all small `c > 0`, then `a ≤ b`. -/
lemma le_of_forall_factor {a b : ℝ≥0∞} (k : ℕ)
    (h : ∀ c : ℝ≥0, 0 < c → a ≤ ((1 + c : ℝ≥0) : ℝ≥0∞) ^ k * b) : a ≤ b := by
  have h1 : Tendsto (fun c : ℝ≥0 => ((1 + c : ℝ≥0) : ℝ≥0∞) ^ k * b) (𝓝[>] 0) (𝓝 (1 * b)) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
    have h2 : Continuous fun c : ℝ≥0 => (((1 + c) ^ k : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.continuous_coe.comp (by fun_prop)
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h3
  rw [one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with c hc using h c hc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma measurable_gph (n : E) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h) : Measurable (gph n h) :=
  measurable_subtypeVal.add (hh.smul_const n)

lemma emb_gph (n : E) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h) : MeasurableEmbedding (gph n h) :=
  (measurable_gph n hh).measurableEmbedding (gph_injective n h)

/-- **Surface measure of a graph.** `h` is differentiable on the open set `U` with a continuous
derivative `h'`. -/
theorem surf_graph {n : E} (hn : ‖n‖ = 1) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h) {U : Set (ℝ ∙ n)ᗮ}
    {h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ} (hd : ∀ w ∈ U, HasStrictFDerivAt h (h' w) w)
    (hc : ∀ w ∈ U, ContinuousAt (fun w => ‖h' w‖) w) {A : Set (ℝ ∙ n)ᗮ} (hA : MeasurableSet A)
    (hAU : A ⊆ U) :
    (μHE[finrank ℝ E - 1] : Measure E) (gph n h '' A) = ∫⁻ w in A, ENNReal.ofReal (jac (h' w)) := by
  set k := finrank ℝ E - 1 with hk
  set ν₁ : Measure (ℝ ∙ n)ᗮ := (μHE[k] : Measure E).comap (gph n h) with hν₁
  set ν₂ : Measure (ℝ ∙ n)ᗮ := volume.withDensity fun w => ENNReal.ofReal (jac (h' w)) with hν₂
  have e1 : ∀ B, ν₁ B = (μHE[k] : Measure E) (gph n h '' B) := fun B => (emb_gph n hh).comap_apply _ B
  have e2 : ∀ B, MeasurableSet B → ν₂ B = ∫⁻ w in B, ENNReal.ofReal (jac (h' w)) := fun B hB =>
    withDensity_apply _ hB
  rw [← e1, ← e2 A hA]
  -- near a point both measures agree up to a factor close to one
  have hloc : ∀ c : ℝ≥0, 0 < c → ∀ x ∈ U, ∃ O ∈ 𝓝 x, ∀ B ⊆ O ∩ U, MeasurableSet B →
      ν₁ B ≤ (((1 + c : ℝ≥0) : ℝ≥0∞) ^ (k + 1) • ν₂) B ∧ ν₂ B ≤ (((1 + c : ℝ≥0) : ℝ≥0∞) ^ (k + 1) • ν₁) B := by
    intro c hc0 x hx
    obtain ⟨s, hs, hap⟩ := (hd x hx).approximates_deriv_on_nhds (c := c) (Or.inr hc0)
    have hJ : ContinuousAt (fun w => jac (h' w)) x := by
      have h1 : Continuous fun y : ℝ => √(1 + y ^ 2) := by fun_prop
      exact h1.continuousAt.comp (hc x hx)
    have hJ0 := lt_of_lt_of_le one_pos (one_le_jac (h' x))
    have hc1 : (0 : ℝ) < c := hc0
    have h2 : ∀ᶠ w in 𝓝 x, jac (h' w) < (1 + c) * jac (h' x) :=
      hJ.eventually (gt_mem_nhds (by nlinarith))
    have h3 : ∀ᶠ w in 𝓝 x, jac (h' x) < (1 + c) * jac (h' w) :=
      (hJ.const_mul (1 + (c : ℝ))).eventually (lt_mem_nhds (by nlinarith))
    refine ⟨s ∩ {w | jac (h' w) < (1 + c) * jac (h' x) ∧ jac (h' x) < (1 + c) * jac (h' w)},
      inter_mem hs (h2.and h3), fun B hB hBm => ?_⟩
    have hBs : B ⊆ s := fun w hw => (hB hw).1.1
    obtain ⟨g1, g2⟩ := graph_local hn (hap.mono_set hBs)
    have g3 := hausdorff_comp g1 k
    have g4 := hausdorff_comp g2 k
    rw [surf_lift hn] at g3 g4
    have cast1 : ENNReal.ofReal (1 + (c : ℝ)) = ((1 + c : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
    have i1 : ENNReal.ofReal (jac (h' x)) * volume B ≤ ((1 + c : ℝ≥0) : ℝ≥0∞) * ν₂ B := by
      rw [e2 B hBm, ← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' hBm fun w hw => ?_
      rw [← cast1, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hB hw).1.2.2.le
    have i2 : ν₂ B ≤ ((1 + c : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal (jac (h' x)) * volume B) := by
      rw [e2 B hBm, ← mul_assoc, ← setLIntegral_const]
      refine setLIntegral_mono' hBm fun w hw => ?_
      rw [← cast1, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hB hw).1.2.1.le
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, pow_succ, mul_assoc]
    constructor
    · rw [e1]; exact g3.trans (mul_le_mul_right i1 _)
    · refine i2.trans ?_
      calc _ ≤ ((1 + c : ℝ≥0) : ℝ≥0∞) * (((1 + c : ℝ≥0) : ℝ≥0∞) ^ k * ν₁ B) :=
            mul_le_mul_right (by rw [e1]; exact g4) _
        _ = _ := by ring
  refine le_antisymm (le_of_forall_factor (k + 1) fun c hc0 => ?_)
    (le_of_forall_factor (k + 1) fun c hc0 => ?_)
  · refine le_of_local (ν₂ := ((1 + c : ℝ≥0) : ℝ≥0∞) ^ (k + 1) • ν₂) (fun x hx => ?_) hAU hA
    obtain ⟨O, hO, h1⟩ := hloc c hc0 x hx
    exact ⟨O, hO, fun B hB hBm => (h1 B hB hBm).1⟩
  · refine le_of_local (ν₂ := ((1 + c : ℝ≥0) : ℝ≥0∞) ^ (k + 1) • ν₁) (fun x hx => ?_) hAU hA
    obtain ⟨O, hO, h1⟩ := hloc c hc0 x hx
    exact ⟨O, hO, fun B hB hBm => (h1 B hB hBm).2⟩

/-- The same as an equality of measures, the form in which it is used. -/
theorem surf_graph_measure {n : E} (hn : ‖n‖ = 1) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h)
    {U : Set (ℝ ∙ n)ᗮ} (hU : MeasurableSet U) {h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ}
    (hd : ∀ w ∈ U, HasStrictFDerivAt h (h' w) w) (hc : ∀ w ∈ U, ContinuousAt (fun w => ‖h' w‖) w) :
    (μHE[finrank ℝ E - 1] : Measure E).restrict (gph n h '' U)
      = ((volume.restrict U).withDensity fun w => ENNReal.ofReal (jac (h' w))).map (gph n h) := by
  have he := emb_gph n hh
  ext s hs
  rw [Measure.restrict_apply hs, he.map_apply, withDensity_apply _ (he.measurable hs),
    Measure.restrict_restrict (he.measurable hs), ← surf_graph hn hh hd hc
      ((he.measurable hs).inter hU) inter_subset_right]
  congr 1
  rw [image_inter (gph_injective n h), image_preimage_eq_inter_range, inter_assoc,
    inter_eq_right.2 (image_subset_range _ _)]

#print axioms surf_graph_measure

end SL.Grad
