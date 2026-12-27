import SingleLevel.GradientsBracket

/-! Surface measure on a hyperplane and the limit for one linear constraint, Steps 2 and 5 of the proof of
`lem:gradV`. Surface measure is `μHE[d - 1]`, the Hausdorff measure of dimension `d - 1` with the
normalization in which it equals Lebesgue measure on Euclidean space of that dimension. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

lemma finrank_perp {n : E} (hn : ‖n‖ = 1) : finrank ℝ (ℝ ∙ n)ᗮ = finrank ℝ E - 1 := by
  have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (by rintro rfl; simp at hn)] at h
  omega

lemma inner_perp {n : E} (w : (ℝ ∙ n)ᗮ) : ⟪n, (w : E)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2

/-- Surface measure on the hyperplane `⟪n, u⟫ = c` is Lebesgue measure on `nᗮ`, moved by `c n`. -/
lemma surface_hyperplane {n : E} (hn : ‖n‖ = 1) (c : ℝ) :
    MeasurePreserving (fun w : (ℝ ∙ n)ᗮ => (w : E) + c • n) volume
      ((μHE[finrank ℝ E - 1] : Measure E).restrict {u | ⟪n, u⟫_ℝ = c}) := by
  have hiso : Isometry (fun w : (ℝ ∙ n)ᗮ => (w : E) + c • n) :=
    (isometry_add_right (c • n)).comp isometry_subtypeVal
  refine ⟨hiso.continuous.measurable, ?_⟩
  have h := hiso.map_euclideanHausdorffMeasure (d := finrank ℝ (ℝ ∙ n)ᗮ)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, finrank_perp hn] at h
  rw [h]
  congr 1
  ext u
  simp only [mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨w, rfl⟩
    rw [inner_add_right, inner_perp, inner_smul_right, real_inner_self_eq_norm_sq, hn]; simp
  · intro hu
    refine ⟨⟨u - c • n, ?_⟩, by simp⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, hu]; simp

lemma norm_le_of_perp {n : E} (w : (ℝ ∙ n)ᗮ) (t : ℝ) : ‖(w : E)‖ ≤ ‖(w : E) + t • n‖ := by
  have h : ⟪(w : E), t • n⟫_ℝ = 0 := by rw [inner_smul_right, real_inner_comm, inner_perp]; simp
  have := norm_add_sq_real (w : E) (t • n)
  rw [h] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖t • n‖])

/-- The bound `eq:Kl` of the paper, `∫ (1 + ‖w‖) φ̄(‖w‖) dw < ∞` over a hyperplane. -/
lemma radial_integrable {n : E} (hn : ‖n‖ = 1) {φb : ℝ → ℝ} (hanti : AntitoneOn φb (Ici 0))
    (hnn : ∀ r, 0 ≤ r → 0 ≤ φb r)
    (hint : IntegrableOn (fun r => r ^ (finrank ℝ E - 1) * φb r) (Ioi 0)) :
    Integrable (fun w : (ℝ ∙ n)ᗮ => φb ‖w‖ * (1 + ‖w‖)) := by
  have hm : AEStronglyMeasurable φb (volume.restrict (Ici 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ici hanti).aestronglyMeasurable
  have hm' : AEStronglyMeasurable φb (volume.restrict (Ioi 0)) :=
    hm.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  rcases subsingleton_or_nontrivial (ℝ ∙ n)ᗮ with hs | hs
  · have : (fun w : (ℝ ∙ n)ᗮ => φb ‖w‖ * (1 + ‖w‖)) = fun _ => φb 0 := by
      ext w; rw [Subsingleton.elim w 0]; simp
    rw [this]
    have hf : IsFiniteMeasure (volume : Measure (ℝ ∙ n)ᗮ) :=
      ⟨(Set.subsingleton_univ.isCompact).measure_lt_top⟩
    exact integrable_const _
  · rw [integrable_fun_norm_addHaar (μ := (volume : Measure (ℝ ∙ n)ᗮ)) (f := fun r => φb r * (1 + r))]
    have hd : 1 ≤ finrank ℝ (ℝ ∙ n)ᗮ := finrank_pos
    obtain ⟨m, hmd⟩ : ∃ m, finrank ℝ (ℝ ∙ n)ᗮ = m + 1 := ⟨_, (Nat.sub_add_cancel hd).symm⟩
    have hd2 := finrank_perp hn
    rw [← hd2, hmd] at hint
    rw [hmd, Nat.add_sub_cancel]
    simp only [smul_eq_mul]
    have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ m * (φb r * (1 + r)))
        (volume.restrict (Ioi 0)) := by
      refine (continuous_pow m).aestronglyMeasurable.mul (hm'.mul ?_)
      exact (by fun_prop : Continuous fun r : ℝ => 1 + r).aestronglyMeasurable
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    refine IntegrableOn.union ?_ ?_
    · refine Integrable.mono' (g := fun _ => φb 0 * 2) (integrableOn_const (by simp))
        (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have h0 := hnn r hr.1.le
      rw [Real.norm_of_nonneg (by have := hr.1; positivity)]
      have h1 : φb r ≤ φb 0 := hanti self_mem_Ici (mem_Ici.2 hr.1.le) hr.1.le
      have h2 : r ^ m ≤ 1 := pow_le_one₀ hr.1.le hr.2
      calc r ^ m * (φb r * (1 + r)) ≤ 1 * (φb 0 * 2) := by
            refine mul_le_mul h2 ?_ (mul_nonneg h0 (by linarith [hr.1])) zero_le_one
            exact mul_le_mul h1 (by linarith [hr.2]) (by linarith [hr.1]) (h0.trans h1)
        _ = φb 0 * 2 := one_mul _
    · refine Integrable.mono' ((hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2)
        (hmeas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : (1 : ℝ) < r := hr
      have h0 := hnn r (by linarith)
      rw [Real.norm_of_nonneg (by positivity)]
      have : r ^ m * (1 + r) ≤ 2 * r ^ (m + 1) := by
        rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans hr1) m]
      calc r ^ m * (φb r * (1 + r)) = (r ^ m * (1 + r)) * φb r := by ring
        _ ≤ 2 * r ^ (m + 1) * φb r := mul_le_mul_of_nonneg_right this h0
        _ = 2 * (r ^ (m + 1) * φb r) := by ring

/-- The value of a linear constraint, `d(z)ᵀ u + e(z)`. -/
def lin (a : Z → E) (b : Z → ℝ) (z : Z) (u : E) : ℝ := ⟪a z, u⟫_ℝ + b z

lemma lin_fderiv {a : Z → E} {b : Z → ℝ} {z₀ : Z} (ha : DifferentiableAt ℝ a z₀)
    (hb : DifferentiableAt ℝ b z₀) (v : E) :
    ∃ D : Z × E →L[ℝ] ℝ, HasFDerivAt (fun p : Z × E => lin a b p.1 p.2) D (z₀, v) ∧
      (∀ e, D (e, 0) = ⟪gradient (fun z => lin a b z v) z₀, e⟫_ℝ) ∧ ∀ w, D (0, w) = ⟪a z₀, w⟫_ℝ := by
  have h1 : DifferentiableAt ℝ (fun p : Z × E => lin a b p.1 p.2) (z₀, v) := by
    unfold lin
    have h2 : DifferentiableAt ℝ (fun p : Z × E => a p.1) (z₀, v) :=
      DifferentiableAt.comp (z₀, v) (g := a) (f := Prod.fst) ha differentiableAt_fst
    have h3 : DifferentiableAt ℝ (fun p : Z × E => b p.1) (z₀, v) :=
      DifferentiableAt.comp (z₀, v) (g := b) (f := Prod.fst) hb differentiableAt_fst
    exact (h2.inner ℝ differentiableAt_snd).add h3
  refine ⟨_, h1.hasFDerivAt, fun e => ?_, fun w => ?_⟩
  · have h4 : HasFDerivAt (fun z : Z => (z, v)) (ContinuousLinearMap.inl ℝ Z E) z₀ :=
      hasFDerivAt_prodMk_left z₀ v
    have h5 := HasFDerivAt.comp z₀ (g := fun p : Z × E => lin a b p.1 p.2) h1.hasFDerivAt h4
    have h6 : fderiv ℝ (fun z => lin a b z v) z₀ = _ := h5.fderiv
    rw [gradient, InnerProductSpace.toDual_symm_apply, h6]; simp
  · have h4 : HasFDerivAt (fun u : E => (z₀, u)) (ContinuousLinearMap.inr ℝ Z E) v :=
      hasFDerivAt_prodMk_right z₀ v
    have h5 := HasFDerivAt.comp v (g := fun p : Z × E => lin a b p.1 p.2) h1.hasFDerivAt h4
    have h6 : HasFDerivAt (fun u : E => lin a b z₀ u) (innerSL ℝ (a z₀)) v := by
      unfold lin; exact (innerSL ℝ (a z₀)).hasFDerivAt.add_const _
    have := congrArg (fun A : E →L[ℝ] ℝ => A w) (h5.unique h6)
    simpa using this

/-- `|Δ(u)| ≤ M' τ (1 + ‖u‖)` for small steps, the first display of the proof. -/
lemma lin_change {a : Z → E} {b : Z → ℝ} {z₀ : Z} (ha : DifferentiableAt ℝ a z₀)
    (hb : DifferentiableAt ℝ b z₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ δ in 𝓝 (0 : Z), ∀ u : E,
      |lin a b (z₀ + δ) u - lin a b z₀ u| ≤ M * ‖δ‖ * (1 + ‖u‖) := by
  obtain ⟨c1, hc1, h1⟩ := ha.isBigO_sub.exists_pos
  obtain ⟨c2, hc2, h2⟩ := hb.isBigO_sub.exists_pos
  have ht : Tendsto (fun δ : Z => z₀ + δ) (𝓝 0) (𝓝 z₀) := by
    simpa using (continuous_const.add continuous_id).tendsto (x := (0 : Z)) (f := fun δ => z₀ + δ)
  refine ⟨c1 + c2, by positivity, ?_⟩
  filter_upwards [ht.eventually h1.bound, ht.eventually h2.bound] with δ g1 g2 u
  simp only [add_sub_cancel_left] at g1 g2
  have e1 : lin a b (z₀ + δ) u - lin a b z₀ u = ⟪a (z₀ + δ) - a z₀, u⟫_ℝ + (b (z₀ + δ) - b z₀) := by
    unfold lin; rw [inner_sub_left]; ring
  rw [e1]
  have h3 : |⟪a (z₀ + δ) - a z₀, u⟫_ℝ| ≤ c1 * ‖δ‖ * ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right g1 (norm_nonneg _))
  have h4 : |b (z₀ + δ) - b z₀| ≤ c2 * ‖δ‖ := g2
  have h5 : 0 ≤ c2 * ‖δ‖ * ‖u‖ := by positivity
  have h6 : 0 ≤ c1 * ‖δ‖ := by positivity
  calc _ ≤ c1 * ‖δ‖ * ‖u‖ + c2 * ‖δ‖ := (abs_add_le _ _).trans (add_le_add h3 h4)
    _ ≤ (c1 + c2) * ‖δ‖ * (1 + ‖u‖) := by nlinarith

lemma measurable_lin (a : Z → E) (b : Z → ℝ) (z : Z) : Measurable (lin a b z) := by
  unfold lin; exact (by fun_prop : Continuous fun u : E => ⟪a z, u⟫_ℝ + b z).measurable

end SL.Grad
