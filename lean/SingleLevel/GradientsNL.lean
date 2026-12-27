import SingleLevel.GradientsNLTerm
import SingleLevel.GradientsVMain

/-! Lemma `lem:gradNL`, the gradient of the violation of one constraint that is not linear in the data. The
integral over the boundary is taken with the Hausdorff measure `μHE[d - 1]`. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- `V(z) = P(ψ(z, u) > 0)` for data with density `φ`. -/
noncomputable def violNL (ψ : Z → E → ℝ) (φ : E → ℝ) (z : Z) : ℝ := (law φ).real {u | 0 < ψ z u}

/-- The conditions of `lem:gradNL`. The paper also asks that the boundary is not empty, which is not
needed. -/
structure GradNLHyp (ψ : Z → E → ℝ) (φ : E → ℝ) (z₀ : Z) : Prop where
  prob : IsProbabilityMeasure (law φ)
  meas : Measurable φ
  nonneg : ∀ u, 0 ≤ φ u
  cont : Continuous fun p : Z × E => ψ p.1 p.2
  compact : IsCompact (bdry ψ z₀)
  smooth : ∀ u ∈ bdry ψ z₀, ContDiffAt ℝ 1 (fun p : Z × E => ψ p.1 p.2) (z₀, u)
  grad_ne : ∀ u ∈ bdry ψ z₀, gradient (ψ z₀) u ≠ 0
  bdd : ∃ C, ∀ᶠ u in 𝓝ˢ (bdry ψ z₀), φ u ≤ C
  ae_cont : ∀ᵐ u ∂((surf E).restrict (bdry ψ z₀)), ContinuousAt φ u
  away : ∀ O ∈ 𝓝ˢ (bdry ψ z₀), ∃ c, 0 < c ∧ ∀ u, u ∉ O → c ≤ |ψ z₀ u|
  unif : ∀ O ∈ 𝓝ˢ (bdry ψ z₀), TendstoUniformlyOn ψ (ψ z₀) (𝓝 z₀) Oᶜ

/-- The weight `ω`, the integral of `φ / ‖∇_u ψ‖` over the boundary. -/
noncomputable def omegaNL (ψ : Z → E → ℝ) (φ : E → ℝ) (z₀ : Z) : ℝ :=
  ∫ u in bdry ψ z₀, φ u / ‖gradient (ψ z₀) u‖ ∂(surf E)

/-- The right side of `eq:gradNL`. -/
noncomputable def gradNLvec (ψ : Z → E → ℝ) (φ : E → ℝ) (z₀ : Z) : Z :=
  ∫ u in bdry ψ z₀, (φ u / ‖gradient (ψ z₀) u‖) • gradient (fun z => ψ z u) z₀ ∂(surf E)

/-- `a^crit`, the mean of `∇_z ψ(z₀, u)` given that the constraint is at its limit. -/
noncomputable def acritNL (ψ : Z → E → ℝ) (φ : E → ℝ) (z₀ : Z) : Z :=
  (omegaNL ψ φ z₀)⁻¹ • gradNLvec ψ φ z₀

section
variable {ψ : Z → E → ℝ} {φ : E → ℝ} {z₀ : Z}

lemma GradNLHyp.chart_at (H : GradNLHyp ψ φ z₀) {C : ℝ} (hC : ∀ᶠ u in 𝓝ˢ (bdry ψ z₀), φ u ≤ C) {u₀ : E}
    (hu : u₀ ∈ bdry ψ z₀) :
    ∃ (n : E) (U : Set (ℝ ∙ n)ᗮ) (I : Set ℝ) (h : (ℝ ∙ n)ᗮ → ℝ) (h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ)
      (c K : ℝ), IsChart ψ z₀ n U I h h' c K ∧ u₀ ∈ box n U I ∧ box n U I ⊆ {u | φ u ≤ C} :=
  exists_chart (H.smooth u₀ hu) hu (H.grad_ne u₀ hu) (mem_nhdsSet_iff_forall.1 hC u₀ hu)

/-- The boundary has finite surface measure. -/
lemma GradNLHyp.surf_lt_top (H : GradNLHyp ψ φ z₀) : (surf E) (bdry ψ z₀) < ⊤ := by
  obtain ⟨C, hC⟩ := H.bdd
  refine H.compact.measure_lt_top_of_nhdsWithin fun u hu => ?_
  obtain ⟨n, U, I, h, h', c, K, hc, hub, -⟩ := H.chart_at hC hu
  exact hc.finite_near hu hub

lemma GradNLHyp.meas_bdry (H : GradNLHyp ψ φ z₀) : MeasurableSet (bdry ψ z₀) :=
  H.compact.isClosed.measurableSet

lemma GradNLHyp.meas_psi (H : GradNLHyp ψ φ z₀) (z : Z) : Measurable (ψ z) :=
  (H.cont.comp (Continuous.prodMk_right z)).measurable

lemma GradNLHyp.dpsi_cont (H : GradNLHyp ψ φ z₀) : ContinuousOn (dpsi ψ z₀) (bdry ψ z₀) := fun u hu => by
  have h1 := (H.smooth u hu).continuousAt_fderiv one_ne_zero
  have h2 : ContinuousAt (fun u : E => (z₀, u)) u := (Continuous.prodMk_right z₀).continuousAt
  exact (ContinuousAt.comp (g := fderiv ℝ fun p : Z × E => ψ p.1 p.2) h1 h2).continuousWithinAt

lemma GradNLHyp.gradu_cont (H : GradNLHyp ψ φ z₀) : ContinuousOn (gradient (ψ z₀)) (bdry ψ z₀) := by
  have h1 : ContinuousOn (fun u => (InnerProductSpace.toDual ℝ E).symm
      ((dpsi ψ z₀ u).comp (ContinuousLinearMap.inr ℝ Z E))) (bdry ψ z₀) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (H.dpsi_cont.clm_comp continuousOn_const)
  refine h1.congr fun u hu => ?_
  refine ext_inner_right ℝ fun x => ?_
  rw [InnerProductSpace.toDual_symm_apply, ← dpsi_right ((H.smooth u hu).differentiableAt one_ne_zero)]
  simp

lemma GradNLHyp.gradz_cont (H : GradNLHyp ψ φ z₀) :
    ContinuousOn (fun u => gradient (fun z => ψ z u) z₀) (bdry ψ z₀) := by
  have h1 : ContinuousOn (fun u => (InnerProductSpace.toDual ℝ Z).symm
      ((dpsi ψ z₀ u).comp (ContinuousLinearMap.inl ℝ Z E))) (bdry ψ z₀) :=
    (InnerProductSpace.toDual ℝ Z).symm.continuous.comp_continuousOn
      (H.dpsi_cont.clm_comp continuousOn_const)
  refine h1.congr fun u hu => ?_
  refine ext_inner_right ℝ fun x => ?_
  rw [InnerProductSpace.toDual_symm_apply, ← dpsi_left ((H.smooth u hu).differentiableAt one_ne_zero)]
  simp

lemma GradNLHyp.integrable_of_cont (H : GradNLHyp ψ φ z₀) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopology F] {A : E → F} (hA : ContinuousOn A (bdry ψ z₀)) :
    Integrable (fun u => φ u • A u) ((surf E).restrict (bdry ψ z₀)) := by
  obtain ⟨C, hC⟩ := H.bdd
  obtain ⟨C', hC'⟩ := H.compact.exists_bound_of_continuousOn hA
  have : IsFiniteMeasure ((surf E).restrict (bdry ψ z₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact H.surf_lt_top⟩
  refine Integrable.mono' (integrable_const (C * C'))
    (H.meas.aestronglyMeasurable.smul (hA.aestronglyMeasurable H.meas_bdry)) ?_
  filter_upwards [ae_restrict_mem H.meas_bdry] with u hu
  have h1 : φ u ≤ C := mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hC u hu)
  rw [norm_smul, Real.norm_of_nonneg (H.nonneg u)]
  exact mul_le_mul h1 (hC' u hu) (norm_nonneg _) ((H.nonneg u).trans h1)

/-- The integrals of `lem:gradNL` exist. -/
theorem GradNLHyp.integrable (H : GradNLHyp ψ φ z₀) :
    Integrable (fun u => φ u / ‖gradient (ψ z₀) u‖) ((surf E).restrict (bdry ψ z₀)) ∧
    Integrable (fun u => (φ u / ‖gradient (ψ z₀) u‖) • gradient (fun z => ψ z u) z₀)
      ((surf E).restrict (bdry ψ z₀)) := by
  have h1 : ContinuousOn (fun u => ‖gradient (ψ z₀) u‖⁻¹) (bdry ψ z₀) :=
    H.gradu_cont.norm.inv₀ fun u hu => norm_ne_zero_iff.2 (H.grad_ne u hu)
  constructor
  · simpa [div_eq_mul_inv] using H.integrable_of_cont h1
  · refine (H.integrable_of_cont (h1.smul H.gradz_cont)).congr (Eventually.of_forall fun u => ?_)
    change _ = (φ u / ‖gradient (ψ z₀) u‖) • gradient (fun z => ψ z u) z₀
    rw [div_eq_mul_inv, ← smul_smul]; rfl

/-- **Lemma `lem:gradNL`** (gradient of the violation), equation `eq:gradNL`. -/
theorem gradNL (H : GradNLHyp ψ φ z₀) : HasGradientAt (violNL ψ φ) (gradNLvec ψ φ z₀) z₀ := by
  refine hasGradientAt_of_seq fun δ η hδ hδ0 _ hη => ?_
  have hP := H.prob
  have hφi := law_int H.meas H.nonneg
  obtain ⟨C, hC⟩ := H.bdd
  -- finitely many charts and a partition of unity that sums to one on a neighborhood `Q` of the boundary
  choose! n U I h h' c K hch hmem hsub using fun u₀ (hu : u₀ ∈ bdry ψ z₀) => H.chart_at hC hu
  obtain ⟨t, htM, htc⟩ := H.compact.elim_nhds_subcover (fun u => box (n u) (U u) (I u))
    fun u hu => (isOpen_box (hch u hu).unit (hch u hu).openU (hch u hu).openI).mem_nhds (hmem u hu)
  let Bx : E → Set E := fun x => box (n x) (U x) (I x)
  let B : Fin t.card → Set E := fun j => Bx (t.equivFin.symm j)
  have hjM : ∀ j, ((t.equivFin.symm j : t) : E) ∈ bdry ψ z₀ := fun j => htM _ (t.equivFin.symm j).2
  have hBo : ∀ j, IsOpen (B j) := fun j =>
    isOpen_box (hch _ (hjM j)).unit (hch _ (hjM j)).openU (hch _ (hjM j)).openI
  have hBc : bdry ψ z₀ ⊆ ⋃ j, B j := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (htc hu)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    have h1 : u ∈ Bx x := hux
    simpa only [B, Equiv.symm_apply_apply] using h1
  obtain ⟨Q, hQ, hMQ, hQB⟩ := exists_compact_between H.compact (isOpen_iUnion hBo) hBc
  obtain ⟨χ, hχs, hχ1, hχI, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact hBo hQ hQB
  have hχ0 : ∀ j u, u ∉ B j → χ j u = 0 := fun j u hu =>
    image_eq_zero_of_notMem_tsupport fun h => hu (hχs j h)
  have hχa : ∀ j u, |χ j u| ≤ 1 := fun j u => by
    rw [abs_of_nonneg (hχI j u).1]; exact (hχI j u).2
  -- the limit of each chart
  have hterm : ∀ j, Tendsto (fun k => ‖δ k‖⁻¹ * ∫ u, (ind (ψ (z₀ + δ k) u) - ind (ψ z₀ u)) * χ j u * φ u)
      atTop (𝓝 (∫ u in bdry ψ z₀, χ j u * (φ u / ‖gradient (ψ z₀) u‖ *
        ⟪gradient (fun z => ψ z u) z₀, η⟫_ℝ) ∂(surf E))) := fun j =>
    chart_limit (hch _ (hjM j)) H.meas_psi H.meas H.nonneg (fun u hu => hsub _ (hjM j) hu)
      (χ j).continuous (hχa j) (hχ0 j) H.ae_cont hδ hδ0 hη
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hterm j
  -- the sum of the limits
  have hGi : Integrable (fun u => φ u / ‖gradient (ψ z₀) u‖ * ⟪gradient (fun z => ψ z u) z₀, η⟫_ℝ)
      ((surf E).restrict (bdry ψ z₀)) := by
    refine (H.integrable.2.inner_const (𝕜 := ℝ) η).congr (Eventually.of_forall fun u => ?_)
    simp only [inner_smul_left, RCLike.conj_to_real]
  have hlim : ∑ j, ∫ u in bdry ψ z₀, χ j u * (φ u / ‖gradient (ψ z₀) u‖ *
        ⟪gradient (fun z => ψ z u) z₀, η⟫_ℝ) ∂(surf E) = ⟪gradNLvec ψ φ z₀, η⟫_ℝ := by
    rw [← integral_finsetSum _ fun j _ => hGi.bdd_mul (χ j).continuous.aestronglyMeasurable
      (Eventually.of_forall fun u => hχa j u)]
    have h1 : ∫ u in bdry ψ z₀, ∑ j, χ j u * (φ u / ‖gradient (ψ z₀) u‖ *
        ⟪gradient (fun z => ψ z u) z₀, η⟫_ℝ) ∂(surf E) = ∫ u in bdry ψ z₀,
          φ u / ‖gradient (ψ z₀) u‖ * ⟪gradient (fun z => ψ z u) z₀, η⟫_ℝ ∂(surf E) := by
      refine setIntegral_congr_fun H.meas_bdry fun u hu => ?_
      have h2 : ∑ j, χ j u = 1 := by simpa using hχ1 (interior_subset (hMQ hu))
      rw [← Finset.sum_mul, h2, one_mul]
    rw [h1, gradNLvec, real_inner_comm, ← integral_inner H.integrable.2 η]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [inner_smul_right, real_inner_comm]
  rw [hlim] at hsum
  refine hsum.congr' ?_
  -- away from the boundary the status does not change
  have hQn : interior Q ∈ 𝓝ˢ (bdry ψ z₀) := isOpen_interior.mem_nhdsSet.2 hMQ
  obtain ⟨c₀, hc₀, haway⟩ := H.away _ hQn
  have hu := Metric.tendstoUniformlyOn_iff.1 (H.unif _ hQn) c₀ hc₀
  have hz : Tendsto (fun k => z₀ + δ k) atTop (𝓝 z₀) := by simpa using hδ0.const_add z₀
  filter_upwards [hz.eventually hu] with k hk
  have hst : ∀ u, u ∉ Q → ind (ψ (z₀ + δ k) u) = ind (ψ z₀ u) := by
    intro u huQ
    by_contra hne
    have huQ' : u ∉ interior Q := fun h => huQ (interior_subset h)
    have h1 := abs_le_of_ind_ne hne
    have h2 := hk u huQ'
    rw [dist_comm, Real.dist_eq] at h2
    linarith [haway u huQ']
  have hsm : ∀ z, MeasurableSet {u | 0 < ψ z u} := fun z =>
    measurableSet_lt measurable_const (H.meas_psi z)
  have hV : ∀ z, violNL ψ φ z = ∫ u, ind (ψ z u) * φ u := by
    intro z
    rw [violNL, law_real H.meas H.nonneg (hsm z), ← integral_indicator (hsm z)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [indicator, mem_ofPred_eq, ind]; split_ifs <;> simp
  have hi : ∀ z, Integrable fun u => ind (ψ z u) * φ u := fun z =>
    hφi.bdd_mul (c := 1) (measurable_ind.comp (H.meas_psi z)).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (ind_nonneg _)]; exact ind_le_one _)
  rw [← Finset.mul_sum, hV, hV, ← integral_sub (hi _) (hi _), ← integral_finsetSum]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    by_cases huQ : u ∈ Q
    · have h2 : ∑ j, χ j u = 1 := by simpa using hχ1 huQ
      rw [← Finset.sum_mul, ← Finset.mul_sum, h2]; ring
    · simp [hst u huQ]
  · intro j _
    refine hφi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun u => ?_)
    · exact (((measurable_ind.comp (H.meas_psi _)).sub (measurable_ind.comp (H.meas_psi _))).mul
        (χ j).continuous.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (abs_ind_sub_le _ _) (hχa j u) (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- **Lemma `lem:gradNL`, last sentence.** If `ω > 0`, the gradient is `ω a^crit`. -/
theorem gradNL_crit (H : GradNLHyp ψ φ z₀) (hω : 0 < omegaNL ψ φ z₀) :
    HasGradientAt (violNL ψ φ) (omegaNL ψ φ z₀ • acritNL ψ φ z₀) z₀ := by
  rw [acritNL, smul_smul, mul_inv_cancel₀ hω.ne', one_smul]; exact gradNL H

#print axioms gradNL
#print axioms gradNL_crit
#print axioms GradNLHyp.integrable

end

end SL.Grad
