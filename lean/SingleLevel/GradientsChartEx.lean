import SingleLevel.GradientsChart

/-! Step 1 of the proof of `lem:gradNL`, existence of charts, by the implicit function theorem. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Around every point of the boundary at which `∇_u ψ ≠ 0` there is a chart, inside any given
neighborhood `O`. -/
theorem exists_chart {ψ : Z → E → ℝ} {z₀ : Z} {u₀ : E}
    (hψ : ContDiffAt ℝ 1 (fun p : Z × E => ψ p.1 p.2) (z₀, u₀)) (h0 : ψ z₀ u₀ = 0)
    (hg : gradient (ψ z₀) u₀ ≠ 0) {O : Set E} (hO : O ∈ 𝓝 u₀) :
    ∃ (n : E) (U : Set (ℝ ∙ n)ᗮ) (I : Set ℝ) (h : (ℝ ∙ n)ᗮ → ℝ) (h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ)
      (c K : ℝ), IsChart ψ z₀ n U I h h' c K ∧ u₀ ∈ box n U I ∧ box n U I ⊆ O := by
  classical
  set Ψ : Z × E → ℝ := fun p => ψ p.1 p.2 with hΨ
  set g := gradient (ψ z₀) u₀ with hgd
  set p := ‖g‖ with hp
  have hp0 : 0 < p := norm_pos_iff.2 hg
  set n : E := p⁻¹ • g with hnd
  have hn : ‖n‖ = 1 := by rw [hnd, norm_smul, norm_inv, Real.norm_of_nonneg hp0.le, ← hp,
    inv_mul_cancel₀ hp0.ne']
  have hdiff : DifferentiableAt ℝ Ψ (z₀, u₀) := hψ.differentiableAt one_ne_zero
  set D₀ := dpsi ψ z₀ u₀ with hD₀
  have hD₀n : D₀ (0, n) = p := by
    rw [hD₀, dpsi_right hdiff, ← hgd, hnd, inner_smul_right, real_inner_self_eq_norm_sq, ← hp]
    field_simp
  -- the coordinates of `u₀`
  obtain ⟨w₀, t₀, hu₀⟩ : ∃ (w₀ : (ℝ ∙ n)ᗮ) (t₀ : ℝ), u₀ = (w₀ : E) + t₀ • n := by
    refine ⟨⟨u₀ - ⟪n, u₀⟫_ℝ • n, ?_⟩, ⟪n, u₀⟫_ℝ, by simp⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn]; ring
  -- the function in the coordinates `(w, t)`
  let e : (ℝ ∙ n)ᗮ × ℝ →L[ℝ] E :=
    (ℝ ∙ n)ᗮ.subtypeL.comp (ContinuousLinearMap.fst ℝ _ ℝ) + (ContinuousLinearMap.snd ℝ _ ℝ).smulRight n
  have he : ∀ q, e q = (q.1 : E) + q.2 • n := fun q => rfl
  let f : (ℝ ∙ n)ᗮ × ℝ → ℝ := fun q => ψ z₀ (e q)
  have hu₀' : e (w₀, t₀) = u₀ := hu₀.symm
  have hfc : ContDiffAt ℝ 1 f (w₀, t₀) := by
    have h1 : ContDiffAt ℝ 1 (fun q : (ℝ ∙ n)ᗮ × ℝ => (z₀, e q)) (w₀, t₀) :=
      contDiffAt_const.prodMk e.contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1 Ψ (z₀, e (w₀, t₀)) := by rw [hu₀']; exact hψ
    exact ContDiffAt.comp (w₀, t₀) (g := Ψ) h2 h1
  have hf0 : f (w₀, t₀) = 0 := by simp only [f, hu₀']; exact h0
  have hfd : ∀ x, fderiv ℝ f (w₀, t₀) x = D₀ (0, e x) := by
    intro x
    have h1 : HasFDerivAt (fun q : (ℝ ∙ n)ᗮ × ℝ => (z₀, e q))
        ((0 : (ℝ ∙ n)ᗮ × ℝ →L[ℝ] Z).prod e) (w₀, t₀) :=
      (hasFDerivAt_const z₀ _).prodMk e.hasFDerivAt
    have h2 : HasFDerivAt Ψ D₀ (z₀, e (w₀, t₀)) := by rw [hu₀']; exact hdiff.hasFDerivAt
    have h3 := HasFDerivAt.comp (w₀, t₀) (g := Ψ) h2 h1
    have h4 : fderiv ℝ f (w₀, t₀) = _ := h3.fderiv
    rw [h4]; rfl
  have hinv : (fderiv ℝ f (w₀, t₀) ∘L .inr ℝ (ℝ ∙ n)ᗮ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 p hp0.ne'), ?_⟩
    ext
    have h1 : fderiv ℝ f (w₀, t₀) (0, 1) = p := by
      rw [hfd, he]; simpa using hD₀n
    simpa using h1.symm
  set h₀ := hfc.implicitFunction one_ne_zero hinv with hh₀
  have F1 : ∀ᶠ w in 𝓝 w₀, f (w, h₀ w) = 0 := by
    have := hfc.eventually_apply_implicitFunction one_ne_zero hinv
    rw [hf0] at this; exact this
  have F2c : ContDiffAt ℝ 1 h₀ w₀ := hfc.contDiffAt_implicitFunction one_ne_zero hinv
  have F2 : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ 1 h₀ w := F2c.eventually (by simp)
  have F3 : Tendsto h₀ (𝓝 w₀) (𝓝 t₀) := by
    have := F2c.continuousAt.tendsto
    rwa [show h₀ w₀ = t₀ from hfc.implicitFunction_apply_self one_ne_zero hinv] at this
  -- the neighborhood of `(z₀, u₀)`
  have G1 : ∀ᶠ q in 𝓝 (z₀, u₀), ContDiffAt ℝ 1 Ψ q := hψ.eventually (by simp)
  have hη : (0 : ℝ≥0) < (p / 2).toNNReal := Real.toNNReal_pos.2 (half_pos hp0)
  obtain ⟨S, hS, hap⟩ := (hψ.hasStrictFDerivAt_fderiv one_ne_zero).approximates_deriv_on_nhds
    (c := (p / 2).toNNReal) (Or.inr hη)
  have hηc : ((p / 2).toNNReal : ℝ) = p / 2 := Real.coe_toNNReal _ (half_pos hp0).le
  have G2 : ∀ᶠ q in 𝓝 (z₀, u₀), 0 < fderiv ℝ Ψ q (0, n) := by
    have h1 : ContinuousAt (fun q => fderiv ℝ Ψ q (0, n)) (z₀, u₀) :=
      (hψ.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact h1.eventually (lt_mem_nhds (by change 0 < D₀ (0, n); rw [hD₀n]; exact hp0))
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ := mem_nhds_prod_iff.1 (inter_mem hS (G1.and G2))
  have hz₀ := mem_of_mem_nhds hN₁
  have hbox : e ⁻¹' (N₂ ∩ O) ∈ 𝓝 (w₀, t₀) := by
    refine e.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hu₀']; exact inter_mem hN₂ hO
  obtain ⟨U₁, hU₁, I₁, hI₁, hUI⟩ := mem_nhds_prod_iff.1 hbox
  set I := interior I₁ with hI
  have hI0 : I ∈ 𝓝 t₀ := interior_mem_nhds.2 hI₁
  set U := interior (U₁ ∩ ({w | f (w, h₀ w) = 0} ∩ {w | ContDiffAt ℝ 1 h₀ w} ∩ h₀ ⁻¹' I) ∩
    Metric.ball w₀ 1) with hU
  have hU0 : U ∈ 𝓝 w₀ := interior_mem_nhds.2
    (inter_mem (inter_mem hU₁ (inter_mem (inter_mem F1 F2) (F3 hI0))) (Metric.ball_mem_nhds _ one_pos))
  have hUs : ∀ w ∈ U, w ∈ U₁ ∧ f (w, h₀ w) = 0 ∧ ContDiffAt ℝ 1 h₀ w ∧ h₀ w ∈ I := fun w hw => by
    obtain ⟨⟨h1, ⟨h2, h3⟩, h4⟩, -⟩ := interior_subset hw; exact ⟨h1, h2, h3, h4⟩
  have hin : ∀ w ∈ U, ∀ t ∈ I, (w : E) + t • n ∈ N₂ ∩ O := fun w hw t ht =>
    hUI (mk_mem_prod (hUs w hw).1 (interior_subset ht))
  have hUo : IsOpen U := isOpen_interior
  set h : (ℝ ∙ n)ᗮ → ℝ := U.piecewise h₀ 0 with hh
  have hhU : ∀ w ∈ U, h w = h₀ w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have hhev : ∀ w ∈ U, h =ᶠ[𝓝 w] h₀ := fun w hw => by
    filter_upwards [hUo.mem_nhds hw] with x hx using hhU x hx
  have hΓ : ∀ w ∈ U, gph n h w = (w : E) + h₀ w • n := fun w hw => by simp only [gph, hhU w hw]
  have hΓN : ∀ w ∈ U, (z₀, gph n h w) ∈ S ∩ {q | ContDiffAt ℝ 1 Ψ q ∧ 0 < fderiv ℝ Ψ q (0, n)} :=
    fun w hw => hN (mk_mem_prod hz₀ (by rw [hΓ w hw]; exact (hin w hw _ (hUs w hw).2.2.2).1))
  have hdΓ : ∀ w ∈ U, DifferentiableAt ℝ Ψ (z₀, gph n h w) := fun w hw =>
    (hΓN w hw).2.1.differentiableAt one_ne_zero
  have hstr : ∀ w ∈ U, HasStrictFDerivAt h (fderiv ℝ h₀ w) w := fun w hw =>
    ((hUs w hw).2.2.1.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq (hhev w hw).symm
  refine ⟨n, U, I, h, fun w => fderiv ℝ h₀ w, p / 2, ‖D₀‖ + p / 2, ?_, ?_, ?_⟩
  · refine ⟨hn, hUo, isOpen_interior, ?_, ?_, ?_, ?_, half_pos hp0, by positivity, ?_, ?_, ?_, ?_, hstr, ?_, ?_⟩
    · refine lt_of_le_of_lt (measure_mono (t := Metric.ball w₀ 1) fun w hw => (interior_subset hw).2) ?_
      exact measure_ball_lt_top
    · refine ContinuousOn.measurable_piecewise (fun w hw => ?_) continuousOn_const hUo.measurableSet
      exact (hUs w hw).2.2.1.continuousAt.continuousWithinAt
    · intro w hw; rw [hhU w hw]; exact (hUs w hw).2.2.2
    · intro w hw; rw [hΓ w hw]; exact (hUs w hw).2.1
    · -- lower bound
      intro w hw t ht
      have h1 : (z₀, (w : E) + t • n) ∈ S := (hN (mk_mem_prod hz₀ (hin w hw t ht).1)).1
      have h2 := hap _ h1 _ (hΓN w hw).1
      have h3 : ((z₀, (w : E) + t • n) : Z × E) - (z₀, gph n h w) = (t - h w) • ((0 : Z), n) := by
        simp only [gph, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero]
        congr 1; module
      have h4 : ψ z₀ (gph n h w) = 0 := by rw [hΓ w hw]; exact (hUs w hw).2.1
      have h5 : ‖((0 : Z), n)‖ = 1 := by simp [Prod.norm_def, hn]
      rw [h3, map_smul, norm_smul, h5, mul_one, hηc] at h2
      change ‖ψ z₀ ((w : E) + t • n) - ψ z₀ (gph n h w) - (t - h w) • D₀ (0, n)‖ ≤ _ at h2
      rw [h4, sub_zero, hD₀n, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
      have h6 := abs_sub_abs_le_abs_sub ((t - h w) * p) (ψ z₀ ((w : E) + t • n))
      rw [abs_sub_comm, abs_mul, abs_of_pos hp0] at h6
      linarith
    · -- upper bound
      filter_upwards [hN₁] with z hz w hw t ht
      have h1 : (z₀, (w : E) + t • n) ∈ S := (hN (mk_mem_prod hz₀ (hin w hw t ht).1)).1
      have h2 : (z, (w : E) + t • n) ∈ S := (hN (mk_mem_prod hz (hin w hw t ht).1)).1
      have h3 := hap _ h2 _ h1
      have h4 : ((z, (w : E) + t • n) : Z × E) - (z₀, (w : E) + t • n) = (z - z₀, 0) := by simp
      have h5 : ‖((z - z₀, 0) : Z × E)‖ = ‖z - z₀‖ := by simp [Prod.norm_def]
      rw [h4, h5, hηc] at h3
      have h6 := (fderiv ℝ Ψ (z₀, u₀)).le_opNorm ((z - z₀, 0) : Z × E)
      rw [h5] at h6
      have h7 := norm_le_norm_add_norm_sub' (ψ z ((w : E) + t • n) - ψ z₀ ((w : E) + t • n))
        (fderiv ℝ Ψ (z₀, u₀) ((z - z₀, 0) : Z × E))
      rw [← Real.norm_eq_abs, add_mul]
      exact h7.trans (add_le_add h6 h3)
    · intro w hw; exact (hdΓ w hw).hasFDerivAt
    · intro w hw; exact (hΓN w hw).2.2
    · intro w hw
      exact ((hUs w hw).2.2.1.continuousAt_fderiv one_ne_zero).norm
    · -- the tangent plane
      intro w hw
      rw [dpsi_right (hdΓ w hw)]
      refine jac_of_tangent hn ?_ fun x => ?_
      · rw [← dpsi_right (hdΓ w hw)]; exact (hΓN w hw).2.2
      · have k1 : HasFDerivAt (fun w : (ℝ ∙ n)ᗮ => (z₀, gph n h w))
            ((0 : (ℝ ∙ n)ᗮ →L[ℝ] Z).prod ((ℝ ∙ n)ᗮ.subtypeL + (fderiv ℝ h₀ w).smulRight n)) w :=
          (hasFDerivAt_const z₀ w).prodMk
            ((ℝ ∙ n)ᗮ.subtypeL.hasFDerivAt.add ((hstr w hw).hasFDerivAt.smul_const n))
        have k2 := HasFDerivAt.comp w (g := Ψ) (hdΓ w hw).hasFDerivAt k1
        have k3 : HasFDerivAt (Ψ ∘ fun w => (z₀, gph n h w)) (0 : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) w := by
          refine (hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq ?_
          filter_upwards [hUo.mem_nhds hw] with y hy
          change ψ z₀ (gph n h y) = 0
          rw [hΓ y hy]; exact (hUs y hy).2.1
        have k4 := congrArg (fun A : (ℝ ∙ n)ᗮ →L[ℝ] ℝ => A x) (k2.unique k3)
        rw [← dpsi_right (hdΓ w hw)]
        exact k4
  · exact ⟨w₀, mem_of_mem_nhds hU0, t₀, mem_of_mem_nhds hI0, hu₀⟩
  · rintro u ⟨w, hw, t, ht, rfl⟩; exact (hin w hw t ht).2

end SL.Grad
