import SingleLevel.GradientsChartEx
import SingleLevel.GradientsTerm

/-! Steps 3 and 4 of the proof of `lem:gradNL`, the limit in one chart, and the surface measure of the
boundary is finite. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

section
variable {ψ : Z → E → ℝ} {z₀ : Z} {n : E} {U : Set (ℝ ∙ n)ᗮ} {I : Set ℝ} {h : (ℝ ∙ n)ᗮ → ℝ}
  {h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ} {c K : ℝ}

/-- `𝓜 = {u | ψ(z₀, u) = 0}`. -/
def bdry (ψ : Z → E → ℝ) (z₀ : Z) : Set E := {u | ψ z₀ u = 0}

/-- Integrals over the part of the boundary in the box, `dS = ‖∇_u ψ‖ dw / ∂_n ψ`. -/
lemma IsChart.integral_surf (H : IsChart ψ z₀ n U I h h' c K) (hm : MeasurableSet (bdry ψ z₀)) (F : E → ℝ)
    (hF : ∀ u, u ∉ box n U I → F u = 0) :
    ∫ u in bdry ψ z₀, F u ∂(surf E) = ∫ w in U, jac (h' w) * F (gph n h w) := by
  have h1 : ∫ u in bdry ψ z₀, F u ∂(surf E) = ∫ u in gph n h '' U, F u ∂(surf E) := by
    rw [H.graph]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := F) (μ := surf E) hm inter_subset_left ?_
    rintro u ⟨hu, hu'⟩
    exact hF u fun hb => hu' ⟨hu, hb⟩
  rw [h1, surf, surf_graph_measure H.unit H.meas H.openU.measurableSet H.strict H.cont,
    (emb_gph n H.meas).integral_map]
  have h2 : AEMeasurable (fun w => (jac (h' w)).toNNReal) (volume.restrict U) := by
    have h3 : ContinuousOn (fun w => (jac (h' w)).toNNReal) U := by
      intro w hw
      have h4 : Continuous fun y : ℝ => (√(1 + y ^ 2)).toNNReal := by fun_prop
      exact (h4.continuousAt.comp (H.cont w hw)).continuousWithinAt
    exact h3.aemeasurable H.openU.measurableSet
  have h5 : (fun w => ENNReal.ofReal (jac (h' w))) = fun w => (((jac (h' w)).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h5, integral_withDensity_eq_integral_smul₀ h2]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (zero_le_one.trans (one_le_jac _))]

/-- A property of almost every point of the boundary holds at almost every point of the chart. -/
lemma IsChart.ae_chart (H : IsChart ψ z₀ n U I h h' c K) {p : E → Prop}
    (hp : ∀ᵐ u ∂((surf E).restrict (bdry ψ z₀)), p u) : ∀ᵐ w ∂(volume.restrict U), p (gph n h w) := by
  have h1 : ∀ᵐ u ∂((surf E).restrict (gph n h '' U)), p u := by
    refine ae_mono (Measure.restrict_mono ?_ le_rfl) hp
    rw [H.graph]; exact inter_subset_left
  rw [surf, surf_graph_measure H.unit H.meas H.openU.measurableSet H.strict H.cont,
    (emb_gph n H.meas).ae_map_iff] at h1
  refine (withDensity_absolutelyContinuous' (f := fun w => ENNReal.ofReal (jac (h' w))) ?_ ?_).ae_le h1
  · have h3 : ContinuousOn (fun w => ENNReal.ofReal (jac (h' w))) U := by
      intro w hw
      have h4 : Continuous fun y : ℝ => ENNReal.ofReal (√(1 + y ^ 2)) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      exact (h4.continuousAt.comp (H.cont w hw)).continuousWithinAt
    exact h3.aemeasurable H.openU.measurableSet
  · refine Eventually.of_forall fun w => ?_
    exact (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (one_le_jac _))).ne'

/-- Steps 3 and 4 of the proof of `lem:gradNL`. -/
theorem chart_limit (H : IsChart ψ z₀ n U I h h' c K) (hm : ∀ z, Measurable (ψ z)) {φ : E → ℝ}
    (hφm : Measurable φ) (hφ0 : ∀ u, 0 ≤ φ u) {C : ℝ} (hφC : ∀ u ∈ box n U I, φ u ≤ C) {χ : E → ℝ}
    (hχ : Continuous χ) (hχ1 : ∀ u, |χ u| ≤ 1) (hχ0 : ∀ u, u ∉ box n U I → χ u = 0)
    (hcont : ∀ᵐ u ∂((surf E).restrict (bdry ψ z₀)), ContinuousAt φ u)
    {δ : ℕ → Z} {e : Z} (hδ : ∀ k, δ k ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (he : Tendsto (fun k => ‖δ k‖⁻¹ • δ k) atTop (𝓝 e)) :
    Tendsto (fun k => ‖δ k‖⁻¹ * ∫ u, (ind (ψ (z₀ + δ k) u) - ind (ψ z₀ u)) * χ u * φ u) atTop
      (𝓝 (∫ u in bdry ψ z₀, χ u * (φ u / ‖gradient (ψ z₀) u‖ *
        ⟪gradient (fun z => ψ z u) z₀, e⟫_ℝ) ∂(surf E))) := by
  have hτ : ∀ k, 0 < ‖δ k‖ := fun k => norm_pos_iff.2 (hδ k)
  have hτ0 : Tendsto (fun k => ‖δ k‖) atTop (𝓝 0) := by simpa using hδ0.norm
  have hUm := H.openU.measurableSet
  -- a point of the box over `w` has `w ∈ U`
  have hbox : ∀ (w : (ℝ ∙ n)ᗮ) (t : ℝ), (w : E) + t • n ∈ box n U I → w ∈ U ∧ t ∈ I := by
    rintro w t ⟨w', hw', t', ht', heq⟩
    obtain ⟨rfl, rfl⟩ := split_unique H.unit heq
    exact ⟨hw', ht'⟩
  have hC : ∀ w, 0 ≤ U.indicator (fun _ => max C 0) w := fun w =>
    indicator_nonneg (fun _ _ => le_max_right _ _) w
  set a : (ℝ ∙ n)ᗮ → ℝ := fun w =>
    ⟪gradient (fun z => ψ z (gph n h w)) z₀, e⟫_ℝ / dpsi ψ z₀ (gph n h w) (0, n) with ha
  have key := core_limit (n := n) H.unit H.meas hτ
    (F := fun k u => (ind (ψ (z₀ + δ k) u) - ind (ψ z₀ u)) * χ u * φ u)
    (fun k => (((measurable_ind.comp (hm _)).sub (measurable_ind.comp (hm _))).mul
      hχ.measurable).mul hφm)
    (G := U.indicator fun _ => max C 0) (B := fun _ => K / c) (measurable_const.indicator hUm)
    measurable_const hC (fun _ => div_nonneg H.Kpos H.cpos.le)
    (by
      have : Integrable (U.indicator fun _ : (ℝ ∙ n)ᗮ => max C 0) :=
        (integrable_indicator_iff hUm).2 (integrableOn_const H.vol.ne)
      exact this.mul_const _)
    ?_ (g := fun w => χ (gph n h w) * φ (gph n h w)) (α := a) ?_
  · -- the limit as a surface integral
    have h1 : ∀ w, w ∉ U → χ (gph n h w) = 0 := fun w hw => hχ0 _ fun hb => hw (hbox w _ hb).1
    rw [H.integral_surf (measurableSet_eq_fun (hm z₀) measurable_const) _
      (fun u hu => by rw [hχ0 u hu, zero_mul])]
    have h2 : ∫ w, χ (gph n h w) * φ (gph n h w) * a w
        = ∫ w in U, χ (gph n h w) * φ (gph n h w) * a w := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
      rw [h1 w hw]; ring
    have h3 : ∫ w in U, χ (gph n h w) * φ (gph n h w) * a w
        = ∫ w in U, jac (h' w) * (χ (gph n h w) * (φ (gph n h w) / ‖gradient (ψ z₀) (gph n h w)‖ *
          ⟪gradient (fun z => ψ z (gph n h w)) z₀, e⟫_ℝ)) := by
      refine setIntegral_congr_fun hUm fun w hw => ?_
      have h4 := H.jac_eq w hw
      have h5 := H.pos w hw
      have h6 := zero_lt_one.trans_le (one_le_jac (h' w))
      simp only [ha]
      rw [← h4]; field_simp
    rw [← h3, ← h2]; exact key.2
  · -- domination
    have h1 : ∀ᶠ k in atTop, ∀ w ∈ U, ∀ t ∈ I,
        |ψ (z₀ + δ k) ((w : E) + t • n) - ψ z₀ ((w : E) + t • n)| ≤ K * ‖δ k‖ := by
      have h2 : Tendsto (fun k => z₀ + δ k) atTop (𝓝 z₀) := by simpa using hδ0.const_add z₀
      filter_upwards [h2.eventually H.upper] with k hk w hw t ht
      simpa using hk w hw t ht
    filter_upwards [h1] with k hk p
    obtain ⟨w, r⟩ := p
    have hu : pt n h ‖δ k‖ (w, r) = (w : E) + (h w + ‖δ k‖ * r) • n := rfl
    set u := pt n h ‖δ k‖ (w, r)
    simp only
    have hnn : 0 ≤ if |r| ≤ K / c then U.indicator (fun _ => max C 0) w else 0 := by
      split_ifs
      · exact hC w
      · exact le_rfl
    by_cases hb : u ∈ box n U I
    · by_cases hst : ind (ψ (z₀ + δ k) u) = ind (ψ z₀ u)
      · rw [hst]; simpa using hnn
      · obtain ⟨hw, ht⟩ := hbox w _ (hu ▸ hb)
        have h2 : |ψ z₀ u| ≤ K * ‖δ k‖ := (abs_le_of_ind_ne hst).trans (hk w hw _ ht)
        have h3 := (H.lower w hw _ ht).trans h2
        rw [add_sub_cancel_left, abs_mul, abs_of_pos (hτ k)] at h3
        have h4 : |r| ≤ K / c := by
          rw [le_div_iff₀ H.cpos]
          exact le_of_mul_le_mul_left (by linarith : ‖δ k‖ * (|r| * c) ≤ ‖δ k‖ * K) (hτ k)
        rw [ite_eq_left h4, indicator_of_mem hw, abs_mul, abs_mul, abs_of_nonneg (hφ0 u)]
        calc _ ≤ 1 * 1 * max C 0 := by
              refine mul_le_mul (mul_le_mul (abs_ind_sub_le _ _) (hχ1 u) (abs_nonneg _) zero_le_one)
                ((hφC u hb).trans (le_max_left _ _)) (hφ0 u) (by norm_num)
          _ = max C 0 := by ring
    · rw [hχ0 u hb]; simpa using hnn
  · -- convergence at almost every point
    have h1 : ∀ᵐ w, w ∈ U → ContinuousAt φ (gph n h w) :=
      (ae_restrict_iff' hUm).1 (H.ae_chart hcont)
    filter_upwards [h1] with w hw
    by_cases hwU : w ∈ U
    · set v := gph n h w with hv
      have hD := H.diff w hwU
      have hbr := bracket_limit hD (H.zero w hwU) (H.pos w hwU) hτ hτ0 he
      filter_upwards [hbr] with r hr
      have hpt : ∀ k, pt n h ‖δ k‖ (w, r) = v + (‖δ k‖ * r) • n := by
        intro k; simp only [pt, hv, gph, add_smul, add_assoc]
      have hconv : Tendsto (fun k => v + (‖δ k‖ * r) • n) atTop (𝓝 v) := by
        simpa using ((hτ0.mul_const r).smul_const n).const_add v
      simp only [hpt]
      rw [dpsi_left hD.differentiableAt] at hr
      have h2 := ((hχ.tendsto v).comp hconv).mul ((hw hwU).tendsto.comp hconv)
      have h3 := (tendsto_nhds_of_eventually_eq hr).mul h2
      refine (h3.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
      simp only [Function.comp]; ring
    · refine Eventually.of_forall fun r => ?_
      have h2 : ∀ t : ℝ, χ ((w : E) + t • n) = 0 := fun t => hχ0 _ fun hb => hwU (hbox w t hb).1
      have h3 : χ (gph n h w) = 0 := h2 _
      simp only [pt, h2, h3, mul_zero, zero_mul]; exact tendsto_const_nhds

/-- Near a point of the boundary the boundary has finite surface measure. -/
lemma IsChart.finite_near (H : IsChart ψ z₀ n U I h h' c K) {u₀ : E} (h0 : ψ z₀ u₀ = 0)
    (hu : u₀ ∈ box n U I) : (surf E).FiniteAtFilter (𝓝[bdry ψ z₀] u₀) := by
  have h1 : u₀ ∈ gph n h '' U := by rw [H.graph]; exact ⟨h0, hu⟩
  obtain ⟨w₀, hw₀, rfl⟩ := h1
  have hJ : ContinuousAt (fun w => jac (h' w)) w₀ := by
    have h1 : Continuous fun y : ℝ => √(1 + y ^ 2) := by fun_prop
    exact h1.continuousAt.comp (H.cont w₀ hw₀)
  obtain ⟨U', hU'1, hU'o, hw₀'⟩ := mem_nhds_iff.1 (inter_mem (H.openU.mem_nhds hw₀)
    (hJ.eventually (gt_mem_nhds (lt_add_one (jac (h' w₀))))))
  refine ⟨gph n h '' U', ?_, ?_⟩
  · have h2 : gph n h '' U' = bdry ψ z₀ ∩ box n U' I := by
      ext u; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨H.zero w (hU'1 hw).1, w, hw, h w, H.mem w (hU'1 hw).1, rfl⟩
      · rintro ⟨hu0, w, hw, t, ht, rfl⟩
        have h3 : (w : E) + t • n ∈ gph n h '' U := by
          rw [H.graph]; exact ⟨hu0, w, (hU'1 hw).1, t, ht, rfl⟩
        obtain ⟨w', hw', heq⟩ := h3
        obtain ⟨rfl, h4⟩ := split_unique H.unit heq
        exact ⟨_, hw, heq⟩
    rw [h2]
    refine inter_mem_nhdsWithin _ ?_
    exact (isOpen_box H.unit hU'o H.openI).mem_nhds ⟨w₀, hw₀', h w₀, H.mem w₀ hw₀, rfl⟩
  · rw [surf, surf_graph H.unit H.meas H.strict H.cont hU'o.measurableSet fun w hw => (hU'1 hw).1]
    calc _ ≤ ∫⁻ _ in U', ENNReal.ofReal (jac (h' w₀) + 1) :=
          setLIntegral_mono' hU'o.measurableSet fun w hw =>
            ENNReal.ofReal_le_ofReal (hU'1 hw).2.le
      _ = ENNReal.ofReal (jac (h' w₀) + 1) * volume U' := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono fun w hw => (hU'1 hw).1).trans_lt H.vol)

end

end SL.Grad
