import SingleLevel.GradientsLinear

/-! Steps 2 and 5 of the proof of `lem:gradV` for one constraint `d(z)ᵀ u + e(z) ≤ 0` with `d(z₀) ≠ 0`.
The other constraints enter through a factor `c` between minus one and one that converges at almost
every point of the hyperplane. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Condition (iii) of `lem:gradV` without the continuity, a density with an integrable radial bound.
The paper also asks that the bound is bounded, which follows from `anti`, and `0 ≤ φ̄`, which follows from
`0 ≤ φ ≤ φ̄` as soon as `E` has a point of every norm. -/
structure RadialBound (φ : E → ℝ) (φb : ℝ → ℝ) : Prop where
  meas : Measurable φ
  nonneg : ∀ u, 0 ≤ φ u
  anti : AntitoneOn φb (Ici 0)
  le : ∀ u, φ u ≤ φb ‖u‖
  int : IntegrableOn (fun r => r ^ (finrank ℝ E - 1) * φb r) (Ioi 0)

/-- Surface measure `σ` of the paper, in dimension `d - 1`. -/
noncomputable abbrev surf (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E := μHE[finrank ℝ E - 1]

/-- The hyperplane `𝓗 = {u | d(z₀)ᵀ u + e(z₀) = 0}`. -/
def Hyp (a : Z → E) (b : Z → ℝ) (z₀ : Z) : Set E := {u | lin a b z₀ u = 0}

lemma measurableSet_Hyp (a : Z → E) (b : Z → ℝ) (z₀ : Z) : MeasurableSet (Hyp a b z₀) :=
  measurable_lin a b z₀ (measurableSet_singleton 0)

lemma RadialBound.bound_nonneg {φ : E → ℝ} {φb : ℝ → ℝ} (h : RadialBound φ φb) {n : E}
    (hn : ‖n‖ = 1) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ φb r := by
  have := (h.nonneg (r • n)).trans (h.le (r • n))
  rwa [norm_smul, hn, mul_one, Real.norm_of_nonneg hr] at this

section geometry
variable {a : Z → E} {b : Z → ℝ} {z₀ : Z}

/-- The unit normal `n_l`. -/
noncomputable def nrm (a : Z → E) (z₀ : Z) : E := ‖a z₀‖⁻¹ • a z₀

lemma norm_nrm (hd : a z₀ ≠ 0) : ‖nrm a z₀‖ = 1 := by
  rw [nrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hd)]

lemma smul_nrm (hd : a z₀ ≠ 0) : a z₀ = ‖a z₀‖ • nrm a z₀ := by
  rw [nrm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hd), one_smul]

/-- The distance of the hyperplane from the origin, with a sign. -/
noncomputable def off (a : Z → E) (b : Z → ℝ) (z₀ : Z) : ℝ := -(b z₀ / ‖a z₀‖)

lemma Hyp_eq (hd : a z₀ ≠ 0) : Hyp a b z₀ = {u | ⟪nrm a z₀, u⟫_ℝ = off a b z₀} := by
  ext u
  have h := norm_ne_zero_iff.2 hd
  simp only [Hyp, lin, off, mem_ofPred_eq]
  conv_lhs => rw [smul_nrm hd, inner_smul_left]
  simp only [RCLike.conj_to_real]
  constructor
  · intro h'; field_simp; linarith
  · intro h'; rw [h']; field_simp; ring

/-- `ψ(z₀, w + (h + t) n) = ‖d‖ t`. -/
lemma lin_pt (hd : a z₀ ≠ 0) (w : (ℝ ∙ nrm a z₀)ᗮ) (t : ℝ) :
    lin a b z₀ ((w : E) + (off a b z₀ + t) • nrm a z₀) = ‖a z₀‖ * t := by
  have h := norm_ne_zero_iff.2 hd
  unfold lin
  conv_lhs => rw [smul_nrm hd, inner_smul_left]
  rw [inner_add_right, inner_perp, inner_smul_right, real_inner_self_eq_norm_sq, norm_nrm hd]
  simp only [RCLike.conj_to_real, off]; field_simp; ring

/-- The parametrization of the hyperplane and its surface measure. -/
lemma mp_Hyp (hd : a z₀ ≠ 0) :
    MeasurePreserving (fun w : (ℝ ∙ nrm a z₀)ᗮ => (w : E) + off a b z₀ • nrm a z₀) volume
      ((surf E).restrict (Hyp a b z₀)) := by
  rw [Hyp_eq hd]; exact surface_hyperplane (norm_nrm hd) _

lemma emb_Hyp {n : E} (c : ℝ) : MeasurableEmbedding (fun w : (ℝ ∙ n)ᗮ => (w : E) + c • n) := by
  have hiso : Isometry (fun w : (ℝ ∙ n)ᗮ => (w : E) + c • n) :=
    (isometry_add_right (c • n)).comp isometry_subtypeVal
  exact hiso.isClosedEmbedding.measurableEmbedding

/-- The first moment of the density on the hyperplane is finite, so that the weight and the critical
scenario of the lemma are finite numbers. -/
theorem integrable_surface (hd : a z₀ ≠ 0) {φ : E → ℝ} {φb : ℝ → ℝ} (hφ : RadialBound φ φb) :
    Integrable (fun u => φ u * (1 + ‖u‖)) ((surf E).restrict (Hyp a b z₀)) := by
  rw [← (mp_Hyp (b := b) hd).integrable_comp_emb (emb_Hyp _)]
  have h := (radial_integrable (norm_nrm hd) hφ.anti (hφ.bound_nonneg (norm_nrm hd)) hφ.int).const_mul
    (1 + |off a b z₀|)
  refine h.mono' ?_ (Eventually.of_forall fun w => ?_)
  · have : Measurable fun u : E => φ u * (1 + ‖u‖) := hφ.meas.mul (by fun_prop)
    exact (this.comp (emb_Hyp _).measurable).aestronglyMeasurable
  · simp only [Function.comp]
    set u := (w : E) + off a b z₀ • nrm a z₀ with hu
    have h1 : ‖w‖ ≤ ‖u‖ := norm_le_of_perp w _
    have h2 : ‖u‖ ≤ ‖w‖ + |off a b z₀| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_nrm hd, mul_one, Real.norm_eq_abs]; rfl
    have h3 : φ u ≤ φb ‖w‖ := (hφ.le u).trans (hφ.anti (mem_Ici.2 (norm_nonneg _))
      (mem_Ici.2 (norm_nonneg _)) h1)
    rw [Real.norm_of_nonneg (mul_nonneg (hφ.nonneg u) (by positivity))]
    calc φ u * (1 + ‖u‖) ≤ φb ‖w‖ * ((1 + |off a b z₀|) * (1 + ‖w‖)) := by
          refine mul_le_mul h3 ?_ (by positivity) ((hφ.nonneg u).trans h3)
          nlinarith [mul_nonneg (abs_nonneg (off a b z₀)) (norm_nonneg w)]
      _ = (1 + |off a b z₀|) * (φb ‖w‖ * (1 + ‖w‖)) := by ring

end geometry

/-- Steps 2 and 5 for one constraint. -/
theorem term_limit {a : Z → E} {b : Z → ℝ} {z₀ : Z} (hd : a z₀ ≠ 0) (ha : DifferentiableAt ℝ a z₀)
    (hb : DifferentiableAt ℝ b z₀) {φ : E → ℝ} {φb : ℝ → ℝ} (hφ : RadialBound φ φb)
    (hcont : ∀ᵐ u ∂((surf E).restrict (Hyp a b z₀)), ContinuousAt φ u)
    {δ : ℕ → Z} {e : Z} (hδ : ∀ k, δ k ≠ 0) (hδ0 : Tendsto δ atTop (𝓝 0))
    (he : Tendsto (fun k => ‖δ k‖⁻¹ • δ k) atTop (𝓝 e))
    {c : ℕ → E → ℝ} (hcm : ∀ k, Measurable (c k)) (hc1 : ∀ k u, |c k u| ≤ 1) {cinf : E → ℝ}
    (hc : ∀ᵐ v ∂((surf E).restrict (Hyp a b z₀)), ∀ u : ℕ → E, Tendsto u atTop (𝓝 v) →
      Tendsto (fun k => c k (u k)) atTop (𝓝 (cinf v))) :
    Integrable (fun u => cinf u * φ u * ⟪gradient (fun z => lin a b z u) z₀, e⟫_ℝ)
      ((surf E).restrict (Hyp a b z₀)) ∧
    Tendsto (fun k => ‖δ k‖⁻¹ * ∫ u, (ind (lin a b (z₀ + δ k) u) - ind (lin a b z₀ u)) * c k u * φ u)
      atTop (𝓝 (‖a z₀‖⁻¹ * ∫ u in Hyp a b z₀,
        cinf u * φ u * ⟪gradient (fun z => lin a b z u) z₀, e⟫_ℝ ∂(surf E))) := by
  have hN : 0 < ‖a z₀‖ := norm_pos_iff.2 hd
  have hn := norm_nrm hd
  set n := nrm a z₀ with hndef
  set o := off a b z₀ with hodef
  have hτ : ∀ k, 0 < ‖δ k‖ := fun k => norm_pos_iff.2 (hδ k)
  have hτ0 : Tendsto (fun k => ‖δ k‖) atTop (𝓝 0) := by simpa using hδ0.norm
  obtain ⟨M, hM, hchange⟩ := lin_change ha hb
  have hφbnn := hφ.bound_nonneg hn
  -- the bound `G` and the half length `B` of the segment over `w`
  have hφbm : Measurable (fun w : (ℝ ∙ n)ᗮ => φb ‖w‖) := by
    have h1 : Antitone (fun r => φb (max r 0)) := fun r s hrs =>
      hφ.anti (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hrs)
    have h2 := h1.measurable.comp (measurable_norm (α := (ℝ ∙ n)ᗮ))
    convert h2 using 2 with w
    simp
  set C := 2 * M / ‖a z₀‖ * (1 + |o|) with hC
  have hC0 : 0 ≤ C := by positivity
  have key := core_limit (n := n) hn (h := fun _ => o) measurable_const hτ
    (F := fun k u => (ind (lin a b (z₀ + δ k) u) - ind (lin a b z₀ u)) * c k u * φ u)
    (fun k => (((measurable_ind.comp (measurable_lin a b _)).sub
      (measurable_ind.comp (measurable_lin a b _))).mul (hcm k)).mul hφ.meas)
    (G := fun w => φb ‖w‖) (B := fun w => C * (1 + ‖w‖)) hφbm (by fun_prop)
    (fun w => hφbnn _ (norm_nonneg _)) (fun w => by positivity)
    (by
      refine ((radial_integrable hn hφ.anti hφbnn hφ.int).const_mul C).congr
        (Eventually.of_forall fun w => ?_)
      simp only; ring)
    ?_ (g := fun w => cinf ((w : E) + o • n) * φ ((w : E) + o • n))
    (α := fun w => ⟪gradient (fun z => lin a b z ((w : E) + o • n)) z₀, e⟫_ℝ / ‖a z₀‖) ?_
  · have hmp := mp_Hyp (b := b) hd
    rw [← hodef, ← hndef] at hmp
    have heq : ∀ w : (ℝ ∙ n)ᗮ, cinf ((w : E) + o • n) * φ ((w : E) + o • n) *
        (⟪gradient (fun z => lin a b z ((w : E) + o • n)) z₀, e⟫_ℝ / ‖a z₀‖)
        = ‖a z₀‖⁻¹ * (cinf ((w : E) + o • n) * φ ((w : E) + o • n) *
          ⟪gradient (fun z => lin a b z ((w : E) + o • n)) z₀, e⟫_ℝ) := fun w => by
      field_simp
    simp only [heq] at key
    constructor
    · rw [← hmp.integrable_comp_emb (emb_Hyp _)]
      have := key.1.const_mul ‖a z₀‖
      refine this.congr (Eventually.of_forall fun w => ?_)
      simp only [Function.comp, mul_inv_cancel_left₀ hN.ne']
    · rw [← hmp.integral_comp (emb_Hyp _), ← integral_const_mul]
      exact key.2
  · -- domination
    have h1 := hδ0.eventually hchange
    have h2 : ∀ᶠ k in atTop, M * ‖δ k‖ ≤ ‖a z₀‖ / 2 := by
      have : Tendsto (fun k => M * ‖δ k‖) atTop (𝓝 0) := by simpa using hτ0.const_mul M
      exact (this.eventually (gt_mem_nhds (half_pos hN))).mono fun k hk => hk.le
    filter_upwards [h1, h2] with k hk1 hk2 p
    obtain ⟨w, r⟩ := p
    set u := pt n (fun _ => o) ‖δ k‖ (w, r) with hu
    have hu' : u = (w : E) + (o + ‖δ k‖ * r) • n := rfl
    have hG : φ u ≤ φb ‖w‖ := (hφ.le u).trans (hφ.anti (mem_Ici.2 (norm_nonneg _))
      (mem_Ici.2 (norm_nonneg _)) (norm_le_of_perp w _))
    simp only
    by_cases hst : ind (lin a b (z₀ + δ k) u) = ind (lin a b z₀ u)
    · rw [hst]; simp only [sub_self, zero_mul, abs_zero]
      split_ifs
      · exact hφbnn _ (norm_nonneg _)
      · exact le_rfl
    · have hr : |r| ≤ C * (1 + ‖w‖) := by
        have h3 := (abs_le_of_ind_ne hst).trans (hk1 u)
        have h4 : lin a b z₀ u = ‖a z₀‖ * (‖δ k‖ * r) := lin_pt hd w _
        rw [h4, abs_mul, abs_mul, abs_of_pos hN, abs_of_pos (hτ k)] at h3
        have h5 : ‖u‖ ≤ ‖w‖ + (|o| + ‖δ k‖ * |r|) := by
          rw [hu']
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
          refine add_le_add le_rfl ((abs_add_le _ _).trans ?_)
          rw [abs_mul, abs_of_pos (hτ k)]
        have h6 : ‖a z₀‖ * |r| ≤ M * (1 + ‖w‖ + |o|) + M * ‖δ k‖ * |r| := by
          have h7 : ‖δ k‖ * (‖a z₀‖ * |r|) ≤ ‖δ k‖ * (M * (1 + ‖u‖)) := by nlinarith
          have h8 := le_of_mul_le_mul_left h7 (hτ k)
          nlinarith [mul_le_mul_of_nonneg_left h5 hM.le]
        have h9 : ‖a z₀‖ / 2 * |r| ≤ M * (1 + ‖w‖ + |o|) := by
          nlinarith [mul_le_mul_of_nonneg_right hk2 (abs_nonneg r)]
        have h10 : M * (1 + ‖w‖ + |o|) ≤ M * ((1 + |o|) * (1 + ‖w‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM.le
          nlinarith [mul_nonneg (abs_nonneg o) (norm_nonneg w)]
        have h11 : |r| ≤ M * ((1 + |o|) * (1 + ‖w‖)) / (‖a z₀‖ / 2) := by
          rw [le_div_iff₀ (half_pos hN)]; linarith
        refine h11.trans (le_of_eq ?_)
        rw [hC]; field_simp
      rw [ite_eq_left hr, abs_mul, abs_mul, abs_of_nonneg (hφ.nonneg u)]
      calc _ ≤ 1 * 1 * φb ‖w‖ := by
            refine mul_le_mul (mul_le_mul (abs_ind_sub_le _ _) (hc1 k u) (abs_nonneg _) zero_le_one) hG
              (hφ.nonneg u) (by norm_num)
        _ = φb ‖w‖ := by ring
  · -- convergence at almost every point
    have hmp := mp_Hyp (b := b) hd
    rw [← hodef, ← hndef] at hmp
    have hc' := hmp.quasiMeasurePreserving.ae hc
    have hcont' := hmp.quasiMeasurePreserving.ae hcont
    filter_upwards [hc', hcont'] with w hw1 hw2
    set v := (w : E) + o • n with hv
    obtain ⟨D, hD, hD1, hD2⟩ := lin_fderiv ha hb v
    have hDn : D (0, n) = ‖a z₀‖ := by
      rw [hD2]
      conv_lhs => rw [smul_nrm hd, inner_smul_left, ← hndef, real_inner_self_eq_norm_sq, hn]
      simp
    have h0 : lin a b z₀ v = 0 := by
      have := lin_pt (b := b) hd w 0
      rw [add_zero, mul_zero] at this; exact this
    have hbr := bracket_limit hD h0 (by rw [hDn]; exact hN) hτ hτ0 he
    filter_upwards [hbr] with r hr
    have hpt : ∀ k, pt n (fun _ => o) ‖δ k‖ (w, r) = v + (‖δ k‖ * r) • n := by
      intro k; simp only [pt, hv, add_smul, add_assoc]
    have hconv : Tendsto (fun k => v + (‖δ k‖ * r) • n) atTop (𝓝 v) := by
      simpa using ((hτ0.mul_const r).smul_const n).const_add v
    simp only [hpt]
    rw [hDn, hD1] at hr
    have h1 := (hw1 _ hconv).mul (hw2.tendsto.comp hconv)
    have h2 := (tendsto_nhds_of_eventually_eq hr).mul h1
    refine (h2.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
    simp only [Function.comp]; ring

end SL.Grad
