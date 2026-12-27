import SingleLevel.GradientsV

/-! Lemma `lem:gradV`, the statement and the sum over the constraints. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The law of `u` with density `φ`. -/
noncomputable def law (φ : E → ℝ) : Measure E := volume.withDensity fun u => ENNReal.ofReal (φ u)

/-- The joint violation `V(z) = P(max_l ψ_l(z, u) > 0)` for `ψ_l(z, u) = d_l(z)ᵀ u + e_l(z)`. -/
noncomputable def jointViol {L : ℕ} (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (φ : E → ℝ) (z : Z) : ℝ :=
  (law φ).real {u | ∃ l, 0 < lin (d l) (e l) z u}

/-- `𝓗_l ∩ {ψ_k(z₀, ·) ≤ 0 for k ≠ l}`. -/
def critSet {L : ℕ} (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (z₀ : Z) (l : Fin L) : Set E :=
  Hyp (d l) (e l) z₀ ∩ {u | ∀ k, k ≠ l → lin (d k) (e k) z₀ u ≤ 0}

/-- The weight `ω_l`. -/
noncomputable def omega {L : ℕ} (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (φ : E → ℝ) (z₀ : Z)
    (l : Fin L) : ℝ := ‖d l z₀‖⁻¹ * ∫ u in critSet d e z₀ l, φ u ∂(surf E)

/-- The critical scenario `u_l^crit`, the mean of `u` under the normalized surface density. It is zero by
convention if the weight is zero. -/
noncomputable def ucrit {L : ℕ} (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (φ : E → ℝ) (z₀ : Z)
    (l : Fin L) : E :=
  (∫ u in critSet d e z₀ l, φ u ∂(surf E))⁻¹ • ∫ u in critSet d e z₀ l, φ u • u ∂(surf E)

/-- The conditions of `lem:gradV`. -/
structure GradVHyp {L : ℕ} (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (φ : E → ℝ) (φb : ℝ → ℝ)
    (z₀ : Z) : Prop where
  prob : IsProbabilityMeasure (law φ)
  diff_d : ∀ l, DifferentiableAt ℝ (d l) z₀
  diff_e : ∀ l, DifferentiableAt ℝ (e l) z₀
  /-- (i) -/
  notTight : ∀ l, d l z₀ ≠ 0 ∨ (d l z₀ = 0 ∧ e l z₀ ≠ 0)
  moment : (∃ l, d l z₀ = 0) → Integrable (fun u => ‖u‖) (law φ)
  /-- (ii) -/
  differ : ∀ l k, l ≠ k → d l z₀ ≠ 0 → d k z₀ ≠ 0 → Hyp (d l) (e l) z₀ ≠ Hyp (d k) (e k) z₀
  /-- (iii) -/
  bound : RadialBound φ φb
  cont : ∀ l, d l z₀ ≠ 0 → ∀ᵐ u ∂((surf E).restrict (Hyp (d l) (e l) z₀)), ContinuousAt φ u

section
variable {L : ℕ} {d : Fin L → Z → E} {e : Fin L → Z → ℝ} {φ : E → ℝ} {φb : ℝ → ℝ} {z₀ : Z}

lemma law_int (hφm : Measurable φ) (hφ0 : ∀ u, 0 ≤ φ u) [IsProbabilityMeasure (law φ)] :
    Integrable φ := by
  refine ⟨hφm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hφ0)]
  have h := measure_univ (μ := law φ)
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [h]; exact ENNReal.one_lt_top

lemma law_real (hφm : Measurable φ) (hφ0 : ∀ u, 0 ≤ φ u) {s : Set E} (hs : MeasurableSet s) :
    (law φ).real s = ∫ u in s, φ u := by
  rw [Measure.real, law, withDensity_apply _ hs,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hφ0) hφm.aestronglyMeasurable]

/-- One if constraint `l` holds. -/
noncomputable def hold (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (l : Fin L) (z : Z) (u : E) : ℝ :=
  1 - ind (lin (d l) (e l) z u)

lemma hold_eq (l : Fin L) (z : Z) (u : E) :
    hold d e l z u = if lin (d l) (e l) z u ≤ 0 then 1 else 0 := by
  unfold hold ind; split_ifs with h1 h2 h2
  · exact absurd h1 (not_lt.2 h2)
  · simp
  · simp
  · exact absurd (not_lt.1 h1) h2

lemma measurable_hold (l : Fin L) (z : Z) : Measurable (hold d e l z) :=
  measurable_const.sub (measurable_ind.comp (measurable_lin _ _ _))

lemma abs_hold_le (l : Fin L) (z : Z) (u : E) : |hold d e l z u| ≤ 1 := by
  rw [hold_eq]; split_ifs <;> simp

lemma prod_hold (s : Finset (Fin L)) (z : Z) (u : E) :
    ∏ l ∈ s, hold d e l z u = if ∀ l ∈ s, lin (d l) (e l) z u ≤ 0 then 1 else 0 := by
  simp only [hold_eq, Finset.prod_ite_zero, Finset.prod_const_one]

lemma abs_prod_hold_le (s : Finset (Fin L)) (z : Z) (u : E) : |∏ l ∈ s, hold d e l z u| ≤ 1 := by
  rw [prod_hold]; split_ifs <;> simp

lemma measurable_prod_hold (s : Finset (Fin L)) (z : Z) :
    Measurable fun u => ∏ l ∈ s, hold d e l z u :=
  Finset.measurable_fun_prod _ fun l _ => measurable_hold l z

/-- The joint violation is one minus the integral of the product of the indicators. -/
lemma jointViol_eq (hφm : Measurable φ) (hφ0 : ∀ u, 0 ≤ φ u) (hφi : Integrable φ) (z : Z) :
    jointViol d e φ z = (∫ u, φ u) - ∫ u, (∏ l, hold d e l z u) * φ u := by
  have hs : MeasurableSet {u | ∃ l, 0 < lin (d l) (e l) z u} := by
    have : {u | ∃ l, 0 < lin (d l) (e l) z u} = ⋃ l, {u | 0 < lin (d l) (e l) z u} := by
      ext u; simp
    rw [this]
    exact MeasurableSet.iUnion fun l => measurableSet_lt measurable_const (measurable_lin _ _ _)
  have hi : Integrable fun u => (∏ l, hold d e l z u) * φ u :=
    hφi.bdd_mul (measurable_prod_hold _ z).aestronglyMeasurable
      (Eventually.of_forall fun u => abs_prod_hold_le _ z u)
  rw [jointViol, law_real hφm hφ0 hs, ← integral_indicator hs, ← integral_sub hφi hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [prod_hold, indicator, mem_ofPred_eq, Finset.mem_univ, true_implies]
  by_cases h : ∃ l, 0 < lin (d l) (e l) z u
  · have h' : ¬ ∀ l, lin (d l) (e l) z u ≤ 0 := by push Not; exact h
    simp [h, h']
  · have h' : ∀ l, lin (d l) (e l) z u ≤ 0 := by push Not at h; exact h
    simp [h']

/-- The factor of constraint `l`. The constraints before `l` are taken at `z₀ + δ` and those after `l` at
`z₀`. With this choice the change of the product is exactly the sum of the terms, so the overlap of
Steps 3 and 4 never has to be estimated. -/
noncomputable def fac (d : Fin L → Z → E) (e : Fin L → Z → ℝ) (z₀ : Z) (l : Fin L) (δ : Z) (u : E) : ℝ :=
  (∏ j with j < l, hold d e j (z₀ + δ) u) * ∏ j with l < j, hold d e j z₀ u

lemma telescope (δ : Z) (u : E) :
    (∏ l, hold d e l z₀ u) - ∏ l, hold d e l (z₀ + δ) u
      = ∑ l, (ind (lin (d l) (e l) (z₀ + δ) u) - ind (lin (d l) (e l) z₀ u)) * fac d e z₀ l δ u := by
  have h := Finset.prod_sub_ordered Finset.univ (fun l => hold d e l z₀ u)
    (fun l => hold d e l z₀ u - hold d e l (z₀ + δ) u)
  simp only [sub_sub_cancel] at h
  rw [h, sub_sub_cancel]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [fac, hold]; ring

lemma viol_sub (h : GradVHyp d e φ φb z₀) (δ : Z) :
    jointViol d e φ (z₀ + δ) - jointViol d e φ z₀
      = ∑ l, ∫ u, (ind (lin (d l) (e l) (z₀ + δ) u) - ind (lin (d l) (e l) z₀ u))
          * fac d e z₀ l δ u * φ u := by
  have hP := h.prob
  have hφi := law_int h.bound.meas h.bound.nonneg
  have hi : ∀ z, Integrable fun u => (∏ l, hold d e l z u) * φ u := fun z =>
    hφi.bdd_mul (measurable_prod_hold _ z).aestronglyMeasurable
      (Eventually.of_forall fun u => abs_prod_hold_le _ z u)
  rw [jointViol_eq h.bound.meas h.bound.nonneg hφi, jointViol_eq h.bound.meas h.bound.nonneg hφi,
    sub_sub_sub_cancel_left, ← integral_sub (hi _) (hi _), ← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [← Finset.sum_mul, ← telescope, sub_mul]
  · intro l _
    refine hφi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun u => ?_)
    · exact (((measurable_ind.comp (measurable_lin _ _ _)).sub
        (measurable_ind.comp (measurable_lin _ _ _))).mul
          ((measurable_prod_hold _ _).mul (measurable_prod_hold _ _))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, fac, abs_mul]
      have h1 := abs_prod_hold_le (d := d) (e := e) {j | j < l} (z₀ + δ) u
      have h2 := abs_prod_hold_le (d := d) (e := e) {j | l < j} z₀ u
      calc _ ≤ 1 * (1 * 1) := mul_le_mul (abs_ind_sub_le _ _)
            (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by norm_num

/-- Almost everywhere on `𝓗_l` the factor tends to the indicator of the other constraints. -/
lemma fac_tendsto (h : GradVHyp d e φ φb z₀) {l : Fin L} (hl : d l z₀ ≠ 0) {δ : ℕ → Z}
    (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ v ∂((surf E).restrict (Hyp (d l) (e l) z₀)), ∀ u : ℕ → E, Tendsto u atTop (𝓝 v) →
      Tendsto (fun k => fac d e z₀ l (δ k) (u k)) atTop
        (𝓝 (({u | ∀ k, k ≠ l → lin (d k) (e k) z₀ u ≤ 0} : Set E).indicator 1 v)) := by
  have h1 : ∀ᵐ v ∂((surf E).restrict (Hyp (d l) (e l) z₀)), ∀ j, j ≠ l →
      lin (d j) (e j) z₀ v ≠ 0 := by
    rw [ae_all_iff]; intro j
    by_cases hj : j = l
    · exact Eventually.of_forall fun v hv => absurd hj hv
    · have := ae_ne_zero (a := d l) (b := e l) (a' := d j) (b' := e j) hl (by
        rcases h.notTight j with h2 | h2
        · exact Or.inl ⟨h2, h.differ j l hj h2 hl⟩
        · exact Or.inr h2)
      filter_upwards [this] with v hv _ using hv
  filter_upwards [h1] with v hv u hu
  have hlim : ∀ j, j ≠ l → ∀ η : ℕ → Z, Tendsto η atTop (𝓝 0) →
      Tendsto (fun k => hold d e j (z₀ + η k) (u k)) atTop (𝓝 (hold d e j z₀ v)) := by
    intro j hj η hη
    obtain ⟨D, hD, -, -⟩ := lin_fderiv (h.diff_d j) (h.diff_e j) v
    have h2 : Tendsto (fun k => (z₀ + η k, u k)) atTop (𝓝 (z₀, v)) := by
      refine Tendsto.prodMk_nhds ?_ hu
      simpa using hη.const_add z₀
    have h3 : Tendsto (fun k => lin (d j) (e j) (z₀ + η k) (u k)) atTop
        (𝓝 (lin (d j) (e j) z₀ v)) := hD.continuousAt.tendsto.comp h2
    exact ((ind_continuousAt (hv j hj)).tendsto.comp h3).const_sub 1
  have h4 : Tendsto (fun k => fac d e z₀ l (δ k) (u k)) atTop
      (𝓝 ((∏ j with j < l, hold d e j z₀ v) * ∏ j with l < j, hold d e j z₀ v)) := by
    refine (tendsto_finsetProd _ fun j hj => ?_).mul (tendsto_finsetProd _ fun j hj => ?_)
    · exact hlim j (Finset.mem_filter.1 hj).2.ne δ hδ0
    · simpa using hlim j (Finset.mem_filter.1 hj).2.ne' (fun _ => 0) tendsto_const_nhds
  convert h4 using 2
  rw [prod_hold, prod_hold]
  simp only [indicator, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Pi.one_apply]
  by_cases h5 : ∀ k, k ≠ l → lin (d k) (e k) z₀ v ≤ 0
  · have a1 : ∀ k, k < l → lin (d k) (e k) z₀ v ≤ 0 := fun k hk => h5 k hk.ne
    have a2 : ∀ k, l < k → lin (d k) (e k) z₀ v ≤ 0 := fun k hk => h5 k hk.ne'
    rw [ite_eq_left h5, ite_eq_left a1, ite_eq_left a2, one_mul]
  · rw [ite_eq_right h5]
    push Not at h5
    obtain ⟨k, hk, hk'⟩ := h5
    rcases lt_or_gt_of_ne hk with h6 | h6
    · rw [ite_eq_right (fun h7 => absurd (h7 k h6) (not_le.2 hk')), zero_mul]
    · rw [mul_comm, ite_eq_right (fun h7 => absurd (h7 k h6) (not_le.2 hk')), zero_mul]

/-- The limit of term `l`, written with the weight and the critical scenario. The last display of Step 5. -/
lemma crit_eq (h : GradVHyp d e φ φb z₀) {l : Fin L} (hl : d l z₀ ≠ 0) (η : Z) :
    ‖d l z₀‖⁻¹ * ∫ u in Hyp (d l) (e l) z₀,
        ({u | ∀ k, k ≠ l → lin (d k) (e k) z₀ u ≤ 0} : Set E).indicator 1 u * φ u *
          ⟪gradient (fun z => lin (d l) (e l) z u) z₀, η⟫_ℝ ∂(surf E)
      = ⟪omega d e φ z₀ l • gradient (fun z => lin (d l) (e l) z (ucrit d e φ z₀ l)) z₀, η⟫_ℝ := by
  set O : Set E := {u | ∀ k, k ≠ l → lin (d k) (e k) z₀ u ≤ 0} with hO
  have hOm : MeasurableSet O := by
    have : O = ⋂ k, ⋂ (_ : k ≠ l), {u | lin (d k) (e k) z₀ u ≤ 0} := by ext u; simp [hO]
    rw [this]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_lin _ _ _) measurable_const
  have hint := (integrable_surface (b := e l) hl h.bound)
  have hS : critSet d e z₀ l = O ∩ Hyp (d l) (e l) z₀ := inter_comm _ _
  have hint2 : Integrable (fun u => φ u * (1 + ‖u‖)) ((surf E).restrict (critSet d e z₀ l)) :=
    hint.mono_measure (Measure.restrict_mono (by rw [hS]; exact inter_subset_right) le_rfl)
  have hi1 : Integrable φ ((surf E).restrict (critSet d e z₀ l)) :=
    hint2.mono' h.bound.meas.aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (h.bound.nonneg u)]
      nlinarith [mul_nonneg (h.bound.nonneg u) (norm_nonneg u)])
  have hi2 : Integrable (fun u => φ u • u) ((surf E).restrict (critSet d e z₀ l)) :=
    hint2.mono' (h.bound.meas.smul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [norm_smul, Real.norm_of_nonneg (h.bound.nonneg u)]
        nlinarith [h.bound.nonneg u])
  have e1 : ∫ u in Hyp (d l) (e l) z₀, O.indicator 1 u * φ u *
          ⟪gradient (fun z => lin (d l) (e l) z u) z₀, η⟫_ℝ ∂(surf E)
      = ∫ u in critSet d e z₀ l, (⟪fderiv ℝ (d l) z₀ η, φ u • u⟫_ℝ + fderiv ℝ (e l) z₀ η * φ u)
          ∂(surf E) := by
    rw [hS, ← Measure.restrict_restrict hOm, ← integral_indicator hOm]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [indicator, Pi.one_apply]
    split_ifs
    · rw [inner_gradient_lin (h.diff_d l) (h.diff_e l), inner_smul_right]; ring
    · simp
  have hi3 : Integrable (fun u => ⟪fderiv ℝ (d l) z₀ η, φ u • u⟫_ℝ)
      ((surf E).restrict (critSet d e z₀ l)) := (innerSL ℝ (fderiv ℝ (d l) z₀ η)).integrable_comp hi2
  rw [e1, integral_add hi3 (hi1.const_mul _),
    integral_const_mul]
  have e2 : ∫ u in critSet d e z₀ l, ⟪fderiv ℝ (d l) z₀ η, φ u • u⟫_ℝ ∂(surf E)
      = ⟪fderiv ℝ (d l) z₀ η, ∫ u in critSet d e z₀ l, φ u • u ∂(surf E)⟫_ℝ :=
    integral_inner hi2 _
  rw [e2, inner_smul_left, inner_gradient_lin (h.diff_d l) (h.diff_e l), omega, ucrit,
    inner_smul_right]
  simp only [RCLike.conj_to_real]
  by_cases h0 : ∫ u in critSet d e z₀ l, φ u ∂(surf E) = 0
  · have h1 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall h.bound.nonneg) hi1).1 h0
    have h2 : ∫ u in critSet d e z₀ l, φ u • u ∂(surf E) = 0 := by
      rw [← integral_zero E E]
      refine integral_congr_ae ?_
      filter_upwards [h1] with u hu
      simp [hu]
    rw [h0, h2]; simp
  · field_simp

open Classical in
/-- **Lemma `lem:gradV`** (gradient of the joint violation), the printed statement. The sum runs over the
constraints with `d_l(z₀) ≠ 0`. The proof replaces Steps 3 and 4 of the paper by an exact identity, see
`fac`. -/
theorem gradV (h : GradVHyp d e φ φb z₀) :
    HasGradientAt (jointViol d e φ)
      (∑ l with d l z₀ ≠ 0, omega d e φ z₀ l •
        gradient (fun z => lin (d l) (e l) z (ucrit d e φ z₀ l)) z₀) z₀ := by
  refine hasGradientAt_of_seq fun δ η hδ hδ0 _ hη => ?_
  have hP := h.prob
  have hφi := law_int h.bound.meas h.bound.nonneg
  have hterm : ∀ l, Tendsto (fun k => ‖δ k‖⁻¹ * ∫ u, (ind (lin (d l) (e l) (z₀ + δ k) u)
      - ind (lin (d l) (e l) z₀ u)) * fac d e z₀ l (δ k) u * φ u) atTop
      (𝓝 (if d l z₀ ≠ 0 then ⟪omega d e φ z₀ l •
        gradient (fun z => lin (d l) (e l) z (ucrit d e φ z₀ l)) z₀, η⟫_ℝ else 0)) := by
    intro l
    have hcm : ∀ k, Measurable (fac d e z₀ l (δ k)) := fun k =>
      (measurable_prod_hold _ _).mul (measurable_prod_hold _ _)
    have hc1 : ∀ k u, |fac d e z₀ l (δ k) u| ≤ 1 := fun k u => by
      rw [fac, abs_mul]
      exact (mul_le_mul (abs_prod_hold_le _ _ _) (abs_prod_hold_le _ _ _) (abs_nonneg _)
        zero_le_one).trans (by norm_num)
    by_cases hl : d l z₀ = 0
    · have h0 : e l z₀ ≠ 0 := by
        rcases h.notTight l with h1 | h1
        · exact absurd hl h1
        · exact h1.2
      rw [ite_eq_right (by simpa using hl)]
      refine det_term hl h0 (h.diff_d l) (h.diff_e l) h.bound.meas h.bound.nonneg ?_ hδ hδ0 hcm hc1
      have hm := h.moment ⟨l, hl⟩
      rw [law, integrable_withDensity_iff_integrable_smul' (by
        exact h.bound.meas.ennreal_ofReal) (Eventually.of_forall fun u => ENNReal.ofReal_lt_top)] at hm
      refine (hφi.add hm).congr (Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply, ENNReal.toReal_ofReal (h.bound.nonneg u), smul_eq_mul]; ring
    · rw [ite_eq_left hl, ← crit_eq h hl η]
      exact (term_limit hl (h.diff_d l) (h.diff_e l) h.bound (h.cont l hl) hδ hδ0 hη hcm hc1
        (fac_tendsto h hl hδ0)).2
  have := tendsto_finsetSum Finset.univ fun l _ => hterm l
  rw [← Finset.sum_filter, ← sum_inner] at this
  refine this.congr fun k => ?_
  rw [viol_sub h, Finset.mul_sum]

end

end SL.Grad

#print axioms SL.Grad.gradV
#print axioms SL.Grad.integrable_surface
