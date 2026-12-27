import SingleLevel.DataLowerMain

/-! Theorem 15(b), Step 4 (`eq:meankl`): the mean of `KL(q ‖ π)` under the prior `Π'`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

section one
variable {γ p α : ℝ}

/-- `ε_l = e^{-α φ(1/γ_l)} + e^{-α φ(2)}`. -/
noncomputable def epsOne (γ p α : ℝ) : ℝ :=
  Real.exp (-α * phiFn (1 / gl γ p)) + Real.exp (-α * phiFn 2)

/-- `Π(G) ≥ 1 - ε`. -/
lemma box_mass (h : Ok γ p) (hα : 0 < α) :
    1 - epsOne γ p α ≤ (prior γ p α).real (Icc (tm γ p) (tp γ p)) := by
  have := prior_prob h hα
  have h1 : (Icc (tm γ p) (tp γ p))ᶜ ⊆ Iio (tm γ p) ∪ Ioi (tp γ p) := by
    intro s hs
    by_contra hc
    rw [mem_union, not_or, mem_Iio, mem_Ioi, not_lt, not_lt] at hc
    exact hs ⟨hc.1, hc.2⟩
  have h2 := (measureReal_mono (μ := prior γ p α) h1).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub measurableSet_Icc] at h2
  have h3 := low_mass h hα
  have h4 := high_mass h hα
  unfold prior epsOne at *
  linarith

/-- `E_Π'[X] ≤ 1/(1 - ε)` for `X = t / (γ P q)`. -/
lemma mean_X_box (h : Ok γ p) (hα : 0 < α) (he : epsOne γ p α < 1) :
    ∫ s, s / (γ * p) ∂(priorBox γ p α) ≤ 1 / (1 - epsOne γ p α) := by
  have := prior_prob h hα
  have hβ := beta2_pos h hα
  have hgp := h.gp_pos
  have hG := prior_box_pos h hα
  have hid : Integrable (fun s => s) (prior γ p α) := beta_integrable_id hα hβ
  rw [integral_priorBox, integral_div]
  have h1 : ∫ s in Icc (tm γ p) (tp γ p), s ∂(prior γ p α) ≤ γ * p := by
    rw [← beta2_mean h hα, ← beta_mean hα hβ]
    refine setIntegral_le_integral hid ?_
    filter_upwards [beta_ae_mem] with s hs
    exact hs.1.le
  calc _ ≤ 1 / (prior γ p α).real (Icc (tm γ p) (tp γ p)) :=
        div_le_div_of_nonneg_right ((div_le_one hgp).2 h1) hG.le
    _ ≤ _ := one_div_le_one_div_of_le (by linarith) (box_mass h hα)

/-- `E_Π'[-log X] ≤ (ω(α) + 2 e^{-α φ(2)}) / (1 - ε)`. -/
lemma mean_log_box (h : Ok γ p) (hα : 1 ≤ α) (he : epsOne γ p α < 1) :
    -∫ s, Real.log (s / (γ * p)) ∂(priorBox γ p α)
      ≤ (omegaFn α + 2 * Real.exp (-α * phiFn 2)) / (1 - epsOne γ p α) := by
  have hα0 : 0 < α := by linarith
  have := prior_prob h hα0
  have hβ := beta2_pos h hα0
  have hgp := h.gp_pos
  have hG := prior_box_pos h hα0
  have hid : Integrable (fun s => s) (prior γ p α) := beta_integrable_id hα0 hβ
  have hlg : Integrable (fun s => Real.log s) (prior γ p α) := beta_integrable_log hα0 hβ
  set f : ℝ → ℝ := fun s => Real.log (s / (γ * p)) with hf
  have hfe : f =ᵐ[prior γ p α] fun s => Real.log s - Real.log (γ * p) := by
    filter_upwards [beta_ae_mem] with s hs
    exact Real.log_div hs.1.ne' hgp.ne'
  have hfi : Integrable f (prior γ p α) := by
    rw [integrable_congr hfe]; exact hlg.sub (integrable_const _)
  -- without the conditioning
  have h1 : ∫ s, f s ∂(prior γ p α) = -(omegaFn α - omegaFn (α + beta2 γ p α)) := by
    rw [integral_congr_ae hfe, integral_sub hlg (integrable_const _),
      ← beta_log_gap hα0 hβ, beta_mean hα0 hβ, beta2_mean h hα0]
    have e : ∫ _s, Real.log (γ * p) ∂(prior γ p α) = Real.log (γ * p) := by simp
    rw [e]
    unfold prior; ring
  have h1' := (omegaFn_pos (x := α + beta2 γ p α) (by linarith)).le
  have hsplit : ∫ s, f s ∂(prior γ p α)
      = ∫ s in Iio (tm γ p), f s ∂(prior γ p α)
        + ∫ s in Icc (tm γ p) (tp γ p), f s ∂(prior γ p α)
        + ∫ s in Ioi (tp γ p), f s ∂(prior γ p α) := by
    have e1 : Iio (tm γ p) ∪ Icc (tm γ p) (tp γ p) = Iic (tp γ p) :=
      Iio_union_Icc_eq_Iic h.tm_lt_tp.le
    have d1 : Disjoint (Iio (tm γ p)) (Icc (tm γ p) (tp γ p)) :=
      disjoint_left.2 fun x hx hx2 => absurd hx2.1 (not_le.2 hx)
    rw [← setIntegral_union d1 measurableSet_Icc hfi.integrableOn hfi.integrableOn, e1,
      ← compl_Iic, integral_add_compl measurableSet_Iic hfi]
  -- `log X < 0` below the box
  have h2 : ∫ s in Iio (tm γ p), f s ∂(prior γ p α) ≤ 0 := by
    refine setIntegral_nonpos_ae measurableSet_Iio ?_
    filter_upwards [beta_ae_mem] with s hs hs2
    refine Real.log_nonpos (div_nonneg hs.1.le hgp.le) ((div_le_one hgp).2 ?_)
    exact (lt_trans hs2 h.tm_lt).le
  -- `log X ≤ X` above the box
  have h3 : ∫ s in Ioi (tp γ p), f s ∂(prior γ p α) ≤ 2 * Real.exp (-α * phiFn 2) := by
    have h4 : ∫ s in Ioi (tp γ p), f s ∂(prior γ p α)
        ≤ ∫ s in Ioi (tp γ p), s / (γ * p) ∂(prior γ p α) := by
      refine setIntegral_mono_ae_restrict hfi.integrableOn (hid.div_const _).integrableOn ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [beta_ae_mem] with s hs hs2
      have := Real.log_le_sub_one_of_pos (div_pos hs.1 hgp)
      change Real.log _ ≤ _
      linarith
    refine h4.trans ?_
    rw [integral_div, div_le_iff₀ hgp]
    have := high_mean h hα
    unfold prior; linarith
  have hnum : -∫ s in Icc (tm γ p) (tp γ p), f s ∂(prior γ p α)
      ≤ omegaFn α + 2 * Real.exp (-α * phiFn 2) := by linarith
  have hA : 0 ≤ omegaFn α + 2 * Real.exp (-α * phiFn 2) := by
    have := (omegaFn_pos hα0).le; positivity
  rw [integral_priorBox, ← neg_div]
  calc _ ≤ (omegaFn α + 2 * Real.exp (-α * phiFn 2))
        / (prior γ p α).real (Icc (tm γ p) (tp γ p)) := div_le_div_of_nonneg_right hnum hG.le
    _ ≤ _ := div_le_div_of_nonneg_left hA (by linarith) (box_mass h hα0)

end one

section
variable {ι : Type*} [Fintype ι]

/-- The risk share `π_l = T_l(τ) / ∑_k T_k(τ)` of one size, for a law in `𝓕`. -/
noncomputable def share (τ : ℝ) (η : Measure (ι → ℝ)) (l : ι) : ℝ :=
  tail η l τ / ∑ k, tail η k τ

/-- `KL(q ‖ π)`. -/
noncomputable def klShare (q : ι → ℝ) (τ : ℝ) (η : Measure (ι → ℝ)) : ℝ :=
  ∑ l, q l * Real.log (q l / share τ η l)

/-- `K(ν, γ)` as printed in `eq:meankl`. -/
noncomputable def kFun (P : ℝ) (q : ι → ℝ) (ν γ : ℝ) : ℝ :=
  (⨆ l, Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l))))
    + ∑ l, q l / (1 - epsOne γ (P * q l) (ν * q l))
      * (omegaFn (ν * q l) + 2 * Real.exp (-(ν * q l) * phiFn 2))

/-- Under a hard law `KL(q ‖ π) = log ∑ q_j X_j - ∑ q_l log X_l` with `X_l = t_l / (γ P q_l)`. -/
lemma kl_hard [Nonempty ι] {P lam τ γ : ℝ} {q : ι → ℝ} (hP : 0 < P) (hγ : 0 < γ)
    (hok : ∀ l, Ok γ (P * q l)) (hl : 0 < lam) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
    {t : ι → ℝ} (ht : t ∈ Box γ P q) :
    klShare q τ (hardVec τ lam γ P q t)
      = Real.log (∑ j, q j * (t j / (γ * (P * q j))))
        - ∑ l, q l * Real.log (t l / (γ * (P * q l))) := by
  have ht0 : ∀ l, 0 < t l := fun l => (Box.mem01 hok ht l).1
  have hS : 0 < ∑ j, q j * (t j / (γ * (P * q j))) := Finset.sum_pos (fun j _ => by
    have := hq j; have := ht0 j; positivity) Finset.univ_nonempty
  have e1 : ∑ j, q j * (t j / (γ * (P * q j))) = (∑ j, t j) / (γ * P) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hq j; field_simp
  unfold klShare share
  simp_rw [hardVec_tail hok hl ht, hardTail_tau]
  have h1 : ∀ l, q l * Real.log (q l / (t l / ∑ k, t k))
      = q l * Real.log (∑ j, q j * (t j / (γ * (P * q j))))
        - q l * Real.log (t l / (γ * (P * q l))) := by
    intro l
    have h2 := hq l; have h3 := ht0 l
    have hT : 0 < ∑ k, t k := Finset.sum_pos (fun j _ => ht0 j) Finset.univ_nonempty
    rw [← mul_sub, ← Real.log_div hS.ne' (by positivity)]
    congr 2
    rw [e1]; field_simp
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq1, one_mul]

lemma integrable_coord (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)] (l : ι) {f : ℝ → ℝ}
    (hf : Integrable f (ρ l)) : Integrable (fun t : ι → ℝ => f (t l)) (Measure.pi ρ) :=
  (measurePreserving_eval ρ l).integrable_comp_of_integrable hf

lemma integral_coord (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)] (l : ι) {f : ℝ → ℝ}
    (hf : Integrable f (ρ l)) : ∫ t : ι → ℝ, f (t l) ∂(Measure.pi ρ) = ∫ s, f s ∂(ρ l) := by
  have h1 := (measurePreserving_eval ρ l).map_eq
  have h2 : ∫ s, f s ∂((Measure.pi ρ).map (Function.eval l)) = ∫ t, f (Function.eval l t) ∂(Measure.pi ρ) :=
    integral_map (measurable_pi_apply l).aemeasurable (by rw [h1]; exact hf.aestronglyMeasurable)
  rw [h1] at h2
  exact h2.symm

/-- Jensen's inequality for the first logarithm, for a product prior on a box. -/
lemma log_part [Nonempty ι] (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)] {lo hi c q : ι → ℝ}
    (hρ : ∀ l, ∀ᵐ s ∂ρ l, s ∈ Icc (lo l) (hi l)) (hlo : ∀ l, 0 < lo l) (hc : ∀ l, 0 < c l)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) {M : ℝ}
    (hM : ∀ l, ∫ s, s / c l ∂(ρ l) ≤ Real.exp M) :
    Integrable (fun t : ι → ℝ => Real.log (∑ j, q j * (t j / c j))) (Measure.pi ρ) ∧
      ∫ t : ι → ℝ, Real.log (∑ j, q j * (t j / c j)) ∂(Measure.pi ρ) ≤ M := by
  have hXi : ∀ l, Integrable (fun s : ℝ => s / c l) (ρ l) := fun l =>
    (integrable_id_Icc (hρ l) (hlo l)).div_const _
  have hX : ∀ l, Integrable (fun t : ι → ℝ => t l / c l) (Measure.pi ρ) := fun l =>
    integrable_coord ρ l (f := fun s => s / c l) (hXi l)
  have eX : ∀ l, ∫ t : ι → ℝ, t l / c l ∂(Measure.pi ρ) = ∫ s, s / c l ∂(ρ l) := fun l =>
    integral_coord ρ l (f := fun s => s / c l) (hXi l)
  set Y : (ι → ℝ) → ℝ := fun t => ∑ j, q j * (t j / c j) with hY
  have hYi : Integrable Y (Measure.pi ρ) := integrable_finsetSum _ fun j _ => (hX j).const_mul _
  set y0 := ∑ j, q j * (lo j / c j) with hy0
  have hy0p : 0 < y0 :=
    Finset.sum_pos (fun j _ => mul_pos (hq j) (div_pos (hlo j) (hc j))) Finset.univ_nonempty
  have hYlow : ∀ᵐ t ∂(Measure.pi ρ), y0 ≤ Y t := by
    have h1 : ∀ᵐ t ∂(Measure.pi ρ), ∀ l, t l ∈ Icc (lo l) (hi l) := by
      rw [ae_all_iff]
      exact fun l => (Measure.quasiMeasurePreserving_eval ρ l).ae (hρ l)
    filter_upwards [h1] with t ht
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (ht j).1 (hc j).le) (hq j).le
  set m := ∫ t, Y t ∂(Measure.pi ρ) with hm
  have hm0 : 0 < m := by
    refine hy0p.trans_le ?_
    have := integral_mono_ae (integrable_const _) hYi hYlow
    simpa using this
  have hlogle : ∀ᵐ t ∂(Measure.pi ρ), Real.log (Y t) ≤ Real.log m + (Y t / m - 1) := by
    filter_upwards [hYlow] with t ht
    have hYt : 0 < Y t := hy0p.trans_le ht
    have := Real.log_le_sub_one_of_pos (div_pos hYt hm0)
    rw [Real.log_div hYt.ne' hm0.ne'] at this
    linarith
  have hYm : Measurable Y := Finset.measurable_sum _ fun j _ =>
    ((measurable_pi_apply j).div_const _).const_mul _
  have hdom1 : Integrable (fun t => Y t / m - 1) (Measure.pi ρ) :=
    (hYi.div_const m).sub (integrable_const _)
  have hdom : Integrable (fun t => Real.log m + (Y t / m - 1)) (Measure.pi ρ) :=
    (integrable_const _).add hdom1
  have hlogYi : Integrable (fun t => Real.log (Y t)) (Measure.pi ρ) :=
    integrable_of_le_of_le (Real.measurable_log.comp hYm).aestronglyMeasurable
      (hYlow.mono fun t ht => Real.log_le_log hy0p ht) hlogle (integrable_const _) hdom
  refine ⟨hlogYi, ?_⟩
  have h1 : ∫ t, Real.log (Y t) ∂(Measure.pi ρ) ≤ Real.log m := by
    refine (integral_mono_ae hlogYi hdom hlogle).trans (le_of_eq ?_)
    rw [integral_add (integrable_const _) hdom1,
      integral_sub (hYi.div_const m) (integrable_const _), integral_div, ← hm, div_self hm0.ne']
    simp
  refine h1.trans ?_
  rw [Real.log_le_iff_le_exp hm0]
  have e1 : m = ∑ j, q j * ∫ s, s / c j ∂(ρ j) := by
    rw [hm, hY, integral_finsetSum _ fun j _ => (hX j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, eX]
  rw [e1]
  calc _ ≤ ∑ j, q j * Real.exp M :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (hq j).le
    _ = Real.exp M := by rw [← Finset.sum_mul, hq1, one_mul]

/-- The second part of the divergence, for a product prior on a box. -/
lemma sum_part (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)] {lo hi c q B : ι → ℝ}
    (hρ : ∀ l, ∀ᵐ s ∂ρ l, s ∈ Icc (lo l) (hi l)) (hlo : ∀ l, 0 < lo l) (hc : ∀ l, 0 < c l)
    (hq : ∀ l, 0 < q l) (hB : ∀ l, -∫ s, Real.log (s / c l) ∂(ρ l) ≤ B l) :
    Integrable (fun t : ι → ℝ => ∑ l, q l * Real.log (t l / c l)) (Measure.pi ρ) ∧
      -∫ t : ι → ℝ, ∑ l, q l * Real.log (t l / c l) ∂(Measure.pi ρ) ≤ ∑ l, q l * B l := by
  have hLi : ∀ l, Integrable (fun s : ℝ => Real.log (s / c l)) (ρ l) := fun l => by
    have h1 : (fun s : ℝ => Real.log (s / c l)) =ᵐ[ρ l] fun s => Real.log s - Real.log (c l) :=
      (hρ l).mono fun s hs => Real.log_div ((hlo l).trans_le hs.1).ne' (hc l).ne'
    rw [integrable_congr h1]
    exact (integrable_log_Icc (hρ l) (hlo l)).sub (integrable_const _)
  have hL : ∀ l, Integrable (fun t : ι → ℝ => Real.log (t l / c l)) (Measure.pi ρ) := fun l =>
    integrable_coord ρ l (f := fun s => Real.log (s / c l)) (hLi l)
  have eL : ∀ l, ∫ t : ι → ℝ, Real.log (t l / c l) ∂(Measure.pi ρ) = ∫ s, Real.log (s / c l) ∂(ρ l) :=
    fun l => integral_coord ρ l (f := fun s => Real.log (s / c l)) (hLi l)
  refine ⟨integrable_finsetSum _ fun l _ => (hL l).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun l _ => (hL l).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [integral_const_mul, eL, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hB l) (hq l).le

/-- **Step 4, `eq:meankl`.** Under the prior `Π'` the mean of `KL(q ‖ π)` is at most `K(ν, γ)`. -/
theorem mean_kl_le [Nonempty ι] {P lam τ γ ν : ℝ} {q : ι → ℝ} (h : Allowed P q ν γ) (hP : 0 < P)
    (hl : 0 < lam) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
    (he : ∀ l, epsOne γ (P * q l) (ν * q l) < 1) :
    Integrable (fun t => klShare q τ (hardVec τ lam γ P q t)) (priorVec P q ν γ) ∧
    ∫ t, klShare q τ (hardVec τ lam γ P q t) ∂(priorVec P q ν γ) ≤ kFun P q ν γ := by
  have hγ : 0 < γ := by linarith [h.hγ]
  have hok := h.ok hP hq
  have hα : ∀ l, 0 < ν * q l := fun l => mul_pos h.hν (hq l)
  have hpr : ∀ l, IsProbabilityMeasure (priorBox γ (P * q l) (ν * q l)) := fun l =>
    priorBox_prob (hok l) (hα l)
  have hbox := priorVec_box h hP hq
  set M := ⨆ l, Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l))) with hM
  have hMle : ∀ l, ∫ s, s / (γ * (P * q l)) ∂(priorBox γ (P * q l) (ν * q l)) ≤ Real.exp M := by
    intro j
    refine (mean_X_box (hok j) (hα j) (he j)).trans ?_
    have h3 : 0 < 1 / (1 - epsOne γ (P * q j) (ν * q j)) := one_div_pos.2 (by linarith [he j])
    rw [← Real.log_le_iff_le_exp h3]
    exact le_ciSup (f := fun l => Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l))))
      (Set.finite_range _).bddAbove j
  obtain ⟨i1, b1⟩ := log_part (fun l => priorBox γ (P * q l) (ν * q l))
    (fun l => priorBox_mem _ _ _) (fun l => (hok l).tm_pos) (fun l => (hok l).gp_pos) hq hq1 hMle
  obtain ⟨i2, b2⟩ := sum_part (fun l => priorBox γ (P * q l) (ν * q l))
    (fun l => priorBox_mem _ _ _) (fun l => (hok l).tm_pos) (fun l => (hok l).gp_pos) hq
    (fun l => mean_log_box (hok l) (h.alpha l) (he l))
  have hkl : (fun t => klShare q τ (hardVec τ lam γ P q t)) =ᵐ[priorVec P q ν γ]
      fun t => Real.log (∑ j, q j * (t j / (γ * (P * q j))))
        - ∑ l, q l * Real.log (t l / (γ * (P * q l))) :=
    hbox.mono fun t ht => kl_hard hP hγ hok hl hq hq1 ht
  refine ⟨(integrable_congr hkl).2 (i1.sub i2), ?_⟩
  rw [integral_congr_ae hkl]
  unfold priorVec
  rw [integral_sub i1 i2]
  have e : ∀ l, q l * ((omegaFn (ν * q l) + 2 * Real.exp (-(ν * q l) * phiFn 2))
        / (1 - epsOne γ (P * q l) (ν * q l)))
      = q l / (1 - epsOne γ (P * q l) (ν * q l))
        * (omegaFn (ν * q l) + 2 * Real.exp (-(ν * q l) * phiFn 2)) := fun l => by ring
  simp_rw [e] at b2
  unfold kFun
  linarith

end

end SL.DL

#print axioms SL.DL.mean_kl_le
