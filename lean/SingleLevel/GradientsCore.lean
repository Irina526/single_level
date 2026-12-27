import Mathlib

/-! Core of the two gradient lemmas, `lem:gradV` and `lem:gradNL`.

A boundary is written over the hyperplane `W = nᗮ` with a unit vector `n`, as the points `w + h(w) n`.
A point near it is `w + (h(w) + τ r) n`. This file proves the substitution
`∫ F(u) du = τ ∫∫ F(w + (h(w) + τ r) n) dr dw`, the limit under the integral (Step 5 of the first proof
and Step 4 of the second), and that limits along sequences of steps give the gradient. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The point `w + (h(w) + τ r) n`. -/
def pt (n : E) (h : (ℝ ∙ n)ᗮ → ℝ) (τ : ℝ) (p : (ℝ ∙ n)ᗮ × ℝ) : E := (p.1 : E) + (h p.1 + τ * p.2) • n

/-- `E` is the product of the hyperplane `nᗮ` and the line through `n`, with the product of the
Lebesgue measures. -/
lemma mp_split {n : E} (hn : ‖n‖ = 1) :
    MeasurePreserving (fun p : (ℝ ∙ n)ᗮ × ℝ => (p.1 : E) + p.2 • n) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (fun p : (ℝ ∙ n)ᗮ × ℝ =>
      (p.1, LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) n hn p.2)) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id _).prod (LinearIsometryEquiv.toSpanUnitSingleton (𝕜 := ℝ) n hn).measurePreserving
  have h2 : MeasurePreserving (Prod.swap : (ℝ ∙ n)ᗮ × (ℝ ∙ n) → (ℝ ∙ n) × (ℝ ∙ n)ᗮ)
      (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h3 := ((WithLp.volume_preserving_toLp (ℝ ∙ n) (ℝ ∙ n)ᗮ)).comp (h2.comp h1)
  have h4 := ((ℝ ∙ n).orthogonalDecomposition.symm.measurePreserving).comp h3
  convert h4 using 1
  ext p
  simp [add_comm]

/-- The substitution `u = w + (h(w) + τ r) n`. -/
lemma mp_pt {n : E} (hn : ‖n‖ = 1) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h) {τ : ℝ} (hτ : 0 < τ) :
    MeasurePreserving (pt n h τ) (volume.prod volume) (ENNReal.ofReal τ⁻¹ • volume) := by
  have h1 : MeasurePreserving (fun p : (ℝ ∙ n)ᗮ × ℝ => (p.1, h p.1 + τ * p.2)) (volume.prod volume)
      (volume.prod (ENNReal.ofReal τ⁻¹ • volume)) := by
    refine (MeasurePreserving.id _).skew_product (g := fun w r => h w + τ * r) ?_ ?_
    · simp only [Function.uncurry_def]; fun_prop
    · refine Eventually.of_forall fun w => ?_
      have e : (fun r => h w + τ * r) = (fun x => h w + x) ∘ (fun r => τ * r) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Real.map_volume_mul_left hτ.ne',
        Measure.map_smul _ (by fun_prop), map_add_left_eq_self, abs_of_pos (inv_pos.2 hτ)]
  have h2 : MeasurePreserving (fun p : (ℝ ∙ n)ᗮ × ℝ => (p.1 : E) + p.2 • n)
      (volume.prod (ENNReal.ofReal τ⁻¹ • volume)) (ENNReal.ofReal τ⁻¹ • volume) := by
    have := (mp_split hn).smul_measure (ENNReal.ofReal τ⁻¹)
    rwa [← Measure.prod_smul_right] at this
  exact h2.comp h1

/-- `∫ (1{r > -a} - 1{r > 0}) dr = a`, for both signs of `a`. -/
lemma integral_step (a : ℝ) : ∫ r : ℝ, ((if 0 < r + a then (1 : ℝ) else 0) - if 0 < r then 1 else 0) = a := by
  rcases le_total 0 a with h | h
  · have e : (fun r : ℝ => (if 0 < r + a then (1 : ℝ) else 0) - if 0 < r then 1 else 0)
        = (Ioc (-a) 0).indicator 1 := by
      ext r
      by_cases h1 : 0 < r + a <;> by_cases h2 : 0 < r <;>
        simp only [h1, h2, indicator, mem_Ioc, ite_true, ite_false, Pi.one_apply] <;> grind
    rw [e, integral_indicator_one measurableSet_Ioc]
    simp [Measure.real, h]
  · have e : (fun r : ℝ => (if 0 < r + a then (1 : ℝ) else 0) - if 0 < r then 1 else 0)
        = fun r => -(Ioc 0 (-a)).indicator 1 r := by
      ext r
      by_cases h1 : 0 < r + a <;> by_cases h2 : 0 < r <;>
        simp only [h1, h2, indicator, mem_Ioc, ite_true, ite_false, Pi.one_apply] <;> grind
    rw [e, integral_neg, integral_indicator_one measurableSet_Ioc]
    simp [Measure.real, h]

/-- The limit under the integral, in the coordinates `(w, r)`. This is dominated convergence. The bound
is `G(w)` for `|r| ≤ B(w)` and zero elsewhere, with an integrable product `G B`. -/
theorem core_limit {n : E} (hn : ‖n‖ = 1) {h : (ℝ ∙ n)ᗮ → ℝ} (hh : Measurable h) {τ : ℕ → ℝ}
    (hτ : ∀ k, 0 < τ k) {F : ℕ → E → ℝ} (hF : ∀ k, Measurable (F k)) {G B : (ℝ ∙ n)ᗮ → ℝ}
    (hGm : Measurable G) (hBm : Measurable B) (hG : ∀ w, 0 ≤ G w) (hB : ∀ w, 0 ≤ B w)
    (hGB : Integrable (fun w => G w * B w))
    (hdom : ∀ᶠ k in atTop, ∀ p : (ℝ ∙ n)ᗮ × ℝ,
      |F k (pt n h (τ k) p)| ≤ if |p.2| ≤ B p.1 then G p.1 else 0)
    {g α : (ℝ ∙ n)ᗮ → ℝ}
    (hlim : ∀ᵐ w, ∀ᵐ r : ℝ, Tendsto (fun k => F k (pt n h (τ k) (w, r))) atTop
      (𝓝 (g w * ((if 0 < r + α w then (1 : ℝ) else 0) - if 0 < r then 1 else 0)))) :
    Integrable (fun w => g w * α w) ∧
    Tendsto (fun k => (τ k)⁻¹ * ∫ u, F k u) atTop (𝓝 (∫ w, g w * α w)) := by
  set f : (ℝ ∙ n)ᗮ × ℝ → ℝ :=
    fun p => g p.1 * ((if 0 < p.2 + α p.1 then (1 : ℝ) else 0) - if 0 < p.2 then 1 else 0) with hf
  have hptm : ∀ k, Measurable (pt n h (τ k)) := fun k => (mp_pt hn hh (hτ k)).measurable
  have hFm : ∀ k, Measurable (fun p => F k (pt n h (τ k) p)) := fun k => (hF k).comp (hptm k)
  -- convergence at almost every point of the product
  have hset : MeasurableSet {p : (ℝ ∙ n)ᗮ × ℝ | ∃ c, Tendsto (fun k => F k (pt n h (τ k) p)) atTop (𝓝 c)} :=
    measurableSet_exists_tendsto hFm
  have hae0 : ∀ᵐ p : (ℝ ∙ n)ᗮ × ℝ ∂(volume.prod volume),
      ∃ c, Tendsto (fun k => F k (pt n h (τ k) p)) atTop (𝓝 c) := by
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    filter_upwards [hlim] with w hw
    filter_upwards [hw] with r hr using ⟨_, hr⟩
  -- a measurable version of the limit
  obtain ⟨f', hf'm, hf'⟩ := measurable_limit_of_tendsto_metrizable_ae (μ := volume.prod volume)
    (fun k => (hFm k).aemeasurable) hae0
  set bd : (ℝ ∙ n)ᗮ × ℝ → ℝ := fun p => if |p.2| ≤ B p.1 then G p.1 else 0 with hbd
  have hbdm : Measurable bd := by
    refine Measurable.ite ?_ (hGm.comp measurable_fst) measurable_const
    exact measurableSet_le (by fun_prop) (hBm.comp measurable_fst)
  have hinner : ∀ w, (fun r : ℝ => bd (w, r)) = (Icc (-B w) (B w)).indicator (fun _ => G w) := by
    intro w; ext r; simp [hbd, indicator, abs_le]
  have hbdi : Integrable bd (volume.prod volume) := by
    refine (integrable_prod_iff hbdm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · rw [hinner w]
      exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    · have : (fun w => ∫ r : ℝ, ‖bd (w, r)‖) = fun w => 2 * (G w * B w) := by
        ext w
        have e : (fun r : ℝ => ‖bd (w, r)‖) = (Icc (-B w) (B w)).indicator (fun _ => G w) := by
          rw [← hinner w]; ext r
          simp only [hbd]; split_ifs <;> simp [abs_of_nonneg (hG w)]
        rw [e, integral_indicator measurableSet_Icc]
        simp [Measure.real, hB w]; ring
      rw [this]; exact hGB.const_mul 2
  have hlimP : Tendsto (fun k => ∫ p, F k (pt n h (τ k) p) ∂(volume.prod volume)) atTop
      (𝓝 (∫ p, f' p ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence bd
      (Eventually.of_forall fun k => (hFm k).aestronglyMeasurable) ?_ hbdi hf'
    filter_upwards [hdom] with k hk using Eventually.of_forall fun p => hk p
  have hf'i : Integrable f' (volume.prod volume) := by
    refine hbdi.mono' hf'm.aestronglyMeasurable ?_
    filter_upwards [hf'] with p hp
    refine le_of_tendsto hp.norm ?_
    filter_upwards [hdom] with k hk using hk p
  have hinn : ∀ᵐ w, ∫ r : ℝ, f' (w, r) = g w * α w := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf', hlim] with w hw hw'
    rw [← integral_step (α w), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hw, hw'] with r h1 h2 using tendsto_nhds_unique h1 h2
  refine ⟨hf'i.integral_prod_left.congr hinn, ?_⟩
  rw [integral_prod _ hf'i, integral_congr_ae hinn] at hlimP
  refine hlimP.congr fun k => ?_
  have hmp := mp_pt hn hh (hτ k)
  rw [← integral_map (φ := pt n h (τ k)) hmp.measurable.aemeasurable (hF k).aestronglyMeasurable,
    hmp.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (hτ k)).le, smul_eq_mul]

/-- If the difference quotient tends to `⟪g, δ̄⟫` along every sequence of steps whose directions tend to
a unit vector `δ̄`, then `g` is the gradient. This is the last sentence of both proofs. -/
theorem hasGradientAt_of_seq {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] {f : Z → ℝ} {g z₀ : Z}
    (H : ∀ (δ : ℕ → Z) (e : Z), (∀ k, δ k ≠ 0) → Tendsto δ atTop (𝓝 0) → ‖e‖ = 1 →
      Tendsto (fun k => ‖δ k‖⁻¹ • δ k) atTop (𝓝 e) →
      Tendsto (fun k => ‖δ k‖⁻¹ * (f (z₀ + δ k) - f z₀)) atTop (𝓝 ⟪g, e⟫_ℝ)) :
    HasGradientAt f g z₀ := by
  have hp : ProperSpace Z := FiniteDimensional.proper ℝ Z
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  by_contra hcon
  obtain ⟨x, hx0, hx⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hne : ∀ k, x k ≠ 0 := by
    intro k hk; apply hx k; simp [hk]
  have hpos : ∀ k, 0 < ‖x k‖ := fun k => norm_pos_iff.2 (hne k)
  obtain ⟨e, he, φ, hφ, hφe⟩ := (isCompact_sphere (0 : Z) 1).tendsto_subseq
    (x := fun k => ‖x k‖⁻¹ • x k) (fun k => by
      simp [norm_smul, inv_mul_cancel₀ (hpos k).ne'])
  have he1 : ‖e‖ = 1 := by simpa using he
  have h1 := H (x ∘ φ) e (fun k => hne _) (hx0.comp hφ.tendsto_atTop) he1 hφe
  have h2 : Tendsto (fun k => ⟪g, ‖x (φ k)‖⁻¹ • x (φ k)⟫_ℝ) atTop (𝓝 ⟪g, e⟫_ℝ) :=
    tendsto_const_nhds.inner hφe
  have h3 := (h1.sub h2).norm
  rw [sub_self, norm_zero] at h3
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hc)).exists
  apply hx (φ k)
  have e1 : ‖(x ∘ φ) k‖⁻¹ * (f (z₀ + (x ∘ φ) k) - f z₀) - ⟪g, ‖x (φ k)‖⁻¹ • x (φ k)⟫_ℝ
      = ‖x (φ k)‖⁻¹ * (f (z₀ + x (φ k)) - f z₀ - ⟪g, x (φ k)⟫_ℝ) := by
    rw [inner_smul_right]; simp only [Function.comp]; ring
  rw [e1, norm_mul, norm_inv, norm_norm, inv_mul_lt_iff₀ (hpos _)] at hk
  simpa [mul_comm] using hk.le

end SL.Grad
