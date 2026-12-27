import SingleLevel.LearnSplitLimit

/-! Part (c) of `research_group/learnmult_theorem/theorem.tex` (version 2) for the price split. If the
numbers `ω_l` are not proportional to the hazards `λ_l`, then for some `c > 0`, with probability tending to
one, every price split has `C(ŝ) ≥ C(s⋆) + c`. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `ℋ` is bounded below on a cone around the kernel of `g`. -/
lemma Assumption1.cone (h : S.Assumption1) :
    ∃ m₀ > 0, ∀ δ : L → ℝ, δ ≠ 0 → |S.g ⬝ᵥ δ| < m₀ * ‖δ‖ → m₀ * ‖δ‖ ^ 2 ≤ δ ⬝ᵥ S.H *ᵥ δ := by
  obtain ⟨q, hq⟩ := h.exists_quad
  let F : (L → ℝ) → ℝ := fun δ => max (q δ δ) |S.g ⬝ᵥ δ|
  have hF : Continuous F := by
    have h1 : Continuous fun δ : L → ℝ => S.g ⬝ᵥ δ := by unfold dotProduct; fun_prop
    exact Continuous.max (by fun_prop) h1.abs
  have hpos : ∀ δ : L → ℝ, δ ≠ 0 → 0 < F δ := fun δ hδ => by
    by_cases h1 : S.g ⬝ᵥ δ = 0
    · obtain ⟨y, rfl⟩ := (h.span δ).1 h1
      refine lt_max_of_lt_left ?_
      rw [← hq, quad_restr]
      have hy : y ≠ 0 := fun hy => hδ (by rw [hy, Matrix.mulVec_zero])
      simpa using h.posDef_H.dotProduct_mulVec_pos hy
    · exact lt_max_of_lt_right (abs_pos.2 h1)
  have key : ∃ m₀ > 0, ∀ δ ∈ Metric.sphere (0 : L → ℝ) 1, m₀ ≤ F δ := by
    rcases (Metric.sphere (0 : L → ℝ) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun δ hδ => by rw [he] at hδ; exact hδ.elim⟩
    · obtain ⟨δ₀, h0, hmin⟩ := (isCompact_sphere (0 : L → ℝ) 1).exists_isMinOn hne hF.continuousOn
      exact ⟨F δ₀, hpos δ₀ (fun h1 => by simp [h1] at h0), fun δ hδ => hmin hδ⟩
  obtain ⟨m₀, hm₀, hmin⟩ := key
  refine ⟨m₀, hm₀, fun δ hδ hg => ?_⟩
  have hn : 0 < ‖δ‖ := norm_pos_iff.2 hδ
  have h1 := hmin (‖δ‖⁻¹ • δ) (by simp [norm_smul, hn.ne'])
  have h2 : |S.g ⬝ᵥ (‖δ‖⁻¹ • δ)| < m₀ := by
    rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_lt_iff₀ hn]
    linarith
  have h3 : m₀ ≤ q (‖δ‖⁻¹ • δ) (‖δ‖⁻¹ • δ) := (le_max_iff.1 h1).resolve_right (not_le.2 h2)
  rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  rw [hq]; linarith

/-- **Quadratic growth.** Near `s⋆` every `s` with `R(s) = P` has `C(s) ≥ C(s⋆) + c |s - s⋆|²`. -/
theorem Assumption1.growth (h : S.Assumption1) :
    ∃ c > 0, ∀ᶠ s in 𝓝 S.s₀, S.R s = S.R S.s₀ → c * ‖s - S.s₀‖ ^ 2 ≤ S.cost s - S.cost S.s₀ := by
  obtain ⟨m₀, hm₀, hcone⟩ := h.cone
  have hκ := h.κ_pos
  refine ⟨m₀ / 4, by positivity, ?_⟩
  have h1 := h.loss_taylor.bound (c := m₀ / 4) (by positivity)
  have h2 := h.strict_R.hasFDerivAt.isLittleO.bound (c := m₀ / (2 * S.κ)) (by positivity)
  filter_upwards [h1, h2] with s h3 h4 hR
  rcases eq_or_ne s S.s₀ with rfl | hs
  · simp
  have hδ : s - S.s₀ ≠ 0 := sub_ne_zero.2 hs
  have hn : 0 < ‖s - S.s₀‖ := norm_pos_iff.2 hδ
  have h5 : (∑ l, (-S.κ⁻¹ * S.g l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l)
      (s - S.s₀) = -S.κ⁻¹ * (S.g ⬝ᵥ (s - S.s₀)) := by
    rw [_root_.sum_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp; ring
  rw [h5, hR, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv,
    abs_of_pos hκ, inv_mul_le_iff₀ hκ] at h4
  have h6 : S.κ * (m₀ / (2 * S.κ) * ‖s - S.s₀‖) = m₀ / 2 * ‖s - S.s₀‖ := by field_simp
  rw [h6] at h4
  have h7 := hcone _ hδ (h4.trans_lt (by nlinarith))
  rw [hR, sub_self, mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖s - S.s₀‖)] at h3
  have := (abs_le.1 h3).1
  linarith

/-- If `ω` is not proportional to `λ`, no vector near `s⋆` solves the equations of a price split up to a
fixed error. -/
lemma Assumption1.gap (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) {w : L → ℝ} (hw : ∀ l, 0 < w l)
    (hne : ¬ ∃ t, ∀ l, w l = t * S.haz l) :
    ∃ c₁ > 0, ∀ᶠ s in 𝓝 S.s₀, ∀ θ : ℝ, ∃ l, c₁ ≤ |S.T (s l) - θ * (S.dcost s l / w l)| := by
  have hh := h.haz_pos hp
  obtain ⟨l, k, hlk⟩ : ∃ l k, w l * S.haz k ≠ w k * S.haz l := by
    by_contra hno
    push Not at hno
    refine hne ?_
    rcases isEmpty_or_nonempty L with hL | ⟨⟨k⟩⟩
    · exact ⟨0, fun l => hL.elim l⟩
    · exact ⟨w k / S.haz k, fun l => by have := hno l k; field_simp [(hh k).ne']; linarith⟩
  let D : (L → ℝ) → ℝ := fun s =>
    S.T (s l) * (S.dcost s k / w k) - S.T (s k) * (S.dcost s l / w l)
  let A : (L → ℝ) → ℝ := fun s => |S.dcost s k / w k| + |S.dcost s l / w l|
  have cT : ∀ l, ContinuousAt (fun s : L → ℝ => S.T (s l)) S.s₀ := fun l =>
    (h.strict_tail_comp l).continuousAt
  have cC : ∀ l, ContinuousAt (fun s : L → ℝ => S.dcost s l / w l) S.s₀ := fun l =>
    (h.strict_dcost l).continuousAt.div_const _
  have cD : ContinuousAt D S.s₀ := ((cT l).mul (cC k)).sub ((cT k).mul (cC l))
  have cA : ContinuousAt A S.s₀ := (cC k).abs.add (cC l).abs
  have hD : D S.s₀ ≠ 0 := by
    have e1 : D S.s₀ = S.p l * (S.g k / w k) - S.p k * (S.g l / w l) := rfl
    have hκ := h.κ_pos.ne'
    have h1 := (hp l).ne'
    have h2 := (hp k).ne'
    have h3 := (hw l).ne'
    have h4 := (hw k).ne'
    rw [e1, h.g_eq hp k, h.g_eq hp l]
    intro h5
    have h6 : S.κ * S.p l * S.p k * (w l * S.haz k - w k * S.haz l) = 0 := by
      have h8 : S.κ * S.p l * S.p k * (w l * S.haz k - w k * S.haz l) =
          w l * w k * (S.p l * (S.κ * S.haz k * S.p k / w k) - S.p k * (S.κ * S.haz l * S.p l / w l)) := by
        field_simp
      rw [h8, h5, mul_zero]
    have h7 : S.κ * S.p l * S.p k ≠ 0 := by positivity
    exact hlk (sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left h7))
  have hA0 : 0 ≤ A S.s₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hDp := abs_pos.2 hD
  refine ⟨|D S.s₀| / (4 * (A S.s₀ + 1)), by positivity, ?_⟩
  filter_upwards [cD.abs.eventually (lt_mem_nhds (show |D S.s₀| / 2 < |D S.s₀| by linarith)),
    cA.eventually (gt_mem_nhds (show A S.s₀ < A S.s₀ + 1 by linarith))] with s h1 h2 θ
  by_contra hno
  push Not at hno
  set c₁ := |D S.s₀| / (4 * (A S.s₀ + 1)) with hc₁
  have h3 : D s = (S.T (s l) - θ * (S.dcost s l / w l)) * (S.dcost s k / w k) -
      (S.T (s k) - θ * (S.dcost s k / w k)) * (S.dcost s l / w l) := by
    change S.T (s l) * (S.dcost s k / w k) - S.T (s k) * (S.dcost s l / w l) = _
    ring
  have h4 : |D s| ≤ c₁ * A s := by
    rw [h3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul_of_nonneg_right (hno l).le (abs_nonneg (S.dcost s k / w k))
    have h6 := mul_le_mul_of_nonneg_right (hno k).le (abs_nonneg (S.dcost s l / w l))
    change _ ≤ c₁ * (|S.dcost s k / w k| + |S.dcost s l / w l|)
    linarith
  have h5 : c₁ * A s ≤ c₁ * (A S.s₀ + 1) := by
    have : 0 ≤ c₁ := by positivity
    gcongr
  have h6 : c₁ * (A S.s₀ + 1) = |D S.s₀| / 4 := by rw [hc₁]; field_simp
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- **Part (c) for the price split.** Let the positive numbers `ω_l` not be proportional to the hazards.
There is a neighborhood `𝒰` of `s⋆`, which does not depend on `ω`, and a `c > 0` that depends on `ω`, such
that for every `𝒩 ⊆ 𝒰` and every `ρ_N → 0` the probability that some price split in `𝒩` has
`C(s) < C(s⋆) + c` tends to zero. If `𝒰` could depend on `ω` the statement would be empty, because no price
split lies in a small enough neighborhood. -/
theorem Assumption1.price_split_other (h : S.Assumption1) (hS : S.Law) (hv : IsSample S.μ v Pr)
    [IsProbabilityMeasure Pr] :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ w : L → ℝ, (∀ l, 0 < w l) → (¬ ∃ t, ∀ l, w l = t * S.haz l) →
      ∃ c > 0, ∀ 𝒩 ⊆ 𝒰, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun N : ℕ => Pr {ω | ∃ s, S.IsPriceSplitAt w ρ 𝒩 (fun i => v i ω) N s ∧
        S.cost s < S.cost S.s₀ + c}) atTop (𝓝 0) := by
  have hp := hS.p_pos h
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨c₂, hc₂, hgrow⟩ := h.growth
  obtain ⟨𝒰₁, h𝒰₁, hemp⟩ := h.emp_local hS hv'
  refine ⟨𝒰₁ ∩ {s | S.R s = S.R S.s₀ → c₂ * ‖s - S.s₀‖ ^ 2 ≤ S.cost s - S.cost S.s₀} ∩
    Metric.closedBall S.s₀ 1, inter_mem (inter_mem h𝒰₁ hgrow) (Metric.closedBall_mem_nhds _ one_pos),
    fun w hw hne => ?_⟩
  obtain ⟨c₁, hc₁, hgap⟩ := h.gap hp hw hne
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgap
  refine ⟨c₂ * r ^ 2, by positivity, fun 𝒩 h𝒩 ρ hρ => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨M, hM, hMδ⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal (Fintype.card L / M ^ 2) ≤ δ / 2 := by
    have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (Fintype.card L / M ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop (α := ℝ) (two_ne_zero)).const_div_atTop (Fintype.card L : ℝ))
      simpa using this
    obtain ⟨M, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 (δ / 2) (ENNReal.half_pos hδ.ne')).and
      (eventually_gt_atTop 0)).exists
    exact ⟨M, h3, h2⟩
  have hsmall : Tendsto (fun N : ℕ => c₁ / 8 * (1 + (√(N : ℝ))⁻¹) + M * (√(N : ℝ))⁻¹ +
      ρ N * (√(N : ℝ))⁻¹) atTop (𝓝 (c₁ / 8 * (1 + 0) + M * 0 + 0 * 0)) :=
    (((tendsto_const_nhds.add tendsto_inv_sqrt).const_mul _).add (tendsto_inv_sqrt.const_mul _)).add
      (hρ.mul tendsto_inv_sqrt)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hemp (c₁ / 8) (by positivity)) (δ / 2)
    (ENNReal.half_pos hδ.ne'), hsmall.eventually (gt_mem_nhds (show _ < c₁ by linarith)),
    eventually_gt_atTop 0] with N h1 h2 hN
  have hsub : ∀ᵐ ω ∂Pr, ω ∈ {ω | ∃ s, S.IsPriceSplitAt w ρ 𝒩 (fun i => v i ω) N s ∧
        S.cost s < S.cost S.s₀ + c₂ * r ^ 2} →
      ω ∈ {ω | ∃ s ∈ 𝒰₁, ∃ l, c₁ / 8 * (‖s - S.s₀‖ + (√N)⁻¹) <
          |S.E (fun i => v' i ω) N s l - S.E (fun i => v' i ω) N S.s₀ l|} ∪
        {ω | ∃ l, M * (√N)⁻¹ ≤ |S.E (fun i => v' i ω) N S.s₀ l|} := by
    filter_upwards [hvv] with ω hω
    rintro ⟨s, hs, hcost⟩
    rw [hω] at hs
    have hmem := h𝒩 hs.mem
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt, not_le] at hno
    obtain ⟨hB, hC⟩ := hno
    -- the vector is far from `s⋆`
    have hsr : ‖s - S.s₀‖ < r := by
      by_contra h3
      have h4 : c₂ * r ^ 2 ≤ c₂ * ‖s - S.s₀‖ ^ 2 := by
        have := not_lt.1 h3
        gcongr
      have h5 := hmem.1.2 hs.size
      linarith
    obtain ⟨θ, -, hr'⟩ := hs.eq
    obtain ⟨l, hl⟩ := hball s (by rwa [Metric.mem_ball, dist_eq_norm]) θ
    have h3 := hB s hmem.1.1 l
    have h4 := hC l
    have h5 := hr' l
    have h6 : ‖s - S.s₀‖ ≤ 1 := by
      have := hmem.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h7 : S.T (s l) - θ * (S.dcost s l / w l) = S.resid w (fun i => v' i ω) N s θ l -
        (S.E (fun i => v' i ω) N s l - S.E (fun i => v' i ω) N S.s₀ l) -
          S.E (fun i => v' i ω) N S.s₀ l := by
      simp only [resid, E]; ring
    rw [h7] at hl
    have h8 := (hl.trans (abs_sub _ _)).trans (add_le_add_left (abs_sub _ _) _)
    have h9 : c₁ / 8 * (‖s - S.s₀‖ + (√(N : ℝ))⁻¹) ≤ c₁ / 8 * (1 + (√(N : ℝ))⁻¹) := by gcongr
    linarith
  refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
  calc _ ≤ δ / 2 + δ / 2 := add_le_add h1 ((h.cheb₀ hS hv' hN hM).trans hMδ)
    _ = δ := ENNReal.add_halves δ

end Setup
end Learn
end SL

