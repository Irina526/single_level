import SingleLevel.TargetsPrice

/-! Appendix `app:targets`, Section `app:one`. Proposition `prop:theil` (one uncertain cost, target on
average). -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SL.Targets

/-- The tail of a law on the line. -/
noncomputable def tail (ν : Measure ℝ) (s : ℝ) : ℝ := ν.real (Ioi s)

section tail
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

lemma tail_eq (s : ℝ) : tail ν s = 1 - cdf ν s := by
  rw [tail, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]

lemma tail_anti : Antitone (tail ν) := fun s t h => by
  rw [tail_eq, tail_eq]
  have := monotone_cdf ν h
  linarith

/-- The size at which the tail equals `p`. -/
noncomputable def tailInv (ν : Measure ℝ) (p : ℝ) : ℝ := sInf {t | tail ν t ≤ p}

lemma tailInv_spec (hc : Continuous (tail ν)) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    tail ν (tailInv ν p) = p ∧ ∀ c, tailInv ν p ≤ c ↔ tail ν c ≤ p := by
  have hT : Tendsto (tail ν) atTop (𝓝 0) := by
    have := (tendsto_cdf_atTop ν).const_sub 1
    rw [sub_self] at this
    exact this.congr fun s => (tail_eq s).symm
  have hB : Tendsto (tail ν) atBot (𝓝 1) := by
    have := (tendsto_cdf_atBot ν).const_sub 1
    rw [sub_zero] at this
    exact this.congr fun s => (tail_eq s).symm
  have hne : {t | tail ν t ≤ p}.Nonempty := by
    obtain ⟨t, ht⟩ := (hT.eventually (gt_mem_nhds h0)).exists
    exact ⟨t, ht.le⟩
  obtain ⟨b, hb⟩ := (hB.eventually (lt_mem_nhds h1)).exists
  have hbd : BddBelow {t | tail ν t ≤ p} := ⟨b, fun t (ht : tail ν t ≤ p) => by
    by_contra hcon
    have := tail_anti (ν := ν) (not_le.1 hcon).le
    linarith⟩
  have hcl : IsClosed {t | tail ν t ≤ p} := isClosed_le hc continuous_const
  have h2 : tail ν (tailInv ν p) ≤ p := hcl.csInf_mem hne hbd
  refine ⟨le_antisymm h2 ?_, fun c => ⟨fun h => (tail_anti h).trans h2, fun h => csInf_le hbd h⟩⟩
  have h3 : Tendsto (tail ν) (𝓝[<] (tailInv ν p)) (𝓝 (tail ν (tailInv ν p))) :=
    (hc.tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h3 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra hcon
  exact absurd (csInf_le hbd (not_le.1 hcon).le) (not_le.2 ht)

omit [IsProbabilityMeasure ν] in
/-- The tangent inequality `log(T(s)/T(ρ)) ≤ -λ(s - ρ)` of the proof. -/
lemma tangent {ρ lam : ℝ} (hconv : ConvexOn ℝ {s | 0 < tail ν s} fun s => -Real.log (tail ν s))
    (hd : HasDerivAt (fun s => -Real.log (tail ν s)) lam ρ) (hρ : 0 < tail ν ρ) {s : ℝ}
    (hs : 0 < tail ν s) : lam * (s - ρ) ≤ Real.log (tail ν ρ) - Real.log (tail ν s) := by
  rcases lt_trichotomy s ρ with h | h | h
  · have h1 := hconv.slope_le_of_hasDerivAt hs hρ h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · rw [h]; simp
  · have h1 := hconv.le_slope_of_hasDerivAt hρ hs h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
    linarith

end tail

/-- The problem of Proposition `prop:theil`. A decision is a pair of `y ∈ Z'(x)` and a guaranteed cost
`t`, which enters no other constraint. The cost is `f̄_x(y) + σ_x(y) ξ`, `ν` is the law of `ξ`, the goal
is `t` (so `γ = 0`) and the risk is the probability that the cost is larger than `t`. -/
noncomputable def costCtx {Ω Y : Type*} (Z' : Ω → Set Y) (fbar σ : Ω → Y → ℝ) (ν : Measure ℝ)
    (vbar : ℝ) : Ctx Ω (Y × ℝ) where
  Z x := {p | p.1 ∈ Z' x}
  h _ p := p.2
  V x p := ν.real {e | p.2 < fbar x p.1 + σ x p.1 * e}
  vbar := vbar

lemma costCtx_V {Ω Y : Type*} {Z' : Ω → Set Y} {fbar σ : Ω → Y → ℝ} {ν : Measure ℝ} {vbar : ℝ}
    {x : Ω} {y : Y} (hσ : 0 < σ x y) (s : ℝ) :
    (costCtx Z' fbar σ ν vbar).V x (y, fbar x y + s * σ x y) = tail ν s := by
  simp only [costCtx, tail]
  congr 1
  ext e
  simp only [mem_ofPred_eq, mem_Ioi]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- **Proposition `prop:theil`.** The decision `y₀` of one size is kept and only the guaranteed cost
changes. Different from the paper: `T` need not be strictly decreasing, and `-log T` is convex where
`T > 0`. So exponential tails are included. If `T` is strictly decreasing, `T > 0` everywhere. -/
theorem theil {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {Z' : Ω → Set Y} {fbar σ : Ω → Y → ℝ} {vbar ε ρ lam : ℝ} {y₀ : Ω → Y}
    (hc : Continuous (tail ν)) (hρ : tail ν ρ = ε) (hε : 0 < ε) (hv : ε < vbar) (hv1 : vbar < 1)
    (hconv : ConvexOn ℝ {s | 0 < tail ν s} fun s => -Real.log (tail ν s))
    (hd : HasDerivAt (fun s => -Real.log (tail ν s)) lam ρ) (hlam : 0 < lam)
    (h₀ : (costCtx Z' fbar σ ν vbar).FinPol μ
      fun x => (y₀ x, fbar x (y₀ x) + ρ * σ x (y₀ x)))
    (hσm : Measurable fun x => σ x (y₀ x)) (hσi : Integrable (fun x => σ x (y₀ x)) μ)
    (hσ0 : ∀ᵐ x ∂μ, 0 < σ x (y₀ x)) :
    let q : Ω → ℝ := fun x => σ x (y₀ x) / ∫ x, σ x (y₀ x) ∂μ
    let W : ℝ := (∫ x, σ x (y₀ x) ∂μ) / lam
    (∀ᵐ x ∂μ, ε * q x ≤ vbar) →
    (costCtx Z' fbar σ ν vbar).EV μ (fun x => (y₀ x, fbar x (y₀ x) + ρ * σ x (y₀ x))) = ε ∧
    (∃ t₁ : Ω → ℝ, (costCtx Z' fbar σ ν vbar).FinPol μ (fun x => (y₀ x, t₁ x)) ∧
      (costCtx Z' fbar σ ν vbar).EV μ (fun x => (y₀ x, t₁ x)) = ε ∧
      ∫ x, t₁ x ∂μ ≤ ∫ x, (fbar x (y₀ x) + ρ * σ x (y₀ x)) ∂μ - W * ∫ x, q x * Real.log (q x) ∂μ) ∧
    (0 < W * ∫ x, q x * Real.log (q x) ∂μ ∨
      ∀ᵐ x ∂μ, σ x (y₀ x) = ∫ x, σ x (y₀ x) ∂μ) := by
  intro q W hcap
  set P := costCtx Z' fbar σ ν vbar with hP
  set s₀ : Ω → ℝ := fun x => σ x (y₀ x) with hs₀
  set m : ℝ := ∫ x, s₀ x ∂μ with hm
  have hm0 : 0 < m := by
    rw [hm, integral_pos_iff_support_of_nonneg_ae (hσ0.mono fun x hx => hx.le) hσi]
    have h1 : (Function.support s₀) =ᵐ[μ] univ := by
      rw [eventuallyEqSet_univ]
      filter_upwards [hσ0] with x hx using hx.ne'
    rw [measure_congr h1]; simp
  have hqm : Measurable q := hσm.div_const m
  have hqi : Integrable q μ := hσi.div_const m
  have hq1 : ∫ x, q x ∂μ = 1 := by
    simp only [q]; rw [integral_div]; exact div_self hm0.ne'
  -- the new sizes
  set G : Set Ω := {x | 0 < s₀ x ∧ ε * q x ≤ vbar} with hG
  have hGm : MeasurableSet G := by
    have h1 : MeasurableSet {x | 0 < s₀ x} := measurableSet_lt measurable_const hσm
    have h2 : MeasurableSet {x | ε * q x ≤ vbar} :=
      measurableSet_le (hqm.const_mul ε) measurable_const
    exact h1.inter h2
  have hGae : ∀ᵐ x ∂μ, x ∈ G := by filter_upwards [hσ0, hcap] with x h1 h2 using ⟨h1, h2⟩
  have hq0 : ∀ x ∈ G, 0 < q x := fun x hx => div_pos hx.1 hm0
  classical
  let s : Ω → ℝ := fun x => if x ∈ G then tailInv ν (ε * q x) else ρ
  have hsG : ∀ x ∈ G, tail ν (s x) = ε * q x ∧ ∀ c, s x ≤ c ↔ tail ν c ≤ ε * q x := by
    intro x hx
    simp only [s, hx, ite_true]
    exact tailInv_spec hc (mul_pos hε (hq0 x hx)) (hx.2.trans_lt hv1)
  have hsm : Measurable s := by
    refine measurable_of_Iic fun c => ?_
    have h1 : s ⁻¹' Iic c = (G ∩ {x | tail ν c ≤ ε * q x}) ∪ (Gᶜ ∩ {_x | ρ ≤ c}) := by
      ext x
      by_cases hx : x ∈ G
      · simp only [mem_preimage, mem_Iic, (hsG x hx).2 c, mem_union, mem_inter_iff, hx, true_and,
          mem_compl_iff, not_true, false_and, or_false, mem_ofPred_eq]
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hx, false_and, mem_compl_iff,
          not_false_iff, true_and, false_or, mem_ofPred_eq, s, ite_false]
    rw [h1]
    exact (hGm.inter (measurableSet_le measurable_const (hqm.const_mul ε))).union
      (hGm.compl.inter (MeasurableSet.const _))
  -- lower and upper bounds of the gain in one context
  have hlow : ∀ x ∈ G, W * (q x * Real.log (q x)) ≤ (ρ - s x) * s₀ x := by
    intro x hx
    have h1 := tangent hconv hd (by rw [hρ]; exact hε) (s := s x)
      (by rw [(hsG x hx).1]; exact mul_pos hε (hq0 x hx))
    rw [hρ, (hsG x hx).1, Real.log_mul hε.ne' (hq0 x hx).ne'] at h1
    have h2 : Real.log (q x) / lam ≤ ρ - s x := by rw [div_le_iff₀ hlam]; linarith
    have h3 : W * q x = s₀ x / lam := by
      change m / lam * (s₀ x / m) = _
      field_simp
    calc W * (q x * Real.log (q x)) = Real.log (q x) / lam * s₀ x := by
          rw [← mul_assoc, h3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hx.1.le
  have hupp : ∀ x ∈ G, (ρ - s x) * s₀ x ≤ |ρ - tailInv ν vbar| * s₀ x := by
    intro x hx
    refine mul_le_mul_of_nonneg_right ?_ hx.1.le
    have h1 := tailInv_spec hc (hε.trans hv) hv1
    have h2 : tailInv ν vbar ≤ s x := (h1.2 _).2 (by rw [(hsG x hx).1]; exact hx.2)
    exact (sub_le_sub_left h2 ρ).trans (le_abs_self _)
  have hW : 0 < W := div_pos hm0 hlam
  have hent : ∀ x ∈ G, q x - 1 ≤ q x * Real.log (q x) := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 (hq0 x hx))
    rw [Real.log_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hq0 x hx).le
    rw [mul_sub, mul_inv_cancel₀ (hq0 x hx).ne'] at h2
    linarith
  have hgm : Measurable fun x => (ρ - s x) * s₀ x := (measurable_const.sub hsm).mul hσm
  have hbd : Integrable (fun x => W + |ρ - tailInv ν vbar| * s₀ x) μ :=
    (integrable_const W).add (hσi.const_mul _)
  have hgi : Integrable (fun x => (ρ - s x) * s₀ x) μ := by
    refine hbd.mono' hgm.aestronglyMeasurable ?_
    filter_upwards [hGae] with x hx
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hlow x hx
    have h2 := hupp x hx
    have h3 := mul_le_mul_of_nonneg_left (hent x hx) hW.le
    have h4 : 0 ≤ W * q x := mul_nonneg hW.le (hq0 x hx).le
    have h5 : 0 ≤ |ρ - tailInv ν vbar| * s₀ x := mul_nonneg (abs_nonneg _) hx.1.le
    constructor <;> nlinarith
  have hentm : Measurable fun x => q x * Real.log (q x) := hqm.mul (Real.measurable_log.comp hqm)
  have henti : Integrable (fun x => q x * Real.log (q x)) μ := by
    have h6 : Integrable (fun x => W * (q x * Real.log (q x))) μ := by
      refine hbd.mono' (hentm.const_mul W).aestronglyMeasurable ?_
      filter_upwards [hGae] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hlow x hx
      have h2 := hupp x hx
      have h3 := mul_le_mul_of_nonneg_left (hent x hx) hW.le
      have h4 : 0 ≤ W * q x := mul_nonneg hW.le (hq0 x hx).le
      have h5 : 0 ≤ |ρ - tailInv ν vbar| * s₀ x := mul_nonneg (abs_nonneg _) hx.1.le
      constructor <;> nlinarith
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hW.ne') _).1 h6
  refine ⟨?_, ?_, ?_⟩
  · rw [Ctx.EV, integral_congr_ae (g := fun _ => ε)]
    · simp
    · filter_upwards [hσ0] with x hx
      rw [hP, costCtx_V hx, hρ]
  · refine ⟨fun x => fbar x (y₀ x) + s x * σ x (y₀ x), ?_, ?_, ?_⟩
    · have ht : (fun x => fbar x (y₀ x) + s x * σ x (y₀ x)) =
          fun x => (fbar x (y₀ x) + ρ * σ x (y₀ x)) - (ρ - s x) * s₀ x := by
        ext x; simp only [s₀]; ring
      have hy : Measurable y₀ := measurable_fst.comp h₀.meas
      have ht₀ : Measurable fun x => fbar x (y₀ x) + ρ * σ x (y₀ x) := measurable_snd.comp h₀.meas
      refine ⟨hy.prodMk (by rw [ht]; exact ht₀.sub hgm), fun x => ⟨(h₀.mem x).1, ?_⟩, ?_, ?_⟩
      · by_cases hx : x ∈ G
        · rw [hP, costCtx_V hx.1, (hsG x hx).1]; exact hx.2
        · have h1 : s x = ρ := by simp [s, hx]
          simp only [h1]; exact (h₀.mem x).2
      · change Integrable (fun x => fbar x (y₀ x) + s x * σ x (y₀ x)) μ
        rw [ht]; exact h₀.int_h.sub hgi
      · refine (hqi.const_mul ε).congr ?_
        filter_upwards [hGae] with x hx
        rw [hP, costCtx_V hx.1, (hsG x hx).1]
    · rw [Ctx.EV, integral_congr_ae (g := fun x => ε * q x), integral_const_mul, hq1, mul_one]
      filter_upwards [hGae] with x hx
      rw [hP, costCtx_V hx.1, (hsG x hx).1]
    · have h1 : ∫ x, (fbar x (y₀ x) + s x * σ x (y₀ x)) ∂μ =
          ∫ x, (fbar x (y₀ x) + ρ * σ x (y₀ x)) ∂μ - ∫ x, (ρ - s x) * s₀ x ∂μ := by
        have h3 : Integrable (fun x => fbar x (y₀ x) + ρ * σ x (y₀ x)) μ := h₀.int_h
        rw [← integral_sub h3 hgi]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change _ = (fbar x (y₀ x) + ρ * σ x (y₀ x)) - _
        simp only [s₀]; ring
      have h2 : W * ∫ x, q x * Real.log (q x) ∂μ ≤ ∫ x, (ρ - s x) * s₀ x ∂μ := by
        rw [← integral_const_mul]
        exact integral_mono_ae (henti.const_mul W) hgi (hGae.mono hlow)
      rw [h1]; linarith
  · -- the entropy is positive unless the spread is constant
    have h1 : ∫ x, (q x * Real.log (q x) - (q x - 1)) ∂μ = ∫ x, q x * Real.log (q x) ∂μ := by
      have h3 : Integrable (fun x => q x - 1) μ := hqi.sub (integrable_const _)
      rw [integral_sub henti h3, integral_sub hqi (integrable_const _), hq1]
      simp
    have h2 : 0 ≤ᵐ[μ] fun x => q x * Real.log (q x) - (q x - 1) :=
      hGae.mono fun x hx => sub_nonneg.2 (hent x hx)
    rcases (integral_nonneg_of_ae h2).eq_or_lt with h3 | h3
    · right
      rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae h2 (henti.sub (hqi.sub (integrable_const _)))] at h3
      filter_upwards [h3, hGae] with x h4 hx
      by_contra hne
      have h5 : (q x)⁻¹ ≠ 1 := fun h => hne (by
        have h6 : q x = 1 := inv_eq_one.1 h
        simp only [q] at h6
        exact (div_eq_one_iff_eq hm0.ne').1 h6)
      have h6 := Real.log_lt_sub_one_of_pos (inv_pos.2 (hq0 x hx)) h5
      rw [Real.log_inv] at h6
      have h7 := mul_lt_mul_of_pos_left h6 (hq0 x hx)
      rw [mul_sub, mul_inv_cancel₀ (hq0 x hx).ne'] at h7
      simp only [Pi.zero_apply] at h4
      linarith
    · left
      rw [h1] at h3
      exact mul_pos hW h3

end SL.Targets

#print axioms SL.Targets.theil
