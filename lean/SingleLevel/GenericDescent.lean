import SingleLevel.GenericLocal

/-! Descent directions at a decision, to first and to second order, used for Corollary 20. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- If `f(0) = 0` and the derivative along the line vanishes at zero and is differentiable there, `f`
grows at most quadratically. -/
lemma quadratic_bound {f h : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (h t) t)
    (h0 : h 0 = 0) (hh : DifferentiableAt ℝ h 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ f 0 + K * t ^ 2 := by
  obtain ⟨K, hK⟩ := hh.isBigO_sub.bound
  rw [h0] at hK
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hf.and hK)
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (h x) x ∧ ‖h x - 0‖ ≤ K * ‖x - 0‖ := by
    intro x hx
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt ht.2
  have := (convex_Icc (0 : ℝ) t).image_sub_le_mul_sub_of_deriv_le (f := f) (C := max K 0 * t)
    (fun x hx => (hin x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hin x (interior_subset hx)).1.differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      have h1 := hin x hx'
      rw [h1.1.deriv]
      have h2 := h1.2
      rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx'.1] at h2
      calc h x ≤ |h x| := le_abs_self _
        _ ≤ K * x := h2
        _ ≤ max K 0 * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx'.1
        _ ≤ max K 0 * t := mul_le_mul_of_nonneg_left hx'.2 (le_max_right _ _))
    0 ⟨le_rfl, ht.1.le⟩ t ⟨ht.1.le, le_rfl⟩ ht.1.le
  nlinarith

/-- A function with negative continuous derivative falls at least linearly near a point. -/
lemma linear_fall {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T) (hT' : ∀ x, deriv T x < 0) (x₀ : ℝ) :
    ∃ α : ℝ, 0 < α ∧ ∃ r : ℝ, 0 < r ∧ ∀ x h, |x - x₀| < r → 0 ≤ h → h < r →
      T (x + h) ≤ T x - α * h := by
  have hd : Differentiable ℝ T := hT.differentiable (by norm_num)
  have hc : Continuous (deriv T) := hT.continuous_deriv (by norm_num)
  have h1 : deriv T x₀ < deriv T x₀ / 2 := by linarith [hT' x₀]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (gt_mem_nhds h1))
  refine ⟨-(deriv T x₀ / 2), by linarith [hT' x₀], r / 2, half_pos hr, fun x h hx h0 hh => ?_⟩
  have hx := abs_lt.1 hx
  have := (convex_Icc x (x + h)).image_sub_le_mul_sub_of_deriv_le (f := T) (C := deriv T x₀ / 2)
    hd.continuous.continuousOn hd.differentiableOn
    (fun y hy => by
      have hy := interior_subset hy
      refine (hball ?_).le
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hx.1, hx.2])
    x ⟨le_rfl, by linarith⟩ (x + h) ⟨by linarith, le_rfl⟩ (by linarith)
  linarith

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

lemma tendsto_line (z p : V n) : Tendsto (fun t : ℝ => z + t • p) (𝓝[>] 0) (𝓝 z) := by
  have : Continuous (fun t : ℝ => z + t • p) := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A direction that stays in `Z`, lowers the cost and leads to risk below `ε` gives a better
decision. -/
lemma better_of_dir [Finite J] [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {c z p : V n} {ε : ℝ}
    (hz : z ∈ P.Z) (hcalm : P.Calm b z)
    (hp : ∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, p⟫_ℝ ≤ 0) (hc : ⟪c, p⟫_ℝ < 0)
    (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, P.risk T b (z + t • p) < ε) :
    ∃ z' ∈ P.Z, P.Calm b z' ∧ P.risk T b z' < ε ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ := by
  have h2 := (tendsto_line z p).eventually ((P.isOpen_calm b).mem_nhds hcalm)
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ :=
    (((eventually_feas hz hp).and h2).and hr |>.and self_mem_nhdsWithin).exists
  have h4 : 0 < t := h4
  refine ⟨_, h1, h2, h3, ?_⟩
  rw [inner_add_right, inner_smul_right]
  nlinarith [mul_neg_of_pos_of_neg h4 hc]

lemma risk_lt_of_lt [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z : V n} {ε : ℝ}
    (hcalm : P.Calm b z) (hr : P.risk T b z < ε) (p : V n) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, P.risk T b (z + t • p) < ε :=
  (tendsto_line z p).eventually ((P.continuousAt_risk hT hcalm).eventually (gt_mem_nhds hr))

lemma hasDerivAt_partRisk_line {T : ℝ → ℝ} (hT : Differentiable ℝ T) {b : L → ℝ} {A : Finset L}
    {z p : V n} {t : ℝ} (h : ∀ l ∈ A, 0 < P.spread l (z + t • p)) :
    HasDerivAt (fun t : ℝ => P.partRisk A T b (z + t • p))
      ⟪P.partGrad A T (fun l => P.slack b l (z + t • p)) (z + t • p), p⟫_ℝ t := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • p) ((1 : ℝ) • p) t :=
    ((hasDerivAt_id t).smul_const p).const_add z
  rw [one_smul] at h1
  exact (P.hasFDerivAt_partRisk hT h).comp_hasDerivAt t h1

/-- **First order.** A direction with negative derivative of the smooth part of the risk lowers the
total risk, whatever the constraints without uncertainty do. -/
lemma risk_first [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z p : V n} {ε : ℝ}
    (hcalm : P.Calm b z) (hr : P.risk T b z ≤ ε)
    (hp : ⟪P.partGrad (P.act z) T (fun l => P.slack b l z) z, p⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, P.risk T b (z + t • p) < ε := by
  obtain ⟨C, hC, h1⟩ := P.risk_le_part hT hcalm p
  set D := ⟪P.partGrad (P.act z) T (fun l => P.slack b l z) z, p⟫_ℝ with hD
  have hd : HasDerivAt (fun t : ℝ => P.partRisk (P.act z) T b (z + t • p)) D 0 := by
    have := P.hasDerivAt_partRisk_line hT.diff (b := b) (A := P.act z) (z := z) (p := p) (t := 0)
      (fun l hl => by simpa using P.mem_act.1 hl)
    simpa using this
  have hs := hd.tendsto_slope_zero_right
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, C * t < -D / 2 := by
    have : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => C * t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, hs.eventually (gt_mem_nhds (show D < D / 2 by linarith)),
    self_mem_nhdsWithin] with t e1 e2 e3 ht
  have ht : 0 < t := ht
  have e1 := e1 b fun _ => le_rfl
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at e3
  rw [← P.risk_eq_part hcalm, inv_mul_lt_iff₀ ht] at e3
  nlinarith

lemma differentiableAt_slack_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : F → V n} {q : F} {i : L} {b : L → ℝ} (hζ : DifferentiableAt ℝ ζ q)
    (h : 0 < P.spread i (ζ q)) : DifferentiableAt ℝ (fun q => P.slack b i (ζ q)) q := by
  have h1 : DifferentiableAt ℝ (P.slack b i ∘ ζ) q :=
    (P.hasFDerivAt_slack h).differentiableAt.comp q hζ
  exact h1

/-- **Second order**, inequality (eq:sqrt) in the paper along the curve `t = θ τ²`. If the smooth part
of the risk is stationary in the direction `p`, a step `τ` along `p` is paid for by a relaxation
`θ τ²` of the right-hand side. -/
lemma risk_second [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z p : V n} {ε : ℝ}
    (hcalm : P.Calm b z) (hr : P.risk T b z ≤ ε) {l₀ : L} (hl₀ : 0 < P.spread l₀ z)
    (hp : ⟪P.partGrad (P.act z) T (fun l => P.slack b l z) z, p⟫_ℝ = 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      P.risk T (fun l => b l + θ * τ ^ 2) (z + τ • p) < ε := by
  classical
  obtain ⟨C, hC, h1⟩ := P.risk_le_part hT hcalm p
  have hline : Tendsto (fun t : ℝ => z + t • p) (𝓝 0) (𝓝 z) := by
    have : Continuous (fun t : ℝ => z + t • p) := by fun_prop
    simpa using this.tendsto 0
  have hsp : ∀ᶠ t : ℝ in 𝓝 0, ∀ l ∈ P.act z, 0 < P.spread l (z + t • p) :=
    (Finset.eventually_all _).2 fun l hl => hline.eventually (P.eventually_spread (P.mem_act.1 hl))
  -- the smooth part grows at most quadratically
  obtain ⟨K, hK, h2⟩ := quadratic_bound
    (f := fun t : ℝ => P.partRisk (P.act z) T b (z + t • p))
    (h := fun t => ⟪P.partGrad (P.act z) T (fun l => P.slack b l (z + t • p)) (z + t • p), p⟫_ℝ)
    (hsp.mono fun t ht => P.hasDerivAt_partRisk_line hT.diff ht) (by simpa using hp) (by
      have hz0 : DifferentiableAt ℝ (fun t : ℝ => z + t • p) 0 := by fun_prop
      refine DifferentiableAt.inner ℝ ?_ (differentiableAt_const _)
      have hpos : ∀ i ∈ P.act z, 0 < P.spread i (z + (0 : ℝ) • p) := fun i hi => by
        simpa using P.mem_act.1 hi
      exact P.differentiableAt_partGrad hT.smooth (fun i hi =>
        P.differentiableAt_slack_comp hz0 (hpos i hi)) hz0 hpos)
  -- one constraint gains at a linear rate from the relaxation
  obtain ⟨α, hα, r, hr0, hfall⟩ := linear_fall hT.smooth hT.deriv_neg (P.slack b l₀ z)
  set σ := P.spread l₀ z with hσ
  have hθ : 0 < (C + K + 1) * (2 * σ) / α := by positivity
  set θ := (C + K + 1) * (2 * σ) / α with hθdef
  refine ⟨θ, hθ, ?_⟩
  have hline' : Tendsto (fun t : ℝ => z + t • p) (𝓝[>] 0) (𝓝 z) := tendsto_line z p
  have e3 : ∀ᶠ τ : ℝ in 𝓝[>] 0, P.spread l₀ (z + τ • p) < 2 * σ :=
    hline'.eventually ((P.continuous_spread l₀).continuousAt.eventually
      (gt_mem_nhds (by rw [← hσ]; linarith)))
  have e4 : ∀ᶠ τ : ℝ in 𝓝[>] 0, |P.slack b l₀ (z + τ • p) - P.slack b l₀ z| < r := by
    have := hline'.eventually ((P.hasFDerivAt_slack (b := b) hl₀).continuousAt.eventually
      (Metric.ball_mem_nhds _ hr0))
    exact this.mono fun τ h => by simpa [Real.dist_eq] using h
  have e5 : ∀ᶠ τ : ℝ in 𝓝[>] 0, θ * τ ^ 2 / P.spread l₀ (z + τ • p) < r := by
    have h3 : Tendsto (fun τ : ℝ => θ * τ ^ 2 / P.spread l₀ (z + τ • p)) (𝓝[>] 0)
        (𝓝 (θ * 0 ^ 2 / P.spread l₀ z)) := by
      refine Tendsto.div ?_ (((P.continuous_spread l₀).tendsto z).comp hline') hl₀.ne'
      have : Continuous fun τ : ℝ => θ * τ ^ 2 := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h3.eventually (gt_mem_nhds ?_)
    simpa using hr0
  filter_upwards [h1, h2, hsp.filter_mono nhdsWithin_le_nhds, e3, e4, e5, self_mem_nhdsWithin]
    with τ g1 g2 g3 g4 g5 g6 hτ
  have hτ : 0 < τ := hτ
  have g1 := g1 (fun l => b l + θ * τ ^ 2) fun l => by
    have : 0 ≤ θ * τ ^ 2 := by positivity
    linarith
  simp only [zero_smul, add_zero] at g2
  rw [← P.risk_eq_part hcalm] at g2
  have hl₀A : l₀ ∈ P.act z := P.mem_act.2 hl₀
  have hsl : ∀ l, P.slack (fun l => b l + θ * τ ^ 2) l (z + τ • p) =
      P.slack b l (z + τ • p) + θ * τ ^ 2 / P.spread l (z + τ • p) := fun l => by
    simp only [slack]; ring
  have g7 : P.partRisk (P.act z) T (fun l => b l + θ * τ ^ 2) (z + τ • p) ≤
      P.partRisk (P.act z) T b (z + τ • p) - (C + K + 1) * τ ^ 2 := by
    unfold partRisk
    rw [← Finset.add_sum_erase _ _ hl₀A, ← Finset.add_sum_erase (P.act z) _ hl₀A]
    have k1 : ∑ l ∈ (P.act z).erase l₀, T (P.slack (fun l => b l + θ * τ ^ 2) l (z + τ • p)) ≤
        ∑ l ∈ (P.act z).erase l₀, T (P.slack b l (z + τ • p)) := by
      refine Finset.sum_le_sum fun l hl => hT.anti.antitone ?_
      rw [hsl]
      have := g3 l (Finset.mem_of_mem_erase hl)
      have : 0 ≤ θ * τ ^ 2 / P.spread l (z + τ • p) := by positivity
      linarith
    have hs0 := g3 l₀ hl₀A
    have k2 := hfall _ (θ * τ ^ 2 / P.spread l₀ (z + τ • p)) g5 (by positivity) g6
    rw [← hsl] at k2
    have k3 : (C + K + 1) * τ ^ 2 ≤ α * (θ * τ ^ 2 / P.spread l₀ (z + τ • p)) := by
      have : (C + K + 1) * τ ^ 2 = α * (θ * τ ^ 2 / (2 * σ)) := by
        rw [hθdef]; field_simp
      rw [this]
      gcongr
    linarith
  have : 0 < τ ^ 2 := by positivity
  nlinarith

end Ell
end SL
