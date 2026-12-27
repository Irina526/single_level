import SingleLevel.LearnTrainExist
import SingleLevel.LearnSplitOther

/-! Theorem 1(c) of the note for trained sets, and Theorem 1(a), (b), (c) in one statement. -/

section

/-! Part (c) of Theorem 1 of `research_group/learnmult_theorem/theorem.tex` (version 2) for trained sets. If
the weights are not proportional to the hazards, then for some `c > 0`, with probability tending to one,
every trained set has `C(ŝ) ≥ C(s⋆) + c`. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]

/-- A direction in which the cost and the expected hinge function both decrease. -/
lemma exists_descent (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) {w : L → ℝ}
    (hne : ¬ ∃ t, ∀ l, w l = t * S.haz l) :
    ∃ η : L → ℝ, S.g ⬝ᵥ η = -1 ∧ (fun l => w l * S.p l) ⬝ᵥ η = 1 := by
  have hh := h.haz_pos hp
  have hκ := h.κ_pos
  obtain ⟨l, k, hlk⟩ : ∃ l k, w l * S.haz k ≠ w k * S.haz l := by
    by_contra hno
    push Not at hno
    refine hne ?_
    rcases isEmpty_or_nonempty L with hL | ⟨⟨k⟩⟩
    · exact ⟨0, fun l => hL.elim l⟩
    · exact ⟨w k / S.haz k, fun l => by have := hno l k; field_simp [(hh k).ne']; linarith⟩
  set D := S.g l * (w k * S.p k) - S.g k * (w l * S.p l) with hD
  have hD0 : D ≠ 0 := by
    have e : D = -(S.κ * S.p l * S.p k * (w l * S.haz k - w k * S.haz l)) := by
      rw [hD, h.g_eq hp k, h.g_eq hp l]; ring
    have h1 : S.κ * S.p l * S.p k ≠ 0 := by have := hp l; have := hp k; positivity
    rw [e, neg_ne_zero]
    exact mul_ne_zero h1 (sub_ne_zero.2 hlk)
  refine ⟨Pi.single l ((-(w k * S.p k) - S.g k) / D) + Pi.single k ((S.g l + w l * S.p l) / D), ?_, ?_⟩
  · rw [dotProduct_add, dotProduct_single, dotProduct_single]
    field_simp
    rw [hD]; ring
  · rw [dotProduct_add, dotProduct_single, dotProduct_single]
    field_simp
    rw [hD]; ring

/-- The derivative of `H` at points where the tail is continuous. -/
lemma Hm_hasDeriv [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (w η : L → ℝ) :
    HasDerivAt (fun τ : ℝ => S.Hm w (S.s₀ + τ • η)) (-((fun l => w l * S.p l) ⬝ᵥ η)) 0 := by
  have := hS.prob
  have h1 : ∀ l, HasDerivAt (fun τ : ℝ => w l * mexc S.μ ((S.s₀ + τ • η) l)) (w l * (-S.p l * η l)) 0 :=
    fun l => by
    have h2 := mexc_hasDeriv hS.spherical hM.memLp hS.tail (S.norm_dirz (h.pos₀ l))
      (h.smooth_tail l).continuousAt
    have h3 : HasDerivAt (fun τ : ℝ => (S.s₀ + τ • η) l) (η l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η l)).const_add (S.s₀ l)
    have h4 : HasDerivAt (mexc S.μ) (-S.T (S.s₀ l)) ((fun τ : ℝ => (S.s₀ + τ • η) l) 0) := by
      simpa using h2
    exact (h4.comp (0 : ℝ) h3).const_mul (w l)
  have h5 := HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h1 l
  refine h5.congr_deriv ?_
  rw [dotProduct, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma Hm_continuousAt [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (w : L → ℝ) :
    ∀ᶠ s in 𝓝 S.s₀, ContinuousAt (S.Hm w) s := by
  have := hS.prob
  have h1 : ∀ᶠ s in 𝓝 S.s₀, ∀ l, ContinuousAt S.T (s l) := eventually_all.2 fun l =>
    ((continuous_apply l).tendsto S.s₀).eventually
      (((h.smooth_tail l).eventually (by norm_num)).mono fun t ht => ht.continuousAt)
  filter_upwards [h1] with s hs
  unfold Hm
  refine tendsto_finsetSum _ fun l _ => ?_
  have h2 := (mexc_hasDeriv hS.spherical hM.memLp hS.tail (S.norm_dirz (h.pos₀ l)) (hs l)).continuousAt
  exact (ContinuousAt.comp (f := fun s : L → ℝ => s l) (g := mexc S.μ) h2
    (continuous_apply l).continuousAt).const_mul _

lemma cost_deriv (η : L → ℝ) : fderiv ℝ S.cost S.s₀ η = S.g ⬝ᵥ η := by
  have h1 : η = ∑ k, η k • (Pi.single k 1 : L → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single η]
    exact Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1, map_sum]
  rw [dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- One step `τ η` lowers the cost and the expected hinge function by a fixed amount, for all starting
points near `s⋆`. -/
lemma exists_step [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) {w : L → ℝ}
    (hne : ¬ ∃ t, ∀ l, w l = t * S.haz l) {r : ℝ} (hr : 0 < r) :
    ∃ x : L → ℝ, ∃ c₁ > 0, ∃ ρ' > 0, ρ' ≤ r ∧ ∀ δ : L → ℝ, ‖δ‖ ≤ ρ' → ‖δ + x‖ ≤ r ∧
      S.Ct (δ + x) < S.Ct δ ∧ S.Hm w (S.s₀ + (δ + x)) ≤ S.Hm w (S.s₀ + δ) - c₁ := by
  have hp := hS.p_pos h
  obtain ⟨η, h1, h2⟩ := exists_descent h hp hne
  have d1 : HasDerivAt (fun τ : ℝ => S.cost (S.s₀ + τ • η)) (-1) 0 := by
    have h3 : HasFDerivAt S.cost (fderiv ℝ S.cost S.s₀) (S.s₀ + (0 : ℝ) • η) := by
      rw [zero_smul, add_zero]
      exact (h.smooth_cost.differentiableAt (by norm_num)).hasFDerivAt
    have h4 : HasDerivAt (fun τ : ℝ => S.s₀ + τ • η) η 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add S.s₀
    have h5 := h3.comp_hasDerivAt (0 : ℝ) h4
    refine h5.congr_deriv ?_
    have h6 := cost_deriv (S := S) η
    rw [h6, h1]
  have d2 : HasDerivAt (fun τ : ℝ => S.Hm w (S.s₀ + τ • η)) (-1) 0 := by
    have := Hm_hasDeriv h hS hM w η
    rwa [h2] at this
  have hlt : ∀ {f : ℝ → ℝ}, HasDerivAt f (-1) 0 → ∀ᶠ τ in 𝓝[>] (0 : ℝ), f τ < f 0 := fun {f} hf => by
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))
    filter_upwards [h3.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)), self_mem_nhdsWithin]
      with τ h4 h5
    have h6 : 0 < τ := h5
    rw [slope_def_field, sub_zero, div_neg_iff] at h4
    rcases h4 with ⟨-, h4⟩ | ⟨h4, -⟩ <;> linarith
  have hx0 : Tendsto (fun τ : ℝ => S.s₀ + τ • η) (𝓝[>] 0) (𝓝 S.s₀) := by
    have : Continuous fun τ : ℝ => S.s₀ + τ • η := by fun_prop
    have h3 := this.tendsto 0
    rw [zero_smul, add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hcost : ∀ᶠ s in 𝓝 S.s₀, ContinuousAt S.cost s :=
    (h.smooth_cost.eventually (by norm_num)).mono fun s hs => hs.continuousAt
  have hball : ∀ᶠ s in 𝓝 S.s₀, ‖s - S.s₀‖ < r / 2 := by
    filter_upwards [Metric.ball_mem_nhds S.s₀ (half_pos hr)] with s hs
    simpa [dist_eq_norm] using hs
  obtain ⟨τ, a1, a2, a3, a4, a5⟩ := ((hlt d1).and ((hlt d2).and ((hx0.eventually hcost).and
    ((hx0.eventually (Hm_continuousAt h hS hM w)).and (hx0.eventually hball))))).exists
  simp only [zero_smul, add_zero] at a1 a2
  rw [add_sub_cancel_left] at a5
  set x := τ • η with hx
  set c₁ := (S.Hm w S.s₀ - S.Hm w (S.s₀ + x)) / 2 with hc₁
  have hc₁0 : 0 < c₁ := by rw [hc₁]; linarith
  -- continuity in the starting point
  have sh : ∀ {f : (L → ℝ) → ℝ}, ContinuousAt f (S.s₀ + x) → ContinuousAt f S.s₀ →
      Tendsto (fun δ : L → ℝ => f (S.s₀ + (δ + x)) - f (S.s₀ + δ)) (𝓝 0)
        (𝓝 (f (S.s₀ + x) - f S.s₀)) := fun {f} hf hf' => by
    have t1 : Tendsto (fun δ : L → ℝ => S.s₀ + (δ + x)) (𝓝 0) (𝓝 (S.s₀ + x)) := by
      have : Continuous fun δ : L → ℝ => S.s₀ + (δ + x) := by fun_prop
      simpa using this.tendsto 0
    have t2 : Tendsto (fun δ : L → ℝ => S.s₀ + δ) (𝓝 0) (𝓝 S.s₀) := by
      have : Continuous fun δ : L → ℝ => S.s₀ + δ := by fun_prop
      simpa using this.tendsto 0
    exact (hf.tendsto.comp t1).sub (hf'.tendsto.comp t2)
  have b1 := (sh a3 hcost.self_of_nhds).eventually (gt_mem_nhds (sub_neg.2 a1))
  have b2 := (sh a4 (Hm_continuousAt h hS hM w).self_of_nhds).eventually
    (gt_mem_nhds (show S.Hm w (S.s₀ + x) - S.Hm w S.s₀ < -c₁ by linarith))
  obtain ⟨ρ', hρ', hb⟩ := Metric.eventually_nhds_iff.1 (b1.and b2)
  refine ⟨x, c₁, hc₁0, min (ρ' / 2) (r / 2), by positivity, (min_le_right _ _).trans (by linarith),
    fun δ hδ => ?_⟩
  have hδ1 : ‖δ‖ ≤ ρ' / 2 := hδ.trans (min_le_left _ _)
  have hδ2 : ‖δ‖ ≤ r / 2 := hδ.trans (min_le_right _ _)
  obtain ⟨c1, c2⟩ := hb (y := δ) (by rw [dist_zero_right]; linarith)
  refine ⟨(norm_add_le _ _).trans (by linarith), ?_, by linarith⟩
  rw [Ct, Ct]; linarith

/-- Away from `s⋆` the cost of a vector with almost the right total risk exceeds `C(s⋆)`. -/
lemma cost_away [Nonempty L] (h : S.Assumption1) : ∃ m₀ > 0, ∃ r₀ > 0, ∀ δ : L → ℝ, ‖δ‖ ≤ r₀ → ∀ ρ' > 0,
    ρ' ≤ ‖δ‖ → S.κ * |S.Rt δ| ≤ m₀ / 8 * ρ' ^ 2 → S.κ * |S.Rt δ| ≤ m₀ / 4 * ρ' →
      m₀ / 4 * ρ' ^ 2 ≤ S.Ct δ := by
  obtain ⟨m₀, hm₀, hcone⟩ := h.cone
  obtain ⟨K, hK, ρ₁, hρ₁, hR⟩ := R_loc h
  obtain ⟨ρ₂, hρ₂, hq⟩ := q_loc h (m₀ / 8) (by positivity)
  refine ⟨m₀, hm₀, min (min ρ₁ ρ₂) (m₀ / (4 * (K + 1))), by positivity, fun δ hδ ρ' hρ' hδ' h1 h2 => ?_⟩
  have hδ1 := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : ‖δ‖ ≤ m₀ / (4 * (K + 1)) := hδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hδ3
  have hn : 0 < ‖δ‖ := hρ'.trans_le hδ'
  have h3 := hR δ hδ1
  have h4 := hq δ hδ2
  rw [gL_apply] at h3
  have h5 : |S.g ⬝ᵥ δ| < m₀ * ‖δ‖ := by
    have h6 : K * ‖δ‖ ^ 2 ≤ m₀ / 4 * ‖δ‖ := by nlinarith
    have h7 : m₀ / 4 * ρ' ≤ m₀ / 4 * ‖δ‖ := by gcongr
    have h8 : 0 < m₀ * ‖δ‖ := by positivity
    linarith
  have h6 := hcone δ (norm_pos_iff.1 hn) h5
  have h7 : ρ' ^ 2 ≤ ‖δ‖ ^ 2 := by gcongr
  have h8 : S.κ * S.Rt δ ≤ S.κ * |S.Rt δ| := mul_le_mul_of_nonneg_left (le_abs_self _) h.κ_pos.le
  have h9 := (abs_le.1 h4).1
  have h10 : m₀ * ρ' ^ 2 ≤ m₀ * ‖δ‖ ^ 2 := by gcongr
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- The increment of `Ĥ - H` for the weights `w`. -/
noncomputable def Dw (S : Setup n m J L d) (w : L → ℝ) (v : ℕ → Ω → V m) (N : ℕ) (δ : L → ℝ) (ω : Ω) : ℝ :=
  (S.empHinge w (fun i => v i ω) N (S.s₀ + δ) - S.empHinge w (fun i => v i ω) N S.s₀) -
    (S.Hm w (S.s₀ + δ) - S.Hm w S.s₀)

lemma empHinge_lin (w : L → ℝ) (x : ℕ → V m) (N : ℕ) (s : L → ℝ) :
    S.empHinge w x N s = ∑ l, w l * S.empHinge (Pi.single l 1) x N s := by
  have h1 : ∀ l v, S.hinge (Pi.single l 1) s v = max 0 (S.err l (S.z s) v - s l) := fun l v => by
    simp [hinge, Pi.single_apply]
  simp only [empHinge, h1]
  simp only [hinge]
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum, mul_div_assoc]

lemma Hm_lin (w s : L → ℝ) : S.Hm w s = ∑ l, w l * S.Hm (Pi.single l 1) s := by
  simp [Hm, Pi.single_apply]

/-- `Ĥ - H` is small on a ball that does not depend on the weights. -/
lemma Dw_small [IsProbabilityMeasure Pr] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : Sample Pr S.μ v) : ∃ r₀ > 0, ∀ w : L → ℝ, ∀ η > 0, ∀ p > 0,
      Ev Pr p fun N ω => ∀ δ : L → ℝ, ‖δ‖ ≤ r₀ → |S.Dw w v N δ ω| ≤ η := by
  obtain ⟨ρb, hρb, hball⟩ := exists_ball h
  choose ρ hρ hfix using fun l : L => (h.fam_ok hS hM (Pi.single l 1)).exp_fix hv
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l, r ≤ ρ l := eventually_all.2 fun l =>
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hρ l))).mono fun _ h => h.le
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ ρb :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hρb)).mono fun _ h => h.le
  obtain ⟨r₀, hr1, hr2, hr0⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  refine ⟨r₀, hr0, fun w η hη p hp => ?_⟩
  have hW : 0 ≤ ∑ l, |w l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine (ev_all (fun l q hq => hfix l (η / (∑ l, |w l| + 1)) (by positivity) q hq) hp).mono le_rfl
    (Eventually.of_forall fun N ω hω δ hδ => ?_)
  have e : S.Dw w v N δ ω = ∑ l, w l * (S.fam (Pi.single l 1)).Dd S.μ v N δ ω := by
    have e1 : ∀ l, (S.fam (Pi.single l 1)).Dd S.μ v N δ ω = S.Dw (Pi.single l 1) v N δ ω := fun l => by
      rw [Dw, empHinge_sub h hS hM _ v N (hball δ (hδ.trans hr2)).2]; ring
    simp only [e1, Dw]
    rw [empHinge_lin w, empHinge_lin w _ _ S.s₀, Hm_lin w, Hm_lin w S.s₀]
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  calc _ ≤ ∑ l, |w l| * (η / (∑ l, |w l| + 1)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hω l δ (hδ.trans (hr1 l))) (abs_nonneg _)
    _ = (∑ l, |w l|) / (∑ l, |w l| + 1) * η := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 * η := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = η := one_mul _

/-- **Theorem 1(c) of the note (version 2) for trained sets.** There is a radius `r₀ > 0`, which does not
depend on the weights, such that for weights `ω` not proportional to the hazards and every closed ball `𝒩` of
radius `r ≤ r₀` there is a `c > 0` such that, for every `ρ_N → 0`, the probability that some trained set in `𝒩`
has `C(s) < C(s⋆) + c` tends to zero. The weights need not be positive. -/
theorem Assumption1.trained_other [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] :
    ∃ r₀ > 0, ∀ w : L → ℝ, (¬ ∃ t, ∀ l, w l = t * S.haz l) → ∀ r > 0, r ≤ r₀ →
      ∃ c > 0, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun N : ℕ => Pr {ω | ∃ s, S.IsTrainedAt w ρ (Metric.closedBall S.s₀ r)
        (fun i => v i ω) N s ∧ S.cost s < S.cost S.s₀ + c}) atTop (𝓝 0) := by
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨r₁, hr₁, hD⟩ := Dw_small h hS hM hv'
  obtain ⟨m₀, hm₀, r₂, hr₂, haway⟩ := cost_away h
  refine ⟨min r₁ r₂, by positivity, fun w hne r hr hrr => ?_⟩
  obtain ⟨x, c₁, hc₁, ρ', hρ', hρr, hstep⟩ := exists_step h hS hM hne hr
  refine ⟨m₀ / 4 * ρ' ^ 2, by positivity, fun ρ hρ => tendsto_iff_real.2 ?_⟩
  have hκ := h.κ_pos
  have hsm : ∀ᶠ N : ℕ in atTop, S.κ * (ρ N / N) < min (m₀ / 8 * ρ' ^ 2) (m₀ / 4 * ρ') := by
    have h1 := (hρ.div_atTop tendsto_natCast_atTop_atTop).const_mul S.κ
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  have hev : ∀ p > 0, Ev Pr p fun N ω => ¬ ∃ s, S.IsTrainedAt w ρ (Metric.closedBall S.s₀ r)
      (fun i => v' i ω) N s ∧ S.cost s < S.cost S.s₀ + m₀ / 4 * ρ' ^ 2 := fun p hp => by
    refine (hD w (c₁ / 4) (by positivity) p hp).mono le_rfl ?_
    filter_upwards [hsm] with N hN ω hω
    rintro ⟨s, hs, hsc⟩
    set δ := s - S.s₀ with hδ
    have hsδ : S.s₀ + δ = s := by rw [hδ]; abel
    have hδr : ‖δ‖ ≤ r := by simpa [dist_eq_norm] using hs.mem
    rcases le_or_gt ‖δ‖ ρ' with hle | hgt
    · obtain ⟨a1, a2, a3⟩ := hstep δ hle
      have b1 := hω δ (hδr.trans (hrr.trans (min_le_left _ _)))
      have b2 := hω (δ + x) (a1.trans (hrr.trans (min_le_left _ _)))
      rw [Dw, abs_le] at b1 b2
      have b3 := hs.min (S.s₀ + (δ + x)) (by simpa [dist_eq_norm] using a1) (by
        rw [← hsδ]; linarith [b1.1, b2.2])
      rw [Ct, Ct, hsδ] at a2
      linarith
    · have hRt : S.κ * |S.Rt δ| ≤ S.κ * (ρ N / N) := by
        have := hs.size
        rw [Rt, hsδ]; gcongr
      have b1 := haway δ (hδr.trans (hrr.trans (min_le_right _ _))) ρ' hρ' hgt.le
        (hRt.trans (hN.le.trans (min_le_left _ _))) (hRt.trans (hN.le.trans (min_le_right _ _)))
      rw [Ct, hsδ] at b1
      linarith
  have h1 := tendsto_of_ev hev
  refine h1.congr fun N => measureReal_congr ?_
  filter_upwards [hvv] with ω hω
  simp only [not_not, hω]

end Setup
end Learn
end SL

end

section

/-! Theorem 1(a), (b), (c) of `research_group/learnmult_theorem/theorem.tex` (version 2) in one statement,
with one compact neighborhood `𝒩` for all parts. Part (d) is `Assumption1.theorem1d_rv` in
`LearnTrainOrder.lean`. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- **Theorem 1(a), (b), (c) of the note.** Under Assumption 1, for elliptical data with second moments and at
least one constraint, there is a compact neighborhood `𝒩` of `s⋆` with the following properties.

(existence) There is `ρ₀_N → 0` such that for `ρ_N ≥ ρ₀_N` there are measurable `ŝ_N` that are price splits, and
measurable `ŝ_N` that are trained sets, with probability tending to one, both with the hazards as weights.

(limits) For every `ρ_N → 0`, `N [C(ŝ_N) - C(s⋆)]` tends in law to `½ Xᵀ ℋ_B X` for every choice of price splits
and to `½ (X^tr)ᵀ ℋ_B X^tr` for every choice of trained sets, where `X ~ N(0, 𝒜_B⁻¹ Γ_B 𝒜_B⁻¹)` and
`X^tr ~ N(0, 𝒜_B⁻¹ Γ^tr_B 𝒜_B⁻¹)`. The random variables `C(ŝ_N)` must be measurable.

(other weights) If the positive numbers `ω_l` are not proportional to the hazards, there is `c > 0` such that
for every `ρ_N → 0`, with probability tending to one, every price split and every trained set in `𝒩` has
`C(s) ≥ C(s⋆) + c`. -/
theorem Assumption1.theorem1abc [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {Pr₁ : Measure Ω₁} {Pr₂ : Measure Ω₂} [IsProbabilityMeasure Pr₁]
    [IsProbabilityMeasure Pr₂] {X : Ω₁ → V d} {Xtr : Ω₂ → V d}
    (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr₁)
    (hXtr : HasLaw Xtr (multivariateGaussian 0 (S.covX S.GamTr)) Pr₂) :
    ∃ 𝒩 : Set (L → ℝ), IsCompact 𝒩 ∧ 𝒩 ∈ 𝓝 S.s₀ ∧
      (∃ ρ₀ : ℕ → ℝ, (∀ N, 0 < ρ₀ N) ∧ Tendsto ρ₀ atTop (𝓝 0) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ N in atTop, ρ₀ N ≤ ρ N) →
          (∃ ŝ : ℕ → Ω → L → ℝ, (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
            S.IsPriceSplit S.haz ρ 𝒩 v Pr ŝ) ∧
          ∃ ŝ : ℕ → Ω → L → ℝ, (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
            S.IsTrained S.haz ρ 𝒩 v Pr ŝ) ∧
      (∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
        (∀ N, AEMeasurable (fun ω => S.cost (ŝ N ω)) Pr) →
        (S.IsPriceSplit S.haz ρ 𝒩 v Pr ŝ →
          TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
            (fun ω => S.half (X ω)) (fun _ => Pr) Pr₁) ∧
        (S.IsTrained S.haz ρ 𝒩 v Pr ŝ →
          TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
            (fun ω => S.half (Xtr ω)) (fun _ => Pr) Pr₂)) ∧
      ∀ w : L → ℝ, (∀ l, 0 < w l) → (¬ ∃ t, ∀ l, w l = t * S.haz l) →
        ∃ c > 0, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) →
          Tendsto (fun N : ℕ => Pr {ω | ∃ s, (S.IsPriceSplitAt w ρ 𝒩 (fun i => v i ω) N s ∨
            S.IsTrainedAt w ρ 𝒩 (fun i => v i ω) N s) ∧ S.cost s < S.cost S.s₀ + c}) atTop (𝓝 0) := by
  obtain ⟨𝒰₁, h𝒰₁, ha⟩ := h.theorem1a hS hv hX
  obtain ⟨r₁, hr₁, hb⟩ := h.theorem1b hS hM hv hXtr
  obtain ⟨𝒰₂, h𝒰₂, hc⟩ := h.price_split_other hS hv
  obtain ⟨r₂, hr₂, hd⟩ := h.trained_other hS hM hv
  obtain ⟨r₃, hr₃, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h𝒰₁ h𝒰₂)
  set r := min r₃ (min r₁ r₂) with hr
  have hr0 : 0 < r := by positivity
  have hrsub : Metric.closedBall S.s₀ r ⊆ 𝒰₁ ∩ 𝒰₂ :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hsub
  have e1 : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hnh : Metric.closedBall S.s₀ r ∈ 𝓝 S.s₀ := Metric.closedBall_mem_nhds _ hr0
  obtain ⟨⟨ρa, a1, a2, a3⟩, a4⟩ := ha _ hnh (hrsub.trans Set.inter_subset_left)
  obtain ⟨⟨ρb, b1, b2, b3⟩, b4⟩ := hb r hr0 e1
  refine ⟨Metric.closedBall S.s₀ r, isCompact_closedBall _ _, hnh, ⟨fun N => max (ρa N) (ρb N),
    fun N => lt_max_of_lt_left (a1 N), by simpa using a2.max b2, fun ρ hρ =>
      ⟨a3 ρ (hρ.mono fun N hN => (le_max_left _ _).trans hN),
        b3 ρ (hρ.mono fun N hN => (le_max_right _ _).trans hN)⟩⟩,
    fun ρ hρ ŝ hm => ⟨fun hs => a4 ρ hρ ŝ hs hm, fun hs => b4 ρ hρ ŝ hs hm⟩, fun w hw hne => ?_⟩
  obtain ⟨c₁, hc₁, h1⟩ := hc w hw hne
  obtain ⟨c₂, hc₂, h2⟩ := hd w hne r hr0 e2
  refine ⟨min c₁ c₂, by positivity, fun ρ hρ => ?_⟩
  have h3 := (h1 _ (hrsub.trans Set.inter_subset_right) ρ hρ).add (h2 ρ hρ)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun N => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨s, hs | hs, hsc⟩
  · exact Or.inl ⟨s, hs, hsc.trans_le (by gcongr; exact min_le_left _ _)⟩
  · exact Or.inr ⟨s, hs, hsc.trans_le (by gcongr; exact min_le_right _ _)⟩

end Setup
end Learn
end SL

end

#print axioms SL.Learn.Setup.Assumption1.trained_other
#print axioms SL.Learn.Setup.Assumption1.theorem1abc
