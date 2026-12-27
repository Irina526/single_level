import SingleLevel.Ell

/-! Section 6 of the paper, basic facts: gradients of the spread, of the slack and of the total risk,
the optimal value of `RC(s)`, and risks along feasible decisions. Everything is computed here, nothing
is assumed about derivatives except that the tail is differentiable at the slacks. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The optimal value `C(s)` of `RC(s)`, `+∞` if it is infeasible. -/
noncomputable def val (s b : L → ℝ) (c : V n) : EReal :=
  ⨅ z ∈ {z | P.RCFeas s b z}, ((⟪c, z⟫_ℝ : ℝ) : EReal)

/-- The vector `ã_l = ā_l + s_l(z) ∇σ_l(z)` of Theorem 17. -/
noncomputable def atilde (b : L → ℝ) (l : L) (z : V n) : V n :=
  P.a l + P.slack b l z • gradient (P.spread l) z

lemma spread_nn (l : L) (z : V n) : 0 ≤ P.spread l z := norm_nonneg _

lemma spread_cont (l : L) : Continuous (P.spread l) := (P.B l).continuous.norm

/-- Gradient of the spread, `Bᵀ B z / ‖B z‖`. -/
lemma hasGradientAt_spread {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasGradientAt (P.spread l)
      ((P.spread l z)⁻¹ • ContinuousLinearMap.adjoint (P.B l) (P.B l z)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x => ‖P.B l x‖ ^ 2) _ z := (P.B l).hasFDerivAt.norm_sq
  have hne : ‖P.B l z‖ ^ 2 ≠ 0 := pow_ne_zero _ h.ne'
  have h2 := h1.sqrt hne
  have h3 : (fun x => √(‖P.B l x‖ ^ 2)) = P.spread l := by
    funext x; exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  refine h2.congr_fderiv ?_
  ext w
  have h4 : √(‖P.B l z‖ ^ 2) = P.spread l z := Real.sqrt_sq (norm_nonneg _)
  rw [h4]
  simp [ContinuousLinearMap.adjoint_inner_left]
  field_simp

/-- `∇σ_l(z₀)ᵀ z = ⟪B z₀, B z⟫ / σ_l(z₀)`. -/
lemma inner_gradient_spread {l : L} {z₀ : V n} (h : 0 < P.spread l z₀) (z : V n) :
    ⟪gradient (P.spread l) z₀, z⟫_ℝ = ⟪P.B l z₀, P.B l z⟫_ℝ / P.spread l z₀ := by
  rw [(hasGradientAt_spread P h).gradient, inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real, inv_mul_eq_div]

/-- `∇σ_l(z₀)ᵀ z₀ = σ_l(z₀)`. -/
lemma inner_gradient_spread_self {l : L} {z₀ : V n} (h : 0 < P.spread l z₀) :
    ⟪gradient (P.spread l) z₀, z₀⟫_ℝ = P.spread l z₀ := by
  rw [inner_gradient_spread P h, real_inner_self_eq_norm_sq]
  exact (div_eq_iff h.ne').2 (sq _)

/-- `∇σ_l(z₀)ᵀ z ≤ σ_l(z)` (Cauchy and Schwarz). -/
lemma inner_gradient_spread_le {l : L} {z₀ : V n} (h : 0 < P.spread l z₀) (z : V n) :
    ⟪gradient (P.spread l) z₀, z⟫_ℝ ≤ P.spread l z := by
  rw [inner_gradient_spread P h, div_le_iff₀ h, mul_comm]
  exact real_inner_le_norm _ _

/-- Gradient of the slack, `∇s_l(z) = -ã_l / σ_l(z)`. -/
lemma hasGradientAt_slack (b : L → ℝ) {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasGradientAt (P.slack b l) (-(P.spread l z)⁻¹ • atilde P b l z) z := by
  have hs := hasGradientAt_spread P h
  have hg := hs.gradient
  rw [hasGradientAt_iff_hasFDerivAt] at hs ⊢
  have hi : HasFDerivAt (fun x => ⟪P.a l, x⟫_ℝ) (innerSL ℝ (P.a l)) z :=
    (innerSL ℝ (P.a l)).hasFDerivAt
  have hv := (hasDerivAt_inv h.ne').comp_hasFDerivAt z hs
  have h1 := (hi.const_sub (b l)).mul hv
  refine h1.congr_fderiv ?_
  ext w
  simp [atilde, hg, Ell.slack]
  field_simp
  ring

lemma rowRisk_pos_spread (T : ℝ → ℝ) (b : L → ℝ) {l : L} {z : V n} (h : 0 < P.spread l z) :
    P.rowRisk T b l z = T (P.slack b l z) := by
  rw [Ell.rowRisk, ite_eq_right h.ne']

lemma rowRisk_eventually (T : ℝ → ℝ) (b : L → ℝ) {l : L} {z : V n} (h : 0 < P.spread l z) :
    P.rowRisk T b l =ᶠ[𝓝 z] fun x => T (P.slack b l x) := by
  filter_upwards [(spread_cont P l).continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact rowRisk_pos_spread P T b hx

/-- Gradient of the risk of one constraint, `-(T'(s_l) / σ_l) ã_l`. -/
lemma hasGradientAt_rowRisk {T : ℝ → ℝ} (b : L → ℝ) {l : L} {z : V n} (h : 0 < P.spread l z)
    (hT : DifferentiableAt ℝ T (P.slack b l z)) :
    HasGradientAt (P.rowRisk T b l)
      ((-deriv T (P.slack b l z) / P.spread l z) • atilde P b l z) z := by
  have h1 := hasGradientAt_slack P b h
  rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
  have h2 := hT.hasDerivAt.comp_hasFDerivAt z h1
  refine (h2.congr_of_eventuallyEq (rowRisk_eventually P T b h)).congr_fderiv ?_
  ext w
  simp
  ring

/-- Gradient of the total risk (first line of the proof of Theorem 17). -/
lemma hasGradientAt_risk [Fintype L] {T : ℝ → ℝ} (b : L → ℝ) {z : V n} (h : ∀ l, 0 < P.spread l z)
    (hT : ∀ l, DifferentiableAt ℝ T (P.slack b l z)) :
    HasGradientAt (P.risk T b)
      (∑ l, (-deriv T (P.slack b l z) / P.spread l z) • atilde P b l z) z := by
  have h1 : ∀ l ∈ Finset.univ, HasFDerivAt (P.rowRisk T b l) _ z := fun l _ =>
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_rowRisk P b (h l) (hT l))
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum h1

/-! Risks of feasible decisions. Only that `T` is nonincreasing and nonnegative is used. -/

lemma le_slack_iff {b : L → ℝ} {l : L} {z : V n} (h : 0 < P.spread l z) {x : ℝ} :
    x ≤ P.slack b l z ↔ ⟪P.a l, z⟫_ℝ + x * P.spread l z ≤ b l := by
  rw [Ell.slack, le_div_iff₀ h]; constructor <;> intro h <;> linarith

lemma rowRisk_nn {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (b : L → ℝ) (l : L) (z : V n) :
    0 ≤ P.rowRisk T b l z := by
  unfold Ell.rowRisk; split_ifs <;> simp [h0]

/-- A decision that keeps `x` standard deviations in constraint `l` breaks it with probability at most
`T x`. -/
lemma rowRisk_le {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {b : L → ℝ} {l : L} {z : V n}
    {x : ℝ} (h : ⟪P.a l, z⟫_ℝ + x * P.spread l z ≤ b l) : P.rowRisk T b l z ≤ T x := by
  rcases (spread_nn P l z).eq_or_lt with h1 | h1
  · rw [Ell.rowRisk, ite_eq_left h1.symm, ite_eq_left (by rw [← h1] at h; simpa using h)]; exact h0 x
  · rw [rowRisk_pos_spread P T b h1]; exact hT ((le_slack_iff P h1).2 h)

/-- Every decision that is feasible for `RC(s)` has total risk at most `R(s)`. -/
lemma risk_le [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {s b : L → ℝ}
    {z : V n} (h : P.RCFeas s b z) : P.risk T b z ≤ ∑ l, T (s l) :=
  Finset.sum_le_sum fun l _ => rowRisk_le P h0 hT (h.2 l)

/-- A decision in `Z` with positive spreads is feasible for its own slack vector. -/
lemma feas_slack {b : L → ℝ} {z : V n} (hz : z ∈ P.Z) (h : ∀ l, 0 < P.spread l z) :
    P.RCFeas (fun l => P.slack b l z) b z :=
  ⟨hz, fun l => (le_slack_iff P (h l)).1 le_rfl⟩

lemma val_le {s b : L → ℝ} {c z : V n} (h : P.RCFeas s b z) :
    val P s b c ≤ ((⟪c, z⟫_ℝ : ℝ) : EReal) := iInf₂_le z h

lemma val_eq {s b : L → ℝ} {c z : V n} (h : P.RCSol s b c z) :
    val P s b c = ((⟪c, z⟫_ℝ : ℝ) : EReal) :=
  le_antisymm (val_le P h.1) (le_iInf₂ fun z' hz' => EReal.coe_le_coe_iff.2 (h.2 z' hz'))

/-- **One multiplier for one inequality.** `S` is a convex set of pairs (change of the cost, change of
the constraint). If no pair lowers both and some pair lowers the constraint, one multiplier `κ ≥ 0`
makes `α + κ β ≥ 0` on all of `S`. This replaces the lemma of Farkas in Lemma 16 and the separating
hyperplane in Appendix C.1. -/
lemma one_multiplier {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (h : ∀ p ∈ S, p.2 < 0 → 0 ≤ p.1)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ S) (h₀ : p₀.2 < 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ p ∈ S, 0 ≤ p.1 + κ * p.2 := by
  let A : Set ℝ := (fun p : ℝ × ℝ => p.1 / -p.2) '' {p | p ∈ S ∧ p.2 < 0}
  have hA0 : ∀ x ∈ A, 0 ≤ x := by
    rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
    exact div_nonneg (h p hp hp2) (by linarith)
  have hAne : A.Nonempty := ⟨_, p₀, ⟨hp₀, h₀⟩, rfl⟩
  -- pairs with `β = 0`
  have hzero : ∀ p ∈ S, p.2 = 0 → 0 ≤ p.1 := fun p hp hp2 => by
    by_contra hneg
    push Not at hneg
    obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) * p.1 + t * p₀.1 < 0 := by
      have hc : Tendsto (fun t : ℝ => (1 - t) * p.1 + t * p₀.1) (𝓝[>] 0) (𝓝 p.1) := by
        have : Continuous fun t : ℝ => (1 - t) * p.1 + t * p₀.1 := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, h1, h2⟩ := ((hc.eventually (eventually_lt_nhds hneg)).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
      exact ⟨t, h2.1, h2.2, h1⟩
    have hmem := hS hp hp₀ (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    have := h _ hmem (by simp [hp2]; exact mul_neg_of_pos_of_neg ht0 h₀)
    simp at this
    linarith
  refine ⟨sInf A, le_csInf hAne hA0, fun p hp => ?_⟩
  rcases lt_trichotomy p.2 0 with h1 | h1 | h1
  · have := csInf_le ⟨0, fun x hx => hA0 x hx⟩ (show p.1 / -p.2 ∈ A from ⟨p, ⟨hp, h1⟩, rfl⟩)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h1, mul_zero, add_zero]; exact hzero p hp h1
  · have hle : -p.1 / p.2 ≤ sInf A := by
      refine le_csInf hAne ?_
      rintro _ ⟨p', ⟨hp', h1'⟩, rfl⟩
      have hd : 0 < p.2 - p'.2 := by linarith
      have hmem := hS hp' hp (show 0 ≤ p.2 / (p.2 - p'.2) by positivity)
        (show 0 ≤ -p'.2 / (p.2 - p'.2) from div_nonneg (by linarith) hd.le)
        (by rw [← add_div]; exact div_self_eq_one₀.2 hd.ne')
      have h2 := hzero _ hmem (by simp; field_simp; ring)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h2
      have h3 : 0 ≤ p.2 * p'.1 - p'.2 * p.1 := by
        have : p.2 / (p.2 - p'.2) * p'.1 + -p'.2 / (p.2 - p'.2) * p.1 =
          (p.2 * p'.1 - p'.2 * p.1) / (p.2 - p'.2) := by ring
        rw [this] at h2
        by_contra hn
        push Not at hn
        exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos hn hd))
      change -p.1 / p.2 ≤ p'.1 / -p'.2
      rw [div_le_div_iff₀ h1 (by linarith)]
      linarith
    rw [div_le_iff₀ h1] at hle
    linarith

end Mult
end SL

#print axioms SL.Mult.hasGradientAt_risk
