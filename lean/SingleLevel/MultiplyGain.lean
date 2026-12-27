import SingleLevel.MultiplyShares

/-! Proposition `prop:gain` (the exact gain) and Theorem `thm:decide` (when the comparison of shares
decides). -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} {P : Ell n m J L}

variable (P) in
/-- Correlation of the errors of constraint `l` at two decisions, see `corr_eq` in `MultiplyLaw`. -/
noncomputable def corr (l : L) (z z₀ : V n) : ℝ :=
  ⟪P.B l z, P.B l z₀⟫_ℝ / (P.spread l z * P.spread l z₀)

/-- **`prop:gain`, the identity.** `z` is any decision with positive spread on the constraints with a
positive price. It need not lie in `Z`, and `ρ` may have any sign. -/
theorem gain_eq [Fintype L] {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ} {ζ : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hy : Dual P b ρ c z₀ y ζ) {z : V n}
    (hz : ∀ l, 0 < y l → 0 < P.spread l z) :
    ⟪c, z₀⟫_ℝ - ⟪c, z⟫_ℝ =
      ∑ l, y l * P.spread l z * (ρ * corr P l z z₀ - P.slack b l z) + ⟪ζ, z - z₀⟫_ℝ := by
  have h1 : ⟪c, z₀⟫_ℝ - ⟪c, z⟫_ℝ = ⟪-c, z - z₀⟫_ℝ := by
    rw [inner_neg_left, inner_sub_right]; ring
  rw [h1, hy.eq, inner_add_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (hy.nonneg l).eq_or_lt with h0 | h0
  · simp [← h0]
  have ht : ⟪P.a l, z₀⟫_ℝ + ρ * P.spread l z₀ = b l := by
    by_contra h; exact h0.ne' (hy.slack l h)
  have hs := hz l h0
  have hs0 := hσ l
  rw [inner_smul_left, inner_add_left, inner_smul_left, inner_sub_right, inner_sub_right,
    inner_gradient_spread_self P hs0, inner_gradient_spread P hs0, corr, Ell.slack,
    real_inner_comm (P.B l z) (P.B l z₀), ← ht]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- **`prop:gain`, the inequality.** For `z ∈ Z` and `ρ ≥ 0`. -/
theorem gain_le [Fintype L] {b : L → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {c z₀ : V n} {y : L → ℝ} {ζ : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hy : Dual P b ρ c z₀ y ζ) {z : V n} (hZ : z ∈ P.Z)
    (hz : ∀ l, 0 < y l → 0 < P.spread l z) :
    ⟪c, z₀⟫_ℝ - ⟪c, z⟫_ℝ ≤
      ∑ l, price P y z₀ l * (P.spread l z / P.spread l z₀) * (ρ - P.slack b l z) := by
  rw [gain_eq hσ hy hz]
  have h1 : ⟪ζ, z - z₀⟫_ℝ ≤ 0 := hy.mem z hZ
  refine (add_le_of_nonpos_right h1).trans (Finset.sum_le_sum fun l _ => ?_)
  rcases (hy.nonneg l).eq_or_lt with h0 | h0
  · simp [← h0, price]
  have hs := hz l h0
  have hs0 := hσ l
  have h2 : price P y z₀ l * (P.spread l z / P.spread l z₀) = y l * P.spread l z := by
    rw [price]; field_simp
  rw [h2]
  have h3 : corr P l z z₀ ≤ 1 := (div_le_one (mul_pos hs hs0)).2 (real_inner_le_norm _ _)
  have h4 := mul_le_mul_of_nonneg_left h3 hρ
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos h0 hs).le

/-- A function that is convex on `S` lies above its tangent there. -/
lemma convexOn_tangent {S : Set (V n)} {h : (V n) → ℝ} (hc : ConvexOn ℝ S h) {z y : V n}
    (hz : z ∈ S) (hy : y ∈ S) (hd : DifferentiableAt ℝ h z) :
    h z + ⟪gradient h z, y - z⟫_ℝ ≤ h y := by
  have hs := (hasDerivAt_line hd (y - z)).tendsto_slope_zero_right
  rw [← inner_gradient_left] at hs
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (h (z + (0 + t) • (y - z)) - h (z + (0 : ℝ) • (y - z))) ≤ h y - h z := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h3 := hc.2 hz hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    have h4 : (1 - t) • z + t • y = z + (0 + t) • (y - z) := by module
    rw [h4] at h3
    simp only [smul_eq_mul, zero_smul, add_zero] at h3 ⊢
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto hs hle]

/-- Along a segment on which `h` stays at most `h z` the derivative at `z` is at most zero. -/
lemma inner_gradient_nonpos {S : Set (V n)} {h : (V n) → ℝ} {z y : V n}
    (hS : Convex ℝ {x | x ∈ S ∧ h x ≤ h z}) (hz : z ∈ S) (hy : y ∈ S) (hle : h y ≤ h z)
    (hd : DifferentiableAt ℝ h z) : ⟪gradient h z, y - z⟫_ℝ ≤ 0 := by
  have hs := (hasDerivAt_line hd (y - z)).tendsto_slope_zero_right
  rw [← inner_gradient_left] at hs
  refine le_of_tendsto hs ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have h3 := (hS ⟨hz, le_rfl⟩ ⟨hy, hle⟩ (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)).2
  have h4 : (1 - t) • z + t • y = z + (0 + t) • (y - z) := by module
  rw [h4] at h3
  simp only [smul_eq_mul, zero_smul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 ht.1).le (by linarith)

/-- **`thm:decide`(a).** If the decisions of `Z` with at most the risk of `z₀` form a convex set and
`z₀` passes the test, no decision with at most this risk is cheaper. Neither `P < 1/2` nor dual prices
are needed, only that the risk is differentiable at `z₀`. -/
theorem decide_a [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {c z₀ : V n} (hz₀ : z₀ ∈ P.Z)
    (hd : DifferentiableAt ℝ (P.risk T b) z₀)
    (hconv : Convex ℝ {z | z ∈ P.Z ∧ P.risk T b z ≤ P.risk T b z₀})
    (ht : P.Passes T b c z₀) {z : V n} (hz : z ∈ P.Z) (hr : P.risk T b z ≤ P.risk T b z₀) :
    ⟪c, z₀⟫_ℝ ≤ ⟪c, z⟫_ℝ := by
  obtain ⟨κ, hκ, hmem⟩ := ht
  have h1 := hmem z hz
  have h2 := inner_gradient_nonpos hconv hz₀ hz hr hd
  rw [inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right c] at h1
  linarith [mul_nonpos_of_nonneg_of_nonpos hκ h2]

/-- `thm:decide`(a), "in particular if `q = π`". -/
theorem decide_a_shares [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (hz₀ : z₀ ∈ P.Z) (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ)
    (hW : 0 < bigW P T b y z₀) (hq : qShare P T b y z₀ = piShare P T b z₀)
    (hconv : Convex ℝ {z | z ∈ P.Z ∧ P.risk T b z ≤ P.risk T b z₀}) {z : V n} (hz : z ∈ P.Z)
    (hr : P.risk T b z ≤ P.risk T b z₀) : ⟪c, z₀⟫_ℝ ≤ ⟪c, z⟫_ℝ :=
  decide_a hz₀ (hasGradientAt_risk P b h.spread h.diff).differentiableAt hconv
    ⟨_, shares_pass h hy hW hq⟩ hz hr

variable (P) in
/-- The decisions of `Z` at which each single constraint fails with probability at most `p`. -/
def DP (T : ℝ → ℝ) (b : L → ℝ) (p : ℝ) : Set (V n) := {z | z ∈ P.Z ∧ ∀ l, P.rowRisk T b l z ≤ p}

variable (P) in
/-- "The risks are convex at level `p`" (Section 6.5). `ConvexOn` includes that `DP` is a convex set,
which follows from the other conditions for elliptical data (`convex_DP` in `MultiplyReduction`). -/
structure ConvexRisks (T : ℝ → ℝ) (b : L → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  half : p < 1 / 2
  cont : ContinuousOn T (Set.Ici 0)
  strict : StrictAntiOn T (Set.Ici 0)
  conv : ∀ l, ConvexOn ℝ (DP P T b p) (P.rowRisk T b l)

/-- A decision of `Z` with total risk at most `p` lies in `DP`. -/
lemma mem_DP [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) {b : L → ℝ} {p : ℝ} {z : V n}
    (hz : z ∈ P.Z) (hr : P.risk T b z ≤ p) : z ∈ DP P T b p :=
  ⟨hz, fun l => (Finset.single_le_sum (fun k _ => rowRisk_nn P h0 b k z)
    (Finset.mem_univ l)).trans hr⟩

/-- With convex risks the decisions that meet the target form a convex set
(`thm:convexrisk`(b), used in the proof of `thm:decide`(c)). -/
lemma ConvexRisks.convex_target [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) {b : L → ℝ} {p : ℝ}
    (hc : ConvexRisks P T b p) : Convex ℝ {z | z ∈ P.Z ∧ P.risk T b z ≤ p} := by
  intro x hx y hy r t hr ht hrt
  refine ⟨convex_Z P hx.1 hy.1 hr ht hrt, ?_⟩
  have h1 : P.risk T b (r • x + t • y) ≤ r * P.risk T b x + t * P.risk T b y := by
    simp only [Ell.risk, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ =>
      (hc.conv l).2 (mem_DP h0 hx.1 hx.2) (mem_DP h0 hy.1 hy.2) hr ht hrt
  have h2 := mul_le_mul_of_nonneg_left hx.2 hr
  have h3 := mul_le_mul_of_nonneg_left hy.2 ht
  have : p = r * p + t * p := by rw [← add_mul, hrt, one_mul]
  linarith

/-- **`thm:decide`(b) for decisions.** With convex risks at the level of the risk of `z₀`, no
decision that is feasible for `RC(s)`, `R(s) ≤ P`, saves more than `W (max_l q_l/π_l - 1)`. The paper
also asks `s ≥ 0`, which follows from `R(s) ≤ P < 1/2` and is not used. -/
theorem decide_b_feas [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {b : L → ℝ}
    {ρ : ℝ} {c z₀ : V n} {y : L → ℝ} {ζ : V n} (hz₀ : z₀ ∈ P.Z) (h : Good P T b z₀)
    (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hc : ConvexRisks P T b (P.risk T b z₀)) {s : L → ℝ} (hs : ∑ l, T (s l) ≤ P.risk T b z₀)
    {z : V n} (hz : P.RCFeas s b z) :
    ⟪c, z₀⟫_ℝ - ⟪c, z⟫_ℝ ≤
      bigW P T b y z₀ * ((⨆ l, qShare P T b y z₀ l / piShare P T b z₀ l) - 1) := by
  have hne := nonempty_of_bigW hW
  have hP := h.bigP_pos
  set M := ⨆ l, qShare P T b y z₀ l / piShare P T b z₀ l with hM
  -- the ratio `w_l / p_l`
  have hratio : ∀ l, wt P T b y z₀ l / prob P T b z₀ l ≤ bigW P T b y z₀ / bigP P T b z₀ * M :=
    fun l => by
    have h1 : qShare P T b y z₀ l / piShare P T b z₀ l ≤ M :=
      le_ciSup (f := fun l => qShare P T b y z₀ l / piShare P T b z₀ l)
        (Set.finite_range _).bddAbove l
    have h2 : wt P T b y z₀ l / prob P T b z₀ l = bigW P T b y z₀ / bigP P T b z₀ *
        (qShare P T b y z₀ l / piShare P T b z₀ l) := by
      have := (h.pos l).ne'
      have h3 : prob P T b z₀ l ≠ 0 := this
      rw [qShare, piShare]; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (div_pos hW hP).le
  have hwt : ∀ l, 0 ≤ wt P T b y z₀ l := fun l =>
    div_nonneg (mul_nonneg (hy.nonneg l) (h.spread l).le) (h.haz_pos l).le
  have hzD : z ∈ DP P T b (P.risk T b z₀) := mem_DP h0 hz.1 ((risk_le P h0 hT hz).trans hs)
  have hz₀D : z₀ ∈ DP P T b (P.risk T b z₀) := mem_DP h0 hz₀ le_rfl
  -- the tangent of each risk
  have htan : ∀ l, ⟪y l • atilde P b l z₀, z - z₀⟫_ℝ ≤
      wt P T b y z₀ l / prob P T b z₀ l * T (s l) - wt P T b y z₀ l := fun l => by
    have hg := hasGradientAt_rowRisk P b (h.spread l) (h.diff l)
    have h1 := convexOn_tangent (hc.conv l) hz₀D hzD hg.differentiableAt
    rw [hg.gradient, rowRisk_pos_spread P T b (h.spread l)] at h1
    have h2 := rowRisk_le P h0 hT (hz.2 l)
    have hp : 0 < prob P T b z₀ l := h.pos l
    have h3 : y l = wt P T b y z₀ l / prob P T b z₀ l *
        (-deriv T (P.slack b l z₀) / P.spread l z₀) := by
      have a1 := (h.spread l).ne'
      have a2 : T (P.slack b l z₀) ≠ 0 := (h.pos l).ne'
      have a3 : deriv T (P.slack b l z₀) ≠ 0 := (h.neg l).ne
      rw [wt, price, haz, prob]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (div_nonneg (hwt l) hp.le)
    have h5 : wt P T b y z₀ l / prob P T b z₀ l * T (P.slack b l z₀) = wt P T b y z₀ l :=
      div_mul_cancel₀ _ hp.ne'
    rw [mul_add, h5, inner_smul_left, RCLike.conj_to_real, ← mul_assoc, ← h3] at h4
    rw [inner_smul_left, RCLike.conj_to_real]
    linarith
  have h1 : ⟪c, z₀⟫_ℝ - ⟪c, z⟫_ℝ = ⟪-c, z - z₀⟫_ℝ := by
    rw [inner_neg_left, inner_sub_right]; ring
  rw [h1, hy.eq' h.spread, inner_add_left, sum_inner]
  have h2 : ⟪ζ, z - z₀⟫_ℝ ≤ 0 := hy.mem z hz.1
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ univ) => htan l
  rw [Finset.sum_sub_distrib] at h3
  have hWM : 0 ≤ bigW P T b y z₀ / bigP P T b z₀ * M := by
    obtain ⟨l⟩ := hne
    exact (div_nonneg (hwt l) (h.pos l).le).trans (hratio l)
  have h4 : ∑ l, wt P T b y z₀ l / prob P T b z₀ l * T (s l) ≤ bigW P T b y z₀ * M := by
    calc _ ≤ ∑ l, bigW P T b y z₀ / bigP P T b z₀ * M * T (s l) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hratio l) (h0 _)
      _ = bigW P T b y z₀ / bigP P T b z₀ * M * ∑ l, T (s l) := by rw [Finset.mul_sum]
      _ ≤ bigW P T b y z₀ / bigP P T b z₀ * M * bigP P T b z₀ := by
          rw [h.risk_eq] at hs; exact mul_le_mul_of_nonneg_left hs hWM
      _ = _ := by field_simp
  have h5 : bigW P T b y z₀ = ∑ l, wt P T b y z₀ l := rfl
  rw [mul_sub, mul_one]
  linarith

/-- **`thm:decide`(b).** The same for the optimal values, `C(ρ 1) - W (max_l q_l/π_l - 1) ≤ C(s)`.
`z₀` solves `RC(ρ 1)`. If `RC(s)` is infeasible, `C(s) = +∞`. -/
theorem decide_b [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {b : L → ℝ}
    {ρ : ℝ} {c z₀ : V n} {y : L → ℝ} {ζ : V n} (hsol : P.RCSol (fun _ => ρ) b c z₀)
    (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hc : ConvexRisks P T b (P.risk T b z₀)) {s : L → ℝ} (hs : ∑ l, T (s l) ≤ P.risk T b z₀) :
    val P (fun _ => ρ) b c -
      ((bigW P T b y z₀ * ((⨆ l, qShare P T b y z₀ l / piShare P T b z₀ l) - 1) : ℝ) : EReal) ≤
        val P s b c := by
  rw [val_eq P hsol, ← EReal.coe_sub]
  refine le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 ?_
  linarith [decide_b_feas h0 hT hsol.1.1 h hy hW hc hs hz]

/-- **`thm:decide`(c).** Convex risks and the independence condition: `z₀` has the lowest cost among
the decisions of `Z` with at most its total risk if and only if `q = π`. -/
theorem decide_c [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {b : L → ℝ}
    {ρ : ℝ} {c z₀ : V n} {y : L → ℝ} {ζ : V n} (hz₀ : z₀ ∈ P.Z) (h : Good P T b z₀)
    (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hc : ConvexRisks P T b (P.risk T b z₀)) (hind : Indep P b z₀) :
    (∀ z ∈ P.Z, P.risk T b z ≤ P.risk T b z₀ → ⟪c, z₀⟫_ℝ ≤ ⟪c, z⟫_ℝ) ↔
      qShare P T b y z₀ = piShare P T b z₀ := by
  constructor
  · intro hopt
    by_contra hq
    have hfail : ¬ P.Passes T b c z₀ := fun ht => hq ((shares_iff h hy hW hind).1 ht)
    have hred : -gradient (P.risk T b) z₀ ∉ P.normalCone z₀ := fun hmem => by
      obtain ⟨l⟩ := nonempty_of_bigW hW
      have h1 := hind (fun l => -(haz P T b z₀ l * prob P T b z₀ l / P.spread l z₀)) (by
        simp only [neg_smul, Finset.sum_neg_distrib]
        rw [← h.gradient_risk]
        exact Submodule.subset_span hmem) l
      exact absurd (neg_eq_zero.1 h1)
        (div_pos (mul_pos (h.haz_pos l) (h.pos l)) (h.spread l)).ne'
    obtain ⟨z', -, h1, -, h2, h3, -⟩ := failed_test P h0 hT hz₀ h.spread
      (hasGradientAt_risk P b h.spread h.diff).differentiableAt hfail hred Filter.univ_mem
    exact absurd (hopt z' h1 h3.le) (not_le.2 h2)
  · intro hq z hz hr
    exact decide_a_shares hz₀ h hy hW hq (hc.convex_target h0) hz hr

end Mult
end SL

#print axioms SL.Mult.gain_eq
#print axioms SL.Mult.gain_le
#print axioms SL.Mult.decide_a_shares
#print axioms SL.Mult.decide_b
#print axioms SL.Mult.decide_c
