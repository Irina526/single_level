import SingleLevel.MultiplyLaw

/-! `prop:reduction` (protection vectors are enough), with entries `+∞`. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- `T` with `T(+∞) = 0`. -/
noncomputable def tailTop (T : ℝ → ℝ) : WithTop ℝ → ℝ := WithTop.recTopCoe 0 T

/-- Feasible for `RC(s)` with entries in `ℝ ∪ {+∞}`. The entry `+∞` asks that constraint `l` holds
without uncertainty, `A_lᵀ z = 0` and `ā_lᵀ z ≤ b_l`. Here `A_lᵀ z = 0` is written `B_l z = 0`, which is
the same because `Σ` is nonsingular. -/
def RCFeasTop (s : L → WithTop ℝ) (b : L → ℝ) (z : V n) : Prop :=
  z ∈ P.Z ∧ ∀ l, (s l = ⊤ → P.B l z = 0 ∧ ⟪P.a l, z⟫_ℝ ≤ b l) ∧
    ∀ x : ℝ, s l = x → ⟪P.a l, z⟫_ℝ + x * P.spread l z ≤ b l

/-- The optimal value `C(s)` for such a protection vector. -/
noncomputable def valTop (s : L → WithTop ℝ) (b : L → ℝ) (c : V n) : EReal :=
  ⨅ z ∈ {z | RCFeasTop P s b z}, ((⟪c, z⟫_ℝ : ℝ) : EReal)

variable {P}

/-- A constraint that fails with probability below `1/2` holds if it is certain, and has a positive
slack otherwise. -/
lemma of_rowRisk_lt {T : ℝ → ℝ} (hT : EllTail T) {b : L → ℝ} {l : L} {z : V n}
    (h : P.rowRisk T b l z < 1 / 2) :
    (P.spread l z = 0 → ⟪P.a l, z⟫_ℝ ≤ b l) ∧ (0 < P.spread l z → 0 < P.slack b l z) := by
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · by_contra hn
    rw [Ell.rowRisk, ite_eq_left h0, ite_eq_right hn] at h
    norm_num at h
  · by_contra hn
    rw [rowRisk_pos_spread P T b h0, ← hT.half] at h
    exact absurd (hT.anti (not_lt.1 hn)) (not_le.2 h)

/-- **`prop:reduction`.** Elliptical data, `P < 1/2`. A decision of `Z` has total risk at most `P` if and
only if it is feasible for `RC(s)` for some `s ∈ [0, +∞]^L` with `R(s) ≤ P`. -/
theorem reduction_iff [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) {p : ℝ} (hp : p < 1 / 2)
    {b : L → ℝ} {z : V n} (hz : z ∈ P.Z) :
    P.risk T b z ≤ p ↔ ∃ s : L → WithTop ℝ, (∀ l, 0 ≤ s l) ∧ RCFeasTop P s b z ∧
      ∑ l, tailTop T (s l) ≤ p := by
  classical
  constructor
  · intro hr
    have hl : ∀ l, P.rowRisk T b l z < 1 / 2 := fun l =>
      ((mem_DP hT.nonneg hz hr).2 l).trans_lt hp
    refine ⟨fun l => if P.spread l z = 0 then ⊤ else (P.slack b l z : WithTop ℝ), fun l => ?_,
      ⟨hz, fun l => ?_⟩, le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) hr⟩
    · beta_reduce
      split_ifs with h
      · exact le_top
      · exact WithTop.coe_nonneg.2
          ((of_rowRisk_lt hT (hl l)).2 (lt_of_le_of_ne (spread_nn P l z) (Ne.symm h))).le
    · beta_reduce
      split_ifs with h
      · exact ⟨fun _ => ⟨norm_eq_zero.1 h, (of_rowRisk_lt hT (hl l)).1 h⟩, fun x hx =>
          absurd hx WithTop.top_ne_coe⟩
      · refine ⟨fun hx => absurd hx WithTop.coe_ne_top, fun x hx => ?_⟩
        rw [← WithTop.coe_inj.1 hx]
        exact (le_slack_iff P (lt_of_le_of_ne (spread_nn P l z) (Ne.symm h))).1 le_rfl
    · have hle := (of_rowRisk_lt hT (hl l)).1
      beta_reduce
      split_ifs with h
      · rw [Ell.rowRisk, ite_eq_left h, ite_eq_left (hle h)]; rfl
      · rw [rowRisk_pos_spread P T b (lt_of_le_of_ne (spread_nn P l z) (Ne.symm h))]; rfl
  · rintro ⟨s, -, hf, hs⟩
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) hs
    have h1 := hf.2 l
    induction hsl : s l using WithTop.recTopCoe with
    | top =>
      obtain ⟨h2, h3⟩ := h1.1 hsl
      have h4 : P.spread l z = 0 := by rw [Ell.spread, h2, norm_zero]
      rw [Ell.rowRisk, ite_eq_left h4, ite_eq_left h3]; exact le_rfl
    | coe x => exact rowRisk_le P hT.nonneg hT.anti (h1.2 x hsl)

/-- **`prop:reduction`, the optimal values.** -/
theorem reduction_inf [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) {p : ℝ} (hp : p < 1 / 2)
    (b : L → ℝ) (c : V n) :
    ⨅ z ∈ {z | z ∈ P.Z ∧ P.risk T b z ≤ p}, ((⟪c, z⟫_ℝ : ℝ) : EReal) =
      ⨅ s ∈ {s : L → WithTop ℝ | (∀ l, 0 ≤ s l) ∧ ∑ l, tailTop T (s l) ≤ p}, valTop P s b c := by
  refine le_antisymm (le_iInf₂ fun s hs => le_iInf₂ fun z hz => ?_) (le_iInf₂ fun z hz => ?_)
  · exact iInf₂_le z ⟨hz.1, (reduction_iff hT hp hz.1).2 ⟨s, hs.1, hz, hs.2⟩⟩
  · obtain ⟨s, h1, h2, h3⟩ := (reduction_iff hT hp hz.1).1 hz.2
    exact (iInf₂_le s ⟨h1, h3⟩).trans (iInf₂_le z h2)

/-- **`prop:reduction`, finite entries.** If all spreads are positive at `z`, finite entries suffice. -/
theorem reduction_finite [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) {p : ℝ} (hp : p < 1 / 2)
    {b : L → ℝ} {z : V n} (hz : z ∈ P.Z) (hσ : ∀ l, 0 < P.spread l z) :
    P.risk T b z ≤ p ↔ ∃ s : L → ℝ, (∀ l, 0 ≤ s l) ∧ P.RCFeas s b z ∧ ∑ l, T (s l) ≤ p := by
  constructor
  · intro hr
    refine ⟨fun l => P.slack b l z, fun l => ((of_rowRisk_lt hT
      (((mem_DP hT.nonneg hz hr).2 l).trans_lt hp)).2 (hσ l)).le, feas_slack P hz hσ, ?_⟩
    rw [Finset.sum_congr rfl fun l _ => (rowRisk_pos_spread P T b (hσ l)).symm]
    exact hr
  · rintro ⟨s, -, hf, hs⟩
    exact (risk_le P hT.nonneg hT.anti hf).trans hs

/-- The set `D_P` of `eq:DP` is `{z ∈ Z | ā_lᵀ z + T⁻¹(P) σ_l(z) ≤ b_l}`, and it is convex. So the convexity
of the domain in `ConvexRisks` is not an extra assumption. -/
theorem convex_DP {T : ℝ → ℝ} (hT : EllTail T) (hstrict : StrictAntiOn T (Set.Ici 0)) {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2) (b : L → ℝ) :
    Convex ℝ (DP P T b p) ∧ ∃ r : ℝ, 0 < r ∧ T r = p ∧
      DP P T b p = {z | z ∈ P.Z ∧ ∀ l, ⟪P.a l, z⟫_ℝ + r * P.spread l z ≤ b l} := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ T r = p := by
    obtain ⟨M, hM1, hM2⟩ := ((hT.lim.eventually (eventually_lt_nhds hp0)).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨r, h1, h2⟩ := intermediate_value_Icc' hM2 hT.cont.continuousOn
      (show p ∈ Set.Icc (T M) (T 0) from ⟨hM1.le, by rw [hT.half]; exact hp.le⟩)
    refine ⟨r, lt_of_le_of_ne h1.1 fun h0 => ?_, h2⟩
    rw [← h0, hT.half] at h2; linarith
  have heq : DP P T b p = {z | z ∈ P.Z ∧ ∀ l, ⟪P.a l, z⟫_ℝ + r * P.spread l z ≤ b l} := by
    ext z
    refine and_congr Iff.rfl (forall_congr' fun l => ⟨fun h => ?_, fun h => ?_⟩)
    · have h1 := of_rowRisk_lt hT (h.trans_lt hp)
      rcases (spread_nn P l z).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, add_zero]; exact h1.1 h0.symm
      · refine (le_slack_iff P h0).1 ?_
        rw [rowRisk_pos_spread P T b h0, ← hr] at h
        by_contra hn
        exact absurd (hstrict (h1.2 h0).le hr0.le (not_le.1 hn)) (not_lt.2 h)
    · exact (rowRisk_le P hT.nonneg hT.anti h).trans hr.le
  refine ⟨?_, r, hr0, hr, heq⟩
  rw [heq]
  intro x hx y hy α β hα hβ hab
  refine ⟨convex_Z P hx.1 hy.1 hα hβ hab, fun l => ?_⟩
  have h1 : P.spread l (α • x + β • y) ≤ α * P.spread l x + β * P.spread l y := by
    simp only [Ell.spread, map_add, map_smul]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  have h2 := mul_le_mul_of_nonneg_left (hx.2 l) hα
  have h3 := mul_le_mul_of_nonneg_left (hy.2 l) hβ
  have h4 := mul_le_mul_of_nonneg_left h1 hr0.le
  have h5 : b l = α * b l + β * b l := by rw [← add_mul, hab, one_mul]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith

/-- **Convex risks for errors on the right-hand side** (text after `thm:threshold`). If the spreads are
constant and positive on `Z` and the tail is convex and strictly decreasing on `[0, ∞)`, the risks are
convex at every level below `1/2`. This also shows that `ConvexRisks` can be satisfied. -/
theorem convexRisks_of_const_spread {T : ℝ → ℝ} (hT : EllTail T)
    (hstrict : StrictAntiOn T (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) T) {σ : L → ℝ}
    (hσ : ∀ l, 0 < σ l) (hσZ : ∀ z ∈ P.Z, ∀ l, P.spread l z = σ l) {b : L → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2) : ConvexRisks P T b p := by
  refine ⟨hp0, hp, hT.cont.continuousOn, hstrict, fun l => ⟨(convex_DP hT hstrict hp0 hp b).1,
    fun x hx y hy α β hα hβ hab => ?_⟩⟩
  have hxy := convex_Z P hx.1 hy.1 hα hβ hab
  have hpos : ∀ z ∈ P.Z, 0 < P.spread l z := fun z hz => by rw [hσZ z hz l]; exact hσ l
  have hs : ∀ z ∈ DP P T b p, 0 ≤ P.slack b l z := fun z hz =>
    ((of_rowRisk_lt hT ((hz.2 l).trans_lt hp)).2 (hpos z hz.1)).le
  have h1 : P.slack b l (α • x + β • y) = α * P.slack b l x + β * P.slack b l y := by
    simp only [Ell.slack, hσZ _ hxy l, hσZ x hx.1 l, hσZ y hy.1 l, inner_add_right,
      inner_smul_right]
    have := (hσ l).ne'
    field_simp
    linear_combination (-(b l)) * hab
  rw [rowRisk_pos_spread P T b (hpos _ hxy), rowRisk_pos_spread P T b (hpos x hx.1),
    rowRisk_pos_spread P T b (hpos y hy.1), h1]
  exact hconv.2 (hs x hx) (hs y hy) hα hβ hab

lemma normalTail_strictAnti : StrictAnti normalTail := strictAnti_of_deriv_neg fun x => by
  rw [(normalTail_hasDeriv x).deriv]; exact neg_neg_of_pos (phi_pos x)

/-- The normal tail is convex on `[0, ∞)`. -/
lemma normalTail_convexOn : ConvexOn ℝ (Set.Ici 0) normalTail := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) ellTail_normal.cont.continuousOn
    (f' := fun x => -phi x) (f'' := fun x => x * phi x)
    (fun x _ => (normalTail_hasDeriv x).hasDerivWithinAt) (fun x _ => ?_) fun x hx => ?_
  · have := (phi_hasDeriv x).neg
    rw [neg_mul, neg_neg] at this
    exact this.hasDerivWithinAt
  · rw [interior_Ici] at hx
    exact mul_nonneg (le_of_lt hx) (phi_pos x).le

end Mult
end SL

#print axioms SL.Mult.reduction_iff
#print axioms SL.Mult.reduction_inf
#print axioms SL.Mult.reduction_finite
#print axioms SL.Mult.convex_DP
#print axioms SL.Mult.convexRisks_of_const_spread
#print axioms SL.Mult.normalTail_convexOn
