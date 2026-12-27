import SingleLevel.ConvexCond
import SingleLevel.ConvexRisk

/-! Convexity of the risk of one constraint on `D_P` from the curvature condition, including segments
through the origin (last part of the proof of `thm:threshold`). -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*}

/-- A function with nonnegative curvature along a segment is convex on it. -/
lemma convex_segment {f : (V n) → ℝ} {H : (V n) → (V n) →L[ℝ] (V n)} {x y : V n}
    (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • (y - x)))
    (h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt (gradient f) (H (x + t • (y - x))) (x + t • (y - x)))
    (h3 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ⟪H (x + t • (y - x)) (y - x), y - x⟫_ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    f (α • x + β • y) ≤ α * f x + β * f y := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (x + t • (y - x)))
      ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := fun t ht => by
    have := (hasGradientAt_iff_hasFDerivAt.1 (h1 t ht).hasGradientAt).comp_hasDerivAt t (hl t)
    exact this.congr_deriv (by simp)
  have d2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ)
      ⟪H (x + t • (y - x)) (y - x), y - x⟫_ℝ t := fun t ht => by
    have := ((h2 t ht).comp_hasDerivAt t (hl t)).inner ℝ (hasDerivAt_const t (y - x))
    simpa using this
  have hc : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun t : ℝ => f (x + t • (y - x)) :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht => (d1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d1 t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (d2 t (interior_subset ht)).hasDerivWithinAt)
      fun t ht => h3 t (interior_subset ht)
  have h := hc.2 (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) hα hβ hab
  have e1 : x + (α * 0 + β * 1) • (y - x) = α • x + β • y := by
    have : α = 1 - β := by linarith
    rw [this]; simp; module
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul] at h
  rwa [e1] at h

/-- Conversely, a function that is convex near `z` has nonnegative curvature at `z`. -/
lemma curvature_of_convexOn {f : (V n) → ℝ} {H : (V n) →L[ℝ] (V n)} {S : Set (V n)} {z : V n}
    (hc : ConvexOn ℝ S f) (hS : S ∈ 𝓝 z) (h1 : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x)
    (h2 : HasFDerivAt (gradient f) H z) (w : V n) : 0 ≤ ⟪H w, w⟫_ℝ := by
  have hl : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have h2' : HasFDerivAt (gradient f) H (z + (0 : ℝ) • w) := by simpa using h2
  have d2 : HasDerivAt (fun t : ℝ => ⟪gradient f (z + t • w), w⟫_ℝ) ⟪H w, w⟫_ℝ 0 := by
    have := (h2'.comp_hasDerivAt 0 hl).inner ℝ (hasDerivAt_const 0 w)
    simpa using this
  have hc0 : Tendsto (fun t : ℝ => z + t • w) (𝓝[>] 0) (𝓝 z) := by
    have := hl.continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto d2.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, hc0.eventually hS, hc0.eventually h1] with t ht hm hd
  have ht : 0 < t := ht
  have hz : z ∈ S := mem_of_mem_nhds hS
  have g1 := convexOn_tangent hc hz hm h1.self_of_nhds
  have g2 := convexOn_tangent hc hm hz hd
  have e1 : z + t • w - z = t • w := by abel
  have e2 : z - (z + t • w) = -(t • w) := by abel
  rw [e1, inner_smul_right] at g1
  rw [e2, inner_neg_right, inner_smul_right] at g2
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  refine mul_nonneg (inv_pos.2 ht).le ?_
  have : 0 ≤ t * (⟪gradient f (z + t • w), w⟫_ℝ - ⟪gradient f z, w⟫_ℝ) := by linarith
  exact nonneg_of_mul_nonneg_right this ht

variable {P : Ell n m J L}

/-- `D_P` as printed in `eq:DP`, with `T⁻¹(P)`. -/
lemma mem_DP_iff {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2) (b : L → ℝ) (z : V n) :
    z ∈ DP P T b p ↔ z ∈ P.Z ∧ ∀ l, ⟪P.a l, z⟫_ℝ + tinv T p * P.spread l z ≤ b l :=
  (feas_tinv_iff hT hs (β := fun _ => p) (fun _ => hp0) (fun _ => hp) b z).symm

/-- On `D_P` the slack is at least `T⁻¹(P)`, which is positive. -/
lemma le_slack_of_DP {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2) {b : L → ℝ} {z : V n} (hz : z ∈ DP P T b p) {l : L}
    (h : 0 < P.spread l z) : 0 < tinv T p ∧ tinv T p ≤ P.slack b l z := by
  refine ⟨?_, (le_slack_iff P h).2 (((mem_DP_iff hT hs hp0 hp b z).1 hz).2 l)⟩
  obtain ⟨h1, h2⟩ := tinv_spec hT hp0 hp.le
  refine lt_of_le_of_ne h1 fun h0 => ?_
  rw [← h0, hT.half] at h2; linarith

/-- The curvature condition `eq:hesscond` at every decision of `D_P` other than zero. -/
def CurvOn (P : Ell n m J L) (b : L → ℝ) (p : ℝ) (l : L) : Prop :=
  ∀ z ∈ DP P normalTail b p, z ≠ 0 →
    1 + nu2 P l - gam P l z ^ 2 ≤ (P.slack b l z * (P.slack b l z + gam P l z) - 1) ^ 2

variable {b : L → ℝ} {p : ℝ} {l : L}

/-- Segments in `D_P` that avoid the origin. -/
lemma convex_avoid (hp0 : 0 < p) (hp : p < 1 / 2) (hinj : Function.Injective (P.B l))
    (hcurv : CurvOn P b p l) {x y : V n} (hx : x ∈ DP P normalTail b p)
    (hy : y ∈ DP P normalTail b p) (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ≠ 0) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) : P.rowRisk normalTail b l (α • x + β • y) ≤
      α * P.rowRisk normalTail b l x + β * P.rowRisk normalTail b l y := by
  have hsa : StrictAntiOn normalTail (Set.Ici 0) := normalTail_strictAnti.strictAntiOn _
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ DP P normalTail b p := fun t ht => by
    have := (convex_DP ellTail_normal hsa hp0 hp b).1 hx hy (show 0 ≤ 1 - t by linarith [ht.2])
      ht.1 (by ring)
    rwa [show (1 - t) • x + t • y = x + t • (y - x) by module] at this
  have hσ := fun t ht => spread_pos_of_injective P hinj (hne t ht)
  refine convex_segment (H := hessN P b l) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) hα hβ hab
  · exact (hess_formula P b (hσ t ht)).1.differentiableAt
  · exact (hess_formula P b (hσ t ht)).2
  · have h1 := le_slack_of_DP ellTail_normal hsa hp0 hp (hD t ht) (hσ t ht)
    exact quad_nonneg P hinj (hσ t ht) (h1.1.trans_le h1.2) (hcurv _ (hD t ht) (hne t ht)) _

/-- The risk vanishes at the origin. -/
lemma rowRisk_zero (T : ℝ → ℝ) (hb : 0 ≤ b l) : P.rowRisk T b l 0 = 0 := by
  rw [Ell.rowRisk, ite_eq_left (by simp [Ell.spread]), ite_eq_left (by simpa using hb)]

/-- The risk is continuous at the origin along a ray, because `b_l > 0`. -/
lemma tendsto_ray {T : ℝ → ℝ} (hT : EllTail T) (hb : 0 < b l) {x : V n} (h : 0 < P.spread l x) :
    Tendsto (fun ε : ℝ => P.rowRisk T b l (ε • x)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => P.slack b l (ε • x)) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun ε : ℝ => b l / P.spread l x * ε⁻¹ - ⟪P.a l, x⟫_ℝ / P.spread l x)
        (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_right _ _
        (Tendsto.const_mul_atTop (div_pos hb h) tendsto_inv_nhdsGT_zero)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have := h.ne'
    rw [Ell.slack, inner_smul_right, show P.spread l (ε • x) = ε * P.spread l x by
      simp [Ell.spread, norm_smul, abs_of_pos hε]]
    field_simp
  refine (hT.lim.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  refine (rowRisk_pos_spread P T b ?_).symm
  simp only [Ell.spread, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  exact mul_pos hε h

/-- Rays. If `0 ∈ D_P`, then `p_l(t x) ≤ t p_l(x)` for `x ∈ D_P` and `t ∈ [0,1]`. -/
lemma convex_ray (hp0 : 0 < p) (hp : p < 1 / 2) (hb : 0 < b l) (hinj : Function.Injective (P.B l))
    (hcurv : CurvOn P b p l) (h0 : (0 : V n) ∈ DP P normalTail b p) {x : V n}
    (hx : x ∈ DP P normalTail b p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    P.rowRisk normalTail b l (t • x) ≤ t * P.rowRisk normalTail b l x := by
  have hsa : StrictAntiOn normalTail (Set.Ici 0) := normalTail_strictAnti.strictAntiOn _
  by_cases hx0 : x = 0
  · rw [hx0, smul_zero, rowRisk_zero _ hb.le, mul_zero]
  rcases ht0.eq_or_lt with ht | ht
  · rw [← ht, zero_smul, rowRisk_zero _ hb.le, zero_mul]
  have hσ := spread_pos_of_injective P hinj hx0
  have hlim := (tendsto_ray ellTail_normal hb hσ).add_const (t * P.rowRisk normalTail b l x)
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht (show (0 : ℝ) < 1 by norm_num))] with ε hε
  have hε1 : ε < t := hε.2.trans_le (min_le_left _ _)
  have hε2 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have hd : 0 < 1 - ε := by linarith
  have hεD : ε • x ∈ DP P normalTail b p := by
    have := (convex_DP ellTail_normal hsa hp0 hp b).1 h0 hx hd.le hε.1.le (by ring)
    simpa using this
  have h1 := convex_avoid (x := ε • x) (y := x) (α := (1 - t) / (1 - ε)) (β := (t - ε) / (1 - ε))
    hp0 hp hinj hcurv hεD hx (fun r hr => ?_)
    (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le)
    (by rw [← add_div]; exact (div_eq_one_iff_eq hd.ne').2 (by ring))
  · have e1 : ((1 - t) / (1 - ε)) • (ε • x) + ((t - ε) / (1 - ε)) • x = t • x := by
      rw [smul_smul, ← add_smul]
      congr 1; field_simp; ring
    rw [e1] at h1
    have h2 : (1 - t) / (1 - ε) ≤ 1 := (div_le_one hd).2 (by linarith)
    have h3 : (t - ε) / (1 - ε) ≤ t := (div_le_iff₀ hd).2 (by nlinarith [hε.1])
    have h4 := rowRisk_nn P ellTail_normal.nonneg b l (ε • x)
    have h5 := rowRisk_nn P ellTail_normal.nonneg b l x
    nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_le_mul_of_nonneg_right h3 h5]
  · rw [show ε • x + r • (x - ε • x) = (ε + r * (1 - ε)) • x by module]
    exact smul_ne_zero (by have := mul_nonneg hr.1 hd.le; have := hε.1; positivity) hx0

/-- Segments through the origin, first half. -/
lemma convex_through (hp0 : 0 < p) (hp : p < 1 / 2) (hb : 0 < b l)
    (hinj : Function.Injective (P.B l)) (hcurv : CurvOn P b p l)
    (h0 : (0 : V n) ∈ DP P normalTail b p) {x y : V n} (hx : x ∈ DP P normalTail b p) {α₀ β₀ α β : ℝ}
    (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hab₀ : α₀ + β₀ = 1) (hz : α₀ • x + β₀ • y = 0) (hle : α₀ ≤ α)
    (hβ : 0 ≤ β) (hab : α + β = 1) : P.rowRisk normalTail b l (α • x + β • y) ≤
      α * P.rowRisk normalTail b l x + β * P.rowRisk normalTail b l y := by
  have g1 := rowRisk_nn P ellTail_normal.nonneg b l x
  have g2 := mul_nonneg hβ (rowRisk_nn P ellTail_normal.nonneg b l y)
  have hα : 0 ≤ α := hα₀.trans hle
  rcases hβ₀.eq_or_lt with h1 | h1
  · -- then `x = 0` and `β = 0`
    have h2 : β = 0 := by linarith
    have h3 : α = 1 := by linarith
    rw [h2, h3]; simp
  · have h2 : α • x + β • y = ((α - α₀) / β₀) • x := by
      have h3 : β₀ • (α • x + β • y) = (α - α₀) • x := by
        have h4 : β₀ • (α • x + β • y) - β • (α₀ • x + β₀ • y) = (β₀ * α - β * α₀) • x := by module
        rw [hz, smul_zero, sub_zero] at h4
        rw [h4]; congr 1
        have : β₀ = 1 - α₀ := by linarith
        have : β = 1 - α := by linarith
        subst_vars; ring
      rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    have h3 : (α - α₀) / β₀ ≤ α := (div_le_iff₀ h1).2 (by nlinarith)
    have h4 : (α - α₀) / β₀ ≤ 1 := h3.trans (by linarith)
    rw [h2]
    have := convex_ray hp0 hp hb hinj hcurv h0 hx (div_nonneg (by linarith) h1.le) h4
    nlinarith [mul_le_mul_of_nonneg_right h3 g1]

/-- **The last part of the proof of `thm:threshold`.** If `eq:hesscond` holds at every decision of `D_P`
other than zero, `M_l` is injective and `b_l > 0`, the risk of constraint `l` is convex on `D_P`. The case
`b_l < 0` is also true, because the origin is then not in `D_P`. For `b_l = 0` the risk is constant along
rays and jumps to zero at the origin. -/
theorem convexOn_DP (hp0 : 0 < p) (hp : p < 1 / 2) (hb : b l ≠ 0)
    (hinj : Function.Injective (P.B l)) (hcurv : CurvOn P b p l) :
    ConvexOn ℝ (DP P normalTail b p) (P.rowRisk normalTail b l) := by
  have hD := (convex_DP (P := P) ellTail_normal (normalTail_strictAnti.strictAntiOn _) hp0 hp b).1
  refine ⟨hD, fun x hx y hy α β hα hβ hab => ?_⟩
  by_cases hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ≠ 0
  · exact convex_avoid hp0 hp hinj hcurv hx hy hne hα hβ hab
  push Not at hne
  obtain ⟨t, ht, h1⟩ := hne
  have h2 : (1 - t) • x + t • y = 0 := by rw [← h1]; module
  have h0 : (0 : V n) ∈ DP P normalTail b p :=
    h2 ▸ hD hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
  have hb : 0 < b l := lt_of_le_of_ne (by
    simpa using (of_rowRisk_lt ellTail_normal ((h0.2 l).trans_lt hp)).1 (by simp [Ell.spread]))
    hb.symm
  rcases le_total (1 - t) α with h3 | h3
  · exact convex_through hp0 hp hb hinj hcurv h0 hx (by linarith [ht.2]) ht.1 (by ring) h2 h3 hβ hab
  · have h4 := convex_through (α₀ := t) (β₀ := 1 - t) (α := β) (β := α) hp0 hp hb hinj hcurv h0 hy
      ht.1 (by linarith [ht.2]) (by ring) (by rw [add_comm]; exact h2) (by linarith) hα
      (by rw [add_comm]; exact hab)
    rw [add_comm (α • x), smul_eq_mul, smul_eq_mul, add_comm (α * _)]
    exact h4

end Mult
end SL

#print axioms SL.Mult.convexOn_DP
#print axioms SL.Mult.curvature_of_convexOn
