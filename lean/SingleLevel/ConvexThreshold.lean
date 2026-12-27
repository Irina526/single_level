import SingleLevel.ConvexSegment

/-! Theorem `thm:threshold` (a threshold for normal coefficients) and the claim after it that the
threshold of part (a) cannot be lowered. -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} {P : Ell n m J L}

/-- `(ν + √(ν² + 8)) / 2`, with `ν² = nu2`. -/
noncomputable def thrA (ν2 : ℝ) : ℝ := (√ν2 + √(ν2 + 8)) / 2

/-- `(-γ + √(γ² + 4 + 4 √(1 + ν² - γ²))) / 2`. -/
noncomputable def thrB (ν2 γ : ℝ) : ℝ := (-γ + √(γ ^ 2 + 4 + 4 * √(1 + ν2 - γ ^ 2))) / 2

/-- Above the threshold of (a), `s (s - ν) ≥ 2`. -/
lemma thrA_le {ν2 s : ℝ} (hν : 0 ≤ ν2) (h : thrA ν2 ≤ s) : 2 ≤ s * (s - √ν2) := by
  have h1 := Real.sq_sqrt hν
  have h2 := Real.sq_sqrt (show 0 ≤ ν2 + 8 by linarith)
  have h3 := Real.sqrt_nonneg ν2
  have h4 := Real.sqrt_nonneg (ν2 + 8)
  have h5 : √(ν2 + 8) ≤ 2 * s - √ν2 := by unfold thrA at h; linarith
  nlinarith [mul_self_le_mul_self h4 h5]

/-- The computation in the proof of (a). -/
lemma cond_a {ν s γ : ℝ} (hν : 0 ≤ ν) (hs : 0 < s) (h : 2 ≤ s * (s - ν)) (hγ : γ ^ 2 ≤ ν ^ 2) :
    1 + ν ^ 2 - γ ^ 2 ≤ (s * (s + γ) - 1) ^ 2 := by
  have h1 := abs_le.1 (abs_le_of_sq_le_sq hγ hν)
  have h2 : ν ≤ s := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hs (sub_pos.2 hn)]
  -- `A = s (s - ν) - 1 ≥ 1` and `δ = γ + ν ≥ 0`
  have h3 : 0 ≤ γ + ν := by linarith [h1.1]
  have e1 : (s * (s + γ) - 1) ^ 2 = (s * (s - ν) - 1) ^ 2 +
      2 * (s * (s - ν) - 1) * (s * (γ + ν)) + s ^ 2 * (γ + ν) ^ 2 := by ring
  have h4 : 0 ≤ s * (γ + ν) := mul_nonneg hs.le h3
  have h5 : ν * (γ + ν) ≤ s * (γ + ν) := mul_le_mul_of_nonneg_right h2 h3
  rw [e1]
  nlinarith [mul_nonneg (show 0 ≤ s * (s - ν) - 2 by linarith) h4,
    sq_nonneg (s * (γ + ν)), sq_nonneg (γ + ν)]

/-- The computation in the proof of (b). -/
lemma cond_b {ν2 s γ g : ℝ} (hg : 0 ≤ g) (hgν : g ^ 2 ≤ ν2) (hγ : g ≤ γ) (hs : 0 < s)
    (h : thrB ν2 g ≤ s) : 1 + ν2 - γ ^ 2 ≤ (s * (s + γ) - 1) ^ 2 := by
  have h0 : 0 ≤ 1 + ν2 - g ^ 2 := by linarith
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sqrt_nonneg (1 + ν2 - g ^ 2)
  set R := √(1 + ν2 - g ^ 2) with hR
  have h3 := Real.sq_sqrt (show 0 ≤ g ^ 2 + 4 + 4 * R by positivity)
  have h4 : √(g ^ 2 + 4 + 4 * R) ≤ 2 * s + g := by unfold thrB at h; linarith
  have h5 : R ≤ s * (s + g) - 1 := by
    nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) h4]
  have h6 : R ≤ s * (s + γ) - 1 := by nlinarith
  nlinarith [mul_self_le_mul_self h2 h6]

variable {b : L → ℝ} {p : ℝ} {l : L}

/-- **`thm:threshold`(a) for one constraint.** Only `b_l ≠ 0` is needed. -/
theorem threshold_a_row (hp0 : 0 < p) (hp : p < 1 / 2) (hb : b l ≠ 0)
    (hinj : Function.Injective (P.B l)) (h : thrA (nu2 P l) ≤ tinv normalTail p) :
    ConvexOn ℝ (DP P normalTail b p) (P.rowRisk normalTail b l) := by
  refine convexOn_DP hp0 hp hb hinj fun z hz hz0 => ?_
  have hσ := spread_pos_of_injective P hinj hz0
  have h1 := le_slack_of_DP ellTail_normal (normalTail_strictAnti.strictAntiOn _) hp0 hp hz hσ
  have hν := nu2_nonneg P hinj
  have h2 := cond_a (Real.sqrt_nonneg _) (h1.1.trans_le h1.2) (thrA_le hν (h.trans h1.2))
    (γ := gam P l z) (by rw [Real.sq_sqrt hν]; exact gam_sq_le P hinj hσ)
  rwa [Real.sq_sqrt hν] at h2

/-- **`thm:threshold`(b) for one constraint**, with `g` for `γ_l`. The conditions `0 ≤ γ_l ≤ ν_l` are written
`0 ≤ g` and `g² ≤ ν²`. -/
theorem threshold_b_row (hp0 : 0 < p) (hp : p < 1 / 2) (hb : b l ≠ 0)
    (hinj : Function.Injective (P.B l)) {g : ℝ} (hg : 0 ≤ g) (hgν : g ^ 2 ≤ nu2 P l)
    (hgz : ∀ z ∈ DP P normalTail b p, g * P.spread l z ≤ ⟪P.a l, z⟫_ℝ)
    (h : thrB (nu2 P l) g ≤ tinv normalTail p) :
    ConvexOn ℝ (DP P normalTail b p) (P.rowRisk normalTail b l) := by
  refine convexOn_DP hp0 hp hb hinj fun z hz hz0 => ?_
  have hσ := spread_pos_of_injective P hinj hz0
  have h1 := le_slack_of_DP ellTail_normal (normalTail_strictAnti.strictAntiOn _) hp0 hp hz hσ
  exact cond_b hg hgν ((le_div_iff₀ hσ).2 (hgz z hz)) (h1.1.trans_le h1.2) (h.trans h1.2)

/-- **`thm:threshold`(a).** Normal data, `b_l > 0`, injective `M_l`, `0 < P < 1/2` and
`T⁻¹(P) ≥ (ν_l + √(ν_l² + 8)) / 2` for all `l`. The risks are then convex at level `P` in the exact
sense of Section 6.5. -/
theorem threshold_a (hp0 : 0 < p) (hp : p < 1 / 2) (hb : ∀ l, 0 < b l)
    (hinj : ∀ l, Function.Injective (P.B l)) (h : ∀ l, thrA (nu2 P l) ≤ tinv normalTail p) :
    ConvexRisks P normalTail b p :=
  ⟨hp0, hp, ellTail_normal.cont.continuousOn, normalTail_strictAnti.strictAntiOn _,
    fun l => threshold_a_row hp0 hp (hb l).ne' (hinj l) (h l)⟩

/-- **`thm:threshold`(b).** -/
theorem threshold_b (hp0 : 0 < p) (hp : p < 1 / 2) (hb : ∀ l, 0 < b l)
    (hinj : ∀ l, Function.Injective (P.B l)) {g : L → ℝ} (hg : ∀ l, 0 ≤ g l)
    (hgν : ∀ l, g l ^ 2 ≤ nu2 P l)
    (hgz : ∀ l, ∀ z ∈ DP P normalTail b p, g l * P.spread l z ≤ ⟪P.a l, z⟫_ℝ)
    (h : ∀ l, thrB (nu2 P l) (g l) ≤ tinv normalTail p) : ConvexRisks P normalTail b p :=
  ⟨hp0, hp, ellTail_normal.cont.continuousOn, normalTail_strictAnti.strictAntiOn _,
    fun l => threshold_b_row hp0 hp (hb l).ne' (hinj l) (hg l) (hgν l) (hgz l) (h l)⟩

/-- **Section 6.5.** "For normal data and positive right-hand sides the risks are convex at small levels, if
no nontrivial combination of the coefficients of a constraint is certain." So the conditions of
`threshold_a` can be satisfied for every such problem. -/
theorem convex_small_levels [Finite L] (hb : ∀ l, 0 < b l)
    (hinj : ∀ l, Function.Injective (P.B l)) :
    ∃ pbar > 0, ∀ p, 0 < p → p < pbar → ConvexRisks P normalTail b p := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun l => thrA (nu2 P l)).bddAbove
  refine ⟨min (normalTail M) (1 / 2), lt_min (normalTail_pos _) (by norm_num), fun p h0 h1 => ?_⟩
  have hp : p < 1 / 2 := h1.trans_le (min_le_right _ _)
  refine threshold_a h0 hp hb hinj fun l => (hM ⟨l, rfl⟩).trans ?_
  have h2 : normalTail (tinv normalTail p) < normalTail M := by
    rw [(tinv_spec ellTail_normal h0 hp.le).2]; exact h1.trans_le (min_le_left _ _)
  exact (normalTail_strictAnti.lt_iff_gt.1 h2).le

/-- `D_P` contains every decision of `Z` with total risk at most `P`. -/
theorem mem_DP_of_risk [Fintype L] {z : V n} (hz : z ∈ P.Z) (hr : P.risk normalTail b z ≤ p) :
    z ∈ DP P normalTail b p := mem_DP ellTail_normal.nonneg hz hr

/-- **Text after `thm:threshold`.** Part (b) with `γ_l = 0` applies if decisions and mean coefficients are
nonnegative. -/
theorem threshold_b_nonneg (hp0 : 0 < p) (hp : p < 1 / 2) (hb : ∀ l, 0 < b l)
    (hinj : ∀ l, Function.Injective (P.B l)) (hz : ∀ z ∈ P.Z, ∀ i, 0 ≤ z i)
    (ha : ∀ l i, 0 ≤ P.a l i) (h : ∀ l, √(4 + 4 * √(1 + nu2 P l)) / 2 ≤ tinv normalTail p) :
    ConvexRisks P normalTail b p :=
  threshold_b hp0 hp hb hinj (g := fun _ => 0) (fun _ => le_rfl)
    (fun l => by simpa using nu2_nonneg P (hinj l))
    (fun l z hzD => by
      rw [zero_mul, PiLp.inner_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hz z hzD.1 i) (ha l i))
    fun l => by simpa [thrB] using h l

/-- Below the threshold of (a) there is a size `s > ν`, `s > r`, with `0 < s (s - ν) < 2`. -/
lemma exists_size {ν2 r : ℝ} (hν : 0 ≤ ν2) (h : r < thrA ν2) :
    ∃ s, r < s ∧ √ν2 < s ∧ s * (s - √ν2) < 2 := by
  have h1 := Real.sq_sqrt hν
  have h2 := Real.sq_sqrt (show 0 ≤ ν2 + 8 by linarith)
  have h3 := Real.sqrt_nonneg ν2
  have h4 := Real.sqrt_nonneg (ν2 + 8)
  have h5 : √ν2 < thrA ν2 := by
    have : √ν2 < √(ν2 + 8) := Real.sqrt_lt_sqrt hν (by linarith)
    unfold thrA; linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt h h5)
  refine ⟨s, (le_max_left _ _).trans_lt hs1, (le_max_right _ _).trans_lt hs1, ?_⟩
  have h6 : 2 * s - √ν2 < √(ν2 + 8) := by unfold thrA at hs2; linarith
  have h7 : 0 ≤ 2 * s - √ν2 := by
    have := (le_max_right r (√ν2)).trans_lt hs1; linarith
  nlinarith [mul_self_lt_mul_self h7 h6]

/-- **The threshold of part (a) cannot be lowered** (text after `thm:threshold`). For one constraint and
`Z = ℝ^n`, `n ≥ 1`, the risk is not convex on `D_P` at any smaller size `T⁻¹(P)`. -/
theorem threshold_sharp (hn : 0 < n) (hZ : P.Z = Set.univ) (hL : ∀ k : L, k = l) (hp0 : 0 < p)
    (hp : p < 1 / 2) (hb : 0 < b l) (hinj : Function.Injective (P.B l))
    (h : tinv normalTail p < thrA (nu2 P l)) :
    ¬ ConvexOn ℝ (DP P normalTail b p) (P.rowRisk normalTail b l) := by
  intro hc
  have hsa : StrictAntiOn normalTail (Set.Ici 0) := normalTail_strictAnti.strictAntiOn _
  obtain ⟨hr0, hr⟩ := tinv_spec ellTail_normal hp0 hp.le
  have hr0 : 0 < tinv normalTail p := lt_of_le_of_ne hr0 fun h0 => by
    rw [← h0, ellTail_normal.half] at hr; linarith
  have hν := nu2_nonneg P hinj
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_size hν h
  have hs0 : 0 < s := hr0.trans hs1
  -- a decision with `γ = -ν` and slack `s`
  obtain ⟨z, hz0, hγ, hsl⟩ : ∃ z : V n, 0 < P.spread l z ∧ gam P l z = -√(nu2 P l) ∧
      P.slack b l z = s := by
    set ν := √(nu2 P l) with hνdef
    have hd : 0 < s - ν := by linarith
    -- a direction with `āᵀ z = -ν σ`
    obtain ⟨z₁, h1, h2⟩ : ∃ z₁ : V n, 0 < P.spread l z₁ ∧ ⟪P.a l, z₁⟫_ℝ = -ν * P.spread l z₁ := by
      set u := (gram P l).inverse (P.a l) with hu
      have hau : ⟪P.a l, u⟫_ℝ = P.spread l u ^ 2 := by
        rw [show ⟪P.a l, u⟫_ℝ = nu2 P l from rfl, nu2_eq P hinj]; rfl
      have hνu : ν = P.spread l u := by
        rw [hνdef, nu2_eq P hinj]; exact Real.sqrt_sq (norm_nonneg _)
      by_cases hu0 : u = 0
      · have ha : P.a l = 0 := by rw [← gram_inverse P hinj (P.a l), ← hu, hu0, map_zero]
        have hne : (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : V n) ≠ 0 := by simp
        refine ⟨_, spread_pos_of_injective P hinj hne, ?_⟩
        rw [hνu, hu0, ha]; simp [Ell.spread]
      · have hσu := spread_pos_of_injective P hinj hu0
        refine ⟨-u, by simpa [Ell.spread] using hσu, ?_⟩
        rw [inner_neg_right, hau, hνu, show P.spread l (-u) = P.spread l u by simp [Ell.spread]]
        ring
    -- rescale it
    set t := b l / ((s - ν) * P.spread l z₁) with ht
    have ht0 : 0 < t := by positivity
    have h3 : P.spread l (t • z₁) = t * P.spread l z₁ := by
      simp [Ell.spread, norm_smul, abs_of_pos ht0]
    refine ⟨t • z₁, by rw [h3]; positivity, ?_, ?_⟩
    · rw [gam, h3, inner_smul_right, h2]; field_simp
    · rw [Ell.slack, h3, inner_smul_right, h2, ht]
      have := h1.ne'; have := hd.ne'; have := hb.ne'
      field_simp; ring
  -- `D_P` is a neighborhood of it
  have hnhds : DP P normalTail b p ∈ 𝓝 z := by
    have hcs : ContinuousAt (P.slack b l) z :=
      (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_slack P b hz0)).continuousAt
    filter_upwards [(spread_cont P l).continuousAt.eventually (lt_mem_nhds hz0),
      hcs.eventually (lt_mem_nhds (show tinv normalTail p < P.slack b l z by rw [hsl]; exact hs1))]
      with x hx1 hx2
    refine ⟨by rw [hZ]; trivial, fun k => ?_⟩
    rw [hL k, rowRisk_pos_spread P _ b hx1, ← hr]
    exact ellTail_normal.anti hx2.le
  have hdiff : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (P.rowRisk normalTail b l) x := by
    filter_upwards [(spread_cont P l).continuousAt.eventually (lt_mem_nhds hz0)] with x hx
    exact (hess_formula P b hx).1.differentiableAt
  have hpsd := (hess_cond P hinj hz0 (by rw [hsl]; exact hs0)).1
    ((isPositive_iff _).2 ⟨hessN_symm P b l z,
      curvature_of_convexOn hc hnhds hdiff (hess_formula P b hz0).2⟩)
  rw [hsl, hγ, neg_sq, Real.sq_sqrt hν] at hpsd
  have h4 : 0 < s * (s - √(nu2 P l)) := mul_pos hs0 (by linarith)
  nlinarith [show s * (s + -√(nu2 P l)) = s * (s - √(nu2 P l)) by ring]

end Mult
end SL

#print axioms SL.Mult.threshold_a
#print axioms SL.Mult.threshold_b
#print axioms SL.Mult.threshold_b_nonneg
#print axioms SL.Mult.convex_small_levels
#print axioms SL.Mult.threshold_sharp
