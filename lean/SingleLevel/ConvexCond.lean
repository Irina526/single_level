import SingleLevel.ConvexHess

/-! Proposition `prop:hess`, the condition `eq:hesscond` for a positive semidefinite Hessian. -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- `ν² = āᵀ (MᵀM)⁻¹ ā`. The inverse exists if `M` is injective (`gram_inverse`). -/
noncomputable def nu2 (l : L) : ℝ := ⟪P.a l, (gram P l).inverse (P.a l)⟫_ℝ

/-- `γ = āᵀz / σ`. -/
noncomputable def gam (l : L) (z : V n) : ℝ := ⟪P.a l, z⟫_ℝ / P.spread l z

/-- `MᵀM` is invertible if `M` is injective. -/
lemma gram_inverse {l : L} (hinj : Function.Injective (P.B l)) (x : V n) :
    gram P l ((gram P l).inverse x) = x := by
  have h1 : Function.Injective (gram P l : (V n) →ₗ[ℝ] (V n)) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h2 : ⟪gram P l w, w⟫_ℝ = 0 := by
      rw [show gram P l w = 0 from hw, inner_zero_left]
    rw [inner_gram, inner_self_eq_zero] at h2
    exact hinj (by rw [h2, map_zero])
  let e : (V n) ≃L[ℝ] (V n) := (LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv
  have he : (e : (V n) →L[ℝ] (V n)) = gram P l := by ext; rfl
  rw [← he, inverse_equiv]
  exact e.apply_symm_apply x

/-- The spread of every decision other than zero is positive if `M` is injective. -/
lemma spread_pos_of_injective {l : L} (hinj : Function.Injective (P.B l)) {z : V n} (hz : z ≠ 0) :
    0 < P.spread l z := norm_pos_iff.2 fun h => hz (hinj (by rw [h, map_zero]))

lemma inner_a_eq {l : L} (hinj : Function.Injective (P.B l)) (w : V n) :
    ⟪P.a l, w⟫_ℝ = ⟪P.B l ((gram P l).inverse (P.a l)), P.B l w⟫_ℝ := by
  rw [← inner_gram, gram_inverse P hinj]

/-- `ν = ‖M (MᵀM)⁻¹ ā‖`. -/
lemma nu2_eq {l : L} (hinj : Function.Injective (P.B l)) :
    nu2 P l = ‖P.B l ((gram P l).inverse (P.a l))‖ ^ 2 := by
  rw [nu2, inner_a_eq P hinj, real_inner_self_eq_norm_sq]

lemma nu2_nonneg {l : L} (hinj : Function.Injective (P.B l)) : 0 ≤ nu2 P l := by
  rw [nu2_eq P hinj]; positivity

/-- `ηᵀz = σ` and `hᵀz = āᵀz + sσ`, and `ηᵀw = ⟪Mz, Mw⟫/σ`. -/
lemma inner_atilde (b : L → ℝ) (l : L) (z w : V n) : ⟪atilde P b l z, w⟫_ℝ =
    ⟪P.a l, w⟫_ℝ + P.slack b l z * ⟪gradient (P.spread l) z, w⟫_ℝ := by
  rw [atilde, inner_add_left, inner_smul_left]; rfl

/-- `|γ| ≤ ν`, by the inequality of Cauchy and Schwarz. -/
lemma gam_sq_le {l : L} (hinj : Function.Injective (P.B l)) {z : V n} (h : 0 < P.spread l z) :
    gam P l z ^ 2 ≤ nu2 P l := by
  rw [gam, inner_a_eq P hinj, nu2_eq P hinj, div_pow, div_le_iff₀ (by positivity), ← mul_pow]
  exact sq_le_sq' (by
    have := abs_real_inner_le_norm (P.B l ((gram P l).inverse (P.a l))) (P.B l z)
    have h1 := (abs_le.1 this).1
    exact h1) (real_inner_le_norm _ _)

/-- Sufficiency in numbers. It is used with `N = ν² - γ²`, `D = s²(‖v‖² - μ²)`, `y = s(x - γμ)`. -/
lemma psd_numbers {N D y μ α : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) (hy : y ^ 2 ≤ N * D)
    (hα : 1 + N ≤ α ^ 2) : 0 ≤ (y + α * μ) ^ 2 - μ ^ 2 + D := by
  set q := y + α * μ with hq
  have h1 : 0 ≤ N * q ^ 2 + 2 * q * y + D := by
    rcases hN.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hy
      have : y = 0 := by nlinarith [sq_nonneg y]
      rw [← h0, this]; linarith
    · have : N * (N * q ^ 2 + 2 * q * y + D) = (N * q + y) ^ 2 + (N * D - y ^ 2) := by ring
      have h2 : 0 ≤ N * (N * q ^ 2 + 2 * q * y + D) := by
        rw [this]; nlinarith [sq_nonneg (N * q + y)]
      exact nonneg_of_mul_nonneg_right h2 h0
  have h2 : (α * μ) ^ 2 = (q - y) ^ 2 := by rw [hq]; ring
  have h3 : (1 + N) * μ ^ 2 ≤ (α * μ) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hα (sq_nonneg μ)
  have h4 : (1 + N) * μ ^ 2 ≤ (1 + N) * (q ^ 2 + D) := by nlinarith
  have := le_of_mul_le_mul_left h4 (by linarith)
  linarith

lemma inner_orth {K W v : V m} {γ μ : ℝ} (hW : ‖W‖ = 1) (h1 : ⟪K, W⟫_ℝ = γ) (h2 : ⟪W, v⟫_ℝ = μ) :
    ⟪K - γ • W, v - μ • W⟫_ℝ = ⟪K, v⟫_ℝ - γ * μ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, h1, h2, real_inner_self_eq_norm_sq, hW]
  ring

/-- Every direction `w` has nonnegative curvature under `eq:hesscond`. -/
lemma quad_nonneg {b : L → ℝ} {l : L} {z : V n} (hinj : Function.Injective (P.B l))
    (h : 0 < P.spread l z) (hs : 0 < P.slack b l z)
    (hc : 1 + nu2 P l - gam P l z ^ 2 ≤ (P.slack b l z * (P.slack b l z + gam P l z) - 1) ^ 2)
    (w : V n) : 0 ≤ ⟪hessN P b l z w, w⟫_ℝ := by
  rw [inner_hessN]
  refine mul_nonneg (div_pos (phi_pos _) (by positivity)).le ?_
  set s := P.slack b l z with hsdef
  set K := P.B l ((gram P l).inverse (P.a l)) with hK
  set γ := gam P l z with hγ
  rw [inner_atilde, ← hsdef, inner_gradient_spread P h, inner_a_eq P hinj, ← hK]
  set v := P.B l w with hv
  set W := (P.spread l z)⁻¹ • P.B l z with hW
  have hWv : ⟪P.B l z, v⟫_ℝ / P.spread l z = ⟪W, v⟫_ℝ := by
    rw [hW, inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div]
  have hWn : ‖W‖ = 1 := by
    rw [hW, norm_smul, norm_inv, Real.norm_of_nonneg h.le]; exact inv_mul_cancel₀ h.ne'
  have hKW : ⟪K, W⟫_ℝ = γ := by
    rw [hW, inner_smul_right, hγ, gam, inner_a_eq P hinj, inv_mul_eq_div]
  rw [hWv]
  set μ := ⟪W, v⟫_ℝ with hμ
  set x := ⟪K, v⟫_ℝ with hx
  have hν : nu2 P l = ‖K‖ ^ 2 := nu2_eq P hinj
  -- the parts orthogonal to `W`
  have e1 : ‖v - μ • W‖ ^ 2 = ‖v‖ ^ 2 - μ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← hμ, norm_smul, hWn, mul_one,
      Real.norm_eq_abs, sq_abs]; ring
  have e2 : ‖K - γ • W‖ ^ 2 = ‖K‖ ^ 2 - γ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hKW, norm_smul, hWn, mul_one,
      Real.norm_eq_abs, sq_abs]; ring
  have e3 : ⟪K - γ • W, v - μ • W⟫_ℝ = x - γ * μ := inner_orth hWn hKW hμ.symm
  have e4 : (x - γ * μ) ^ 2 ≤ (‖K‖ ^ 2 - γ ^ 2) * (‖v‖ ^ 2 - μ ^ 2) := by
    rw [← e1, ← e2, ← e3, ← mul_pow]
    exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm _ _)).1 (real_inner_le_norm _ _)
  have hD : 0 ≤ ‖v‖ ^ 2 - μ ^ 2 := by rw [← e1]; positivity
  have hN : 0 ≤ ‖K‖ ^ 2 - γ ^ 2 := by rw [← e2]; positivity
  have key := psd_numbers (N := ‖K‖ ^ 2 - γ ^ 2) (D := s ^ 2 * (‖v‖ ^ 2 - μ ^ 2))
    (y := s * (x - γ * μ)) (μ := μ) (α := s * (s + γ) - 1) hN (by positivity)
    (by rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left e4 (sq_nonneg s)])
    (by rw [← hν]; linarith)
  have h5 : (s * (x - γ * μ) + (s * (s + γ) - 1) * μ) ^ 2 - μ ^ 2 + s ^ 2 * (‖v‖ ^ 2 - μ ^ 2) =
      s * (s * (x + s * μ) ^ 2 - 2 * μ * (x + s * μ) + s * (‖v‖ ^ 2 - μ ^ 2)) := by ring
  rw [h5] at key
  exact nonneg_of_mul_nonneg_right key hs

/-- **`prop:hess`, the condition `eq:hesscond`.** If `M` is injective, `σ > 0` and `s > 0`, the Hessian of
the risk is positive semidefinite if and only if `(s(s+γ) - 1)² ≥ 1 + ν² - γ²`. `IsPositive` means
symmetric with a nonnegative quadratic form. -/
theorem hess_cond {b : L → ℝ} {l : L} {z : V n} (hinj : Function.Injective (P.B l))
    (h : 0 < P.spread l z) (hs : 0 < P.slack b l z) :
    (hessN P b l z).IsPositive ↔
      1 + nu2 P l - gam P l z ^ 2 ≤ (P.slack b l z * (P.slack b l z + gam P l z) - 1) ^ 2 := by
  constructor
  swap
  · intro hc
    exact (isPositive_iff _).2 ⟨hessN_symm P b l z, fun w => quad_nonneg P hinj h hs hc w⟩
  intro hpos
  have hN := gam_sq_le P hinj h
  set u := (gram P l).inverse (P.a l) with hu
  set s := P.slack b l z with hsdef
  set γ := gam P l z with hγ
  set N := nu2 P l - γ ^ 2 with hNdef
  have hN0 : 0 < 1 + N := by linarith
  set α := s * (s + γ) - 1 with hα
  -- the direction of smallest curvature
  let e : ℝ := α / (s * (1 + N))
  let w : V n := ((1 + e * γ) / P.spread l z) • z - e • u
  have hne := h.ne'
  have g1 : ⟪P.a l, z⟫_ℝ = γ * P.spread l z := by rw [hγ, gam]; field_simp
  have g2 : ⟪P.B l z, P.B l u⟫_ℝ = γ * P.spread l z := by
    rw [real_inner_comm, ← inner_a_eq P hinj, g1]
  have g3 : ⟪P.a l, u⟫_ℝ = N + γ ^ 2 := by rw [hNdef]; simp [nu2, hu]
  have hBw : P.B l w = ((1 + e * γ) / P.spread l z) • P.B l z - e • P.B l u := by
    simp [w]
  have hμ : ⟪gradient (P.spread l) z, w⟫_ℝ = 1 := by
    rw [inner_gradient_spread P h, hBw, inner_sub_right, inner_smul_right, inner_smul_right, g2,
      real_inner_self_eq_norm_sq, show ‖P.B l z‖ = P.spread l z from rfl]
    field_simp; ring
  have hx : ⟪P.a l, w⟫_ℝ = γ - e * N := by
    simp only [w]
    rw [inner_sub_right, inner_smul_right, inner_smul_right, g1, g3]
    field_simp; ring
  have hv : ‖P.B l w‖ ^ 2 = 1 + e ^ 2 * N := by
    rw [hBw, norm_sub_sq_real, inner_smul_left, inner_smul_right, g2, norm_smul, norm_smul, mul_pow,
      mul_pow, ← nu2_eq P hinj, show ‖P.B l z‖ = P.spread l z from rfl, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, show nu2 P l = N + γ ^ 2 by rw [hNdef]; ring]
    simp only [RCLike.conj_to_real]
    field_simp; ring
  have h1 : 0 ≤ ⟪hessN P b l z w, w⟫_ℝ := ((isPositive_iff _).1 hpos).2 w
  rw [inner_hessN, inner_atilde, hμ, hx, hv, ← hsdef] at h1
  have h2 : 0 < phi s / P.spread l z ^ 2 := div_pos (phi_pos _) (by positivity)
  have h3 := nonneg_of_mul_nonneg_right h1 h2
  have h4 : s * (s * (γ - e * N + s * 1) ^ 2 - 2 * 1 * (γ - e * N + s * 1) +
      s * (1 + e ^ 2 * N - 1 ^ 2)) = α ^ 2 / (1 + N) - 1 := by
    simp only [e]
    have hs' := hs.ne'
    have hN' := hN0.ne'
    have hγs : γ = (α + 1) / s - s := by rw [hα]; field_simp; ring
    rw [hγs]
    field_simp
    ring
  have h5 := mul_nonneg hs.le h3
  rw [h4, sub_nonneg, le_div_iff₀ hN0] at h5
  linarith

end Mult
end SL

#print axioms SL.Mult.gram_inverse
#print axioms SL.Mult.hess_cond
