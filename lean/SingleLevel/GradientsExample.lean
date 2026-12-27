import SingleLevel.MultiplyLaw

/-! Example `ex:parabola`. Minimize `z₁ - 0.75 z₂` over `z₂ ≥ 0` subject to `v₁ + (z₂/2) v₂² ≤ z₁`, with a
standard normal vector `v` in the plane. For every size `ρ` with `ρ² > 3/2` the decision of one size is
computed in closed form, and for `ρ² > 15/4`, which holds for the size `2.066` of the paper, it is shown
that it is not the best decision at its own violation. No number is computed by integration here. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL.Grad.Parabola

/-- The normal law in the plane. -/
noncomputable def γ2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- The violation of the decision `z`. -/
noncomputable def viol (z : ℝ × ℝ) : ℝ := γ2.real {v | z.1 < v.1 + z.2 / 2 * v.2 ^ 2}

/-- The cost. -/
noncomputable def cost (z : ℝ × ℝ) : ℝ := z.1 - 3 / 4 * z.2

/-- Robust for the ball of size `ρ`. -/
def Robust (ρ : ℝ) (z : ℝ × ℝ) : Prop := 0 ≤ z.2 ∧ ∀ v : ℝ × ℝ, v.1 ^ 2 + v.2 ^ 2 ≤ ρ ^ 2 →
  v.1 + z.2 / 2 * v.2 ^ 2 ≤ z.1

/-- `√(ρ² - 1.5)`, the cost of the decision of one size. -/
noncomputable def root (ρ : ℝ) : ℝ := √(ρ ^ 2 - 3 / 2)

/-- The decision of one size. -/
noncomputable def dec (ρ : ℝ) : ℝ × ℝ := (root ρ + 3 / 4 * (root ρ)⁻¹, (root ρ)⁻¹)

variable {ρ : ℝ}

lemma root_pos (h : 3 / 2 < ρ ^ 2) : 0 < root ρ := Real.sqrt_pos.2 (by linarith)
lemma root_sq (h : 3 / 2 < ρ ^ 2) : root ρ ^ 2 = ρ ^ 2 - 3 / 2 := Real.sq_sqrt (by linarith)

/-- The cost of the decision of one size is `√(ρ² - 1.5)`. -/
lemma cost_dec : cost (dec ρ) = root ρ := by simp [cost, dec]

/-- The decision of one size is robust. -/
lemma robust_dec (h : 3 / 2 < ρ ^ 2) : Robust ρ (dec ρ) := by
  have hs := root_pos h
  have hs2 := root_sq h
  refine ⟨(inv_pos.2 hs).le, fun v hv => ?_⟩
  simp only [dec]
  have h1 : 0 ≤ (v.1 - root ρ) ^ 2 := sq_nonneg _
  have h2 : (root ρ) * (v.1 + (root ρ)⁻¹ / 2 * v.2 ^ 2) ≤ (root ρ) * (root ρ + 3 / 4 * (root ρ)⁻¹) := by
    have e1 : (root ρ) * (v.1 + (root ρ)⁻¹ / 2 * v.2 ^ 2) = root ρ * v.1 + v.2 ^ 2 / 2 := by
      field_simp
    have e2 : (root ρ) * (root ρ + 3 / 4 * (root ρ)⁻¹) = root ρ ^ 2 + 3 / 4 := by field_simp
    rw [e1, e2]; nlinarith
  exact le_of_mul_le_mul_left h2 hs

/-- **The decision of one size.** It is the only cheapest robust decision. -/
theorem dec_optimal (h : 3 / 2 < ρ ^ 2) {z : ℝ × ℝ} (hz : Robust ρ z) :
    cost (dec ρ) ≤ cost z ∧ (cost z = cost (dec ρ) → z = dec ρ) := by
  have hs := root_pos h
  have hs2 := root_sq h
  obtain ⟨hz2, hz⟩ := hz
  have hq : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h1 := hz (root ρ, √(3 / 2)) (by simp only [hq, hs2]; linarith)
  simp only [hq] at h1
  rw [cost_dec]
  refine ⟨by simp only [cost]; linarith, fun hc => ?_⟩
  simp only [cost] at hc
  -- the scenario `(x, √(ρ² - x²))` close to `x = √(ρ² - 1.5)` shows that the second entry is `1/√(..)`
  have key : ∀ x : ℝ, x ^ 2 ≤ ρ ^ 2 → (x - root ρ) * (1 - z.2 / 2 * (x + root ρ)) ≤ 0 := by
    intro x hx
    have h2 := hz (x, √(ρ ^ 2 - x ^ 2)) (by
      simp only [Real.sq_sqrt (show 0 ≤ ρ ^ 2 - x ^ 2 by linarith)]; linarith)
    simp only [Real.sq_sqrt (show 0 ≤ ρ ^ 2 - x ^ 2 by linarith)] at h2
    have h3 : z.1 = root ρ + 3 / 4 * z.2 := by linarith
    rw [h3] at h2
    have h4 : ρ ^ 2 = root ρ ^ 2 + 3 / 2 := by linarith
    rw [h4] at h2; nlinarith
  have hz2e : z.2 * root ρ = 1 := by
    -- otherwise the first factor and the second one have the same sign for some `x` near the root
    set η := (1 - z.2 * root ρ) / (z.2 + 1) with hη
    have hz21 : 0 < z.2 + 1 := by linarith
    have hηe : η * (z.2 + 1) = 1 - z.2 * root ρ := div_mul_cancel₀ _ hz21.ne'
    by_contra hne
    have hη0 : η ≠ 0 := fun h0 => by rw [h0, zero_mul] at hηe; exact hne (by linarith)
    -- choose `x = root ρ + t η` with a small `t`
    have hcont : Tendsto (fun t : ℝ => (root ρ + t * η) ^ 2) (𝓝[>] 0) (𝓝 (root ρ ^ 2)) := by
      have : Continuous fun t : ℝ => (root ρ + t * η) ^ 2 := by fun_prop
      have h5 := this.tendsto 0
      simp only [zero_mul, add_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2⟩ := ((hcont.eventually (gt_mem_nhds (show root ρ ^ 2 < ρ ^ 2 by linarith))).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have h6 := key _ ht1.le
    have h7 : (root ρ + t * η - root ρ) * (1 - z.2 / 2 * (root ρ + t * η + root ρ))
        = t * η ^ 2 * (z.2 + 1 - t * z.2 / 2) := by
      have : 1 - z.2 / 2 * (root ρ + t * η + root ρ) = η * (z.2 + 1) - z.2 / 2 * (t * η) := by
        rw [hηe]; ring
      rw [this]; ring
    rw [h7] at h6
    have h8 : 0 < z.2 + 1 - t * z.2 / 2 := by nlinarith [ht2.1, ht2.2]
    have h9 : 0 < t * η ^ 2 := mul_pos ht2.1 (by positivity)
    exact absurd h6 (not_le.2 (mul_pos h9 h8))
  have e2 : z.2 = (root ρ)⁻¹ := eq_inv_of_mul_eq_one_left hz2e
  refine Prod.ext ?_ e2
  simp only [dec]; rw [← e2]; linarith

/-- **The worst-case gradient is `(-1, 0.75)`.** At every point of the ball where the constraint of the
decision of one size is tight, `v₂²/2 = 0.75`, so the gradient `(-1, v₂²/2)` in the decision is
`(-1, 0.75)`, for every choice of the measure `μ` of `thm:oneNL`. The dual price is one, because the
gradient of the cost is `(1, -0.75)`. -/
theorem worst_case (h : 3 / 2 < ρ ^ 2) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 ≤ ρ ^ 2)
    (ht : v.1 + (dec ρ).2 / 2 * v.2 ^ 2 = (dec ρ).1) : v.1 = root ρ ∧ v.2 ^ 2 / 2 = 3 / 4 := by
  have hs := root_pos h
  have hs2 := root_sq h
  simp only [dec] at ht
  have e : root ρ * v.1 + v.2 ^ 2 / 2 = root ρ ^ 2 + 3 / 4 := by
    have := congrArg (fun x => root ρ * x) ht
    field_simp at this; linarith
  have h1 : v.1 = root ρ := by
    have : (v.1 - root ρ) ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _)); linarith
  exact ⟨h1, by rw [h1] at e; nlinarith⟩

/-- The printed numbers `z = (2.114, 0.601)` and the cost `1.663`, for every size that rounds to `2.0655`. -/
theorem numbers (h1 : 2.0655 ≤ ρ) (h2 : ρ ≤ 2.0656) :
    |(dec ρ).1 - 2.114| < 0.0005 ∧ |(dec ρ).2 - 0.601| < 0.0005 ∧ |cost (dec ρ) - 1.663| < 0.0005 := by
  have hq : 3 / 2 < ρ ^ 2 := by nlinarith
  have hs := root_pos hq
  have hs2 := root_sq hq
  have a1 : 1.66321 < root ρ := by
    by_contra h; push Not at h; nlinarith
  have a2 : root ρ < 1.66335 := by
    by_contra h; push Not at h; nlinarith
  have b1 : (root ρ)⁻¹ < 0.60125 := by rw [inv_lt_comm₀ hs (by norm_num)]; norm_num at a1 ⊢; linarith
  have b2 : 0.60119 < (root ρ)⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hs]; norm_num at a2 ⊢; linarith
  rw [cost_dec]
  simp only [dec, abs_lt]
  norm_num at a1 a2 b1 b2 ⊢
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end SL.Grad.Parabola
