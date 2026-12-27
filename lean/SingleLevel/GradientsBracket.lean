import SingleLevel.GradientsCore

/-! The limit of the bracket `1{ψ(z₀ + δ, u) > 0} - 1{ψ(z₀, u) > 0}` at a point `u = v + τ r n` near a
point `v` of the boundary, for a constraint that is differentiable in `(z, u)` at `(z₀, v)`. Used for
linear and for curved constraints. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory Set

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- One if the constraint with value `x` fails, zero if it holds. -/
noncomputable def ind (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma ind_nonneg (x : ℝ) : 0 ≤ ind x := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (x : ℝ) : ind x ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma abs_ind_sub_le (x y : ℝ) : |ind x - ind y| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma measurable_ind : Measurable ind :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- If the status changes, the value is at most the change of the value. -/
lemma abs_le_of_ind_ne {x y : ℝ} (h : ind x ≠ ind y) : |y| ≤ |x - y| := by
  unfold ind at h
  split_ifs at h with h1 h2 h2
  · exact absurd rfl h
  · rw [abs_of_nonpos (not_lt.1 h2), abs_of_pos (by linarith [not_lt.1 h2])]; linarith
  · rw [abs_of_pos h2, abs_of_neg (by linarith [not_lt.1 h1])]; linarith [not_lt.1 h1]
  · exact absurd rfl h

lemma ind_eventually_eq {τ x : ℕ → ℝ} {c : ℝ} (hτ : ∀ k, 0 < τ k)
    (hx : Tendsto (fun k => (τ k)⁻¹ * x k) atTop (𝓝 c)) (hc : c ≠ 0) :
    ∀ᶠ k in atTop, ind (x k) = ind c := by
  rcases lt_or_gt_of_ne hc with h | h
  · filter_upwards [hx.eventually (gt_mem_nhds h)] with k hk
    have : x k < 0 := by
      by_contra h'; exact absurd hk (not_lt.2 (mul_nonneg (inv_pos.2 (hτ k)).le (not_lt.1 h')))
    simp [ind, not_lt.2 this.le, not_lt.2 h.le]
  · filter_upwards [hx.eventually (lt_mem_nhds h)] with k hk
    have : 0 < x k := by
      by_contra h'
      exact absurd hk (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (hτ k)).le (not_lt.1 h')))
    simp [ind, this, h]

/-- `ψ(z₀ + δ, v + τ r n) / τ` tends to the derivative in the direction `(δ̄, r n)`. -/
lemma quotient_limit {ψ : Z → E → ℝ} {z₀ : Z} {v : E} {D : Z × E →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun p : Z × E => ψ p.1 p.2) D (z₀, v)) (h0 : ψ z₀ v = 0) (n : E)
    {δ : ℕ → Z} {τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hτ0 : Tendsto τ atTop (𝓝 0)) {e : Z}
    (he : Tendsto (fun k => (τ k)⁻¹ • δ k) atTop (𝓝 e)) (r : ℝ) :
    Tendsto (fun k => (τ k)⁻¹ * ψ (z₀ + δ k) (v + (τ k * r) • n)) atTop (𝓝 (D (e, r • n))) := by
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := hτ0.smul he
    rw [zero_smul] at this
    refine this.congr fun k => ?_
    simp [smul_smul, mul_inv_cancel₀ (hτ k).ne']
  have h1 : Tendsto (fun k => (δ k, (τ k * r) • n)) atTop (𝓝 (0 : Z × E)) := by
    refine hδ.prodMk_nhds ?_
    simpa using (hτ0.mul_const r).smul_const n
  have h2 : Tendsto (fun k => (τ k)⁻¹ • (δ k, (τ k * r) • n)) atTop (𝓝 (e, r • n)) := by
    refine Tendsto.congr (fun k => ?_) (he.prodMk_nhds tendsto_const_nhds)
    simp [smul_smul, inv_mul_cancel_left₀ (hτ k).ne']
  have := (hasFDerivWithinAt_univ.2 hD).lim h1 (Eventually.of_forall fun _ => mem_univ _) h2
  refine this.congr fun k => ?_
  simp [h0]

/-- The bracket at `v + τ r n` is eventually `1{r + α > 0} - 1{r > 0}` with
`α = D(δ̄, 0) / D(0, n)`, except for two values of `r`. -/
lemma bracket_limit {ψ : Z → E → ℝ} {z₀ : Z} {v : E} {D : Z × E →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun p : Z × E => ψ p.1 p.2) D (z₀, v)) (h0 : ψ z₀ v = 0) {n : E}
    (hn : 0 < D (0, n)) {δ : ℕ → Z} {τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hτ0 : Tendsto τ atTop (𝓝 0))
    {e : Z} (he : Tendsto (fun k => (τ k)⁻¹ • δ k) atTop (𝓝 e)) :
    ∀ᵐ r : ℝ, ∀ᶠ k in atTop,
      ind (ψ (z₀ + δ k) (v + (τ k * r) • n)) - ind (ψ z₀ (v + (τ k * r) • n))
        = (if 0 < r + D (e, 0) / D (0, n) then (1 : ℝ) else 0) - if 0 < r then 1 else 0 := by
  have hae : ∀ᵐ r : ℝ, r ≠ 0 ∧ r ≠ -(D (e, 0) / D (0, n)) := by
    have h1 : ∀ᵐ r : ℝ, r ≠ 0 := Measure.ae_ne volume 0
    have h2 : ∀ᵐ r : ℝ, r ≠ -(D (e, 0) / D (0, n)) := Measure.ae_ne volume _
    filter_upwards [h1, h2] with r a b using ⟨a, b⟩
  filter_upwards [hae] with r ⟨hr0, hr1⟩
  have e1 : ∀ x : Z, D (x, r • n) = D (0, n) * (r + D (x, 0) / D (0, n)) := by
    intro x
    have : (x, r • n) = (x, (0 : E)) + r • ((0 : Z), n) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]; field_simp; ring
  have h1 := quotient_limit hD h0 n hτ hτ0 he r
  have h2 := quotient_limit hD h0 n hτ hτ0 (δ := fun _ => 0) (e := 0) (by simp) r
  rw [e1] at h1 h2
  have c1 : D (0, n) * (r + D (e, 0) / D (0, n)) ≠ 0 :=
    mul_ne_zero hn.ne' fun h => hr1 (by linarith)
  have c2 : D (0, n) * (r + D ((0 : Z), (0 : E)) / D (0, n)) ≠ 0 := by
    refine mul_ne_zero hn.ne' ?_
    have : D ((0 : Z), (0 : E)) = 0 := map_zero D
    rw [this]; simpa using hr0
  filter_upwards [ind_eventually_eq hτ h1 c1, ind_eventually_eq hτ h2 c2] with k a b
  rw [add_zero] at b
  rw [a, b]
  have e0 : D ((0 : Z), (0 : E)) = 0 := map_zero D
  simp only [ind, e0, zero_div, add_zero, mul_pos_iff_of_pos_left hn]

end SL.Grad
