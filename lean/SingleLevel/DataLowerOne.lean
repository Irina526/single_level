import SingleLevel.DataLowerPost

/-! Theorem 15(b), Step 3, for one constraint: both terms of `eq:posterior` together. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

variable {γ p α : ℝ}

/-- `E[φ(t / t̄_M) | t = s]`, the binomial mean of the loss of the posterior mean on the box. -/
noncomputable def F (γ p α : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), bw N k s * phiFn (s / pbar γ p α N k)

lemma pbar_pos (h : Ok γ p) (hα : 1 ≤ α) {N k : ℕ} (hk : k ≤ N) : 0 < pbar γ p α N k :=
  h.tm_pos.trans_le (pbar_bounds h hα hk).1

lemma F_nonneg (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    0 ≤ F γ p α N s := Finset.sum_nonneg fun _ hk =>
  mul_nonneg (bw_nonneg h0.le h1) (phiFn_nonneg (div_pos h0
    (pbar_pos h hα (Finset.mem_range_succ_iff.1 hk))))

lemma integrable_term (h : Ok γ p) (hα : 1 ≤ α) {N k : ℕ} (hk : k ≤ N) :
    Integrable (fun s => bw N k s * phiFn (s / pbar γ p α N k)) (prior γ p α) := by
  have hα0 : 0 < α := by linarith
  have hβ := beta2_pos h hα0
  have hprob' := isProbabilityMeasureBeta hα0 hβ
  have hprob : IsProbabilityMeasure (prior γ p α) := hprob'
  have he := pbar_pos h hα hk
  have i1 : Integrable (fun s => phiFn (s / pbar γ p α N k)) (prior γ p α) := by
    have h1 : (fun s => phiFn (s / pbar γ p α N k)) =ᵐ[prior γ p α]
        fun s => s / pbar γ p α N k - 1 - (Real.log s - Real.log (pbar γ p α N k)) := by
      filter_upwards [beta_ae_mem] with s hs
      unfold phiFn
      rw [Real.log_div hs.1.ne' he.ne']
    rw [integrable_congr h1]
    exact (((beta_integrable_id hα0 hβ).div_const _).sub (integrable_const _)).sub
      ((beta_integrable_log hα0 hβ).sub (integrable_const _))
  refine i1.bdd_mul (c := (N.choose k : ℝ)) (continuous_bw N k).measurable.aestronglyMeasurable ?_
  filter_upwards [beta_ae_mem] with s hs
  rw [Real.norm_of_nonneg (bw_nonneg hs.1.le hs.2.le)]
  unfold bw
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (lik_le_one hs.1.le hs.2.le)

lemma integrable_F (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) : Integrable (F γ p α N) (prior γ p α) := by
  unfold F
  exact integrable_finsetSum _ fun k hk => integrable_term h hα (Finset.mem_range_succ_iff.1 hk)

/-- **First term.** `E_Π[φ(t / t̄)] ≥ 1/(2(α + N γ P q)) - 1/(N₀ + N)`. -/
theorem first_term (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) :
    1 / (2 * (α + N * (γ * p))) - 1 / (α / (γ * p) + N) ≤ ∫ s, F γ p α N s ∂(prior γ p α) := by
  have hα0 : 0 < α := by linarith
  have hβ := beta2_pos h hα0
  have hgp := h.gp_pos
  have hprob' := isProbabilityMeasureBeta hα0 hβ
  have hprob : IsProbabilityMeasure (prior γ p α) := hprob'
  -- the weight of the count `k`
  set w : ℕ → ℝ := fun k => ∫ s, bw N k s ∂(prior γ p α) with hw
  have ibw : ∀ k, Integrable (bw N k) (prior γ p α) := fun k => by
    refine Integrable.of_bound (continuous_bw N k).measurable.aestronglyMeasurable (N.choose k : ℝ) ?_
    filter_upwards [beta_ae_mem] with s hs
    rw [Real.norm_of_nonneg (bw_nonneg hs.1.le hs.2.le)]
    unfold bw
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (lik_le_one hs.1.le hs.2.le)
  have hw0 : ∀ k, 0 ≤ w k := fun k => integral_nonneg_of_ae (by
    filter_upwards [beta_ae_mem] with s hs
    exact bw_nonneg hs.1.le hs.2.le)
  have hw1 : ∑ k ∈ Finset.range (N + 1), w k = 1 := by
    rw [hw, ← integral_finsetSum _ fun k _ => ibw k]
    simp_rw [sum_bw]; simp
  have hw2 : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * w k = N * (γ * p) := by
    simp_rw [hw, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ => (ibw k).const_mul _]
    simp_rw [sum_mul_bw]
    rw [integral_const_mul]
    congr 1
    rw [← beta2_mean h hα0]; exact beta_mean hα0 hβ
  set x0 := α + N * (γ * p) with hx0
  have hx0p : 0 < x0 := by positivity
  set o := 1 / (α / (γ * p) + N) with ho
  -- the posterior loss for each count
  have hterm : ∀ k ∈ Finset.range (N + 1),
      w k * (1 / x0 - (k - N * (γ * p)) / (2 * x0 ^ 2) - 1 / (2 * x0) - o)
        ≤ ∫ s, bw N k s * phiFn (s / pbar γ p α N k) ∂(prior γ p α) := by
    intro k hk'
    have hk := Finset.mem_range_succ_iff.1 hk'
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : ∀ f : ℝ → ℝ, ∫ s, bw N k s * f s ∂(prior γ p α)
        = (N.choose k * (beta (α + k) (beta2 γ p α + (N - k)) / beta α (beta2 γ p α)))
          * ∫ s, f s ∂(betaMeasure (α + k) (beta2 γ p α + (N - k))) := by
      intro f
      unfold prior
      rw [mul_assoc, ← integral_lik hα0 hβ hk, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simp only [bw]; ring
    have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
    have hB := isProbabilityMeasureBeta (α := α + k) (β := beta2 γ p α + (N - k)) (by positivity)
      (by linarith)
    have e2 : w k = N.choose k * (beta (α + k) (beta2 γ p α + (N - k)) / beta α (beta2 γ p α)) := by
      have := e1 (fun _ => 1)
      simpa using this
    rw [e1, ← e2]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (first_post h hα0 hk (pbar_pos h hα hk))) (hw0 k)
    have hak : 0 < α + (k : ℝ) := by positivity
    have h1 := (omegaFn_lower hak).le
    have h2 := omegaFn_le_inv (x := α / (γ * p) + N) (by positivity)
    -- tangent of `1/x` at `x0`
    have h3 : 1 / x0 - (α + k - x0) / x0 ^ 2 ≤ 1 / (α + k) := by
      have e : 1 / (α + k) - (1 / x0 - (α + k - x0) / x0 ^ 2)
          = (α + k - x0) ^ 2 / ((α + k) * x0 ^ 2) := by field_simp; ring
      have : 0 ≤ (α + k - x0) ^ 2 / ((α + k) * x0 ^ 2) := by positivity
      linarith
    have e3 : (k : ℝ) - N * (γ * p) = α + k - x0 := by rw [hx0]; ring
    have e4 : 1 / x0 - (k - N * (γ * p)) / (2 * x0 ^ 2) - 1 / (2 * x0)
        = (1 / x0 - (α + k - x0) / x0 ^ 2) / 2 := by rw [e3]; field_simp; ring
    have e5 : 1 / (2 * (α + k)) = 1 / (α + k) / 2 := by field_simp
    rw [e4]; rw [e5] at h1
    linarith
  have hsum := Finset.sum_le_sum hterm
  have e6 : ∫ s, F γ p α N s ∂(prior γ p α)
      = ∑ k ∈ Finset.range (N + 1), ∫ s, bw N k s * phiFn (s / pbar γ p α N k) ∂(prior γ p α) := by
    unfold F
    exact integral_finsetSum _ fun k hk => integrable_term h hα (Finset.mem_range_succ_iff.1 hk)
  rw [e6]
  refine le_trans (le_of_eq ?_) hsum
  have e7 : ∀ k : ℕ, w k * (1 / x0 - (k - N * (γ * p)) / (2 * x0 ^ 2) - 1 / (2 * x0) - o)
      = w k * (1 / (2 * x0) + N * (γ * p) / (2 * x0 ^ 2) - o)
        - (k * w k) * (1 / (2 * x0 ^ 2)) := by
    intro k; field_simp; ring
  simp_rw [e7]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1, hw2]
  ring

/-- Second term, below the box. For `s < t⁻` the loss is at most `γ_l + log(t⁻/s)`. -/
lemma F_low (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) {s : ℝ} (h0 : 0 < s) (hs : s < tm γ p) :
    F γ p α N s ≤ gl γ p + Real.log (tm γ p / s) := by
  have hα0 : 0 < α := by linarith
  have hgp := h.gp_pos
  have htm := h.tm_pos
  have hs1 : s ≤ 1 := by linarith [h.tm_lt_half]
  set N0 := α / (γ * p) with hN0
  have hN0p : 0 < N0 := by positivity
  have hD : 0 < (N0 + N) * tm γ p := by positivity
  have h1 : F γ p α N s ≤ ∑ k ∈ Finset.range (N + 1),
      bw N k s * ((α + k) / ((N0 + N) * tm γ p) + Real.log (tm γ p / s)) := by
    refine Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left ?_ (bw_nonneg h0.le hs1)
    have hk := Finset.mem_range_succ_iff.1 hk'
    have he := pbar_pos h hα hk
    obtain ⟨hb1, hb2⟩ := pbar_bounds h hα hk
    set e := pbar γ p α N k
    have h2 : s / e ≤ 1 := (div_le_one he).2 (hs.le.trans hb1)
    have h3 : Real.log (s / e) = -(Real.log (e / tm γ p) + Real.log (tm γ p / s)) := by
      rw [Real.log_div h0.ne' he.ne', Real.log_div he.ne' htm.ne', Real.log_div htm.ne' h0.ne']
      ring
    have h4 : Real.log (e / tm γ p) ≤ (e - tm γ p) / tm γ p := by
      have := Real.log_le_sub_one_of_pos (div_pos he htm)
      rw [sub_div, div_self htm.ne']; exact this
    have h5 : (e - tm γ p) / tm γ p ≤ (α + k) / ((N0 + N) * tm γ p) := by
      rw [← div_div]; gcongr
    unfold phiFn
    rw [h3]
    linarith
  refine h1.trans ?_
  have e1 : ∀ k : ℕ, bw N k s * ((α + k) / ((N0 + N) * tm γ p) + Real.log (tm γ p / s))
      = bw N k s * (α / ((N0 + N) * tm γ p) + Real.log (tm γ p / s))
        + (k * bw N k s) * (1 / ((N0 + N) * tm γ p)) := by intro k; ring
  simp_rw [e1]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_bw, sum_mul_bw]
  have h6 : (α + N * s) / ((N0 + N) * tm γ p) ≤ gl γ p := by
    rw [div_le_iff₀ hD]
    have e2 : α = N0 * (tm γ p * gl γ p) := by rw [h.tm_mul_gl]; exact (div_mul_cancel₀ α hgp.ne').symm
    have h7 : (N : ℝ) * s ≤ N * tm γ p * gl γ p := by
      have a1 : (N : ℝ) * s ≤ N * tm γ p := mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg N)
      have a2 : (N : ℝ) * tm γ p ≤ N * tm γ p * gl γ p :=
        le_mul_of_one_le_right (by positivity) h.hgl.le
      linarith
    nlinarith
  have e3 : (α + N * s) / ((N0 + N) * tm γ p)
      = α / ((N0 + N) * tm γ p) + N * s * (1 / ((N0 + N) * tm γ p)) := by ring
  linarith

/-- Second term, above the box. For `s > t⁺` the loss is at most `s / t⁻`. -/
lemma F_high (h : Ok γ p) (hα : 1 ≤ α) (N : ℕ) {s : ℝ} (hs : tp γ p < s) (h1 : s ≤ 1) :
    F γ p α N s ≤ s / tm γ p := by
  have hα0 : 0 < α := by linarith
  have htm := h.tm_pos
  have h0 : 0 < s := h.tp_pos.trans hs
  have h2 : F γ p α N s ≤ ∑ k ∈ Finset.range (N + 1), bw N k s * (s / tm γ p) := by
    refine Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left ?_ (bw_nonneg h0.le h1)
    have hk := Finset.mem_range_succ_iff.1 hk'
    have he := pbar_pos h hα hk
    have hb1 := (pbar_bounds h hα hk).1
    have hb2 := pbar_le h hα0 hk
    have h3 : 0 ≤ Real.log (s / pbar γ p α N k) :=
      Real.log_nonneg ((one_le_div he).2 (hb2.trans hs.le))
    have h4 : s / pbar γ p α N k ≤ s / tm γ p := div_le_div_of_nonneg_left h0.le htm hb1
    unfold phiFn; linarith
  rw [← Finset.sum_mul, sum_bw, one_mul] at h2
  exact h2

end SL.DL

#print axioms SL.DL.first_term
#print axioms SL.DL.F_low
#print axioms SL.DL.F_high
