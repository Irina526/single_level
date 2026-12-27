import SingleLevel.DataLowerErr
import SingleLevel.DataLowerBayes

/-! Theorem 15(b), Step 3, for one constraint: the posterior mean on the box and the first term. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

/-! ### Sums over the binomial count -/

/-- The binomial weight `C(N,k) t^k (1-t)^(N-k)`. -/
noncomputable def bw (N k : ℕ) (t : ℝ) : ℝ := N.choose k * lik N k t

lemma bw_nonneg {N k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bw N k t :=
  mul_nonneg (Nat.cast_nonneg _) (lik_nonneg h0 h1)

lemma sum_bw (N : ℕ) (t : ℝ) : ∑ k ∈ Finset.range (N + 1), bw N k t = 1 := by
  have := add_pow t (1 - t) N
  rw [add_sub_cancel, one_pow] at this
  rw [this]
  exact Finset.sum_congr rfl fun k _ => by unfold bw lik; ring

lemma sum_mul_bw (N : ℕ) (t : ℝ) : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * bw N k t = N * t := by
  have h1 := congrArg (Polynomial.eval t) (bernsteinPolynomial.sum_smul ℝ N)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_natCast, nsmul_eq_mul] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => by unfold bw lik; ring

lemma continuous_bw (N k : ℕ) : Continuous (bw N k) := by
  unfold bw; exact continuous_const.mul (continuous_lik N k)

/-! ### The beta law on an interval -/

lemma beta_Icc_pos {a b lo hi : ℝ} (ha : 0 < a) (hb : 0 < b) (hlo : 0 < lo) (hlh : lo < hi)
    (hhi : hi < 1) : 0 < (betaMeasure a b).real (Icc lo hi) := by
  have := isProbabilityMeasureBeta ha hb
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  unfold betaMeasure
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [withDensity_apply _ measurableSet_Icc, setLIntegral_pos_iff hm]
  have h1 : Icc lo hi ⊆ Function.support (betaPDF a b) ∩ Icc lo hi := by
    intro s hs
    refine ⟨?_, hs⟩
    rw [Function.mem_support]
    exact (ENNReal.ofReal_pos.2 (betaPDFReal_pos (hlo.trans_le hs.1) (hs.2.trans_lt hhi) ha hb)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono h1)
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.2 (by linarith)

section one
variable {γ p α : ℝ}

/-- The prior of one `t_l` before conditioning, the beta law with parameters `α` and `N₀ - α`. -/
noncomputable def prior (γ p α : ℝ) : Measure ℝ := betaMeasure α (beta2 γ p α)

/-- The posterior mean of `t_l` on the box, given the count `k`. -/
noncomputable def pbar (γ p α : ℝ) (N k : ℕ) : ℝ :=
  pmean ((prior γ p α).restrict (Icc (tm γ p) (tp γ p))) N k

/-- The posterior mean on the box is the mean of a beta law on the box. -/
lemma pbar_eq (h : Ok γ p) (hα : 0 < α) {N k : ℕ} (hk : k ≤ N) :
    pbar γ p α N k = (∫ s in Icc (tm γ p) (tp γ p), s
        ∂(betaMeasure (α + k) (beta2 γ p α + (N - k))))
      / (betaMeasure (α + k) (beta2 γ p α + (N - k))).real (Icc (tm γ p) (tp γ p)) := by
  have hβ := beta2_pos h hα
  have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have hc : 0 < beta (α + k) (beta2 γ p α + (N - k)) / beta α (beta2 γ p α) :=
    div_pos (beta_pos (by positivity) (by linarith)) (beta_pos hα hβ)
  have hB := isProbabilityMeasureBeta (α := α + k) (β := beta2 γ p α + (N - k)) (by positivity)
    (by linarith)
  have key : ∀ f : ℝ → ℝ, ∫ s in Icc (tm γ p) (tp γ p), lik N k s * f s ∂(prior γ p α)
      = beta (α + k) (beta2 γ p α + (N - k)) / beta α (beta2 γ p α)
        * ∫ s in Icc (tm γ p) (tp γ p), f s ∂(betaMeasure (α + k) (beta2 γ p α + (N - k))) := by
    intro f
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_lik hα hβ hk]
    unfold prior
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc (tm γ p) (tp γ p) <;> simp [hs]
  have k1 := key (fun _ => 1)
  simp only [mul_one] at k1
  have k2 : ∫ _s in Icc (tm γ p) (tp γ p), (1 : ℝ)
      ∂(betaMeasure (α + k) (beta2 γ p α + (N - k)))
      = (betaMeasure (α + k) (beta2 γ p α + (N - k))).real (Icc (tm γ p) (tp γ p)) := by simp
  unfold pbar pmean
  rw [key (fun s => s), k1, k2, mul_div_mul_left _ _ hc.ne']

lemma pbar_bounds (h : Ok γ p) (hα : 1 ≤ α) {N k : ℕ} (hk : k ≤ N) :
    tm γ p ≤ pbar γ p α N k ∧
      pbar γ p α N k - tm γ p ≤ (α + k) / (α / (γ * p) + N) := by
  have hα0 : 0 < α := by linarith
  have hβ := beta2_pos h hα0
  have hβ1 : 1 ≤ beta2 γ p α := by linarith [beta2_ge h hα0]
  have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB := isProbabilityMeasureBeta (α := α + k) (β := beta2 γ p α + (N - k)) (by positivity)
    (by linarith)
  rw [pbar_eq h hα0 hk]
  set B := betaMeasure (α + k) (beta2 γ p α + (N - k)) with hBdef
  have hpos : 0 < B.real (Icc (tm γ p) (tp γ p)) :=
    beta_Icc_pos (by positivity) (by linarith) h.tm_pos h.tm_lt_tp (by linarith [h.htp])
  have hid : Integrable (fun s => s) B := beta_integrable_id (by positivity) (by linarith)
  have e1 : ∫ s in Icc (tm γ p) (tp γ p), (s - tm γ p) ∂B
      = ∫ s in Icc (tm γ p) (tp γ p), s ∂B - tm γ p * B.real (Icc (tm γ p) (tp γ p)) := by
    rw [integral_sub hid.integrableOn (integrable_const _)]
    simp [mul_comm]
  constructor
  · rw [le_div_iff₀ hpos]
    have h2 : 0 ≤ ∫ s in Icc (tm γ p) (tp γ p), (s - tm γ p) ∂B :=
      setIntegral_nonneg measurableSet_Icc fun s hs => sub_nonneg.2 hs.1
    linarith
  · have h3 := mrl (a := α + k) (b := beta2 γ p α + (N - k)) (by linarith) (by linarith)
      h.tm_pos (show tp γ p < 1 by linarith [h.htp])
    rw [← hBdef, e1] at h3
    have e2 : α + k + (beta2 γ p α + (N - k)) = α / (γ * p) + N := by unfold beta2; ring
    rw [e2] at h3
    rw [div_sub' hpos.ne', div_le_iff₀ hpos]
    linarith

lemma pbar_le (h : Ok γ p) (hα : 0 < α) {N k : ℕ} (hk : k ≤ N) : pbar γ p α N k ≤ tp γ p := by
  have hβ := beta2_pos h hα
  have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have hB := isProbabilityMeasureBeta (α := α + k) (β := beta2 γ p α + (N - k)) (by positivity)
    (by linarith)
  rw [pbar_eq h hα hk]
  set B := betaMeasure (α + k) (beta2 γ p α + (N - k)) with hBdef
  have hpos : 0 < B.real (Icc (tm γ p) (tp γ p)) :=
    beta_Icc_pos (by positivity) (by linarith) h.tm_pos h.tm_lt_tp (by linarith [h.htp])
  have hid : Integrable (fun s => s) B := beta_integrable_id (by positivity) (by linarith)
  have h2 : 0 ≤ ∫ s in Icc (tm γ p) (tp γ p), (tp γ p - s) ∂B :=
    setIntegral_nonneg measurableSet_Icc fun s hs => sub_nonneg.2 hs.2
  rw [integral_sub (integrable_const _) hid.integrableOn] at h2
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
    smul_eq_mul] at h2
  rw [div_le_iff₀ hpos]
  linarith

/-! ### First term -/

/-- Without the conditioning, no estimate has a smaller posterior loss than
`log E[t] - E[log t] = ω(α + k) - ω(N₀ + N)`. -/
lemma first_post (h : Ok γ p) (hα : 0 < α) {N k : ℕ} (hk : k ≤ N) {e : ℝ} (he : 0 < e) :
    omegaFn (α + k) - omegaFn (α / (γ * p) + N)
      ≤ ∫ s, phiFn (s / e) ∂(betaMeasure (α + k) (beta2 γ p α + (N - k))) := by
  have hβ := beta2_pos h hα
  have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  have ha' : 0 < α + (k : ℝ) := by positivity
  have hb' : 0 < beta2 γ p α + ((N : ℝ) - k) := by linarith
  have hB := isProbabilityMeasureBeta ha' hb'
  have e2 : α + k + (beta2 γ p α + (N - k)) = α / (γ * p) + N := by unfold beta2; ring
  have hgap := beta_log_gap ha' hb'
  rw [e2] at hgap
  rw [← hgap]
  set B := betaMeasure (α + k) (beta2 γ p α + (N - k)) with hBdef
  have i1 : Integrable (fun s => s) B := beta_integrable_id ha' hb'
  have i2 : Integrable (fun s => Real.log s) B := beta_integrable_log ha' hb'
  have h1 : (fun s => phiFn (s / e)) =ᵐ[B] fun s => (s / e - Real.log s) + (Real.log e - 1) := by
    filter_upwards [beta_ae_mem] with s hs
    unfold phiFn
    rw [Real.log_div hs.1.ne' he.ne']; ring
  have hmean : 0 < ∫ s, s ∂B := by rw [beta_mean ha' hb']; positivity
  have h2 : ∫ s, phiFn (s / e) ∂B
      = (∫ s, s ∂B) / e - ∫ s, Real.log s ∂B + (Real.log e - 1) := by
    rw [integral_congr_ae h1]
    have j1 : Integrable (fun s => s / e - Real.log s) B := (i1.div_const e).sub i2
    rw [integral_add j1 (integrable_const _), integral_sub (i1.div_const e) i2, integral_div]
    simp
  rw [h2]
  have h3 := phiFn_nonneg (div_pos hmean he)
  unfold phiFn at h3
  rw [Real.log_div hmean.ne' he.ne'] at h3
  linarith

end one

end SL.DL

#print axioms SL.DL.pbar_bounds
#print axioms SL.DL.first_post
