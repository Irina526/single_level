import SingleLevel.DataUpperCount

/-! Proposition `prop:onesizedata`(b), and the two comparisons that the paper draws from the
proposition. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

variable {L : Type*} [Fintype L] {N : ℕ} {μ : Measure (L → ℝ)} {P lam τ W : ℝ} {q : L → ℝ}

/-- The size of Proposition `prop:onesizedata`(b), `ρ̂ = τ + λ⁻¹ max {0, log ((M+1)/m)}`. -/
noncomputable def countSize (τ lam m : ℝ) (D : Fin N → L → ℝ) : ℝ :=
  τ + lam⁻¹ * max 0 (Real.log (((countAll τ D : ℝ) + 1) / m))

/-- **Proposition `prop:onesizedata`(b).** For a law in `𝓕` with `∑ T_l(τ) ≥ (1+η) P`, `η > 0`, and
`m = N P ≥ 1`, the size `countSize` is at least `τ`, meets the target, and its loss exists and is at
most `W (KL(q‖π) + (1+t̄)/(2μ) + 5/(6μ²) + 1/(3μ³) + e^{-m φ(1+η)} log m)`, where `μ = N ∑ T_l(τ)`
and `t̄` is any upper bound of the `T_l(τ)`, for example their largest value. -/
theorem oneSize_learned (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hq : ∀ l, 0 < q l)
    (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) {η : ℝ} (hη : 0 < η)
    (hS : (1 + η) * P ≤ riskAt μ τ) (hm : 1 ≤ N * P) {tbar : ℝ} (ht : ∀ l, errTail μ l τ ≤ tbar) :
    (∀ D : Fin N → L → ℝ, τ ≤ countSize τ lam (N * P) D) ∧
    ∫ D, totRisk μ (fun _ : L => countSize τ lam (N * P) D) ∂dataLaw μ N ≤ P ∧
    Integrable (fun D => ∑ l, W * (q l * lam) *
      (countSize τ lam (N * P) D - DL.sStar P q lam τ μ l)) (dataLaw μ N) ∧
    ∫ D, ∑ l, W * (q l * lam) * (countSize τ lam (N * P) D - DL.sStar P q lam τ μ l) ∂dataLaw μ N
      ≤ W * (klSum q (riskShare μ τ) + (1 + tbar) / (2 * (N * riskAt μ τ))
          + 5 / (6 * (N * riskAt μ τ) ^ 2) + 1 / (3 * (N * riskAt μ τ) ^ 3)
          + Real.exp (-(N * P) * phiFn (1 + η)) * Real.log (N * P)) := by
  have := hF.prob
  set m := (N : ℝ) * P with hm_def
  have hm0 : 0 < m := by linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    rw [hm_def, this, zero_mul] at hm0; exact lt_irrefl _ hm0
  have hS0 : 0 < riskAt μ τ := lt_of_lt_of_le (by positivity) hS
  set mu := N * riskAt μ τ with hmu_def
  have hmu0 : 0 < mu := by positivity
  have hmm : (1 + η) * m ≤ mu := by
    have := mul_le_mul_of_nonneg_left hS hN0.le
    rw [hm_def, hmu_def]; linarith
  have hM : ∀ D : Fin N → L → ℝ, (1 : ℝ) ≤ (countAll τ D : ℝ) + 1 := fun D => by
    have : (0 : ℝ) ≤ countAll τ D := Nat.cast_nonneg _
    linarith
  have hge : ∀ D : Fin N → L → ℝ, τ ≤ countSize τ lam m D := fun D => by
    have : 0 ≤ lam⁻¹ * max 0 (Real.log (((countAll τ D : ℝ) + 1) / m)) :=
      mul_nonneg (inv_pos.2 hlam).le (le_max_left _ _)
    unfold countSize; linarith
  have hexc : ∀ D : Fin N → L → ℝ, lam * (countSize τ lam m D - τ)
      = max 0 (Real.log (((countAll τ D : ℝ) + 1) / m)) := fun D => by
    unfold countSize; field_simp; ring
  refine ⟨hge, ?_, ?_⟩
  · -- the risk
    have hr : ∀ D : Fin N → L → ℝ, totRisk μ (fun _ : L => countSize τ lam m D)
        = riskAt μ τ * Real.exp (-max 0 (Real.log (((countAll τ D : ℝ) + 1) / m))) := fun D => by
      rw [totRisk_oneSize hF hP hq hq1 (hge D), ← hexc D]; congr 2; ring
    simp only [hr]
    have hi1 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j =>
      riskAt μ τ * Real.exp (-max 0 (Real.log (((j : ℝ) + 1) / m)))
    have hi2 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j =>
      riskAt μ τ * m * (1 / ((j : ℝ) + 1))
    refine (integral_mono hi1 hi2 fun D => ?_).trans ?_
    · have h1 := hM D
      have h2 : Real.exp (-max 0 (Real.log (((countAll τ D : ℝ) + 1) / m)))
          ≤ m / ((countAll τ D : ℝ) + 1) := by
        rw [← Real.exp_log (show 0 < m / ((countAll τ D : ℝ) + 1) by positivity)]
        refine Real.exp_le_exp.2 ?_
        rw [Real.log_div hm0.ne' (by positivity)]
        have := le_max_right 0 (Real.log (((countAll τ D : ℝ) + 1) / m))
        rw [Real.log_div (by positivity) hm0.ne'] at this
        rw [Real.log_div (by positivity) hm0.ne']
        linarith
      calc _ ≤ riskAt μ τ * (m / ((countAll τ D : ℝ) + 1)) := mul_le_mul_of_nonneg_left h2 hS0.le
        _ = _ := by ring
    · rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (mean_inv_countAll hF.indep hmu0) (by positivity)).trans_eq ?_
      rw [hm_def]; field_simp
  -- the loss
  have hloss : ∀ D : Fin N → L → ℝ, ∑ l, W * (q l * lam) *
      (countSize τ lam m D - DL.sStar P q lam τ μ l)
      = W * (klSum q (riskShare μ τ) + max 0 (Real.log (((countAll τ D : ℝ) + 1) / m))
          - Real.log (riskAt μ τ / P)) := fun D => by
    rw [oneSize_loss_eq hF hP hq hq1 hlam, hexc D]
  simp only [hloss]
  have hi1 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j =>
    W * (klSum q (riskShare μ τ) + max 0 (Real.log (((j : ℝ) + 1) / m)) - Real.log (riskAt μ τ / P))
  refine ⟨hi1, ?_⟩
  let ind : (Fin N → L → ℝ) → ℝ := {D | (countAll τ D : ℝ) < m}.indicator 1
  have hms : MeasurableSet {D : Fin N → L → ℝ | (countAll τ D : ℝ) < m} :=
    measurableSet_lt measurable_countAll measurable_const
  have hi2 : Integrable ind (dataLaw μ N) := (integrable_const (1 : ℝ)).indicator hms
  have hi3 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j =>
    Real.log (((j : ℝ) + 1) / mu)
  have hle : ∀ D : Fin N → L → ℝ, W * (klSum q (riskShare μ τ)
      + max 0 (Real.log (((countAll τ D : ℝ) + 1) / m)) - Real.log (riskAt μ τ / P))
      ≤ W * (klSum q (riskShare μ τ) + Real.log (((countAll τ D : ℝ) + 1) / mu)
        + ind D * Real.log m) := fun D => by
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    have h1 := hM D
    have hM0 : (0 : ℝ) < (countAll τ D : ℝ) + 1 := by linarith
    have e : Real.log (riskAt μ τ / P) = Real.log mu - Real.log m := by
      rw [← Real.log_div hmu0.ne' hm0.ne', hmu_def, hm_def]; congr 1; field_simp
    have hlogm : 0 ≤ Real.log m := Real.log_nonneg hm
    rw [e, Real.log_div hM0.ne' hm0.ne', Real.log_div hM0.ne' hmu0.ne']
    by_cases hlt : (countAll τ D : ℝ) < m
    · have hind : ind D = 1 := by simp [ind, hlt]
      have h3 := Real.log_nonneg h1
      rw [hind]
      rcases max_cases 0 (Real.log ((countAll τ D : ℝ) + 1) - Real.log m) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [h] <;> linarith
    · have hind : ind D = 0 := by simp [ind, hlt]
      have h3 : Real.log m ≤ Real.log ((countAll τ D : ℝ) + 1) :=
        Real.log_le_log hm0 (by linarith [not_lt.1 hlt])
      rw [hind, max_eq_right (by linarith)]
      linarith
  have hi4 : Integrable (fun D => klSum q (riskShare μ τ)
      + Real.log (((countAll τ D : ℝ) + 1) / mu)) (dataLaw μ N) := (integrable_const _).add hi3
  have hi5 : Integrable (fun D => ind D * Real.log m) (dataLaw μ N) := hi2.mul_const _
  refine (integral_mono hi1 ((hi4.add hi5).const_mul W) hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hi4 hi5, integral_add (integrable_const _) hi3,
    integral_mul_const, integral_const, probReal_univ, one_smul]
  refine mul_le_mul_of_nonneg_left ?_ hW.le
  have h1 := mean_log_countAll (N := N) hF.indep ht hmu0
  have h2 : ∫ D, ind D ∂dataLaw μ N ≤ Real.exp (-m * phiFn (1 + η)) := by
    rw [integral_indicator_one hms]
    exact prob_countAll_lt hF.indep hm0 hη.le hmm
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.log_nonneg hm)
  linarith

/-- **After Proposition `prop:onesizedata`**, "it has a smaller loss than every calibrated size if
`KL(q‖π) > Δ_m + (1/(12 m²)) ∑ 1/q_l`". `ρ` is any size `≥ τ`, learned or not, that meets the target. The
errors are assumed to have means, so that the loss of the learned split is a number. -/
theorem learned_beats_size [Nonempty L] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hP1 : P < 1)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) {k : L → ℕ}
    (h1 : ∀ l, 1 ≤ k l) (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l)
    (hi : ∀ l, Integrable (fun ξ : L → ℝ => ξ l) μ)
    (hKL : (Fintype.card L : ℝ) / (2 * (N * P)) + 1 / (12 * (N * P) ^ 2) * ∑ l, 1 / q l
      < klSum q (riskShare μ τ))
    {ρ : Ω → ℝ} (hρ : ∀ ω, τ ≤ ρ ω) (hiρ : Integrable ρ ν)
    (htarget : ∫ ω, totRisk μ (fun _ : L => ρ ω) ∂ν ≤ P) :
    ∫ D, ∑ l, W * (q l * lam) * (learnedSplit k D l - DL.sStar P q lam τ μ l) ∂dataLaw μ N
      < ∫ ω, ∑ l, W * (q l * lam) * (ρ ω - DL.sStar P q lam τ μ l) ∂ν := by
  have := hF.prob
  exact ((learned_loss (classF_pricedSplit hF hP hP1 hq hq1 hlam hW) h1 hk hi).2.trans_lt
    (mul_lt_mul_of_pos_left hKL hW)).trans_le (oneSize_lower hF hP hq hq1 hlam hW hρ hiρ htarget)
end SL

#print axioms SL.oneSize_learned
#print axioms SL.learned_beats_size
