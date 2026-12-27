import SingleLevel.DataUpperExample
import SingleLevel.DataUpperFloor

/-! Proposition `prop:onesizedata`, parts (a) and (c), for a law in the class `𝓕` of Section 5.1
(`DL.ClassF`). The prices are `g_l = W λ q_l`, which is the definition of the price shares for equal
hazards. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

variable {L : Type*} [Fintype L] {P lam τ W : ℝ} {q : L → ℝ} {μ : Measure (L → ℝ)}

/-- `∑ T_l(τ)`. -/
noncomputable def riskAt (μ : Measure (L → ℝ)) (τ : ℝ) : ℝ := ∑ l, errTail μ l τ

/-- The risk shares of one size, `π_l = T_l(τ) / ∑ T_k(τ)`. -/
noncomputable def riskShare (μ : Measure (L → ℝ)) (τ : ℝ) (l : L) : ℝ := errTail μ l τ / riskAt μ τ

/-- `KL(q ‖ r) = ∑ q_l log (q_l / r_l)`. -/
noncomputable def klSum (q r : L → ℝ) : ℝ := ∑ l, q l * Real.log (q l / r l)

section basic
variable (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
include hF hP hq hq1

theorem classF_pos (l : L) : 0 < errTail μ l τ := (mul_pos hP (hq l)).trans_le (hF.floor l)

theorem riskAt_ge : P ≤ riskAt μ τ := by
  have : ∑ l, P * q l ≤ riskAt μ τ := Finset.sum_le_sum fun l _ => hF.floor l
  rwa [← Finset.mul_sum, hq1, mul_one] at this

/-- Every size `ρ ≥ τ` has the risk shares `riskShare μ τ`. -/
theorem errTail_oneSize {ρ : ℝ} (hρ : τ ≤ ρ) (l : L) :
    errTail μ l ρ = riskShare μ τ l * totRisk μ (fun _ : L => ρ) := by
  have hS := (hP.trans_le (riskAt_ge hF hP hq hq1)).ne'
  have h2 : totRisk μ (fun _ : L => ρ) = riskAt μ τ * Real.exp (-lam * (ρ - τ)) := by
    unfold totRisk riskAt
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => hF.exponential l ρ hρ
  rw [h2, riskShare, ← errTail_eq, hF.exponential l ρ hρ, errTail_eq]
  field_simp

theorem totRisk_oneSize {ρ : ℝ} (hρ : τ ≤ ρ) :
    totRisk μ (fun _ : L => ρ) = riskAt μ τ * Real.exp (-lam * (ρ - τ)) := by
  unfold totRisk riskAt
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => hF.exponential l ρ hρ

/-- The loss of the size `ρ ≥ τ` is `W (KL(q‖π) + λ (ρ - τ) - log (∑ T_l(τ) / P))`. -/
theorem oneSize_loss_eq (hlam : 0 < lam) (ρ : ℝ) :
    ∑ l, W * (q l * lam) * (ρ - DL.sStar P q lam τ μ l)
      = W * (klSum q (riskShare μ τ) + lam * (ρ - τ) - Real.log (riskAt μ τ / P)) := by
  have hS := hP.trans_le (riskAt_ge hF hP hq hq1)
  have h : ∀ l, W * (q l * lam) * (ρ - DL.sStar P q lam τ μ l)
      = W * (q l * Real.log (q l / riskShare μ τ l)
          + q l * (lam * (ρ - τ) - Real.log (riskAt μ τ / P))) := fun l => by
    have ht := classF_pos hF hP hq hq1 l
    have e : lam * (ρ - DL.sStar P q lam τ μ l)
        = lam * (ρ - τ) - Real.log (errTail μ l τ / (P * q l)) := by
      unfold DL.sStar; rw [errTail_eq]; field_simp; ring
    have e2 : Real.log (q l / riskShare μ τ l) - Real.log (riskAt μ τ / P)
        = -Real.log (errTail μ l τ / (P * q l)) := by
      unfold riskShare
      rw [Real.log_div (hq l).ne' (div_pos ht hS).ne', Real.log_div ht.ne' hS.ne',
        Real.log_div hS.ne' hP.ne', Real.log_div ht.ne' (mul_pos hP (hq l)).ne',
        Real.log_mul hP.ne' (hq l).ne']
      ring
    calc _ = W * (q l * (lam * (ρ - DL.sStar P q lam τ μ l))) := by ring
      _ = _ := by rw [e]; linear_combination (-W * q l) * e2
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hq1]
  unfold klSum; ring
end basic

/-- **Proposition `prop:onesizedata`(a).** Every method `ŝ = ρ̂ 1` with `ρ̂ ≥ τ` that meets the target
loses at least `W KL(q‖π)`. `Ω` is any probability space, so the method can use the data and an
independent random number. `ρ̂` is assumed to have a mean. If it has none, its mean and its loss are
infinite, because `ρ̂ ≥ τ`. The errors need not be independent for this part. -/
theorem oneSize_lower {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
    (hlam : 0 < lam) (hW : 0 < W) {ρ : Ω → ℝ} (hρ : ∀ ω, τ ≤ ρ ω) (hi : Integrable ρ ν)
    (htarget : ∫ ω, totRisk μ (fun _ : L => ρ ω) ∂ν ≤ P) :
    W * klSum q (riskShare μ τ)
      ≤ ∫ ω, ∑ l, W * (q l * lam) * (ρ ω - DL.sStar P q lam τ μ l) ∂ν := by
  have := hF.prob
  have hS := hP.trans_le (riskAt_ge hF hP hq hq1)
  simp only [oneSize_loss_eq hF hP hq hq1 hlam]
  -- `log x ≤ x - 1` for the risk in units of the target
  have hrisk : ∀ ω, totRisk μ (fun _ : L => ρ ω) = riskAt μ τ * Real.exp (-lam * (ρ ω - τ)) :=
    fun ω => totRisk_oneSize hF hP hq hq1 (hρ ω)
  have hiR : Integrable (fun ω => totRisk μ (fun _ : L => ρ ω)) ν := by
    simp only [hrisk]
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (by
      exact Real.continuous_exp.comp_aestronglyMeasurable
        ((hi.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul _)) 1
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [hρ ω])
  have hle : ∀ ω, W * (klSum q (riskShare μ τ) + 1 - totRisk μ (fun _ : L => ρ ω) / P)
      ≤ W * (klSum q (riskShare μ τ) + lam * (ρ ω - τ) - Real.log (riskAt μ τ / P)) := fun ω => by
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hS (Real.exp_pos (-lam * (ρ ω - τ)))) hP)
    rw [Real.log_div (mul_pos hS (Real.exp_pos _)).ne' hP.ne', Real.log_mul hS.ne'
      (Real.exp_pos _).ne', Real.log_exp] at h1
    rw [hrisk ω, Real.log_div hS.ne' hP.ne']
    linarith
  have hi2 : Integrable (fun ω => W * (klSum q (riskShare μ τ) + lam * (ρ ω - τ)
      - Real.log (riskAt μ τ / P))) ν :=
    (((integrable_const _).add ((hi.sub (integrable_const _)).const_mul _)).sub
      (integrable_const _)).const_mul _
  have hi1 : Integrable (fun ω => W * (klSum q (riskShare μ τ) + 1
      - totRisk μ (fun _ : L => ρ ω) / P)) ν :=
    ((integrable_const _).sub (hiR.div_const _)).const_mul _
  refine le_trans ?_ (integral_mono hi1 hi2 hle)
  rw [integral_const_mul, integral_sub (integrable_const _) (hiR.div_const _), integral_const,
    probReal_univ, one_smul, integral_div]
  refine mul_le_mul_of_nonneg_left ?_ hW.le
  have : (∫ ω, totRisk μ (fun _ : L => ρ ω) ∂ν) / P ≤ 1 := (div_le_one hP).2 htarget
  linarith

/-- **Proposition `prop:onesizedata`(c).** The learned split with every `ŝ_l` raised to at least `τ`
meets the target, its loss exists, and it loses at least `W (L - 2P) / (2 (N+1) P)`. The errors need not
be independent. -/
theorem learned_lower {N : ℕ} [Nonempty L] (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hP1 : P < 1)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) {k : L → ℕ}
    (h1 : ∀ l, 1 ≤ k l) (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    ∫ D, totRisk μ (raisedSplit (fun _ => τ) k D) ∂dataLaw μ N ≤ P ∧
    Integrable (fun D => ∑ l, W * (q l * lam) *
      (raisedSplit (fun _ => τ) k D l - DL.sStar P q lam τ μ l)) (dataLaw μ N) ∧
    W * ((Fintype.card L - 2 * P) / (2 * (N + 1) * P))
      ≤ ∫ D, ∑ l, W * (q l * lam) *
          (raisedSplit (fun _ => τ) k D l - DL.sStar P q lam τ μ l) ∂dataLaw μ N := by
  have := hF.prob
  have hPq : ∀ l, 0 < P * q l := fun l => mul_pos hP (hq l)
  have hc := fun l => (classF_continuous hF hPq l).2
  have hN : ∀ l, k l ≤ N := fun l => le_of_share hP hP1 hq hq1 (hk l)
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h := classF_pricedSplit hF hP hP1 hq hq1 hlam hW
  refine ⟨(raised_risk hc hP hP1 hq hq1 h1 hk).2, ?_⟩
  -- the loss of each constraint
  have hpt : ∀ (D : Fin N → L → ℝ) l, lam * (raisedSplit (fun _ => τ) k D l - DL.sStar P q lam τ μ l)
      = Real.log (P * q l) - min (Real.log (errTail μ l (learnedSplit k D l)))
          (Real.log (errTail μ l τ)) := fun D l => by
    have ht := classF_pos hF hP hq hq1 l
    have hs : lam * (τ - DL.sStar P q lam τ μ l) = Real.log (P * q l) - Real.log (errTail μ l τ) := by
      unfold DL.sStar
      rw [errTail_eq, Real.log_div ht.ne' (hPq l).ne']; field_simp; ring
    unfold raisedSplit
    rcases le_total (learnedSplit k D l) τ with h2 | h2
    · rw [max_eq_right h2, hs, min_eq_right]
      exact Real.log_le_log ht (errTail_antitone l h2)
    · have e : Real.log (errTail μ l (learnedSplit k D l))
          = Real.log (errTail μ l τ) - lam * (learnedSplit k D l - τ) := by
        rw [← errTail_eq, hF.exponential l _ h2, errTail_eq,
          Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [max_eq_left h2, min_eq_left]
      · rw [e]; linarith
      · rw [e]; nlinarith
  have hlog : ∀ l, Integrable (fun D => Real.log (errTail μ l (learnedSplit k D l))) (dataLaw μ N) :=
    fun l => integrable_log_learned l (hc l) (h1 l) (hN l)
  have he : (fun D : Fin N → L → ℝ => ∑ l, W * (q l * lam) *
      (raisedSplit (fun _ => τ) k D l - DL.sStar P q lam τ μ l))
      = fun D => W * ∑ l, q l * (Real.log (P * q l) - min (Real.log (errTail μ l (learnedSplit k D l)))
          (Real.log (errTail μ l τ))) := by
    funext D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hpt D l]; ring
  have hint : Integrable (fun D => W * ∑ l, q l * (Real.log (P * q l) -
      min (Real.log (errTail μ l (learnedSplit k D l))) (Real.log (errTail μ l τ)))) (dataLaw μ N) :=
    (integrable_finsetSum _ fun l _ => ((integrable_const _).sub
      ((hlog l).inf (integrable_const _))).const_mul _).const_mul _
  rw [he]
  refine ⟨hint, ?_⟩
  refine le_trans ?_ (integral_mono (integrable_majorant (P := P) (W := W) (q := q) hc h1 hN) hint
    fun D => ?_)
  · rw [mean_majorant h h1 hk]
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    have h2 : omegaFn ((N : ℝ) + 1) ≤ 1 / (N + 1) := omegaFn_le_inv hN0
    have h3 : ∑ _l : L, 1 / (2 * ((N + 1) * P)) ≤ ∑ l, q l * omegaFn (k l) :=
      Finset.sum_le_sum fun l _ => by
        have hk0 : (0 : ℝ) < k l := by exact_mod_cast h1 l
        have h4 := mul_le_mul_of_nonneg_left (omegaFn_lower hk0).le (hq l).le
        refine le_trans (le_of_eq ?_) h4
        rw [hk l]
        have := (hq l).ne'
        field_simp
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    have e : ((Fintype.card L : ℝ) - 2 * P) / (2 * (N + 1) * P)
        = Fintype.card L * (1 / (2 * ((N + 1) * P))) - 1 / (N + 1) := by field_simp
    linarith
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hW.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left _ _) _) (hq l).le
end SL

#print axioms SL.oneSize_lower
#print axioms SL.learned_lower
