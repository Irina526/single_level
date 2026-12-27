import SingleLevel.DataUpperLoss
import SingleLevel.DataLowerLaw

/-! Laws in the class `𝓕` of Section 5.1 satisfy the assumptions of Theorem `thm:data`(a), so these
assumptions can be met. `DL.ClassF` is the definition of `𝓕` in `DataLowerLaw.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

variable {L : Type*} [Fintype L] {P lam τ W : ℝ} {q : L → ℝ} {μ : Measure (L → ℝ)}

omit [Fintype L] in
theorem errTail_eq (l : L) (s : ℝ) : DL.tail μ l s = errTail μ l s := rfl

/-- Log-concave tails that are positive everywhere are continuous. -/
theorem classF_continuous (hF : DL.ClassF P q lam τ μ) (hPq : ∀ l, 0 < P * q l) (l : L) :
    (∀ s, 0 < errTail μ l s) ∧ Continuous (errTail μ l) := by
  have := hF.prob
  have hpos : ∀ s, 0 < errTail μ l s := fun s => by
    have h1 : 0 < errTail μ l (max s τ) := by
      rw [← errTail_eq, hF.exponential l _ (le_max_right s τ)]
      exact mul_pos ((hPq l).trans_le (hF.floor l)) (Real.exp_pos _)
    exact h1.trans_le (errTail_antitone l (le_max_left s τ))
  refine ⟨hpos, ?_⟩
  have h2 : Continuous fun s => Real.log (errTail μ l s) :=
    continuousOn_univ.1 ((hF.logconcave l).continuousOn isOpen_univ)
  have h3 := Real.continuous_exp.comp h2
  refine h3.congr fun s => ?_
  simp [Real.exp_log (hpos s)]

/-- Every law in `𝓕` satisfies every assumption of `learned_loss` except that the errors have means,
for the prices `g_l = W λ q_l`. -/
theorem classF_pricedSplit (hF : DL.ClassF P q lam τ μ) (hP : 0 < P) (hP1 : P < 1)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) :
    PricedSplit μ P (fun l => W * (q l * lam)) (fun _ => lam) (DL.sStar P q lam τ μ) q W := by
  have hPq : ∀ l, 0 < P * q l := fun l => mul_pos hP (hq l)
  have hWe : W = ∑ l, W * (q l * lam) / lam := by
    have : ∀ l, W * (q l * lam) / lam = W * q l := fun l => by field_simp
    simp only [this]; rw [← Finset.mul_sum, hq1, mul_one]
  refine ⟨hP, hP1, fun l => (classF_continuous hF hPq l).2, fun l => mul_pos hW (mul_pos (hq l) hlam),
    fun _ => hlam, hWe, fun l => by field_simp, fun l => hF.tail_sStar hlam (hPq l), fun l => ?_,
    fun l => ?_⟩
  · have : {s | 0 < errTail μ l s} = univ := eq_univ_of_forall (classF_continuous hF hPq l).1
    rw [this]; exact hF.logconcave l
  · have hs : τ ≤ DL.sStar P q lam τ μ l := hF.le_sStar hlam (hPq l)
    have ht : 0 < DL.tail μ l τ := (hPq l).trans_le (hF.floor l)
    have h2 : HasDerivAt (fun s => Real.log (DL.tail μ l τ) + -lam * (s - τ)) (-lam)
        (DL.sStar P q lam τ μ l) := by
      have := (((hasDerivAt_id (DL.sStar P q lam τ μ l)).sub_const τ).const_mul (-lam)).const_add
        (Real.log (DL.tail μ l τ))
      simpa using this
    have he : ∀ s, τ ≤ s → Real.log (errTail μ l s) = Real.log (DL.tail μ l τ) + -lam * (s - τ) :=
      fun s hs2 => by
        rw [← errTail_eq, hF.exponential l s hs2, Real.log_mul ht.ne' (Real.exp_pos _).ne',
          Real.log_exp]
    exact h2.hasDerivWithinAt.congr (fun s hs2 => he s (hs.trans (mem_Ioi.1 hs2).le)) (he _ hs)

/-- The assumptions of Theorem `thm:data`(a) can be met: for every target `P ≤ 1/20`, all price shares
and every scale there is a law of independent errors that satisfies them. -/
theorem pricedSplit_exists (hP : 0 < P) (hP1 : P ≤ 1 / 20) (hq : ∀ l, 0 < q l)
    (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) :
    ∃ (μ : Measure (L → ℝ)) (s : L → ℝ), IsProbabilityMeasure μ ∧
      PricedSplit μ P (fun l => W * (q l * lam)) (fun _ => lam) s q W := by
  have hok : ∀ l, DL.Ok 2 (P * q l) := fun l => by
    have h1 : q l ≤ 1 := hq1 ▸ Finset.single_le_sum (fun i _ => (hq i).le) (Finset.mem_univ l)
    have h2 := mul_pos hP (hq l)
    have h3 : P * q l ≤ 1 / 20 := by nlinarith [hq l]
    refine ⟨h2, by norm_num, ?_, ?_⟩
    · unfold DL.tp; linarith
    · unfold DL.gl DL.tp; linarith
  have ht : (fun l => DL.tp 2 (P * q l)) ∈ DL.Box 2 P q := fun l =>
    ⟨(hok l).tm_lt_tp.le, le_rfl⟩
  have hF := DL.hardVec_classF (τ := 0) hok hlam ht
  refine ⟨_, _, hF.prob, classF_pricedSplit hF hP (by linarith) hq hq1 hlam hW⟩
end SL

#print axioms SL.classF_pricedSplit
#print axioms SL.pricedSplit_exists
