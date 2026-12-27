import SingleLevel.LearnTrainEmp

/-! The centered empirical mean of the remainder `rem ⟪y, w₀⟫ ⟪y, u⟫` of the positive part, uniformly
over a ball `‖u‖ ≤ r`. The bound uses a finite net of the ball, Chebyshev's inequality at the points of
the net, and an envelope for the difference between a point and its neighbor in the net. No theorem on
empirical processes is used. The only condition on the law is that the mean of the remainder is of
second order, which holds when the tail of the error has a bounded derivative. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The constant `2 dim F + 1`. -/
noncomputable def cst (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : ℝ := 2 * (Module.finrank ℝ F : ℝ) + 1

lemma one_le_cst : 1 ≤ cst F := by unfold cst; linarith [(Nat.cast_nonneg (Module.finrank ℝ F) : (0:ℝ) ≤ _)]

lemma cst_pos : 0 < cst F := by linarith [one_le_cst (F := F)]

/-- The envelope: the remainders at the vectors `± c r b_k` for an orthonormal basis `b`. -/
noncomputable def env (a r : ℝ) (y : F) : ℝ :=
  ∑ k, (rem a ⟪y, (cst F * r) • stdOrthonormalBasis ℝ F k⟫_ℝ +
    rem a ⟪y, (-(cst F * r)) • stdOrthonormalBasis ℝ F k⟫_ℝ)

lemma env_nonneg (a r : ℝ) (y : F) : 0 ≤ env a r y :=
  sum_nonneg fun _ _ => add_nonneg (rem_nonneg _ _) (rem_nonneg _ _)

/-- Some coordinate is at least `‖y‖ / dim F`. -/
lemma exists_coord (y : F) (hy : y ≠ 0) :
    ∃ k, ‖y‖ ≤ Module.finrank ℝ F * |⟪y, stdOrthonormalBasis ℝ F k⟫_ℝ| := by
  by_contra hcon
  push Not at hcon
  set b := stdOrthonormalBasis ℝ F
  have hpos : 0 < Module.finrank ℝ F := by
    have : Nontrivial F := ⟨y, 0, hy⟩
    exact Module.finrank_pos
  have h1 : ‖y‖ ≤ ∑ k, |⟪y, b k⟫_ℝ| := by
    calc ‖y‖ = ‖∑ k, ⟪b k, y⟫_ℝ • b k‖ := by rw [b.sum_repr']
      _ ≤ ∑ k, ‖⟪b k, y⟫_ℝ • b k‖ := norm_sum_le _ _
      _ = ∑ k, |⟪y, b k⟫_ℝ| := by
        refine sum_congr rfl fun k _ => ?_
        rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, real_inner_comm]
  have hne : (univ : Finset (Fin (Module.finrank ℝ F))).Nonempty := ⟨⟨0, hpos⟩, mem_univ _⟩
  have h2 : ∑ k, (Module.finrank ℝ F : ℝ) * |⟪y, b k⟫_ℝ| < ∑ _k : Fin (Module.finrank ℝ F), ‖y‖ :=
    sum_lt_sum_of_nonempty hne fun k _ => hcon k
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (0:ℝ) < Module.finrank ℝ F := Nat.cast_pos.2 hpos
  linarith [lt_of_mul_lt_mul_left h2 h3.le]

/-- **The envelope bounds the difference of two remainders** in a ball of radius `r`. -/
lemma rem_sub_le_env {a r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (y : F) {u u' : F} (hu : ‖u‖ ≤ r)
    (hu' : ‖u'‖ ≤ r) (h : ‖u - u'‖ ≤ ε * r) :
    |rem a ⟪y, u⟫_ℝ - rem a ⟪y, u'⟫_ℝ| ≤ ε * env a r y := by
  have hb : ∀ x : F, ∀ t, ‖x‖ ≤ t → |⟪y, x⟫_ℝ| ≤ t * ‖y‖ := fun x t hx =>
    (abs_real_inner_le_norm y x).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  rcases lt_or_ge (r * ‖y‖) |a| with h1 | h1
  · rw [rem_eq_zero ((hb u r hu).trans h1.le), rem_eq_zero ((hb u' r hu').trans h1.le), sub_zero,
      abs_zero]
    exact mul_nonneg hε (env_nonneg _ _ _)
  have h2 : |rem a ⟪y, u⟫_ℝ - rem a ⟪y, u'⟫_ℝ| ≤ ε * (r * ‖y‖) := by
    refine (rem_sub_le _ _ _).trans ?_
    rw [← inner_sub_right]
    exact (hb _ _ h).trans (le_of_eq (by ring))
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hε)
  rcases eq_or_ne y 0 with rfl | hy
  · rw [norm_zero, mul_zero]; exact env_nonneg _ _ _
  obtain ⟨k, hk⟩ := exists_coord y hy
  have h3 : r * ‖y‖ ≤ rem a ⟪y, (cst F * r) • stdOrthonormalBasis ℝ F k⟫_ℝ +
      rem a ⟪y, (-(cst F * r)) • stdOrthonormalBasis ℝ F k⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_smul_right, neg_mul]
    refine le_trans ?_ (rem_add_neg _ _)
    rw [abs_mul, abs_of_nonneg (mul_nonneg cst_pos.le hr), cst]
    have h4 := mul_le_mul_of_nonneg_left hk hr
    nlinarith [mul_nonneg hr (abs_nonneg ⟪y, stdOrthonormalBasis ℝ F k⟫_ℝ)]
  exact h3.trans (single_le_sum (f := fun k => rem a ⟪y, (cst F * r) • stdOrthonormalBasis ℝ F k⟫_ℝ +
      rem a ⟪y, (-(cst F * r)) • stdOrthonormalBasis ℝ F k⟫_ℝ)
      (fun _ _ => add_nonneg (rem_nonneg _ _) (rem_nonneg _ _)) (mem_univ k))

open Classical in
/-- The squared norm on the slab where the error is within `t ‖y‖` of its threshold. -/
noncomputable def sl (w₀ : F) (t : ℝ) (y : F) : ℝ := if |⟪y, w₀⟫_ℝ| ≤ t * ‖y‖ then ‖y‖ ^ 2 else 0

lemma sl_nonneg (w₀ : F) (t : ℝ) (y : F) : 0 ≤ sl w₀ t y := by
  unfold sl; split_ifs <;> positivity

lemma sl_le (w₀ : F) (t : ℝ) (y : F) : sl w₀ t y ≤ ‖y‖ ^ 2 := by
  unfold sl; split_ifs <;> [exact le_rfl; positivity]

lemma rem_sq_le (w₀ : F) {t s : ℝ} (hts : t ≤ s) (y : F) {u : F} (hu : ‖u‖ ≤ t) :
    rem ⟪y, w₀⟫_ℝ ⟪y, u⟫_ℝ ^ 2 ≤ t ^ 2 * sl w₀ s y := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hu
  have hb : |⟪y, u⟫_ℝ| ≤ t * ‖y‖ := (abs_real_inner_le_norm y u).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  unfold sl
  split_ifs with h
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (rem_nonneg _ _) ((rem_le _ _).trans hb) 2
  · rw [rem_eq_zero (hb.trans ((mul_le_mul_of_nonneg_right hts (norm_nonneg _)).trans (not_le.1 h).le))]
    simp

lemma env_sq_le (w₀ : F) {r : ℝ} (hr : 0 ≤ r) (y : F) :
    env ⟪y, w₀⟫_ℝ r y ^ 2 ≤ (cst F * cst F * r) ^ 2 * sl w₀ (cst F * r) y := by
  have hc := cst_pos (F := F)
  have hcr : 0 ≤ cst F * r := mul_nonneg hc.le hr
  have h0 : ∀ k, ∀ s : ℝ, |s| ≤ cst F * r →
      rem ⟪y, w₀⟫_ℝ ⟪y, s • stdOrthonormalBasis ℝ F k⟫_ℝ ≤ cst F * r * √(sl w₀ (cst F * r) y) := by
    intro k s hs
    rw [← Real.sqrt_sq (rem_nonneg ⟪y, w₀⟫_ℝ ⟪y, s • stdOrthonormalBasis ℝ F k⟫_ℝ)]
    have e : cst F * r * √(sl w₀ (cst F * r) y) = √((cst F * r) ^ 2 * sl w₀ (cst F * r) y) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcr]
    rw [e]
    refine Real.sqrt_le_sqrt (rem_sq_le w₀ le_rfl y ?_)
    rwa [norm_smul, (stdOrthonormalBasis ℝ F).norm_eq_one, mul_one, Real.norm_eq_abs]
  have h1 : env ⟪y, w₀⟫_ℝ r y ≤ cst F * cst F * r * √(sl w₀ (cst F * r) y) := by
    calc env ⟪y, w₀⟫_ℝ r y ≤ ∑ _k : Fin (Module.finrank ℝ F),
          (cst F * r * √(sl w₀ (cst F * r) y) + cst F * r * √(sl w₀ (cst F * r) y)) :=
          sum_le_sum fun k _ => add_le_add (h0 k _ (abs_of_nonneg hcr).le)
            (h0 k _ (by rw [abs_neg, abs_of_nonneg hcr]))
      _ = 2 * Module.finrank ℝ F * (cst F * r * √(sl w₀ (cst F * r) y)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ cst F * (cst F * r * √(sl w₀ (cst F * r) y)) := by
          refine mul_le_mul_of_nonneg_right (by unfold cst; linarith)
            (mul_nonneg hcr (Real.sqrt_nonneg _))
      _ = _ := by ring
  refine (pow_le_pow_left₀ (env_nonneg _ _ _) h1 2).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt (sl_nonneg _ _ _)]

variable [MeasurableSpace F] [BorelSpace F]

lemma measurable_sl (w₀ : F) (t : ℝ) : Measurable (sl w₀ t) :=
  Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

end SL.Train
