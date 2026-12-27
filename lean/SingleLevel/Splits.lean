import Mathlib

/-! Theorem 3 (what one size costs at fixed prices) and Theorem 16 (earlier splits, partial moves). -/

open Finset

namespace SL

variable {L : Type*} [Fintype L]

/-- Kullback-Leibler divergence of two finite weight vectors. -/
noncomputable def kl (q p : L → ℝ) : ℝ := ∑ l, q l * Real.log (q l / p l)

/-- Gibbs' inequality, also if the second vector has total weight below one. -/
lemma gibbs {q r : L → ℝ} (hq : ∀ l, 0 ≤ q l) (hr : ∀ l, 0 < r l) (hq1 : ∑ l, q l = 1)
    (hr1 : ∑ l, r l ≤ 1) : 0 ≤ kl q r := by
  have h : ∀ l, q l - r l ≤ q l * Real.log (q l / r l) := fun l => by
    rcases (hq l).eq_or_lt with h0 | hql
    · rw [← h0]; simpa using (hr l).le
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hr l) hql)
    have h2 : Real.log (q l / r l) = -Real.log (r l / q l) := by rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : q l * (r l / q l) = r l := mul_div_cancel₀ _ hql.ne'
    nlinarith [mul_le_mul_of_nonneg_left h1 (hq l)]
  have := Finset.sum_le_sum fun l (_ : l ∈ univ) => h l
  rw [Finset.sum_sub_distrib] at this
  unfold kl; linarith

/-- Data of the split problem at the one-size decision: prices `g`, hazards `lam`, protections `s₀`
with single risks `p`. A price may be zero, as it is for a limit with slack, but not all of them. -/
structure Split (L : Type*) where
  g : L → ℝ
  lam : L → ℝ
  s₀ : L → ℝ
  p : L → ℝ
  g_nn : ∀ l, 0 ≤ g l
  g_some : ∃ l, 0 < g l
  lam_pos : ∀ l, 0 < lam l
  p_pos : ∀ l, 0 < p l

namespace Split

variable (D : Split L)

/-- What the cost falls, to first order, if limit `l` may fail `e` times as often. -/
noncomputable def w (l : L) : ℝ := D.g l / D.lam l
noncomputable def W : ℝ := ∑ l, D.w l
noncomputable def Ptot : ℝ := ∑ l, D.p l
/-- price share -/
noncomputable def q (l : L) : ℝ := D.w l / D.W
/-- risk share -/
noncomputable def pi (l : L) : ℝ := D.p l / D.Ptot
/-- The exponential tail through the risk `p l` at `s₀ l`. -/
noncomputable def expTail (l : L) (s : ℝ) : ℝ := D.p l * Real.exp (-(D.lam l * (s - D.s₀ l)))

lemma w_nn (l : L) : 0 ≤ D.w l := div_nonneg (D.g_nn l) (D.lam_pos l).le

lemma W_pos : 0 < D.W := by
  obtain ⟨l, hl⟩ := D.g_some
  exact Finset.sum_pos' (fun l _ => D.w_nn l) ⟨l, mem_univ l, div_pos hl (D.lam_pos l)⟩
lemma q_nn (l : L) : 0 ≤ D.q l := div_nonneg (D.w_nn l) D.W_pos.le
lemma q_pos {l : L} (h : 0 < D.g l) : 0 < D.q l := div_pos (div_pos h (D.lam_pos l)) D.W_pos

variable [Nonempty L]

lemma P_pos : 0 < D.Ptot := Finset.sum_pos (fun l _ => D.p_pos l) univ_nonempty
lemma pi_pos (l : L) : 0 < D.pi l := div_pos (D.p_pos l) D.P_pos
lemma q_sum : ∑ l, D.q l = 1 := by
  simp only [q]; rw [← Finset.sum_div]; exact div_self D.W_pos.ne'

/-- **Theorem 16(a).** Saving of any protections with exponential tails, in terms of their risk
shares `r = T(s)/P`: `W (KL(q‖π) - KL(q‖r))`. -/
theorem saving_eq (s : L → ℝ) : ∑ l, D.g l * (D.s₀ l - s l) =
    D.W * (kl D.q D.pi - kl D.q fun l => D.expTail l (s l) / D.Ptot) := by
  rw [kl, kl, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (D.g_nn l).eq_or_lt with h0 | hgl
  · have : D.q l = 0 := by simp [q, w, ← h0]
    simp [this, ← h0]
  have hq := D.q_pos hgl
  have hp := D.p_pos l
  have hP := D.P_pos
  have hE : 0 < D.expTail l (s l) := mul_pos hp (Real.exp_pos _)
  rw [← mul_sub, Real.log_div hq.ne' (D.pi_pos l).ne', Real.log_div hq.ne' (div_pos hE hP).ne', pi,
    Real.log_div hp.ne' hP.ne', Real.log_div hE.ne' hP.ne', expTail,
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp, ← mul_assoc]
  have h1 : D.W * D.q l = D.w l := mul_div_cancel₀ _ D.W_pos.ne'
  have h2 : D.w l * D.lam l = D.g l := div_mul_cancel₀ _ (D.lam_pos l).ne'
  rw [h1]
  linear_combination (-(D.s₀ l - s l)) * h2

/-- **Theorem 3(a), (b), upper limit.** Exponential tails: no protections with total risk at most
`P` save more than `W KL(q‖π)`. `C` is the optimal cost; the hypothesis says that `g` are dual prices
at `s₀`. -/
theorem saving_le {C : (L → ℝ) → ℝ} (hC : ∀ s, C D.s₀ + ∑ l, D.g l * (s l - D.s₀ l) ≤ C s)
    {s : L → ℝ} (hs : ∑ l, D.expTail l (s l) ≤ D.Ptot) :
    C D.s₀ - C s ≤ D.W * kl D.q D.pi := by
  have h0 := hC s
  have h1 : ∑ l, D.g l * (D.s₀ l - s l) = -∑ l, D.g l * (s l - D.s₀ l) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  have h2 := D.saving_eq s
  have h3 : 0 ≤ kl D.q fun l => D.expTail l (s l) / D.Ptot :=
    gibbs D.q_nn (fun l => div_pos (mul_pos (D.p_pos l) (Real.exp_pos _)) D.P_pos) D.q_sum
      (by rw [← Finset.sum_div]; exact (div_le_one D.P_pos).2 hs)
  have h4 := mul_nonneg D.W_pos.le h3
  rw [mul_sub] at h2
  linarith

/-- The split whose risks are in proportion to the prices. -/
noncomputable def best (l : L) : ℝ := D.s₀ l - Real.log (D.q l / D.pi l) / D.lam l

lemma expTail_best {l : L} (hg : 0 < D.g l) : D.expTail l (D.best l) = D.Ptot * D.q l := by
  have h1 : -(D.lam l * (D.best l - D.s₀ l)) = Real.log (D.q l / D.pi l) := by
    have := (D.lam_pos l).ne'
    simp only [best]; field_simp; ring
  rw [expTail, h1, Real.exp_log (div_pos (D.q_pos hg) (D.pi_pos l)), pi]
  have := (D.p_pos l).ne'
  have := D.P_pos.ne'
  field_simp

/-- **Theorem 3(b), attained.** At fixed prices the split "risk in proportion to price" has total risk
`P` and saves exactly `W KL(q‖π)`. All prices must be positive here: a limit with price zero would get
no risk at all. -/
theorem best_saves (hg : ∀ l, 0 < D.g l) : ∑ l, D.expTail l (D.best l) = D.Ptot ∧
    ∑ l, D.g l * (D.s₀ l - D.best l) = D.W * kl D.q D.pi := by
  refine ⟨?_, ?_⟩
  · simp only [fun l => D.expTail_best (hg l)]; rw [← Finset.mul_sum, D.q_sum, mul_one]
  · rw [D.saving_eq]
    have : (kl D.q fun l => D.expTail l (D.best l) / D.Ptot) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      change D.q l * Real.log (D.q l / (D.expTail l (D.best l) / D.Ptot)) = 0
      rw [D.expTail_best (hg l), mul_div_cancel_left₀ _ D.P_pos.ne', div_self (D.q_pos (hg l)).ne', Real.log_one,
        mul_zero]
    rw [this, sub_zero]

/-- **Theorem 3(b), lighter tails.** If `log T l` is concave with slope `-lam l` at `s₀ l` (so that `T`
lies below the exponential tail), the same split is allowed and saves `W KL(q‖π)`. So the best saving
is at least that. -/
theorem logconcave_saves (hg : ∀ l, 0 < D.g l) {T : L → ℝ → ℝ} (hT : ∀ l, ConcaveOn ℝ Set.univ fun s => Real.log (T l s))
    (hpos : ∀ l s, 0 < T l s) (hT0 : ∀ l, T l (D.s₀ l) = D.p l)
    (hder : ∀ l, HasDerivAt (fun s => Real.log (T l s)) (-D.lam l) (D.s₀ l)) :
    ∑ l, T l (D.best l) ≤ D.Ptot ∧ ∑ l, D.g l * (D.s₀ l - D.best l) = D.W * kl D.q D.pi := by
  refine ⟨?_, (D.best_saves hg).2⟩
  rw [← (D.best_saves hg).1]
  refine Finset.sum_le_sum fun l _ => ?_
  have htan : ∀ s, Real.log (T l s) ≤ Real.log (D.p l) - D.lam l * (s - D.s₀ l) := fun s => by
    rcases lt_trichotomy s (D.s₀ l) with h | h | h
    · have := (hT l).le_slope_of_hasDerivAt (Set.mem_univ s) (Set.mem_univ (D.s₀ l)) h (hder l)
      rw [slope_def_field, le_div_iff₀ (by linarith), hT0] at this
      linarith
    · rw [h, hT0]; simp
    · have := (hT l).slope_le_of_hasDerivAt (Set.mem_univ (D.s₀ l)) (Set.mem_univ s) h (hder l)
      rw [slope_def_field, div_le_iff₀ (by linarith), hT0] at this
      linarith
  have h1 := htan (D.best l)
  rw [expTail, ← Real.log_le_log_iff (hpos l _) (mul_pos (D.p_pos l) (Real.exp_pos _)),
    Real.log_mul (D.p_pos l).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end Split

/-- **Theorem 16(c).** `C` convex and nondecreasing in the protections, `S` the convex set of
protections that meet the target, closed upward (the last is not even needed). `t a` is the smallest
common shift that brings `s₀ + a d` back to the target. Then a move by the fraction `a` keeps at least
the fraction `a` of the gain of the full move, and risks at most the fraction `a` of its loss. -/
theorem partial_move {C : (L → ℝ) → ℝ} (hC : ConvexOn ℝ Set.univ C) (hmono : Monotone C)
    {S : Set (L → ℝ)} (hS : Convex ℝ S) {s₀ d : L → ℝ} {t : ℝ → ℝ}
    (ht : ∀ a ∈ Set.Icc (0 : ℝ) 1, IsLeast {u : ℝ | s₀ + a • d + (fun _ => u) ∈ S} (t a))
    (h0 : t 0 = 0) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * (C s₀ - C (s₀ + d + fun _ => t 1)) ≤ C s₀ - C (s₀ + a • d + fun _ => t a) := by
  have h0S := (ht 0 ⟨le_rfl, zero_le_one⟩).1
  have h1S := (ht 1 ⟨zero_le_one, le_rfl⟩).1
  simp only [Set.mem_ofPred_eq, h0, one_smul, zero_smul, add_zero] at h0S h1S
  have hz : (s₀ + fun _ : L => (0 : ℝ)) = s₀ := by funext l; simp
  rw [hz] at h0S
  have hcomb : (1 - a) • s₀ + a • (s₀ + d + fun _ => t 1) = s₀ + a • d + fun _ => a * t 1 := by
    funext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hin : s₀ + a • d + (fun _ => a * t 1) ∈ S :=
    hcomb ▸ hS h0S h1S (by linarith [ha.2]) ha.1 (by ring)
  have hle : t a ≤ a * t 1 := (ht a ha).2 hin
  have h1 : C (s₀ + a • d + fun _ => t a) ≤ C (s₀ + a • d + fun _ => a * t 1) :=
    hmono fun l => by simpa using hle
  have h2 := hC.2 (Set.mem_univ s₀) (Set.mem_univ (s₀ + d + fun _ => t 1))
    (show 0 ≤ 1 - a by linarith [ha.2]) ha.1 (by ring)
  rw [hcomb] at h2
  simp only [smul_eq_mul] at h2
  linarith

end SL

#print axioms SL.Split.saving_le
#print axioms SL.Split.logconcave_saves
#print axioms SL.partial_move
