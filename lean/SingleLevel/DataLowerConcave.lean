import SingleLevel.DataLowerTail

/-! Theorem 15(b), Step 1: the logarithm of the hard tail is concave on the whole line. -/

open Set

namespace SL.DL

variable {τ lam γ p t : ℝ}

/-- `log (d e^w - k)` is concave in `w` where it is defined, for `k ≥ 0`. -/
lemma concaveOn_log_exp_sub {d k th τ : ℝ} (hk : 0 ≤ k) (S : Set ℝ) (hS : Convex ℝ S)
    (hpos : ∀ s ∈ S, 0 < d * Real.exp (th * (τ - s)) - k) :
    ConcaveOn ℝ S (fun s => Real.log (d * Real.exp (th * (τ - s)) - k)) := by
  have hpos' : ∀ s ∈ S, 0 < d - k * Real.exp (-(th * (τ - s))) := by
    intro s hs
    have h1 := hpos s hs
    have h2 : d - k * Real.exp (-(th * (τ - s)))
        = Real.exp (-(th * (τ - s))) * (d * Real.exp (th * (τ - s)) - k) := by
      have : Real.exp (-(th * (τ - s))) * Real.exp (th * (τ - s)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (-d) * this
    rw [h2]; positivity
  have heq : ∀ s ∈ S, Real.log (d * Real.exp (th * (τ - s)) - k)
      = th * (τ - s) + Real.log (d - k * Real.exp (-(th * (τ - s)))) := by
    intro s hs
    have : Real.exp (-(th * (τ - s))) * Real.exp (th * (τ - s)) = 1 := by
      rw [← Real.exp_add]; simp
    have e : d * Real.exp (th * (τ - s)) - k
        = Real.exp (th * (τ - s)) * (d - k * Real.exp (-(th * (τ - s)))) := by
      linear_combination k * this
    rw [e, Real.log_mul (Real.exp_pos _).ne' (hpos' s hs).ne', Real.log_exp]
  refine ⟨hS, fun x hx y hy u v hu hv huv => ?_⟩
  have hz := hS hx hy hu hv huv
  simp only [smul_eq_mul] at hz ⊢
  rw [heq x hx, heq y hy, heq _ hz]
  have h1 : u * Real.log (d - k * Real.exp (-(th * (τ - x))))
      + v * Real.log (d - k * Real.exp (-(th * (τ - y))))
      ≤ Real.log (u * (d - k * Real.exp (-(th * (τ - x))))
        + v * (d - k * Real.exp (-(th * (τ - y))))) := by
    simpa using strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 (hpos' x hx))
      (mem_Ioi.2 (hpos' y hy)) hu hv huv
  have h2 : Real.exp (-(th * (τ - (u * x + v * y))))
      ≤ u * Real.exp (-(th * (τ - x))) + v * Real.exp (-(th * (τ - y))) := by
    have := convexOn_exp.2 (mem_univ (-(th * (τ - x)))) (mem_univ (-(th * (τ - y)))) hu hv huv
    simp only [smul_eq_mul] at this
    convert this using 2
    linear_combination (th * τ) * huv
  have h3 : 0 < u * (d - k * Real.exp (-(th * (τ - x))))
        + v * (d - k * Real.exp (-(th * (τ - y)))) := by
    have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 (hpos' x hx)) (mem_Ioi.2 (hpos' y hy)) hu hv huv
    simpa using this
  have h4 : Real.log (u * (d - k * Real.exp (-(th * (τ - x))))
        + v * (d - k * Real.exp (-(th * (τ - y)))))
      ≤ Real.log (d - k * Real.exp (-(th * (τ - (u * x + v * y))))) := by
    apply Real.log_le_log h3
    have := mul_le_mul_of_nonneg_left h2 hk
    have e : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
    linarith
  have e : u * (th * (τ - x)) + v * (th * (τ - y)) = th * (τ - (u * x + v * y)) := by
    linear_combination (th * τ) * huv
  linarith

/-- The tail before it is cut at one. -/
noncomputable def rawTail (τ lam γ p t s : ℝ) : ℝ :=
  (1 - t) * bt γ p * Real.exp (th lam γ p * (τ - s)) - ((1 - t) * bt γ p - t)

/-- `t ≤ (1 - t) β` for `t ≤ t⁺`: the constant in the tail is at most zero. -/
lemma const_nonneg (h : Ok γ p) (ht : t ≤ tp γ p) : 0 ≤ (1 - t) * bt γ p - t := by
  have h1 := h.bt_mul
  have h2 := h.bt_pos
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 ht)]

lemma rawTail_ge (h : Ok γ p) (hl : 0 < lam) (ht1 : t ≤ 1) {s : ℝ} (hs : s ≤ τ) :
    t ≤ rawTail τ lam γ p t s := by
  have h1 : 1 ≤ Real.exp (th lam γ p * (τ - s)) :=
    Real.one_le_exp (mul_nonneg (h.th_pos hl).le (by linarith))
  have h2 : 0 ≤ (1 - t) * bt γ p := mul_nonneg (by linarith) h.bt_pos.le
  unfold rawTail
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]

lemma hardTail_eq_min (ht1 : t ≤ 1) {s : ℝ} (hs : s ≤ τ) :
    hardTail τ lam γ p t s = min 1 (rawTail τ lam γ p t s) := by
  rw [hardTail_of_le hs]
  unfold lowTail
  rw [mul_min_of_nonneg _ _ (sub_nonneg.2 ht1), ← min_add_add_left]
  unfold rawTail
  congr 1 <;> ring

/-- The slope of `log T_l` at `τ` from the left is at least `-λ`, in the integrated form
`log (raw tail) ≤ log t + λ (τ - s)`. -/
lemma log_rawTail_le (h : Ok γ p) (hl : 0 < lam) (ht : t ∈ Icc (tm γ p) (tp γ p)) {s : ℝ}
    (hs : s ≤ τ) : Real.log (rawTail τ lam γ p t s) ≤ Real.log t + -lam * (s - τ) := by
  have ht0 : 0 < t := h.tm_pos.trans_le ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2, h.htp]
  have hθ := h.th_pos hl
  have hβ := h.bt_pos
  set th' := th lam γ p with hth'
  set d := (1 - t) * bt γ p with hd
  have hk := const_nonneg h ht.2
  rw [← hd] at hk
  -- the claim without logarithms: `d e^{θu} - (d - t) ≤ t e^{λu}`
  have hslope : d * th' ≤ t * lam := by
    have h1 := h.bt_mul_th lam
    have h2 := h.tm_pos
    have h3 : 0 < 1 - tm γ p := by linarith [h.tm_lt_half]
    have h4 : (1 - t) * tm γ p ≤ t * (1 - tm γ p) := by nlinarith [ht.1]
    have h5 : d * th' * (1 - tm γ p) = (1 - t) * (lam * tm γ p) := by
      rw [← h1, hd]; ring
    have h6 : d * th' * (1 - tm γ p) ≤ t * lam * (1 - tm γ p) := by
      rw [h5]; nlinarith
    exact le_of_mul_le_mul_right h6 h3
  have hu : 0 ≤ τ - s := by linarith
  have hraw := ht0.trans_le (rawTail_ge (τ := τ) h hl ht1 hs)
  have e0 : Real.exp (-(th' * (τ - s))) * Real.exp (th' * (τ - s)) = 1 := by
    rw [← Real.exp_add]; simp
  -- factor out `e^{θu}`
  have e1 : rawTail τ lam γ p t s
      = Real.exp (th' * (τ - s)) * (t + (d - t) * (1 - Real.exp (-(th' * (τ - s))))) := by
    unfold rawTail
    rw [← hth', ← hd]
    linear_combination (d - t) * e0
  have h7 : 1 - Real.exp (-(th' * (τ - s))) ≤ th' * (τ - s) := by
    linarith [Real.add_one_le_exp (-(th' * (τ - s)))]
  have h8 : 0 ≤ 1 - Real.exp (-(th' * (τ - s))) := by
    have : Real.exp (-(th' * (τ - s))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hθ.le hu; linarith)
    linarith
  have h9 : 0 < t + (d - t) * (1 - Real.exp (-(th' * (τ - s)))) := by
    have := mul_nonneg hk h8; linarith
  rw [e1, Real.log_mul (Real.exp_pos _).ne' h9.ne', Real.log_exp]
  have h10 : Real.log (t + (d - t) * (1 - Real.exp (-(th' * (τ - s)))))
      ≤ Real.log t + (d - t) * (th' * (τ - s)) / t := by
    have h11 : t + (d - t) * (1 - Real.exp (-(th' * (τ - s))))
        = t * (1 + (d - t) * (1 - Real.exp (-(th' * (τ - s)))) / t) := by field_simp
    have h12 : 0 ≤ (d - t) * (1 - Real.exp (-(th' * (τ - s)))) / t := by positivity
    rw [h11, Real.log_mul ht0.ne' (by linarith)]
    have h13 := Real.log_le_sub_one_of_pos
      (show 0 < 1 + (d - t) * (1 - Real.exp (-(th' * (τ - s)))) / t by linarith)
    have h14 : (d - t) * (1 - Real.exp (-(th' * (τ - s)))) / t ≤ (d - t) * (th' * (τ - s)) / t := by
      gcongr
    linarith
  have h15 : th' * (τ - s) + (d - t) * (th' * (τ - s)) / t = d * th' * (τ - s) / t := by
    field_simp; ring
  have h16 : d * th' * (τ - s) / t ≤ lam * (τ - s) := by
    rw [div_le_iff₀ ht0]; nlinarith
  linarith

/-- **Step 1: `log T_l` is concave everywhere.** -/
theorem hardTail_logconcave (h : Ok γ p) (hl : 0 < lam) (ht : t ∈ Icc (tm γ p) (tp γ p)) :
    ConcaveOn ℝ univ (fun s => Real.log (hardTail τ lam γ p t s)) := by
  have ht0 : 0 < t := h.tm_pos.trans_le ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2, h.htp]
  have hlogt : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  refine concaveOn_glue (a := τ) (k := -lam) ?_ ?_ ?_
  · have h1 : ConcaveOn ℝ (Iic τ) (fun s => Real.log (rawTail τ lam γ p t s)) :=
      concaveOn_log_exp_sub (const_nonneg h ht.2) _ (convex_Iic τ)
        (fun s hs => ht0.trans_le (rawTail_ge h hl ht1 hs))
    refine (((concaveOn_const (0 : ℝ) (convex_Iic τ)).inf h1).congr ?_)
    intro s hs
    have h2 := ht0.trans_le (rawTail_ge (τ := τ) h hl ht1 (mem_Iic.1 hs))
    change min 0 (Real.log (rawTail τ lam γ p t s)) = _
    simp only
    rw [hardTail_eq_min ht1 (mem_Iic.1 hs)]
    rcases le_total 1 (rawTail τ lam γ p t s) with h3 | h3
    · rw [min_eq_left h3, min_eq_left (Real.log_nonneg h3), Real.log_one]
    · rw [min_eq_right h3, min_eq_right (Real.log_nonpos h2.le h3)]
  · have h1 : ConcaveOn ℝ (Ici τ) (fun s => Real.log t + -lam * (s - τ)) := by
      refine ⟨convex_Ici τ, fun x _ y _ u v _ _ huv => ?_⟩
      simp only [smul_eq_mul]
      apply le_of_eq
      linear_combination (Real.log t + lam * τ) * huv
    refine h1.congr ?_
    intro s hs
    change _ = Real.log _
    rw [hardTail_of_ge (mem_Ici.1 hs), Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp]
  · intro s
    rw [hardTail_tau]
    rcases le_total τ s with hs | hs
    · rw [hardTail_of_ge hs, Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp]
    · refine le_trans ?_ (log_rawTail_le h hl ht hs)
      rw [hardTail_eq_min ht1 hs]
      have h2 := ht0.trans_le (rawTail_ge (τ := τ) h hl ht1 hs)
      exact Real.log_le_log (lt_min one_pos h2) (min_le_right _ _)

end SL.DL

#print axioms SL.DL.hardTail_logconcave
#print axioms SL.DL.below
