import SingleLevel.Loss

/-! Corollary 11 (`cor:entropy`) and the interval for constraints with slack (text after Theorem 10
of the paper). -/

open Finset

namespace SL.Loss

variable {L : Type*} [Fintype L] {T : L → ℝ → ℝ} {s₀ g : L → ℝ} {C : (L → ℝ) → EReal}
  {I : L → Set ℝ}

lemma q_sum (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) : ∑ l, q T s₀ g l = 1 := by
  have := nonempty_of_W hW
  exact (toSplit h hg hW).q_sum

/-! Constraints with slack. -/

open Classical in
/-- `P₊`, the total risk of the constraints with a positive price. -/
noncomputable def Rplus (T : L → ℝ → ℝ) (s₀ g : L → ℝ) : ℝ :=
  ∑ l ∈ univ.filter (fun l => 0 < g l), T l (s₀ l)

/-- `π̃`, the risk share among the constraints with a positive price. (Its values on the others do not
matter, because `q` is zero there.) -/
noncomputable def riskPlus (T : L → ℝ → ℝ) (s₀ g : L → ℝ) (l : L) : ℝ :=
  T l (s₀ l) / Rplus T s₀ g

open Classical in
/-- The price split among the constraints with a positive price. The others stay where they are. -/
noncomputable def starPlus (T : L → ℝ → ℝ) (s₀ g : L → ℝ) (l : L) : ℝ :=
  if 0 < g l then s₀ l - Real.log (q T s₀ g l / riskPlus T s₀ g l) / lam T s₀ l else s₀ l

lemma exists_pos_of_W (h : Tails T s₀) (hW : 0 < W T s₀ g) : ∃ l, 0 < g l := by
  by_contra hn
  push Not at hn
  have : W T s₀ g ≤ 0 := Finset.sum_nonpos fun l _ =>
    div_nonpos_of_nonpos_of_nonneg (hn l) (h.lam_pos l).le
  linarith

lemma Rplus_pos (h : Tails T s₀) (hW : 0 < W T s₀ g) : 0 < Rplus T s₀ g := by
  classical
  obtain ⟨l, hl⟩ := exists_pos_of_W h hW
  exact Finset.sum_pos (fun l _ => h.pos l) ⟨l, Finset.mem_filter.2 ⟨mem_univ l, hl⟩⟩

/-- **Constraints with slack, the difference.** `W KL(q‖π) - W KL(q‖π̃) = W log(P / P₊)`. -/
theorem slack_diff (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) :
    W T s₀ g * kl (q T s₀ g) (risk T s₀) - W T s₀ g * kl (q T s₀ g) (riskPlus T s₀ g) =
      W T s₀ g * Real.log (R T s₀ / Rplus T s₀ g) := by
  have := nonempty_of_W hW
  have hP : 0 < R T s₀ := Finset.sum_pos (fun l _ => h.pos l) univ_nonempty
  have hP' := Rplus_pos h hW
  rw [← mul_sub]
  congr 1
  have h1 : ∀ l, q T s₀ g l * Real.log (q T s₀ g l / risk T s₀ l) -
      q T s₀ g l * Real.log (q T s₀ g l / riskPlus T s₀ g l) =
        q T s₀ g l * Real.log (R T s₀ / Rplus T s₀ g) := fun l => by
    rcases (hg l).eq_or_lt with h0 | h0
    · have : q T s₀ g l = 0 := by simp [q, ← h0]
      simp [this]
    · have hq : 0 < q T s₀ g l := div_pos (div_pos h0 (h.lam_pos l)) hW
      rw [risk, riskPlus, Real.log_div hq.ne' (div_pos (h.pos l) hP).ne',
        Real.log_div hq.ne' (div_pos (h.pos l) hP').ne', Real.log_div (h.pos l).ne' hP.ne',
        Real.log_div (h.pos l).ne' hP'.ne', Real.log_div hP.ne' hP'.ne']
      ring
  rw [kl, kl, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => h1 l, ← Finset.sum_mul,
    q_sum h hg hW, one_mul]

/-- **Constraints with slack, the interval.** Exponential tails on `I`, prices `g ≥ 0`. The vector
`starPlus` has total risk `P`. If it lies in the intervals and prices are fixed there, it saves exactly
`W KL(q‖π̃)`, so the largest saving (the loss of one size) is at least this, and by part (a) it is at
most `W KL(q‖π)`. -/
theorem slack_interval (h : Tails T s₀) (hp : IsPrice C s₀ g) (hW : 0 < W T s₀ g)
    (hT : ExpOn T s₀ I) (hs₀ : ∀ l, s₀ l ∈ I l)
    (hs : ∀ l, 0 < g l → starPlus T s₀ g l ∈ I l) {C₀ : ℝ} (hC : C s₀ = C₀)
    (hf : Fixed C s₀ g (starPlus T s₀ g)) :
    (∀ l, starPlus T s₀ g l ∈ I l) ∧ R T (starPlus T s₀ g) = R T s₀ ∧
      C s₀ - C (starPlus T s₀ g) =
        ((W T s₀ g * kl (q T s₀ g) (riskPlus T s₀ g) : ℝ) : EReal) ∧
      ∀ s : L → ℝ, (∀ l, s l ∈ I l) → R T s ≤ R T s₀ →
        C s₀ - C s ≤ ((W T s₀ g * kl (q T s₀ g) (risk T s₀) : ℝ) : EReal) := by
  classical
  have := nonempty_of_W hW
  have hP : 0 < R T s₀ := Finset.sum_pos (fun l _ => h.pos l) univ_nonempty
  have hP' := Rplus_pos h hW
  have hI : ∀ l, starPlus T s₀ g l ∈ I l := fun l => by
    by_cases h0 : 0 < g l
    · exact hs l h0
    · rw [starPlus, ite_eq_right h0]; exact hs₀ l
  have hq0 : ∀ l, ¬ 0 < g l → q T s₀ g l = 0 := fun l h0 => by
    have : g l = 0 := le_antisymm (not_lt.1 h0) (hp.1 l)
    simp [q, this]
  -- the risks of the new vector
  have hr : ∀ l, 0 < g l → T l (starPlus T s₀ g l) = q T s₀ g l * Rplus T s₀ g := fun l h0 => by
    have hq : 0 < q T s₀ g l := div_pos (div_pos h0 (h.lam_pos l)) hW
    have hπ : 0 < riskPlus T s₀ g l := div_pos (h.pos l) hP'
    rw [hT l _ (hI l), starPlus, ite_eq_left h0]
    have : -(lam T s₀ l * (s₀ l - Real.log (q T s₀ g l / riskPlus T s₀ g l) / lam T s₀ l - s₀ l)) =
        Real.log (q T s₀ g l / riskPlus T s₀ g l) := by
      have := (h.lam_pos l).ne'
      field_simp
      ring
    rw [this, Real.exp_log (div_pos hq hπ), riskPlus]
    have := (h.pos l).ne'
    field_simp
  refine ⟨hI, ?_, ?_, fun s h1 h2 => loss_le h hp hW (hT.heavy h) hC h1 h2⟩
  · have h1 : ∑ l ∈ univ.filter (fun l => 0 < g l), T l (starPlus T s₀ g l) = Rplus T s₀ g := by
      rw [Finset.sum_congr rfl fun l hl => hr l (Finset.mem_filter.1 hl).2, ← Finset.sum_mul,
        Finset.sum_filter_of_ne fun l _ hne => by_contra fun h0 => hne (hq0 l h0),
        q_sum h hp.1 hW, one_mul]
    have h2 : ∑ l ∈ univ.filter (fun l => ¬ 0 < g l), T l (starPlus T s₀ g l) =
        ∑ l ∈ univ.filter (fun l => ¬ 0 < g l), T l (s₀ l) :=
      Finset.sum_congr rfl fun l hl => by
        rw [starPlus, ite_eq_right (Finset.mem_filter.1 hl).2]
    rw [R, R, ← Finset.sum_filter_add_sum_filter_not univ (fun l => 0 < g l), h1, h2,
      ← Finset.sum_filter_add_sum_filter_not univ (fun l => 0 < g l) fun l => T l (s₀ l)]
    rfl
  · rw [saving_of_fixed hC hf, EReal.coe_eq_coe_iff, saving h hp.1 hW hT hI, mul_sub]
    have h1 := slack_diff h hp.1 hW
    have h2 : kl (q T s₀ g) (fun l => T l (starPlus T s₀ g l) / R T s₀) =
        Real.log (R T s₀ / Rplus T s₀ g) := by
      have : ∀ l, q T s₀ g l * Real.log (q T s₀ g l / (T l (starPlus T s₀ g l) / R T s₀)) =
          q T s₀ g l * Real.log (R T s₀ / Rplus T s₀ g) := fun l => by
        by_cases h0 : 0 < g l
        · have hq : q T s₀ g l ≠ 0 := (div_pos (div_pos h0 (h.lam_pos l)) hW).ne'
          rw [hr l h0]
          congr 2
          field_simp
        · rw [hq0 l h0, zero_mul, zero_mul]
      rw [kl, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_mul, q_sum h hp.1 hW, one_mul]
    rw [h2]
    linarith

/-! Equal laws. -/

variable {t : ℝ → ℝ} {ρ : ℝ}

/-- **Corollary 11 (`cor:entropy`), the shares.** All errors have the tail `t`, all constraints are tight
at the size `ρ`. Then `q_l = g_l / ∑ g`, `π_l = 1/L`, and `W KL(q‖π)` relative to `ρ ∑ g` is
`(log L + ∑ q_l log q_l) / (ρ λ)`. -/
theorem entropy_formula (h : Tails (fun _ : L => t) fun _ => ρ) (hg : ∀ l, 0 < g l) (hρ : 0 < ρ)
    (hW : 0 < W (fun _ : L => t) (fun _ => ρ) g) :
    (∀ l, q (fun _ : L => t) (fun _ => ρ) g l = g l / ∑ k, g k) ∧
    (∀ l, risk (fun _ : L => t) (fun _ => ρ) l = 1 / Fintype.card L) ∧
    W (fun _ : L => t) (fun _ => ρ) g * kl (q (fun _ : L => t) (fun _ => ρ) g)
        (risk (fun _ : L => t) fun _ => ρ) / (ρ * ∑ l, g l) =
      1 / (ρ * (-deriv t ρ / t ρ)) * (Real.log (Fintype.card L) +
        ∑ l, q (fun _ : L => t) (fun _ => ρ) g l * Real.log (q (fun _ : L => t) (fun _ => ρ) g l)) := by
  have := nonempty_of_W hW
  obtain ⟨l₀⟩ := this
  have hne : Nonempty L := ⟨l₀⟩
  set lm := -deriv t ρ / t ρ with hlm
  have hlm0 : 0 < lm := h.lam_pos l₀
  have ht : 0 < t ρ := h.pos l₀
  have hG : 0 < ∑ l, g l := Finset.sum_pos (fun l _ => hg l) univ_nonempty
  have hcard : (0 : ℝ) < Fintype.card L := Nat.cast_pos.2 Fintype.card_pos
  have hWeq : W (fun _ : L => t) (fun _ => ρ) g = (∑ l, g l) / lm := by
    rw [W, Finset.sum_div]; rfl
  have hq : ∀ l, q (fun _ : L => t) (fun _ => ρ) g l = g l / ∑ k, g k := fun l => by
    rw [q, hWeq]
    change g l / lm / _ = _
    field_simp
  have hπ : ∀ l, risk (fun _ : L => t) (fun _ => ρ) l = 1 / Fintype.card L := fun l => by
    have h1 : R (fun _ : L => t) (fun _ => ρ) = Fintype.card L * t ρ := by simp [R]
    rw [risk, h1]; field_simp
  refine ⟨hq, hπ, ?_⟩
  have hkl : kl (q (fun _ : L => t) (fun _ => ρ) g) (risk (fun _ : L => t) fun _ => ρ) =
      Real.log (Fintype.card L) + ∑ l, q (fun _ : L => t) (fun _ => ρ) g l *
        Real.log (q (fun _ : L => t) (fun _ => ρ) g l) := by
    have h1 : ∀ l, q (fun _ : L => t) (fun _ => ρ) g l * Real.log
        (q (fun _ : L => t) (fun _ => ρ) g l / risk (fun _ : L => t) (fun _ => ρ) l) =
        q (fun _ : L => t) (fun _ => ρ) g l * Real.log (Fintype.card L) +
          q (fun _ : L => t) (fun _ => ρ) g l * Real.log (q (fun _ : L => t) (fun _ => ρ) g l) :=
      fun l => by
      have hql : 0 < q (fun _ : L => t) (fun _ => ρ) g l := by rw [hq]; exact div_pos (hg l) hG
      rw [hπ, div_div_eq_mul_div, div_one, Real.log_mul hql.ne' hcard.ne']
      ring
    rw [kl, Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, ← Finset.sum_mul,
      q_sum h (fun l => (hg l).le) hW, one_mul]
  rw [hkl, hWeq]
  field_simp

/-- **Corollary 11 (`cor:entropy`), exponential tails.** The largest saving among the protection vectors
in the intervals is `ρ ∑ g` times the entropy formula. -/
theorem entropy_greatest (h : Tails (fun _ : L => t) fun _ => ρ)
    (hp : IsPrice C (fun _ => ρ) g) (hg : ∀ l, 0 < g l) (hρ : 0 < ρ)
    (hW : 0 < W (fun _ : L => t) (fun _ => ρ) g) (hT : ExpOn (fun _ : L => t) (fun _ => ρ) I)
    (hs : ∀ l, star (fun _ : L => t) (fun _ => ρ) g l ∈ I l) {C₀ : ℝ} (hC : C (fun _ => ρ) = C₀)
    (hf : Fixed C (fun _ => ρ) g (star (fun _ : L => t) (fun _ => ρ) g)) :
    IsGreatest {x : EReal | ∃ s, (∀ l, s l ∈ I l) ∧
        R (fun _ : L => t) s ≤ R (fun _ : L => t) (fun _ => ρ) ∧ x = C (fun _ => ρ) - C s}
      (((ρ * ∑ l, g l) * (1 / (ρ * (-deriv t ρ / t ρ)) * (Real.log (Fintype.card L) +
        ∑ l, (g l / ∑ k, g k) * Real.log (g l / ∑ k, g k))) : ℝ) : EReal) := by
  obtain ⟨h1, -, h3⟩ := entropy_formula h hg hρ hW
  have := nonempty_of_W hW
  have hG : 0 < ρ * ∑ l, g l := mul_pos hρ (Finset.sum_pos (fun l _ => hg l) univ_nonempty)
  simp only [h1] at h3
  rw [← h3, mul_div_cancel₀ _ hG.ne']
  have h4 := split_greatest h hp hg hW hT hs hC hf
  exact h4

/-- **Corollary 11 (`cor:entropy`), log-concave tails.** Some protection vector of total risk at most `P`
saves `ρ ∑ g` times the entropy formula. -/
theorem entropy_least (h : Tails (fun _ : L => t) fun _ => ρ) (hg : ∀ l, 0 < g l) (hρ : 0 < ρ)
    (hW : 0 < W (fun _ : L => t) (fun _ => ρ) g) (h0 : ∀ x, 0 ≤ t x)
    (hT : ConcaveOn ℝ {x | 0 < t x} fun x => Real.log (t x)) {C₀ : ℝ} (hC : C (fun _ => ρ) = C₀)
    (hf : Fixed C (fun _ => ρ) g (star (fun _ : L => t) (fun _ => ρ) g)) :
    ∃ s, R (fun _ : L => t) s ≤ R (fun _ : L => t) (fun _ => ρ) ∧ C (fun _ => ρ) - C s =
      (((ρ * ∑ l, g l) * (1 / (ρ * (-deriv t ρ / t ρ)) * (Real.log (Fintype.card L) +
        ∑ l, (g l / ∑ k, g k) * Real.log (g l / ∑ k, g k))) : ℝ) : EReal) := by
  obtain ⟨h1, -, h3⟩ := entropy_formula h hg hρ hW
  have := nonempty_of_W hW
  have hG : 0 < ρ * ∑ l, g l := mul_pos hρ (Finset.sum_pos (fun l _ => hg l) univ_nonempty)
  simp only [h1] at h3
  rw [← h3, mul_div_cancel₀ _ hG.ne']
  have h4 := lighter_saves (C := C) h hg hW (fun _ => h0) fun _ => hT
  refine ⟨_, h4.1, ?_⟩
  have h5 := h4.2.2 C₀ hC hf
  exact h5

end SL.Loss

#print axioms SL.Loss.slack_diff
#print axioms SL.Loss.slack_interval
#print axioms SL.Loss.entropy_greatest
#print axioms SL.Loss.entropy_least
