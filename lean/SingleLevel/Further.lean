import SingleLevel.Splits

/-! Theorem 3(c) (when one size is best), Theorem 4 (between contexts, between constraints),
Theorem 8(a) (moving prices, two-sided) and Theorem 16(b) (gain of an old price split). -/

open Finset

namespace SL

variable {L : Type*} [Fintype L]

/-- Equality in Gibbs' inequality. -/
lemma kl_eq_zero_iff {q r : L → ℝ} (hq : ∀ l, 0 < q l) (hr : ∀ l, 0 < r l)
    (hq1 : ∑ l, q l = 1) (hr1 : ∑ l, r l = 1) : kl q r = 0 ↔ q = r := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have key : ∀ l, q l - r l ≤ q l * Real.log (q l / r l) := fun l => by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (hr l) (hq l))
      have h2 : Real.log (q l / r l) = -Real.log (r l / q l) := by rw [← Real.log_inv, inv_div]
      have h3 : q l * (r l / q l) = r l := mul_div_cancel₀ _ (hq l).ne'
      rw [h2]; nlinarith [mul_le_mul_of_nonneg_left h1 (hq l).le]
    have keyk : q k - r k < q k * Real.log (q k / r k) := by
      have hne1 : r k / q k ≠ 1 := fun h => hk ((div_eq_one_iff_eq (hq k).ne').1 h).symm
      have h1 := Real.log_lt_sub_one_of_pos (div_pos (hr k) (hq k)) hne1
      have h2 : Real.log (q k / r k) = -Real.log (r k / q k) := by rw [← Real.log_inv, inv_div]
      have h3 : q k * (r k / q k) = r k := mul_div_cancel₀ _ (hq k).ne'
      rw [h2]; nlinarith [mul_lt_mul_of_pos_left h1 (hq k)]
    have := Finset.sum_lt_sum (fun l _ => key l) ⟨k, mem_univ k, keyk⟩
    rw [Finset.sum_sub_distrib, hq1, hr1, sub_self] at this
    exact this.ne' h
  · rintro rfl
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [div_self (hq l).ne', Real.log_one, mul_zero]

namespace Split
variable (D : Split L) [Nonempty L]

lemma pi_sum : ∑ l, D.pi l = 1 := by
  simp only [pi]; rw [← Finset.sum_div]; exact div_self D.P_pos.ne'

/-- **Theorem 3(c), "if", for convex tails.** If price share and risk share agree for one
supergradient `g` of prices, no protections with total risk at most `P` are cheaper than one size.
The tails must lie above their tangents at `s₀` at the protections `s` that are compared (`hT`). This
holds where the tails are convex. It cannot hold at every real number, because a tail is bounded. -/
theorem one_size_best {C : (L → ℝ) → ℝ} (hC : ∀ s, C D.s₀ + ∑ l, D.g l * (s l - D.s₀ l) ≤ C s)
    {T : L → ℝ → ℝ} (hshare : D.q = D.pi) {s : L → ℝ}
    (hT : ∀ l, D.p l - D.lam l * D.p l * (s l - D.s₀ l) ≤ T l (s l))
    (hs : ∑ l, T l (s l) ≤ D.Ptot) : C D.s₀ ≤ C s := by
  have hg : ∀ l, D.g l = D.W / D.Ptot * (D.lam l * D.p l) := fun l => by
    have h := congrFun hshare l
    have h1 := (D.lam_pos l).ne'
    have h2 := D.W_pos.ne'
    have h3 := D.P_pos.ne'
    simp only [q, pi, w] at h
    field_simp at h ⊢
    linarith
  have h1 := (Finset.sum_le_sum fun l (_ : l ∈ univ) => hT l).trans hs
  rw [Finset.sum_sub_distrib] at h1
  have h2 : 0 ≤ ∑ l, D.lam l * D.p l * (s l - D.s₀ l) := by
    have : ∑ l, D.p l = D.Ptot := rfl
    linarith
  have h3 : ∑ l, D.g l * (s l - D.s₀ l) =
      D.W / D.Ptot * ∑ l, D.lam l * D.p l * (s l - D.s₀ l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hg l]; ring
  have h4 := mul_nonneg (div_pos D.W_pos D.P_pos).le h2
  linarith [hC s]

/-- **Theorem 3(c) at fixed prices.** Exponential tails: one size is best among all protections with
total risk at most `P` if and only if price share and risk share agree. -/
theorem one_size_best_iff (hg : ∀ l, 0 < D.g l) : (∀ s : L → ℝ, ∑ l, D.expTail l (s l) ≤ D.Ptot →
    ∑ l, D.g l * D.s₀ l ≤ ∑ l, D.g l * s l) ↔ D.q = D.pi := by
  have hdiff : ∀ s : L → ℝ, ∑ l, D.g l * (D.s₀ l - s l) =
      ∑ l, D.g l * D.s₀ l - ∑ l, D.g l * s l := fun s => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  have hnn : 0 ≤ kl D.q D.pi := gibbs D.q_nn D.pi_pos D.q_sum D.pi_sum.le
  rw [← kl_eq_zero_iff (fun l => D.q_pos (hg l)) D.pi_pos D.q_sum D.pi_sum]
  constructor
  · intro h
    have h1 := h D.best (D.best_saves hg).1.le
    have h2 := (D.best_saves hg).2
    rw [hdiff] at h2
    have h3 : D.W * kl D.q D.pi ≤ 0 := by linarith
    nlinarith [D.W_pos]
  · intro h s hs
    have h1 := D.saving_le (C := fun s => ∑ l, D.g l * s l) (fun s => by
      have h4 : ∑ l, D.g l * (s l - D.s₀ l) = ∑ l, D.g l * s l - ∑ l, D.g l * D.s₀ l := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
      linarith) hs
    rw [h, mul_zero] at h1
    linarith

/-- **Theorem 16(b).** Equal hazards `lam`. Move a fraction `a` along an old split with shares
`q₀, π₀` and restore the total risk by the common shift `log Z / lam`. The total risk is `P` and the
saving is `W (a ∑ q log(q₀/π₀) - log ∑ π (q₀/π₀)^a)`. -/
theorem old_split {lam : ℝ} (hlam : ∀ l, D.lam l = lam) {q₀ π₀ : L → ℝ} (hq₀ : ∀ l, 0 < q₀ l)
    (hπ₀ : ∀ l, 0 < π₀ l) (a : ℝ) :
    let Z := ∑ l, D.pi l * Real.exp (a * Real.log (q₀ l / π₀ l))
    let s := fun l => D.s₀ l - a * Real.log (q₀ l / π₀ l) / lam + Real.log Z / lam
    ∑ l, D.expTail l (s l) = D.Ptot ∧
      ∑ l, D.g l * (D.s₀ l - s l) =
        D.W * (a * ∑ l, D.q l * Real.log (q₀ l / π₀ l) - Real.log Z) := by
  intro Z s
  have hZ : 0 < Z := Finset.sum_pos (fun l _ => mul_pos (D.pi_pos l) (Real.exp_pos _)) univ_nonempty
  have hl0 : lam ≠ 0 := by
    obtain ⟨l⟩ := ‹Nonempty L›; rw [← hlam l]; exact (D.lam_pos l).ne'
  constructor
  · have h : ∀ l, D.expTail l (s l) =
        D.Ptot / Z * (D.pi l * Real.exp (a * Real.log (q₀ l / π₀ l))) := fun l => by
      have h1 : -(D.lam l * (s l - D.s₀ l)) = a * Real.log (q₀ l / π₀ l) - Real.log Z := by
        simp only [s, hlam]; field_simp; ring
      have := D.P_pos.ne'
      rw [expTail, h1, Real.exp_sub, Real.exp_log hZ, pi]; field_simp
    simp only [h]; rw [← Finset.mul_sum]; exact div_mul_cancel₀ _ hZ.ne'
  · have hw : ∀ l, D.g l / lam = D.W * D.q l := fun l => by
      rw [q, mul_div_cancel₀ _ D.W_pos.ne', w, hlam]
    have h : ∀ l, D.g l * (D.s₀ l - s l) =
        D.W * (a * (D.q l * Real.log (q₀ l / π₀ l))) - D.W * Real.log Z * D.q l := fun l => by
      have : D.g l * (D.s₀ l - s l) =
          D.g l / lam * (a * Real.log (q₀ l / π₀ l) - Real.log Z) := by
        simp only [s]; field_simp; ring
      rw [this, hw]; ring
    simp only [h]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, D.q_sum]
    ring

end Split

/-- **Theorem 4, the two terms.** Chain rule: the divergence over pairs (context, limit) is the
divergence between contexts plus the average divergence inside the contexts. With `saving_le` and
`best_saves` for the index set of pairs this is Theorem 4. -/
theorem kl_chain {X : Type*} [Fintype X] [Nonempty L] {q p : X × L → ℝ}
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 < p i) :
    kl q p = kl (fun x => ∑ l, q (x, l)) (fun x => ∑ l, p (x, l)) +
      ∑ x, (∑ l, q (x, l)) *
        kl (fun l => q (x, l) / ∑ k, q (x, k)) (fun l => p (x, l) / ∑ k, p (x, k)) := by
  have hQ : ∀ x, 0 < ∑ l, q (x, l) := fun x => Finset.sum_pos (fun l _ => hq _) univ_nonempty
  have hP : ∀ x, 0 < ∑ l, p (x, l) := fun x => Finset.sum_pos (fun l _ => hp _) univ_nonempty
  simp only [kl]
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have a1 := (hq (x, l)).ne'
  have a2 := (hp (x, l)).ne'
  have a3 := (hQ x).ne'
  have a4 := (hP x).ne'
  rw [← mul_assoc, mul_div_cancel₀ _ a3, ← mul_add, ← Real.log_mul (div_ne_zero a3 a4)
    (div_ne_zero (div_ne_zero a1 a3) (div_ne_zero a2 a4))]
  congr 2
  field_simp

/-- **Theorem 8(a).** Two-sided quadratic bounds on the cost give two-sided bounds on the saving.
`v₂` is the value for the upper bound `M₂`, attained at `s₂`. `v₁` bounds the value for `M₁`. -/
theorem moving_prices {C Q₁ Q₂ : (L → ℝ) → ℝ} {R : Set (L → ℝ)} {s₀ s₂ : L → ℝ} {v₁ v₂ m : ℝ}
    (h1 : ∀ s ∈ R, C s₀ - Q₁ s ≤ C s) (hv₁ : ∀ s ∈ R, Q₁ s ≤ v₁)
    (hs₂ : s₂ ∈ R) (h2 : C s₂ ≤ C s₀ - Q₂ s₂) (hv₂ : Q₂ s₂ = v₂)
    (hm : IsLeast (C '' R) m) : v₂ ≤ C s₀ - m ∧ C s₀ - m ≤ v₁ := by
  obtain ⟨⟨s, hs, rfl⟩, hle⟩ := hm
  exact ⟨by linarith [hle ⟨s₂, hs₂, rfl⟩], by linarith [h1 s hs, hv₁ s hs]⟩

end SL

#print axioms SL.Split.one_size_best
#print axioms SL.Split.one_size_best_iff
#print axioms SL.Split.old_split
#print axioms SL.kl_chain
#print axioms SL.moving_prices
