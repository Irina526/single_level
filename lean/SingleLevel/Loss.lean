import SingleLevel.Further
import SingleLevel.MultiplyBasics

/-! Section 4 of the paper. Lemma 9 (`lem:saving`), Theorem 10 (`thm:cost`) (a), (b), (c), the
interval for constraints with slack and Corollary 11 (`cor:entropy`). Everything is stated with the
definitions of the paper: `T l` are the tails, `s₀` is the slack vector of the one-size decision, `g` is
a vector of prices, and `C` is the optimal cost with values in the extended reals. Part (d) is in
`LossBest.lean`. -/

open Finset

namespace SL.Loss

variable {L : Type*} [Fintype L]

/-- What Section 4.1 assumes on the tails at `s₀`. -/
structure Tails (T : L → ℝ → ℝ) (s₀ : L → ℝ) : Prop where
  pos : ∀ l, 0 < T l (s₀ l)
  diff : ∀ l, DifferentiableAt ℝ (T l) (s₀ l)
  neg : ∀ l, deriv (T l) (s₀ l) < 0

/-- the total risk `R(s)` -/
def R (T : L → ℝ → ℝ) (s : L → ℝ) : ℝ := ∑ l, T l (s l)
/-- the hazard `λ_l` -/
noncomputable def lam (T : L → ℝ → ℝ) (s₀ : L → ℝ) (l : L) : ℝ := -deriv (T l) (s₀ l) / T l (s₀ l)
/-- the scale `W` -/
noncomputable def W (T : L → ℝ → ℝ) (s₀ g : L → ℝ) : ℝ := ∑ l, g l / lam T s₀ l
/-- the price share `q` -/
noncomputable def q (T : L → ℝ → ℝ) (s₀ g : L → ℝ) (l : L) : ℝ := g l / lam T s₀ l / W T s₀ g
/-- the risk share `π` -/
noncomputable def risk (T : L → ℝ → ℝ) (s₀ : L → ℝ) (l : L) : ℝ := T l (s₀ l) / R T s₀

/-- `eq:subgrad`: `g` is a vector of prices at `s₀`. -/
def IsPrice (C : (L → ℝ) → EReal) (s₀ g : L → ℝ) : Prop :=
  (∀ l, 0 ≤ g l) ∧ ∀ s, C s₀ + ((∑ l, g l * (s l - s₀ l) : ℝ) : EReal) ≤ C s

/-- Prices are fixed at `s`. -/
def Fixed (C : (L → ℝ) → EReal) (s₀ g s : L → ℝ) : Prop :=
  C s = C s₀ + ((∑ l, g l * (s l - s₀ l) : ℝ) : EReal)

/-- The price split `eq:split`. -/
noncomputable def star (T : L → ℝ → ℝ) (s₀ g : L → ℝ) (l : L) : ℝ :=
  s₀ l - Real.log (q T s₀ g l / risk T s₀ l) / lam T s₀ l

/-- The tail is exponential on `I`. -/
def ExpOn (T : L → ℝ → ℝ) (s₀ : L → ℝ) (I : L → Set ℝ) : Prop :=
  ∀ l, ∀ x ∈ I l, T l x = T l (s₀ l) * Real.exp (-(lam T s₀ l * (x - s₀ l)))

/-- The tail is exponential on `I` or heavier, `log T_l(x) ≥ log p_l - λ_l (x - s₀_l)`. -/
def HeavyOn (T : L → ℝ → ℝ) (s₀ : L → ℝ) (I : L → Set ℝ) : Prop :=
  ∀ l, ∀ x ∈ I l, 0 < T l x ∧
    Real.log (T l (s₀ l)) - lam T s₀ l * (x - s₀ l) ≤ Real.log (T l x)

variable {T : L → ℝ → ℝ} {s₀ g : L → ℝ} {C : (L → ℝ) → EReal} {I : L → Set ℝ}

omit [Fintype L] in
lemma Tails.lam_pos (h : Tails T s₀) (l : L) : 0 < lam T s₀ l :=
  div_pos (neg_pos.2 (h.neg l)) (h.pos l)

/-- The data as a `Split` of `Splits.lean`. All shares agree by definition. -/
noncomputable def toSplit (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) : Split L where
  g := g
  lam := lam T s₀
  s₀ := s₀
  p l := T l (s₀ l)
  g_nn := hg
  g_some := by
    by_contra hn
    push Not at hn
    have : W T s₀ g ≤ 0 := Finset.sum_nonpos fun l _ =>
      div_nonpos_of_nonpos_of_nonneg (hn l) (h.lam_pos l).le
    linarith
  lam_pos := h.lam_pos
  p_pos := h.pos

lemma nonempty_of_W (hW : 0 < W T s₀ g) : Nonempty L := by
  by_contra hL
  rw [not_nonempty_iff] at hL
  simp [W] at hW

omit [Fintype L] in
lemma ExpOn.heavy (h : Tails T s₀) (hT : ExpOn T s₀ I) : HeavyOn T s₀ I := fun l x hx => by
  rw [hT l x hx, Real.log_mul (h.pos l).ne' (Real.exp_pos _).ne', Real.log_exp]
  exact ⟨mul_pos (h.pos l) (Real.exp_pos _), by linarith⟩

lemma HeavyOn.expTail_le (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g)
    (hT : HeavyOn T s₀ I) {l : L} {x : ℝ} (hx : x ∈ I l) :
    (toSplit h hg hW).expTail l x ≤ T l x := by
  obtain ⟨h1, h2⟩ := hT l x hx
  change T l (s₀ l) * Real.exp (-(lam T s₀ l * (x - s₀ l))) ≤ T l x
  rw [← Real.log_le_log_iff (mul_pos (h.pos l) (Real.exp_pos _)) h1,
    Real.log_mul (h.pos l).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

/-- **Lemma 9 (`lem:saving`).** `g_l ≥ 0`, `W > 0`, exponential tails on `I`. -/
theorem saving (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) (hT : ExpOn T s₀ I)
    {s : L → ℝ} (hs : ∀ l, s l ∈ I l) : ∑ l, g l * (s₀ l - s l) =
      W T s₀ g * (kl (q T s₀ g) (risk T s₀) - kl (q T s₀ g) fun l => T l (s l) / R T s₀) := by
  have := nonempty_of_W hW
  have h1 := (toSplit h hg hW).saving_eq s
  have h2 : (fun l => T l (s l) / R T s₀) =
      fun l => (toSplit h hg hW).expTail l (s l) / (toSplit h hg hW).Ptot :=
    funext fun l => by rw [hT l _ (hs l)]; rfl
  rw [h2]; exact h1

/-- The loss bound of (a) for the linear lower model of the cost. -/
lemma linear_le (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) (hT : HeavyOn T s₀ I)
    {s : L → ℝ} (hs : ∀ l, s l ∈ I l) (hR : R T s ≤ R T s₀) :
    -∑ l, g l * (s l - s₀ l) ≤ W T s₀ g * kl (q T s₀ g) (risk T s₀) := by
  have := nonempty_of_W hW
  have h1 := (toSplit h hg hW).saving_le (C := fun s => ∑ l, g l * (s l - s₀ l)) (s := s)
    (fun s => le_of_eq (by simp [toSplit])) (le_trans (Finset.sum_le_sum fun l _ =>
      hT.expTail_le h hg hW (hs l)) hR)
  have h2 : ∑ l, g l * ((toSplit h hg hW).s₀ l - s₀ l) = 0 :=
    Finset.sum_eq_zero fun l _ => by simp [toSplit]
  simp only [h2, zero_sub] at h1
  exact h1

/-- **Theorem 10(a) (`thm:cost`), upper bound.** Tails exponential on `I` or heavier, prices that may
move. `C(s₀)` is finite, as it is because `z₀` solves the problem. -/
theorem loss_le (h : Tails T s₀) (hg : IsPrice C s₀ g) (hW : 0 < W T s₀ g) (hT : HeavyOn T s₀ I)
    {C₀ : ℝ} (hC : C s₀ = C₀) {s : L → ℝ} (hs : ∀ l, s l ∈ I l) (hR : R T s ≤ R T s₀) :
    C s₀ - C s ≤ ((W T s₀ g * kl (q T s₀ g) (risk T s₀) : ℝ) : EReal) := by
  have h1 := linear_le h hg.1 hW hT hs hR
  have h2 := hg.2 s
  rw [hC] at h2 ⊢
  induction hCs : C s with
  | bot => rw [hCs, ← EReal.coe_add] at h2; exact absurd h2 (not_le.2 (EReal.bot_lt_coe _))
  | top => simp
  | coe x =>
    rw [hCs, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- The saving at a vector at which prices are fixed. -/
lemma saving_of_fixed {C₀ : ℝ} (hC : C s₀ = C₀) {s : L → ℝ} (hf : Fixed C s₀ g s) :
    C s₀ - C s = ((∑ l, g l * (s₀ l - s l) : ℝ) : EReal) := by
  rw [hf, hC, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  have : ∑ l, g l * (s₀ l - s l) = -∑ l, g l * (s l - s₀ l) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]; ring

/-- **Theorem 10(b), the price split.** Exponential tails on `I ∋ s⋆_l`, all prices positive. Then
`T_l(s⋆_l) = P q_l`, so `R(s⋆) = P`, and the linear saving is `W KL(q‖π)`. -/
theorem split_saves (h : Tails T s₀) (hg : ∀ l, 0 < g l) (hW : 0 < W T s₀ g) (hT : ExpOn T s₀ I)
    (hs : ∀ l, star T s₀ g l ∈ I l) : (∀ l, T l (star T s₀ g l) = R T s₀ * q T s₀ g l) ∧
      R T (star T s₀ g) = R T s₀ ∧
      ∑ l, g l * (s₀ l - star T s₀ g l) = W T s₀ g * kl (q T s₀ g) (risk T s₀) := by
  have := nonempty_of_W hW
  let D := toSplit h (fun l => (hg l).le) hW
  have h1 : ∀ l, T l (star T s₀ g l) = D.expTail l (D.best l) := fun l => hT l _ (hs l)
  refine ⟨fun l => (h1 l).trans (D.expTail_best (hg l)), ?_, (D.best_saves hg).2⟩
  rw [R, Finset.sum_congr rfl fun l _ => h1 l]
  exact (D.best_saves hg).1

/-- **Theorem 10(b), the largest saving.** If prices are fixed at `s⋆`, the largest saving among the
protection vectors of part (a) is exactly `W KL(q‖π)`. -/
theorem split_greatest (h : Tails T s₀) (hp : IsPrice C s₀ g) (hg : ∀ l, 0 < g l)
    (hW : 0 < W T s₀ g) (hT : ExpOn T s₀ I) (hs : ∀ l, star T s₀ g l ∈ I l) {C₀ : ℝ}
    (hC : C s₀ = C₀) (hf : Fixed C s₀ g (star T s₀ g)) :
    IsGreatest {x : EReal | ∃ s, (∀ l, s l ∈ I l) ∧ R T s ≤ R T s₀ ∧ x = C s₀ - C s}
      ((W T s₀ g * kl (q T s₀ g) (risk T s₀) : ℝ) : EReal) := by
  obtain ⟨-, h1, h2⟩ := split_saves h hg hW hT hs
  refine ⟨⟨_, hs, h1.le, by rw [saving_of_fixed hC hf, h2]⟩, ?_⟩
  rintro _ ⟨s, h3, h4, rfl⟩
  exact loss_le h hp hW (hT.heavy h) hC h3 h4

/-- **Theorem 10(c), lighter tails.** `log T_l` is concave where `T_l > 0`, and `T_l ≥ 0`. (The paper's
"`log T_l` concave" for a tail that is positive everywhere is a special case, and tails with bounded
support are covered.) Then `R(s⋆) ≤ P` with the linear saving `W KL(q‖π)`, and if prices are fixed at
`s⋆` the vector `s⋆` saves exactly this, so the largest saving is at least `W KL(q‖π)`. -/
theorem lighter_saves (h : Tails T s₀) (hg : ∀ l, 0 < g l) (hW : 0 < W T s₀ g)
    (h0 : ∀ l x, 0 ≤ T l x)
    (hT : ∀ l, ConcaveOn ℝ {x | 0 < T l x} fun x => Real.log (T l x)) :
    R T (star T s₀ g) ≤ R T s₀ ∧
      ∑ l, g l * (s₀ l - star T s₀ g l) = W T s₀ g * kl (q T s₀ g) (risk T s₀) ∧
      ∀ C₀ : ℝ, C s₀ = C₀ → Fixed C s₀ g (star T s₀ g) →
        C s₀ - C (star T s₀ g) = ((W T s₀ g * kl (q T s₀ g) (risk T s₀) : ℝ) : EReal) := by
  have := nonempty_of_W hW
  let D := toSplit h (fun l => (hg l).le) hW
  have hsave : ∑ l, g l * (s₀ l - star T s₀ g l) = W T s₀ g * kl (q T s₀ g) (risk T s₀) :=
    (D.best_saves hg).2
  refine ⟨?_, hsave, fun C₀ hC hf => by rw [saving_of_fixed hC hf, hsave]⟩
  have h1 : R T s₀ = ∑ l, D.expTail l (D.best l) := (D.best_saves hg).1.symm
  rw [h1]
  refine Finset.sum_le_sum fun l _ => ?_
  change T l (star T s₀ g l) ≤ T l (s₀ l) * Real.exp (-(lam T s₀ l * (star T s₀ g l - s₀ l)))
  set x := star T s₀ g l
  rcases (h0 l x).eq_or_lt with hx | hx
  · rw [← hx]; exact (mul_pos (h.pos l) (Real.exp_pos _)).le
  have hder : HasDerivAt (fun x => Real.log (T l x)) (-lam T s₀ l) (s₀ l) := by
    have := (h.diff l).hasDerivAt.log (h.pos l).ne'
    rwa [lam, neg_div, neg_neg]
  have h2 : Real.log (T l x) ≤ Real.log (T l (s₀ l)) - lam T s₀ l * (x - s₀ l) := by
    rcases lt_trichotomy x (s₀ l) with h3 | h3 | h3
    · have := (hT l).le_slope_of_hasDerivAt hx (h.pos l) h3 hder
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this
      linarith
    · rw [h3]; simp
    · have := (hT l).slope_le_of_hasDerivAt (h.pos l) hx h3 hder
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this
      linarith
  rw [← Real.log_le_log_iff hx (mul_pos (h.pos l) (Real.exp_pos _)),
    Real.log_mul (h.pos l).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end SL.Loss

#print axioms SL.Loss.saving
#print axioms SL.Loss.loss_le
#print axioms SL.Loss.split_greatest
#print axioms SL.Loss.lighter_saves
