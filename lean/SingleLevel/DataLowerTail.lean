import Mathlib

/-! Theorem 15(b) of the paper, Step 1 of the proof (`app:data`): the hard tails.
Real analysis only. The laws with these tails are built in `DataLowerLaw.lean`.

`p` stands for `P q_l`, `lam` for the hazard, `t` for `t_l`. -/

open Set

namespace SL.DL

/-- `t⁺ = 2 γ P q`. -/
noncomputable def tp (γ p : ℝ) : ℝ := 2 * γ * p
/-- `t⁻ = P q / (1 - t⁺)`. -/
noncomputable def tm (γ p : ℝ) : ℝ := p / (1 - tp γ p)
/-- `γ_l = γ (1 - t⁺)`. -/
noncomputable def gl (γ p : ℝ) : ℝ := γ * (1 - tp γ p)
/-- `β_l = t⁺ / (1 - t⁺)`. -/
noncomputable def bt (γ p : ℝ) : ℝ := tp γ p / (1 - tp γ p)
/-- `θ_l = λ t⁻ / ((1 - t⁻) β_l)`. -/
noncomputable def th (lam γ p : ℝ) : ℝ := lam * tm γ p / ((1 - tm γ p) * bt γ p)

/-- The tail of the errors below `τ`: `min {1, β (e^{θ(τ-s)} - 1)}`. -/
noncomputable def lowTail (τ lam γ p s : ℝ) : ℝ :=
  min 1 (bt γ p * (Real.exp (th lam γ p * (τ - s)) - 1))

/-- The hard tail `T_l` of Step 1, as printed. -/
noncomputable def hardTail (τ lam γ p t s : ℝ) : ℝ :=
  if τ ≤ s then t * Real.exp (-lam * (s - τ)) else t + (1 - t) * lowTail τ lam γ p s

/-- The conditions on `γ` for one constraint: `t⁺ ≤ 1/2` and `γ_l > 1`, with `0 < P q`, `γ > 1`. -/
structure Ok (γ p : ℝ) : Prop where
  hp : 0 < p
  hγ : 1 < γ
  htp : tp γ p ≤ 1 / 2
  hgl : 1 < gl γ p

namespace Ok
variable {γ p : ℝ} (h : Ok γ p)
include h

lemma tp_pos : 0 < tp γ p := by have := h.hp; have := h.hγ; unfold tp; positivity
lemma one_sub_tp_pos : 0 < 1 - tp γ p := by have := h.htp; linarith
lemma tm_pos : 0 < tm γ p := div_pos h.hp h.one_sub_tp_pos
lemma bt_pos : 0 < bt γ p := div_pos h.tp_pos h.one_sub_tp_pos
/-- `t⁻ (1 - t⁺) = P q`. -/
lemma tm_mul : tm γ p * (1 - tp γ p) = p := div_mul_cancel₀ _ h.one_sub_tp_pos.ne'
lemma bt_mul : bt γ p * (1 - tp γ p) = tp γ p := div_mul_cancel₀ _ h.one_sub_tp_pos.ne'
/-- `t⁻ γ_l = γ P q`. -/
lemma tm_mul_gl : tm γ p * gl γ p = γ * p := by
  have := h.tm_mul; unfold gl; linear_combination γ * this
/-- `P q < t⁻`. -/
lemma p_lt_tm : p < tm γ p := by
  have h1 := h.tm_mul; have h2 := mul_pos h.tm_pos h.tp_pos; linarith
/-- `t⁻ < γ P q`. -/
lemma tm_lt : tm γ p < γ * p := by
  have h1 := h.tm_mul_gl; have h2 := mul_pos h.tm_pos (sub_pos.2 h.hgl); linarith
/-- `γ P q < t⁺`. -/
lemma lt_tp : γ * p < tp γ p := by
  have : 0 < γ * p := mul_pos (by linarith [h.hγ]) h.hp
  unfold tp; linarith
lemma tm_lt_tp : tm γ p < tp γ p := h.tm_lt.trans h.lt_tp
lemma tm_lt_half : tm γ p < 1 / 2 := h.tm_lt_tp.trans_le h.htp
lemma th_pos {lam : ℝ} (hl : 0 < lam) : 0 < th lam γ p :=
  div_pos (mul_pos hl h.tm_pos) (mul_pos (by linarith [h.tm_lt_half]) h.bt_pos)
/-- `β θ (1 - t⁻) = λ t⁻`. -/
lemma bt_mul_th (lam : ℝ) : bt γ p * th lam γ p * (1 - tm γ p) = lam * tm γ p := by
  have h1 := h.bt_pos.ne'
  have h2 : (1 - tm γ p) ≠ 0 := by linarith [h.tm_lt_half]
  unfold th; field_simp

end Ok

section tails
variable {τ lam γ p t : ℝ}

lemma lowTail_nonneg (h : Ok γ p) (hl : 0 < lam) {s : ℝ} (hs : s ≤ τ) :
    0 ≤ lowTail τ lam γ p s := by
  refine le_min zero_le_one (mul_nonneg h.bt_pos.le (sub_nonneg.2 (Real.one_le_exp ?_)))
  exact mul_nonneg (h.th_pos hl).le (by linarith)

lemma lowTail_self : lowTail τ lam γ p τ = 0 := by simp [lowTail]

/-- At `τ` the two branches agree. -/
lemma hardTail_of_le {s : ℝ} (hs : s ≤ τ) :
    hardTail τ lam γ p t s = t + (1 - t) * lowTail τ lam γ p s := by
  rcases hs.lt_or_eq with h | rfl
  · simp [hardTail, not_le.2 h]
  · simp [hardTail, lowTail_self]

lemma hardTail_of_ge {s : ℝ} (hs : τ ≤ s) :
    hardTail τ lam γ p t s = t * Real.exp (-lam * (s - τ)) := by simp [hardTail, hs]

/-- `T_l(τ) = t_l`. -/
lemma hardTail_tau : hardTail τ lam γ p t τ = t := by simp [hardTail]

lemma hardTail_pos (h : Ok γ p) (hl : 0 < lam) (ht : 0 < t) (ht1 : t ≤ 1) (s : ℝ) :
    0 < hardTail τ lam γ p t s := by
  rcases le_total τ s with hs | hs
  · rw [hardTail_of_ge hs]; positivity
  · rw [hardTail_of_le hs]
    have := mul_nonneg (sub_nonneg.2 ht1) (lowTail_nonneg h hl hs)
    linarith

/-- **`eq:below`** of the paper: a protection below `τ` costs more risk than it saves. -/
theorem below (h : Ok γ p) (hl : 0 < lam) {P q : ℝ} (hP : 0 < P) (hq1 : q ≤ 1) (hpq : p = P * q)
    (ht : t ∈ Icc (tm γ p) (tp γ p)) {s : ℝ} (hs1 : τ - 1 / (2 * lam * P) ≤ s) (hs2 : s ≤ τ) :
    p * lam * (τ - s) ≤ hardTail τ lam γ p t s - hardTail τ lam γ p t τ := by
  rw [hardTail_tau, hardTail_of_le hs2]
  have ht2 : t ≤ 1 / 2 := ht.2.trans h.htp
  have hu : 0 ≤ τ - s := by linarith
  have hmain : p * lam * (τ - s) ≤ (1 - t) * lowTail τ lam γ p s := by
    unfold lowTail
    rcases le_total 1 (bt γ p * (Real.exp (th lam γ p * (τ - s)) - 1)) with h1 | h1
    · rw [min_eq_left h1]
      have h2 : τ - s ≤ 1 / (2 * lam * P) := by linarith
      have h3 : p * lam * (τ - s) ≤ p * lam * (1 / (2 * lam * P)) :=
        mul_le_mul_of_nonneg_left h2 (mul_pos h.hp hl).le
      have h4 : p * lam * (1 / (2 * lam * P)) = q / 2 := by rw [hpq]; field_simp
      linarith
    · rw [min_eq_right h1]
      have h2 : th lam γ p * (τ - s) ≤ Real.exp (th lam γ p * (τ - s)) - 1 := by
        linarith [Real.add_one_le_exp (th lam γ p * (τ - s))]
      have hθ := h.th_pos hl
      have hβ := h.bt_pos
      have h3 : (1 - tp γ p) * (bt γ p * (th lam γ p * (τ - s)))
          ≤ (1 - t) * (bt γ p * (Real.exp (th lam γ p * (τ - s)) - 1)) := by
        gcongr
        · linarith
        · exact ht.2
      refine le_trans ?_ h3
      have h4 := h.bt_mul_th lam
      have h5 := h.tm_mul
      have h6 : lam * tm γ p ≤ bt γ p * th lam γ p := by
        rw [← h4]
        have := mul_pos (mul_pos hβ hθ) h.tm_pos
        nlinarith
      have h7 : p * lam * (τ - s) = (1 - tp γ p) * (lam * tm γ p) * (τ - s) := by
        linear_combination (-(lam * (τ - s))) * h5
      rw [h7]
      have h8 := h.one_sub_tp_pos
      calc (1 - tp γ p) * (lam * tm γ p) * (τ - s)
          ≤ (1 - tp γ p) * (bt γ p * th lam γ p) * (τ - s) := by gcongr
        _ = _ := by ring
  linarith

end tails

/-- Gluing: a function that is concave on both sides of `a` and lies below a line through its value
at `a` is concave. -/
lemma concaveOn_glue {F : ℝ → ℝ} {a k : ℝ} (h1 : ConcaveOn ℝ (Iic a) F) (h2 : ConcaveOn ℝ (Ici a) F)
    (h3 : ∀ y, F y ≤ F a + k * (y - a)) : ConcaveOn ℝ univ F := by
  have key : ∀ x y : ℝ, x < y → ∀ u v : ℝ, 0 < u → 0 < v → u + v = 1 →
      u * F x + v * F y ≤ F (u * x + v * y) := by
    intro x y hxy u v hu hv huv
    rcases le_or_gt y a with hy | hy
    · exact h1.2 (hxy.le.trans hy) hy hu.le hv.le huv
    rcases le_or_gt a x with hx | hx
    · exact h2.2 hx (hx.trans hxy.le) hu.le hv.le huv
    have hx' := h3 x
    have hy' := h3 y
    have hv' : v = 1 - u := by linarith
    rcases le_total (u * x + v * y) a with hz | hz
    · -- `z` lies between `x` and `a`
      set r := (u * x + v * y - x) / (a - x) with hr
      have hax : 0 < a - x := by linarith
      have hzx : u * x + v * y - x = v * (y - x) := by rw [hv']; ring
      have hr0 : 0 ≤ r := div_nonneg (by rw [hzx]; nlinarith) hax.le
      have hr1 : r ≤ 1 := by rw [hr, div_le_one hax]; linarith
      have hre : r * (a - x) = v * (y - x) := by rw [hr, div_mul_cancel₀ _ hax.ne', hzx]
      have hzz : (1 - r) * x + r * a = u * x + v * y := by rw [hv'] at hre ⊢; linarith
      have hc := h1.2 (x := x) (y := a) hx.le (mem_Iic.2 le_rfl) (sub_nonneg.2 hr1) hr0 (by ring)
      simp only [smul_eq_mul] at hc
      rw [hzz] at hc
      refine le_trans ?_ hc
      have hvr : v ≤ r := by
        by_contra hcon; push Not at hcon
        nlinarith [mul_pos hax (sub_pos.2 hcon)]
      -- `F a` lies above the chord from `x` to `y` at `a`
      have h4 : (y - x) * F a ≥ (y - a) * F x + (a - x) * F y := by
        nlinarith [mul_le_mul_of_nonneg_left hx' (by linarith : (0 : ℝ) ≤ y - a),
          mul_le_mul_of_nonneg_left hy' hax.le]
      have h5 : r * ((y - a) * F x + (a - x) * F y) ≤ r * ((y - x) * F a) :=
        mul_le_mul_of_nonneg_left h4 hr0
      have hyx : 0 < y - x := by linarith
      refine le_of_mul_le_mul_left ?_ hyx
      rw [hv']
      have e1 : r * (y - a) = r * (y - x) - (1 - u) * (y - x) := by rw [hv'] at hre; linarith
      have e2 : r * (a - x) = (1 - u) * (y - x) := by rw [hv'] at hre; exact hre
      nlinarith [congrArg (· * F x) e1, congrArg (· * F y) e2]
    · -- `z` lies between `a` and `y`
      set r := (y - (u * x + v * y)) / (y - a) with hr
      have hax : 0 < y - a := by linarith
      have hzx : y - (u * x + v * y) = u * (y - x) := by rw [hv']; ring
      have hr0 : 0 ≤ r := div_nonneg (by rw [hzx]; nlinarith) hax.le
      have hr1 : r ≤ 1 := by rw [hr, div_le_one hax]; linarith
      have hre : r * (y - a) = u * (y - x) := by rw [hr, div_mul_cancel₀ _ hax.ne', hzx]
      have hzz : r * a + (1 - r) * y = u * x + v * y := by rw [hv'] ; linarith
      have hc := h2.2 (x := a) (y := y) (mem_Ici.2 le_rfl) hy.le hr0 (sub_nonneg.2 hr1) (by ring)
      simp only [smul_eq_mul] at hc
      rw [hzz] at hc
      refine le_trans ?_ hc
      have h4 : (y - x) * F a ≥ (y - a) * F x + (a - x) * F y := by
        nlinarith [mul_le_mul_of_nonneg_left hx' (by linarith : (0 : ℝ) ≤ y - a),
          mul_le_mul_of_nonneg_left hy' (by linarith : (0 : ℝ) ≤ a - x)]
      have h5 : r * ((y - a) * F x + (a - x) * F y) ≤ r * ((y - x) * F a) :=
        mul_le_mul_of_nonneg_left h4 hr0
      have hyx : 0 < y - x := by linarith
      refine le_of_mul_le_mul_left ?_ hyx
      rw [hv']
      have e1 : r * (a - x) = r * (y - x) - u * (y - x) := by linarith
      nlinarith [congrArg (· * F y) e1, congrArg (· * F x) hre]
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  rcases hu.eq_or_lt with rfl | hu
  · have : v = 1 := by linarith
    simp [this]
  rcases hv.eq_or_lt with rfl | hv
  · have : u = 1 := by linarith
    simp [this]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact key x y hxy u v hu hv huv
  · have : u * x + v * x = x := by rw [← add_mul, huv, one_mul]
    rw [this, ← add_mul, huv, one_mul]
  · have := key y x hxy v u hv hu (by linarith)
    rw [add_comm (u * F x), add_comm (u * x)]; exact this

end SL.DL

#print axioms SL.DL.below
#print axioms SL.DL.concaveOn_glue
