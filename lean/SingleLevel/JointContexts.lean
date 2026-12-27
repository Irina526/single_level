import SingleLevel.LossLP

/-! Theorem `thm:contexts`, Theorem `thm:drift` and Proposition `prop:move` in their printed form.
`T`, `s₀`, `g`, `C`, `W`, `q`, `π` (`risk`), "exponential on `I`" and "prices fixed at `s`" are the
definitions of Section 4 in `Loss.lean`. The cost has values in the extended reals. -/

open Finset

namespace SL.Loss

lemma sub_le_of_le {c a : ℝ} {x : EReal} (h : ((c - a : ℝ) : EReal) ≤ x) : (c : EReal) - x ≤ (a : EReal) := by
  induction x with
  | bot => exact absurd h (not_le.2 (EReal.bot_lt_coe _))
  | top => simp
  | coe x => rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [EReal.coe_le_coe_iff.1 h]

lemma coe_sum {X : Type*} (S : Finset X) (f : X → ℝ) :
    ((∑ x ∈ S, f x : ℝ) : EReal) = ∑ x ∈ S, (f x : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

section contexts
variable {X L : Type*} [Fintype X] [Fintype L]

/-- The tails `μ(x) T_l(· | x)` of the pairs `(x, l)`. -/
def pairT (μ : X → ℝ) (T : X → L → ℝ → ℝ) (i : X × L) (s : ℝ) : ℝ := μ i.1 * T i.1 i.2 s
/-- The prices `μ(x) g_l(x)` of the pairs. -/
def pairG (μ : X → ℝ) (g : X → L → ℝ) (i : X × L) : ℝ := μ i.1 * g i.1 i.2
/-- A policy as a vector over the pairs. -/
def pol (s : X → L → ℝ) (i : X × L) : ℝ := s i.1 i.2
/-- The average cost `∑ μ(x) C_x(s(x))` of a policy. -/
noncomputable def avgC (μ : X → ℝ) (C : X → (L → ℝ) → EReal) (s : X × L → ℝ) : EReal :=
  ∑ x, (μ x : EReal) * C x fun l => s (x, l)

variable {μ : X → ℝ} {T : X → L → ℝ → ℝ} {s₀ g : X → L → ℝ} {C : X → (L → ℝ) → EReal}
  {I : X → L → Set ℝ}

omit [Fintype X] [Fintype L] in
lemma deriv_pair (h : ∀ x, Tails (T x) (s₀ x)) (i : X × L) :
    HasDerivAt (pairT μ T i) (μ i.1 * deriv (T i.1 i.2) (s₀ i.1 i.2)) (pol s₀ i) :=
  ((h i.1).diff i.2).hasDerivAt.const_mul _

omit [Fintype X] [Fintype L] in
/-- The pairs have the hazards `λ_l(x)`. -/
lemma lam_pair (h : ∀ x, Tails (T x) (s₀ x)) (hμ : ∀ x, 0 < μ x) (i : X × L) :
    lam (pairT μ T) (pol s₀) i = lam (T i.1) (s₀ i.1) i.2 := by
  have h1 := (hμ i.1).ne'
  have h2 := ((h i.1).pos i.2).ne'
  rw [lam, (deriv_pair h i).deriv, lam, pairT, pol]
  field_simp

omit [Fintype X] [Fintype L] in
lemma tails_pair (h : ∀ x, Tails (T x) (s₀ x)) (hμ : ∀ x, 0 < μ x) :
    Tails (pairT μ T) (pol s₀) where
  pos i := mul_pos (hμ _) ((h i.1).pos i.2)
  diff i := (deriv_pair h i).differentiableAt
  neg i := by rw [(deriv_pair h i).deriv]; exact mul_neg_of_pos_of_neg (hμ _) ((h i.1).neg i.2)

/-- `P = ∑ μ(x) ∑ p_l(x)`, and `W` and the shares of the text before the theorem. -/
lemma R_pair (s : X → L → ℝ) : R (pairT μ T) (pol s) = ∑ x, μ x * R (T x) (s x) := by
  simp only [R, Fintype.sum_prod_type, pairT, pol, Finset.mul_sum]

lemma W_pair (h : ∀ x, Tails (T x) (s₀ x)) (hμ : ∀ x, 0 < μ x) :
    W (pairT μ T) (pol s₀) (pairG μ g) = ∑ x, μ x * W (T x) (s₀ x) (g x) := by
  simp only [W, Fintype.sum_prod_type, lam_pair h hμ, pairG, Finset.mul_sum, mul_div_assoc]

omit [Fintype L] in
lemma avgC_coe {c : X → ℝ} {s : X × L → ℝ} (h : ∀ x, C x (fun l => s (x, l)) = c x) :
    avgC μ C s = ((∑ x, μ x * c x : ℝ) : EReal) := by
  rw [avgC, coe_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [h, EReal.coe_mul]

omit [Fintype L] in
lemma le_avgC (hμ : ∀ x, 0 < μ x) {c : X → ℝ} {s : X × L → ℝ}
    (h : ∀ x, (c x : EReal) ≤ C x fun l => s (x, l)) :
    ((∑ x, μ x * c x : ℝ) : EReal) ≤ avgC μ C s := by
  rw [avgC, coe_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h x) (EReal.coe_nonneg.2 (hμ x).le)

variable [Nonempty X] [Nonempty L]

/-- **Theorem `thm:contexts`, target on average over contexts.** Among the policies in the intervals
with `∑ μ(x) ∑ T_l(s_l(x) | x) ≤ P` the largest saving over one size is `W KL(q‖π)`, and the
divergence is the sum of the two terms. `g_l(x) > 0` says that all `q(x, l)` are positive. "Prices
fixed" is assumed only at the best split. The same statement holds for any `s₀(x)`, one common size or
not. -/
theorem contexts_average (hμ : ∀ x, 0 < μ x) (h : ∀ x, Tails (T x) (s₀ x))
    (hp : ∀ x, IsPrice (C x) (s₀ x) (g x)) (hg : ∀ x l, 0 < g x l)
    (hT : ∀ x, ExpOn (T x) (s₀ x) (I x)) {c₀ : X → ℝ} (hC : ∀ x, C x (s₀ x) = c₀ x)
    (hs : ∀ x l, star (pairT μ T) (pol s₀) (pairG μ g) (x, l) ∈ I x l)
    (hf : ∀ x, Fixed (C x) (s₀ x) (g x)
      fun l => star (pairT μ T) (pol s₀) (pairG μ g) (x, l)) :
    let q := q (pairT μ T) (pol s₀) (pairG μ g)
    let π := risk (pairT μ T) (pol s₀)
    let W := ∑ x, ∑ l, μ x * g x l / lam (T x) (s₀ x) l
    IsGreatest {y : EReal | ∃ s : X → L → ℝ, (∀ x l, s x l ∈ I x l) ∧
        ∑ x, μ x * ∑ l, T x l (s x l) ≤ ∑ x, μ x * ∑ l, T x l (s₀ x l) ∧
        y = avgC μ C (pol s₀) - avgC μ C (pol s)} ((W * kl q π : ℝ) : EReal) ∧
      kl q π = kl (fun x => ∑ l, q (x, l)) (fun x => ∑ l, π (x, l)) +
        ∑ x, (∑ l, q (x, l)) *
          kl (fun l => q (x, l) / ∑ k, q (x, k)) (fun l => π (x, l) / ∑ k, π (x, k)) := by
  intro q' π' W'
  have ht := tails_pair h hμ
  have hG : ∀ i, 0 < pairG μ g i := fun i => mul_pos (hμ _) (hg _ _)
  have hWe : W' = W (pairT μ T) (pol s₀) (pairG μ g) := by
    simp only [W', W, Fintype.sum_prod_type, lam_pair h hμ, pairG]
  have hW : 0 < W (pairT μ T) (pol s₀) (pairG μ g) :=
    Finset.sum_pos (fun i _ => div_pos (hG i) (ht.lam_pos i)) univ_nonempty
  have hlin : ∀ s : X × L → ℝ, ∑ i, pairG μ g i * (s i - pol s₀ i) =
      ∑ x, μ x * ∑ l, g x l * (s (x, l) - s₀ x l) := fun s => by
    simp only [Fintype.sum_prod_type, pairG, pol, Finset.mul_sum, mul_assoc]
  have hC0 : avgC μ C (pol s₀) = ((∑ x, μ x * c₀ x : ℝ) : EReal) := avgC_coe hC
  have hprice : IsPrice (avgC μ C) (pol s₀) (pairG μ g) := by
    refine ⟨fun i => (hG i).le, fun s => ?_⟩
    rw [hC0, hlin, ← EReal.coe_add, ← Finset.sum_add_distrib]
    simp only [← mul_add]
    refine le_avgC hμ fun x => ?_
    have := (hp x).2 fun l => s (x, l)
    rwa [hC, ← EReal.coe_add] at this
  have hfix : Fixed (avgC μ C) (pol s₀) (pairG μ g) (star (pairT μ T) (pol s₀) (pairG μ g)) := by
    rw [Fixed, hC0, hlin, ← EReal.coe_add, ← Finset.sum_add_distrib]
    simp only [← mul_add]
    exact avgC_coe fun x => by rw [hf x, hC, ← EReal.coe_add]
  have hexp : ExpOn (pairT μ T) (pol s₀) fun i => I i.1 i.2 := fun i x hx => by
    rw [lam_pair h hμ, pairT, hT i.1 i.2 x hx, pairT, pol, mul_assoc]
  have h1 := split_greatest (I := fun i => I i.1 i.2) ht hprice hG hW hexp
    (fun i => hs i.1 i.2) hC0 hfix
  refine ⟨?_, kl_chain (fun i => div_pos (div_pos (hG i) (ht.lam_pos i)) hW)
    fun i => div_pos (ht.pos i) (Finset.sum_pos (fun j _ => ht.pos j) univ_nonempty)⟩
  rw [hWe]
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨s, h2, h3, rfl⟩
    exact ⟨pol s, fun i => h2 _ _, by rw [R_pair, R_pair]; exact h3, rfl⟩
  · rintro ⟨s, h2, h3, rfl⟩
    refine ⟨fun x l => s (x, l), fun x l => h2 (x, l), ?_, rfl⟩
    have h4 : s = pol fun x l => s (x, l) := rfl
    rw [h4, R_pair, R_pair] at h3
    exact h3

/-- **Theorem `thm:contexts`, target in every context.** `s₀(x)` is the slack vector of the size that is
calibrated in context `x`. Among the policies in the intervals with `R_x(s(x)) ≤ P(x)` in every context
the largest saving is `W` times the second term. -/
theorem contexts_every (hμ : ∀ x, 0 < μ x) (h : ∀ x, Tails (T x) (s₀ x))
    (hp : ∀ x, IsPrice (C x) (s₀ x) (g x)) (hg : ∀ x l, 0 < g x l)
    (hT : ∀ x, ExpOn (T x) (s₀ x) (I x)) {c₀ : X → ℝ} (hC : ∀ x, C x (s₀ x) = c₀ x)
    (hs : ∀ x l, star (T x) (s₀ x) (g x) l ∈ I x l)
    (hf : ∀ x, Fixed (C x) (s₀ x) (g x) (star (T x) (s₀ x) (g x))) :
    let q := q (pairT μ T) (pol s₀) (pairG μ g)
    let π := risk (pairT μ T) (pol s₀)
    let W := ∑ x, ∑ l, μ x * g x l / lam (T x) (s₀ x) l
    IsGreatest {y : EReal | ∃ s : X → L → ℝ, (∀ x l, s x l ∈ I x l) ∧
        (∀ x, ∑ l, T x l (s x l) ≤ ∑ l, T x l (s₀ x l)) ∧
        y = avgC μ C (pol s₀) - avgC μ C (pol s)}
      ((W * ∑ x, (∑ l, q (x, l)) *
        kl (fun l => q (x, l) / ∑ k, q (x, k)) (fun l => π (x, l) / ∑ k, π (x, k)) : ℝ) : EReal) := by
  intro q' π' W'
  have ht := tails_pair h hμ
  have hWx : ∀ x, 0 < W (T x) (s₀ x) (g x) := fun x =>
    Finset.sum_pos (fun l _ => div_pos (hg x l) ((h x).lam_pos l)) univ_nonempty
  have hRx : ∀ x, 0 < R (T x) (s₀ x) := fun x => Finset.sum_pos (fun l _ => (h x).pos l) univ_nonempty
  have hWe : W' = ∑ x, μ x * W (T x) (s₀ x) (g x) := by
    simp only [W', W, Finset.mul_sum, mul_div_assoc]
  have hWpos : 0 < W' := by
    rw [hWe]; exact Finset.sum_pos (fun x _ => mul_pos (hμ x) (hWx x)) univ_nonempty
  have hRpos : 0 < R (pairT μ T) (pol s₀) := by
    rw [R_pair]; exact Finset.sum_pos (fun x _ => mul_pos (hμ x) (hRx x)) univ_nonempty
  -- the shares inside a context
  have hq : ∀ x l, q' (x, l) = μ x * (g x l / lam (T x) (s₀ x) l) / W' := fun x l => by
    simp only [q', q, lam_pair h hμ, pairG, W_pair h hμ, ← hWe, mul_div_assoc]
  have hqX : ∀ x, ∑ l, q' (x, l) = μ x * W (T x) (s₀ x) (g x) / W' := fun x => by
    simp only [hq, ← Finset.sum_div, ← Finset.mul_sum, W]
  have hπX : ∀ x, ∑ l, π' (x, l) = μ x * R (T x) (s₀ x) / R (pairT μ T) (pol s₀) := fun x => by
    simp only [π', risk, pairT, pol, ← Finset.sum_div, ← Finset.mul_sum, R]
  have hq1 : ∀ x, (fun l => q' (x, l) / ∑ k, q' (x, k)) = q (T x) (s₀ x) (g x) := fun x => by
    funext l
    have h1 := (hμ x).ne'
    have h2 := (hWx x).ne'
    have h3 := hWpos.ne'
    rw [hqX, hq, q]
    field_simp
  have hπ1 : ∀ x, (fun l => π' (x, l) / ∑ k, π' (x, k)) = risk (T x) (s₀ x) := fun x => by
    funext l
    have h1 := (hμ x).ne'
    have h2 := (hRx x).ne'
    have h3 := hRpos.ne'
    rw [hπX]
    simp only [π', risk, pairT, pol]
    field_simp
  -- the value
  set A : X → ℝ := fun x => W (T x) (s₀ x) (g x) * kl (q (T x) (s₀ x) (g x)) (risk (T x) (s₀ x)) with hA
  have hval : W' * ∑ x, (∑ l, q' (x, l)) *
      kl (fun l => q' (x, l) / ∑ k, q' (x, k)) (fun l => π' (x, l) / ∑ k, π' (x, k)) =
      ∑ x, μ x * A x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 := hWpos.ne'
    rw [hq1, hπ1, hqX, hA]
    field_simp
  have hC0 : avgC μ C (pol s₀) = ((∑ x, μ x * c₀ x : ℝ) : EReal) := avgC_coe hC
  have hsum : ∑ x, μ x * (c₀ x - A x) = ∑ x, μ x * c₀ x - ∑ x, μ x * A x := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hval]
  have hstar : ∀ x, _ := fun x => split_saves (h x) (hg x) (hWx x) (hT x) (hs x)
  refine ⟨⟨fun x => star (T x) (s₀ x) (g x), hs, fun x => (hstar x).2.1.le, ?_⟩, ?_⟩
  · have h1 : avgC μ C (pol fun x => star (T x) (s₀ x) (g x)) =
        ((∑ x, μ x * (c₀ x - A x) : ℝ) : EReal) := avgC_coe fun x => by
      change C x (star (T x) (s₀ x) (g x)) = _
      rw [hf x, hC, ← EReal.coe_add, EReal.coe_eq_coe_iff, sub_eq_add_neg, hA]
      simp only
      rw [← (hstar x).2.2, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hC0, ← EReal.coe_sub, hsum, sub_sub_cancel]
  · rintro _ ⟨s, h1, h2, rfl⟩
    rw [hC0]
    refine sub_le_of_le ?_
    rw [← hsum]
    refine le_avgC hμ fun x => ?_
    have h3 := linear_le (h x) (hp x).1 (hWx x) ((hT x).heavy (h x)) (h1 x) (h2 x)
    have h4 := (hp x).2 (s x)
    rw [hC, ← EReal.coe_add] at h4
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans h4

end contexts

variable {L : Type*} [Fintype L]

/-- **Theorem `thm:drift` (a).** Tails exponential on `I`, prices fixed at `s`, `R(s) = P`, and
`r_l = T_l(s_l) / R(s)` are the risk shares of `s`. Prices may be zero. -/
theorem drift_saving {T : L → ℝ → ℝ} {s₀ g s : L → ℝ} {C : (L → ℝ) → EReal} {I : L → Set ℝ}
    (h : Tails T s₀) (hg : ∀ l, 0 ≤ g l) (hW : 0 < W T s₀ g) (hT : ExpOn T s₀ I)
    (hs : ∀ l, s l ∈ I l) (hR : R T s = R T s₀) {C₀ : ℝ} (hC : C s₀ = C₀) (hf : Fixed C s₀ g s) :
    C s₀ - C s =
      ((W T s₀ g * (kl (q T s₀ g) (risk T s₀) - kl (q T s₀ g) (risk T s)) : ℝ) : EReal) := by
  rw [saving_of_fixed hC hf, saving h hg hW hT hs]
  unfold risk
  rw [hR]

omit [Fintype L] in
/-- **Theorem `thm:drift` (b)** for every cost that is convex (as an extended real function) and
nondecreasing. `t(θ)` is the smallest shift for `0 < θ ≤ 1`, and `t(0) = 0`. `C` may be infinite at
`s^{(1)}` and at `s^{(θ)}`. -/
theorem drift_partial {C : (L → ℝ) → EReal} (hmono : Monotone C)
    (hconv : Convex ℝ {p : (L → ℝ) × ℝ | C p.1 ≤ (p.2 : EReal)}) {S : Set (L → ℝ)}
    (hS : Convex ℝ S) {s₀ v : L → ℝ} (h0 : s₀ ∈ S) {C₀ : ℝ} (hC : C s₀ = C₀) {t : ℝ → ℝ}
    (ht : ∀ θ, 0 < θ → θ ≤ 1 → IsLeast {r : ℝ | s₀ + θ • v + r • (1 : L → ℝ) ∈ S} (t θ))
    (ht0 : t 0 = 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (θ : EReal) * (C s₀ - C (s₀ + (1 : ℝ) • v + t 1 • (1 : L → ℝ))) ≤
      C s₀ - C (s₀ + θ • v + t θ • (1 : L → ℝ)) := by
  rcases hθ.eq_or_lt with rfl | hpos
  · simp [ht0, hC]
  set s1 := s₀ + (1 : ℝ) • v + t 1 • (1 : L → ℝ) with hs1
  have h1 : s1 ∈ S := (ht 1 one_pos le_rfl).1
  have hcomb : (1 - θ) • s₀ + θ • s1 = s₀ + θ • v + (θ * t 1) • (1 : L → ℝ) := by
    funext l; simp [hs1]; ring
  have h2 : t θ ≤ θ * t 1 := (ht θ hpos hθ1).2 (by
    change _ ∈ S
    rw [← hcomb]; exact hS h0 h1 (by linarith) hθ (by ring))
  have h3 : C (s₀ + θ • v + t θ • (1 : L → ℝ)) ≤ C ((1 - θ) • s₀ + θ • s1) := by
    rw [hcomb]
    refine hmono fun l => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  have h4 : ∀ r : ℝ, C s1 ≤ (r : EReal) → C (s₀ + θ • v + t θ • (1 : L → ℝ)) ≤
      (((1 - θ) * C₀ + θ * r : ℝ) : EReal) := fun r hr =>
    h3.trans (hconv (x := (s₀, C₀)) hC.le (y := (s1, r)) hr (by linarith) hθ (by ring))
  rw [hC]
  induction hc : C s1 with
  | top => simp [EReal.coe_mul_bot_of_pos hpos]
  | bot =>
    have h5 : C (s₀ + θ • v + t θ • (1 : L → ℝ)) = ⊥ := by
      refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
      have h6 := h4 ((y - 1 - (1 - θ) * C₀) / θ) (by rw [hc]; exact bot_le)
      have h7 : (1 - θ) * C₀ + θ * ((y - 1 - (1 - θ) * C₀) / θ) = y - 1 := by field_simp; ring
      rw [h7] at h6
      exact h6.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    rw [h5]; simp
  | coe r =>
    have h5 := h4 r hc.le
    rw [← EReal.coe_sub, ← EReal.coe_mul]
    induction hx : C (s₀ + θ • v + t θ • (1 : L → ℝ)) with
    | top => rw [hx] at h5; exact absurd h5 (not_le.2 (EReal.coe_lt_top _))
    | bot => simp
    | coe x =>
      rw [hx, EReal.coe_le_coe_iff] at h5
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- The quadratic model `Q_M` of Proposition `prop:move`. -/
noncomputable def Q (g s₀ : L → ℝ) (M : Matrix L L ℝ) (s : L → ℝ) : ℝ :=
  g ⬝ᵥ (s₀ - s) - 1 / 2 * ((s - s₀) ⬝ᵥ (M.mulVec (s - s₀)))

/-- **Proposition `prop:move`.** The supremum on the right may be `+∞`. That `M₁` and `M₂` are symmetric,
that `g` are prices and that `s₀ ∈ S` is not used. -/
theorem move_bounds {C : (L → ℝ) → EReal} {S : Set (L → ℝ)} {g s₀ s₂ : L → ℝ}
    {M₁ M₂ : Matrix L L ℝ} {C₀ : ℝ} (hC : C s₀ = C₀) {m : EReal} (hm : IsLeast (C '' S) m)
    (h1 : ∀ s ∈ S, C s₀ - (Q g s₀ M₁ s : EReal) ≤ C s) (hs₂ : s₂ ∈ S)
    (hmax : IsMaxOn (Q g s₀ M₂) S s₂) (h2 : C s₂ ≤ C s₀ - (Q g s₀ M₂ s₂ : EReal)) :
    IsGreatest (Q g s₀ M₂ '' S) (Q g s₀ M₂ s₂) ∧ (Q g s₀ M₂ s₂ : EReal) ≤ C s₀ - m ∧
      C s₀ - m ≤ ⨆ s ∈ S, (Q g s₀ M₁ s : EReal) := by
  refine ⟨⟨⟨s₂, hs₂, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩, ?_, ?_⟩
  · have h3 := (hm.2 ⟨s₂, hs₂, rfl⟩).trans h2
    rw [hC, ← EReal.coe_sub] at h3
    rw [hC]
    induction m with
    | bot => simp
    | top => exact absurd h3 (not_le.2 (EReal.coe_lt_top _))
    | coe x =>
      rw [EReal.coe_le_coe_iff] at h3
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  · obtain ⟨⟨s, hs, rfl⟩, -⟩ := hm
    refine le_trans ?_ (le_iSup₂ (f := fun s (_ : s ∈ S) => (Q g s₀ M₁ s : EReal)) s hs)
    have h3 := h1 s hs
    rw [hC, ← EReal.coe_sub] at h3
    rw [hC]
    exact sub_le_of_le h3

end SL.Loss

/-- **Theorem `thm:drift` (b) for the optimal value of the linear program.** Nothing is assumed about
`C` except that it is finite at `s₀`, as it is at a decision of one size (`Prob.robust_slack`). -/
theorem SL.Prob.partial_move_lp {n : ℕ} {J L : Type*} {P : SL.Prob n J L}
    {c : EuclideanSpace ℝ (Fin n)} {S : Set (L → ℝ)} (hS : Convex ℝ S) {s₀ v : L → ℝ} (h0 : s₀ ∈ S)
    {C₀ : ℝ} (hC : P.cost c s₀ = C₀) {t : ℝ → ℝ}
    (ht : ∀ θ, 0 < θ → θ ≤ 1 → IsLeast {r : ℝ | s₀ + θ • v + r • (1 : L → ℝ) ∈ S} (t θ))
    (ht0 : t 0 = 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (θ : EReal) * (P.cost c s₀ - P.cost c (s₀ + (1 : ℝ) • v + t 1 • (1 : L → ℝ))) ≤
      P.cost c s₀ - P.cost c (s₀ + θ • v + t θ • (1 : L → ℝ)) :=
  SL.Loss.drift_partial SL.Prob.cost_mono SL.Prob.convex_epi hS h0 hC ht ht0 hθ hθ1

#print axioms SL.Loss.contexts_average
#print axioms SL.Loss.contexts_every
#print axioms SL.Loss.drift_saving
#print axioms SL.Loss.drift_partial
#print axioms SL.Loss.move_bounds
#print axioms SL.Prob.partial_move_lp
