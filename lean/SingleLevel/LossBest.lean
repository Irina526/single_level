import SingleLevel.Loss
import SingleLevel.Theorem2

/-! Theorem 10(d) (`thm:cost`), when one size is best, in both directions and for any vector of prices,
and the facts about the optimal value of the linear program that Section 4.1 uses. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL.Loss

variable {L : Type*} [Fintype L] {T : L → ℝ → ℝ} {s₀ : L → ℝ} {C : (L → ℝ) → EReal}
  {I : L → Set ℝ}

lemma convex_tangent_on {D : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ D f) {x y : ℝ} (hx : x ∈ D)
    (hy : y ∈ D) (hd : DifferentiableAt ℝ f x) : f x + deriv f x * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hf.deriv_le_slope hx hy h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · rw [h]; simp
  · have := hf.slope_le_deriv hy hx h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

lemma hasDerivAt_R_line (h : Tails T s₀) (v : L → ℝ) :
    HasDerivAt (fun t : ℝ => R T (s₀ + t • v)) (∑ l, deriv (T l) (s₀ l) * v l) 0 := by
  have h1 : ∀ l ∈ univ, HasDerivAt (fun t : ℝ => T l ((s₀ + t • v) l)) (deriv (T l) (s₀ l) * v l) 0 :=
    fun l _ => by
    have h2 : HasDerivAt (fun t : ℝ => s₀ l + t * v l) (v l) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (s₀ l)
    have h3 : HasDerivAt (T l) (deriv (T l) (s₀ l)) (s₀ l + 0 * v l) := by
      simpa using (h.diff l).hasDerivAt
    exact h3.comp (0 : ℝ) h2
  exact HasDerivAt.fun_sum h1

/-- **Theorem 10(d) (`thm:cost`), when one size is best.** `C` is any extended real-valued function with
a convex epigraph that is finite near `s₀`, as the optimal value of a linear program is
(`Prob.convex_epi`). Each `T_l` is convex on `I_l` and `s₀_l` is interior to `I_l`. Then no protection
vector in the intervals with total risk at most `P` is cheaper than `s₀` if and only if some vector of
prices at `s₀` is zero or has `q = π`. -/
theorem one_size_best_iff_price [Nonempty L] (h : Tails T s₀)
    (hepi : Convex ℝ {p : (L → ℝ) × ℝ | C p.1 ≤ (p.2 : EReal)}) {C₀ : ℝ} (hC : C s₀ = C₀)
    (hfin : ∀ᶠ s in 𝓝 s₀, C s ≠ ⊤ ∧ C s ≠ ⊥) (hint : ∀ l, s₀ l ∈ interior (I l))
    (hconv : ∀ l, ConvexOn ℝ (I l) (T l)) :
    (∀ s : L → ℝ, (∀ l, s l ∈ I l) → R T s ≤ R T s₀ → C s₀ ≤ C s) ↔
      ∃ g, IsPrice C s₀ g ∧ (g = 0 ∨ q T s₀ g = risk T s₀) := by
  have hPpos : 0 < R T s₀ := Finset.sum_pos (fun l _ => h.pos l) univ_nonempty
  -- `a_l = λ_l p_l = -T_l'(s₀_l)`
  let a : L → ℝ := fun l => -deriv (T l) (s₀ l)
  have ha : ∀ l, 0 < a l := fun l => neg_pos.2 (h.neg l)
  have hlp : ∀ l, a l / lam T s₀ l = T l (s₀ l) := fun l => by
    have h1 := (h.pos l).ne'
    have h2 : deriv (T l) (s₀ l) ≠ 0 := (h.neg l).ne
    simp only [a, lam]; field_simp
  constructor
  · intro hbest
    -- the convex set of pairs (change of the cost, minus the first-order change of the risk)
    let S : Set (ℝ × ℝ) := (fun p : (L → ℝ) × ℝ => (p.2 - C₀, -∑ l, a l * (p.1 l - s₀ l))) ''
      {p | C p.1 ≤ (p.2 : EReal)}
    have hS : Convex ℝ S := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ α β hα hβ hab
      refine ⟨α • x + β • y, hepi hx hy hα hβ hab, ?_⟩
      ext
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination C₀ * hab
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          Pi.add_apply, Pi.smul_apply]
        rw [mul_neg, mul_neg, ← neg_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        linear_combination (a l * s₀ l) * hab
    -- a pair that lowers the risk to first order cannot lower the cost
    have hno : ∀ p ∈ S, p.2 < 0 → 0 ≤ p.1 := by
      rintro _ ⟨⟨s, r⟩, hsr, rfl⟩ hneg
      simp only at hneg ⊢
      by_contra hr
      push Not at hr
      set v : L → ℝ := s - s₀ with hv
      have hd : ∑ l, deriv (T l) (s₀ l) * v l < 0 := by
        have : ∑ l, deriv (T l) (s₀ l) * v l = -∑ l, a l * (s l - s₀ l) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun l _ => by simp only [a, hv, Pi.sub_apply]; ring
        rw [this]; exact hneg
      have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, R T (s₀ + t • v) ≤ R T s₀ := by
        have hs := (hasDerivAt_R_line h v).tendsto_slope_zero_right
        filter_upwards [hs.eventually (eventually_lt_nhds hd), self_mem_nhdsWithin] with t h1 h2
        have h2 : 0 < t := h2
        simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at h1
        by_contra h3
        push Not at h3
        linarith [mul_pos (inv_pos.2 h2) (sub_pos.2 h3)]
      have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, (s₀ + t • v) l ∈ I l := eventually_all.2 fun l => by
        have hc : Tendsto (fun t : ℝ => (s₀ + t • v) l) (𝓝[>] 0) (𝓝 (s₀ l)) := by
          have : Continuous fun t : ℝ => (s₀ + t • v) l := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact hc.eventually (mem_interior_iff_mem_nhds.1 (hint l))
      obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((e1.and e2).and
        (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
      have h3 := hbest _ h2 h1
      have h4 : ((1 - t) • (s₀, C₀) + t • (s, r) : (L → ℝ) × ℝ) ∈
          {p : (L → ℝ) × ℝ | C p.1 ≤ (p.2 : EReal)} :=
        hepi (by simp [hC]) hsr (by linarith [ht.2]) ht.1.le (by ring)
      have h5 : ((1 - t) • (s₀, C₀) + t • (s, r) : (L → ℝ) × ℝ) =
          (s₀ + t • v, (1 - t) * C₀ + t * r) := by
        ext <;> simp [hv]; ring
      rw [h5] at h4
      have h6 := h3.trans h4
      rw [hC, EReal.coe_le_coe_iff] at h6
      linarith [mul_neg_of_pos_of_neg ht.1 hr]
    -- a point with finite cost and a lower risk
    obtain ⟨τ, hτ, r, hr⟩ : ∃ τ : ℝ, 0 < τ ∧ ∃ r : ℝ, C (s₀ + τ • 1) ≤ (r : EReal) := by
      have hc : Tendsto (fun t : ℝ => s₀ + t • (1 : L → ℝ)) (𝓝[>] 0) (𝓝 s₀) := by
        have : Continuous fun t : ℝ => s₀ + t • (1 : L → ℝ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨τ, h1, h2⟩ := ((hc.eventually hfin).and self_mem_nhdsWithin).exists
      exact ⟨τ, h2, (C (s₀ + τ • 1)).toReal, (EReal.coe_toReal h1.1 h1.2).ge⟩
    obtain ⟨κ, hκ, hall⟩ := SL.Mult.one_multiplier hS hno (p₀ := _) ⟨(s₀ + τ • 1, r), hr, rfl⟩ (by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        add_sub_cancel_left, neg_lt_zero]
      exact Finset.sum_pos (fun l _ => mul_pos (ha l) hτ) univ_nonempty)
    -- the prices `κ a`
    refine ⟨fun l => κ * a l, ⟨fun l => mul_nonneg hκ (ha l).le, fun s => ?_⟩, ?_⟩
    · have hsum : ∑ l, κ * a l * (s l - s₀ l) = κ * ∑ l, a l * (s l - s₀ l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      have hlow : ∀ r : ℝ, C s ≤ r → C₀ + κ * ∑ l, a l * (s l - s₀ l) ≤ r := fun r hr => by
        have := hall _ ⟨(s, r), hr, rfl⟩
        simp only at this
        linarith
      rw [hC, hsum, ← EReal.coe_add]
      induction hCs : C s with
      | bot =>
        have := hlow (C₀ + κ * ∑ l, a l * (s l - s₀ l) - 1) (by rw [hCs]; exact bot_le)
        linarith
      | top => exact le_top
      | coe x => exact EReal.coe_le_coe_iff.2 (hlow x hCs.le)
    · rcases hκ.eq_or_lt with h0 | h0
      · left; funext l; simp [← h0]
      · right
        have h1 : ∀ l, κ * a l / lam T s₀ l = κ * T l (s₀ l) := fun l => by
          rw [mul_div_assoc, hlp]
        funext l
        rw [q, W, risk, Finset.sum_congr rfl fun l _ => h1 l, h1 l, ← Finset.mul_sum,
          mul_div_mul_left _ _ h0.ne']
        rfl
  · rintro ⟨g, hg, hshare⟩ s hs hR
    have key : 0 ≤ ∑ l, g l * (s l - s₀ l) := by
      rcases hshare with rfl | hq
      · simp
      have htan : ∀ l, T l (s₀ l) - a l * (s l - s₀ l) ≤ T l (s l) := fun l => by
        have h1 := convex_tangent_on (hconv l) (interior_subset (hint l)) (hs l) (h.diff l)
        simp only [a]; linarith
      have hW0 : W T s₀ g ≠ 0 := fun h0 => by
        obtain ⟨l⟩ := ‹Nonempty L›
        have h1 := congrFun hq l
        rw [q, h0, div_zero, risk] at h1
        exact (div_pos (h.pos l) hPpos).ne h1
      have hW : 0 < W T s₀ g := lt_of_le_of_ne
        (Finset.sum_nonneg fun l _ => div_nonneg (hg.1 l) (h.lam_pos l).le) (Ne.symm hW0)
      have h2 : ∀ l, g l = W T s₀ g / R T s₀ * a l := fun l => by
        have h1 := congrFun hq l
        rw [q, risk, ← hlp l, div_eq_div_iff hW0 hPpos.ne'] at h1
        have h3 := (h.lam_pos l).ne'
        field_simp at h1 ⊢
        linarith
      have h3 : ∑ l, g l * (s l - s₀ l) = W T s₀ g / R T s₀ * ∑ l, a l * (s l - s₀ l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [h2 l]; ring
      rw [h3]
      refine mul_nonneg (div_pos hW hPpos).le ?_
      have h4 := (Finset.sum_le_sum fun l (_ : l ∈ univ) => htan l).trans hR
      rw [Finset.sum_sub_distrib] at h4
      have : ∑ l, T l (s₀ l) = R T s₀ := rfl
      linarith
    refine le_trans ?_ (hg.2 s)
    rw [hC, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

/-- **After Theorem 10.** If the prices `g > 0` are fixed near `s₀` and the tails are convex, one size is
best exactly when `q = π`. The prices are then the only ones at `s₀`. -/
theorem one_size_best_iff_fixed [Nonempty L] (h : Tails T s₀) {g : L → ℝ}
    (hepi : Convex ℝ {p : (L → ℝ) × ℝ | C p.1 ≤ (p.2 : EReal)}) {C₀ : ℝ} (hC : C s₀ = C₀)
    (hp : IsPrice C s₀ g) (hg : ∀ l, 0 < g l) (hfix : ∀ᶠ s in 𝓝 s₀, Fixed C s₀ g s)
    (hint : ∀ l, s₀ l ∈ interior (I l)) (hconv : ∀ l, ConvexOn ℝ (I l) (T l)) :
    (∀ s : L → ℝ, (∀ l, s l ∈ I l) → R T s ≤ R T s₀ → C s₀ ≤ C s) ↔
      q T s₀ g = risk T s₀ := by
  classical
  have huniq : ∀ g', IsPrice C s₀ g' → g' = g := fun g' hg' => by
    funext l
    have key : ∀ x : ℝ, ∃ t : ℝ, 0 < t ∧ g' l * (t * x) ≤ g l * (t * x) := fun x => by
      have hc : Tendsto (fun t : ℝ => s₀ + t • (Pi.single l x : L → ℝ)) (𝓝[>] 0) (𝓝 s₀) := by
        have : Continuous fun t : ℝ => s₀ + t • (Pi.single l x : L → ℝ) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, h1, h2⟩ := ((hc.eventually hfix).and self_mem_nhdsWithin).exists
      have hs : ∀ g : L → ℝ, ∑ k, g k * ((s₀ + t • (Pi.single l x : L → ℝ)) k - s₀ k) =
          g l * (t * x) := fun g => by simp [Pi.single_apply]
      have h3 := hg'.2 (s₀ + t • (Pi.single l x : L → ℝ))
      rw [h1, hs, hs, hC, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3
      exact ⟨t, h2, by linarith⟩
    obtain ⟨t, h1, h2⟩ := key 1
    obtain ⟨t', h1', h2'⟩ := key (-1)
    refine le_antisymm ?_ ?_
    · exact le_of_mul_le_mul_right (by simpa using h2) h1
    · exact le_of_mul_le_mul_right (by linarith) h1'
  rw [one_size_best_iff_price h hepi hC (hfix.mono fun s hs => by
    rw [hs, hC, ← EReal.coe_add]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩) hint hconv]
  constructor
  · rintro ⟨g', h1, h2⟩
    obtain rfl := huniq g' h1
    refine h2.resolve_left fun h0 => ?_
    obtain ⟨l⟩ := ‹Nonempty L›
    exact (hg l).ne' (congrFun h0 l)
  · exact fun hq => ⟨g, hp, Or.inr hq⟩

end SL.Loss

#print axioms SL.Loss.one_size_best_iff_fixed
#print axioms SL.Loss.one_size_best_iff_price
