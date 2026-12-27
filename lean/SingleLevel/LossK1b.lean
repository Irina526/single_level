import SingleLevel.LossK1

/-! Proposition 30(b) (`prop:k1`), an open set of costs for which one size is optimal although exactly
one uncertain constraint is tight. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Prob
variable {n : ℕ} {J L : Type*} {P : Prob n J L} {μ : Measure (L → ℝ)} {ε : ℝ} [Fintype L]

/-- **Proposition 30(b) (`prop:k1`).** `(ρ, z₀)` is calibrated for some cost, `ρ > ρ_min`, the joint
violation of `z₀` is `ε`, the only tight uncertain constraint is `l₁`, there are `n - 1` tight certain
constraints, and the `n` normals are linearly independent. `w` is the direction with `a_1ᵀ w = -σ_1`
and `H_jᵀ w = 0` on the tight set, and `∇V(z₀)ᵀ w ≠ 0`. Then there is a nonempty open set of costs for
which `(ρ, z₀)` is calibrated and `z₀` is not strictly suboptimal. -/
theorem k1_open [Finite J] (hμ : NiceLaw μ) (hε : ε < 1) {r₀ ρ : ℝ} {c z₀ : V n}
    (hcal : P.Calibrated (P.Target μ ε) r₀ c ρ z₀) (hρ : r₀ < ρ) (hV : P.viol μ z₀ = ε) {l₁ : L}
    (htight : P.tightLimits ρ z₀ = {l₁}) (hcard : (P.tightCertain z₀).ncard + 1 = n)
    (hind : LinearIndependent ℝ fun o : Option (P.tightCertain z₀) => o.elim (P.a l₁) fun j => P.d j)
    {w : V n} (hw1 : ⟪P.a l₁, w⟫_ℝ = -P.σ l₁) (hwj : ∀ j ∈ P.tightCertain z₀, ⟪P.d j, w⟫_ℝ = 0)
    (hvw : ⟪gradient (P.viol μ) z₀, w⟫_ℝ ≠ 0) :
    ∃ O : Set (V n), IsOpen O ∧ O.Nonempty ∧
      ∀ c' ∈ O, P.Calibrated (P.Target μ ε) r₀ c' ρ z₀ ∧ ¬ P.Beaten μ ε c' z₀ := by
  classical
  have : Fintype (P.tightCertain z₀) := Fintype.ofFinite _
  obtain ⟨-, hsol, hzF, hmin⟩ := hcal
  set v := gradient (P.viol μ) z₀ with hv
  have hf := P.feas_iff.1 hsol.1
  have hσ := P.σ_pos l₁
  have ha₁ : ⟪P.a l₁, z₀⟫_ℝ = P.b l₁ - ρ * P.σ l₁ := by
    have : l₁ ∈ P.tightLimits ρ z₀ := by rw [htight]; rfl
    exact this
  -- the derivative of the violation along `w` is negative
  have hneg : ⟪v, w⟫_ℝ < 0 := by
    refine lt_of_le_of_ne ?_ hvw
    have hrow : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : J ⊕ L,
        ⟪P.row i, z₀ + t • -w⟫_ℝ ≤ P.rhs (fun _ => ρ - t) i := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i ∈ tightSet P.row (P.rhs fun _ => ρ) z₀
      · filter_upwards with t
        rcases i with j | l
        · have h1 : ⟪P.d j, z₀⟫_ℝ = P.δ j := hi
          change ⟪P.d j, z₀ + t • -w⟫_ℝ ≤ P.δ j
          rw [inner_add_right, inner_smul_right, inner_neg_right, hwj j hi, h1]; simp
        · have h1 : l ∈ P.tightLimits ρ z₀ := hi
          rw [htight] at h1
          obtain rfl : l = l₁ := h1
          change ⟪P.a l, z₀ + t • -w⟫_ℝ ≤ P.b l - (ρ - t) * P.σ l
          rw [inner_add_right, inner_smul_right, inner_neg_right, hw1, ha₁]; linarith
      · have hlt : ⟪P.row i, z₀⟫_ℝ < P.rhs (fun _ => ρ) i := lt_of_le_of_ne (hsol.1 i) hi
        have hc1 : Continuous fun t : ℝ => P.rhs (fun _ => ρ - t) i - ⟪P.row i, z₀ + t • -w⟫_ℝ := by
          rcases i with j | l
          · change Continuous fun t : ℝ => P.δ j - ⟪P.d j, z₀ + t • -w⟫_ℝ
            fun_prop
          · change Continuous fun t : ℝ => P.b l - (ρ - t) * P.σ l - ⟪P.a l, z₀ + t • -w⟫_ℝ
            fun_prop
        have h0 : 0 < P.rhs (fun _ => ρ - 0) i - ⟪P.row i, z₀ + (0 : ℝ) • -w⟫_ℝ := by
          simpa using hlt
        filter_upwards [((hc1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
          (eventually_gt_nhds h0)] with t ht
        linarith
    have hder := (hasDerivAt_line (viol_diff (P := P) hμ z₀) (-w)).tendsto_slope_zero_right
    rw [← inner_gradient_left, inner_neg_right] at hder
    have : 0 ≤ -⟪v, w⟫_ℝ := by
      refine ge_of_tendsto hder ?_
      filter_upwards [hrow, Ioc_mem_nhdsGT (sub_pos.2 hρ)] with t h1 ht
      have h2 : P.Robust (fun _ => ρ - t) c (z₀ + t • -w) := hsol.transfer h1 fun i hi => by
        rcases i with j | l
        · have h3 : ⟪P.d j, z₀⟫_ℝ = P.δ j := hi
          change ⟪P.d j, z₀ + t • -w⟫_ℝ = P.δ j
          rw [inner_add_right, inner_smul_right, inner_neg_right, hwj j hi, h3]; simp
        · have h3 : l ∈ P.tightLimits ρ z₀ := hi
          rw [htight] at h3
          obtain rfl : l = l₁ := h3
          change ⟪P.a l, z₀ + t • -w⟫_ℝ = P.b l - (ρ - t) * P.σ l
          rw [inner_add_right, inner_smul_right, inner_neg_right, hw1, ha₁]; ring
      have h3 : ε < P.viol μ (z₀ + t • -w) := by
        by_contra hn
        have := hmin (ρ - t) (by linarith [ht.2]) ⟨_, h2, mem_target_viol.2 (not_lt.1 hn)⟩
        linarith [ht.1]
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, hV]
      exact mul_nonneg (inv_pos.2 ht.1).le (by linarith)
    linarith
  -- coordinates in the basis `a_1, H_j`
  let B : Module.Basis (Option (P.tightCertain z₀)) ℝ (V n) :=
    basisOfLinearIndependentOfCardEqFinrank hind (by
      rw [Fintype.card_option, finrank_euclideanSpace_fin, ← Nat.card_eq_fintype_card]
      exact hcard)
  have hB0 : B none = P.a l₁ := by simp [B]
  have hBj : ∀ j, B (some j) = P.d j := fun j => by simp [B]
  have hrep : ∀ u : V n, u = B.repr u none • P.a l₁ + ∑ j, B.repr u (some j) • P.d j := fun u => by
    conv_lhs => rw [← B.sum_repr u, Fintype.sum_option, hB0]
    simp only [hBj]
  set β := B.repr v none with hβ
  set γ : P.tightCertain z₀ → ℝ := fun j => B.repr v (some j) with hγ
  have hin : ∀ u x : V n, ⟪u, x⟫_ℝ =
      B.repr u none * ⟪P.a l₁, x⟫_ℝ + ∑ j, B.repr u (some j) * ⟪P.d j, x⟫_ℝ := fun u x => by
    conv_lhs => rw [hrep u]
    rw [inner_add_left, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
  have hβpos : 0 < β := by
    have h1 := hin v w
    rw [hw1, Finset.sum_eq_zero fun j _ => by rw [hwj j j.2, mul_zero]] at h1
    rw [h1] at hneg
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) hσ.le]
  -- the open set of costs
  let O : Set (V n) := {c' | 0 < B.repr (-c') none ∧ ∀ j, 0 < B.repr (-c') (some j) ∧
    0 < β * B.repr (-c') (some j) - B.repr (-c') none * γ j}
  have hcoord : ∀ o, Continuous fun c' : V n => B.repr (-c') o := fun o =>
    ((B.coord o).continuous_of_finiteDimensional).comp continuous_neg
  refine ⟨O, ?_, ?_, ?_⟩
  · have hO : O = {c' | 0 < B.repr (-c') none} ∩ ⋂ j, ({c' | 0 < B.repr (-c') (some j)} ∩
        {c' | 0 < β * B.repr (-c') (some j) - B.repr (-c') none * γ j}) := by
      ext c'; simp [O]
    rw [hO]
    refine (isOpen_lt continuous_const (hcoord _)).inter (isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (hcoord _)).inter (isOpen_lt continuous_const ?_))
    exact (continuous_const.mul (hcoord _)).sub ((hcoord _).mul continuous_const)
  · set M : ℝ := 1 + ∑ j, |γ j| with hM
    have hM0 : 0 < M := by positivity
    have hMj : ∀ j, 0 < γ j + M := fun j => by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (γ j)) (Finset.mem_univ j)
      linarith [neg_abs_le (γ j)]
    refine ⟨-(v + M • ∑ j, B (some j)), ?_⟩
    have h1 : B.repr (- -(v + M • ∑ j, B (some j))) none = β := by simp [hβ]
    have h2 : ∀ j, B.repr (- -(v + M • ∑ j, B (some j))) (some j) = γ j + M := fun j => by
      simp [hγ, Finsupp.single_apply]
    refine ⟨by rw [h1]; exact hβpos, fun j => ⟨by rw [h2]; exact hMj j, ?_⟩⟩
    rw [h1, h2]
    nlinarith [mul_pos hβpos hM0]
  · rintro c' ⟨hx0, hxj⟩
    set x0 := B.repr (-c') none with hx0'
    -- the two representations of the cost
    have hrep2 : ∀ u : V n, β * ⟪c', u⟫_ℝ = -(x0 * ⟪v, u⟫_ℝ) -
        ∑ j, (β * B.repr (-c') (some j) - x0 * γ j) * ⟪P.d j, u⟫_ℝ := fun u => by
      have h1 := hin (-c') u
      rw [inner_neg_left] at h1
      have h2 := hin v u
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [h2, show ⟪c', u⟫_ℝ = -(-⟪c', u⟫_ℝ) by ring, h1]
      ring
    have hdu : ∀ z, P.InZ z → ∀ j : P.tightCertain z₀, ⟪P.d j, z - z₀⟫_ℝ ≤ 0 := fun z hz j => by
      have h3 : ⟪P.d j, z₀⟫_ℝ = P.δ j := j.2
      rw [inner_sub_right, h3]; linarith [hz j]
    -- first, `z₀` is the unique cheapest decision that meets the target
    have hfirst : ∀ z, P.InZ z → z ∈ P.Target μ ε →
        ⟪c', z₀⟫_ℝ ≤ ⟪c', z⟫_ℝ ∧ (⟪c', z⟫_ℝ ≤ ⟪c', z₀⟫_ℝ → z = z₀) := fun z hz hzt => by
      have h1 := inner_viol_nonpos hμ hε hV hzt
      have h2 := hdu z hz
      have h3 := hrep2 (z - z₀)
      have h4 : 0 ≤ -(x0 * ⟪v, z - z₀⟫_ℝ) :=
        neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hx0.le h1)
      have h5 : ∀ j ∈ Finset.univ, (β * B.repr (-c') (some j) - x0 * γ j) * ⟪P.d j, z - z₀⟫_ℝ ≤ 0 :=
        fun j _ => mul_nonpos_of_nonneg_of_nonpos (hxj j).2.le (h2 j)
      have h6 := Finset.sum_nonpos h5
      have h7 : 0 ≤ β * ⟪c', z - z₀⟫_ℝ := by rw [h3]; linarith
      have h8 := nonneg_of_mul_nonneg_right h7 hβpos
      rw [inner_sub_right] at h8
      refine ⟨by linarith, fun hle => ?_⟩
      have h9 : ⟪c', z - z₀⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
      rw [h9, mul_zero] at h3
      have g1 : ⟪v, z - z₀⟫_ℝ = 0 := by
        have : x0 * ⟪v, z - z₀⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hx0.ne'
      have g2 : ∀ j : P.tightCertain z₀, ⟪P.d j, z - z₀⟫_ℝ = 0 := fun j => by
        have h10 := (Finset.sum_eq_zero_iff_of_nonpos h5).1 (by linarith) j (Finset.mem_univ j)
        exact (mul_eq_zero.1 h10).resolve_left (hxj j).2.ne'
      have g3 : ⟪P.a l₁, z - z₀⟫_ℝ = 0 := by
        have h11 := hin v (z - z₀)
        rw [g1, Finset.sum_eq_zero fun j _ => by rw [g2 j, mul_zero], add_zero] at h11
        exact (mul_eq_zero.1 h11.symm).resolve_left hβpos.ne'
      have g4 : ⟪z - z₀, z - z₀⟫_ℝ = 0 := by
        rw [hin (z - z₀) (z - z₀), g3, Finset.sum_eq_zero fun j _ => by rw [g2 j, mul_zero]]
        ring
      exact sub_eq_zero.1 (inner_self_eq_zero.1 g4)
    refine ⟨⟨hρ.le, ⟨hsol.1, fun z hz => ?_⟩, hzF, fun ρ' hρ' ⟨z', hz', hz't⟩ => ?_⟩, ?_⟩
    · -- `z₀` solves the robust problem for the new cost
      have h1 := hin (-c') (z - z₀)
      have h2 : ⟪P.a l₁, z - z₀⟫_ℝ ≤ 0 := by
        have h3 : ⟪P.a l₁, z⟫_ℝ ≤ P.b l₁ - ρ * P.σ l₁ := hz (Sum.inr l₁)
        rw [inner_sub_right, ha₁]; linarith
      have h3 : ∑ j, B.repr (-c') (some j) * ⟪P.d j, z - z₀⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hxj j).1.le
          (hdu z (P.feas_iff.1 hz).1 j)
      have h4 := mul_nonpos_of_nonneg_of_nonpos hx0.le h2
      rw [inner_neg_left, inner_sub_right] at h1
      linarith
    · -- no smaller size meets the target
      by_contra hlt
      push Not at hlt
      have h1 : Feas P.row (P.rhs fun _ => ρ') z₀ :=
        P.feas_iff.2 ⟨hf.1, fun l => hlt.le.trans (hf.2 l)⟩
      have h2 : z' = z₀ := (hfirst z' (P.feas_iff.1 hz'.1).1 hz't).2 (hz'.2 z₀ h1)
      subst h2
      have h3 : 0 ≤ ⟪c', -w⟫_ℝ := by
        refine IsSol.inner_nonneg hz' fun i hi => ?_
        rcases i with j | l
        · change ⟪P.d j, -w⟫_ℝ ≤ 0
          rw [inner_neg_right, hwj j hi, neg_zero]
        · have h4 : ⟪P.a l, z'⟫_ℝ = P.b l - ρ' * P.σ l := hi
          have h5 := hf.2 l
          rw [slack, le_div_iff₀ (P.σ_pos l)] at h5
          have := mul_lt_mul_of_pos_right hlt (P.σ_pos l)
          linarith
      have h4 := hin (-c') w
      rw [hw1, Finset.sum_eq_zero fun j _ => by rw [hwj j j.2, mul_zero], inner_neg_left] at h4
      rw [inner_neg_right] at h3
      linarith [mul_pos hx0 hσ]
    · -- not strictly suboptimal
      rintro ⟨s, ⟨z', hz'⟩, hall⟩
      obtain ⟨h1, h2⟩ := hall z' hz'
      exact absurd (hfirst z' (P.feas_iff.1 hz'.1).1 h1).1 (not_le.2 h2)

end Prob
end SL

#print axioms SL.Prob.k1_open
