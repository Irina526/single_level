import SingleLevel.LossLP
import SingleLevel.MultiplyReduction

/-! Proposition 5 (`prop:one`), and checks that the conditions of Section 4 can be satisfied: normal
tails, exponential tails, and a linear program with fixed prices. -/

open scoped InnerProductSpace
open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- **Proposition 5 (`prop:one`).** One uncertain constraint `aᵀz + σ(z) ξ ≤ b` with a spread
`σ(z) > 0` that may depend on the decision. `T` is the tail of `ξ`, strictly decreasing, and
`T(ρ_ε) = ε`. Then the violation is at most `ε` if and only if `aᵀz + ρ_ε σ(z) ≤ b`. The continuity of
`T`, which the paper assumes, is not needed once `ρ_ε` is given. -/
theorem one_constraint {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ}
    {T : ℝ → ℝ} (hT : ∀ x, T x = μ.real {ω | x < ξ ω}) (hanti : StrictAnti T) {ρ ε : ℝ}
    (hρ : T ρ = ε) (a : V n) (b : ℝ) {σ : (V n) → ℝ} {z : V n} (hσ : 0 < σ z) :
    μ.real {ω | b < ⟪a, z⟫_ℝ + σ z * ξ ω} ≤ ε ↔ ⟪a, z⟫_ℝ + ρ * σ z ≤ b := by
  have h1 : {ω | b < ⟪a, z⟫_ℝ + σ z * ξ ω} = {ω | (b - ⟪a, z⟫_ℝ) / σ z < ξ ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ hσ]
    constructor <;> intro h <;> linarith
  rw [h1, ← hT, ← hρ, hanti.le_iff_ge, le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- **Proposition 5, the consequence.** `Z` is any set and `f` any cost function. The decisions of `Z`
that are robust for the size `ρ_ε` are those of the chance-constrained problem, so a cheapest robust
decision is not more expensive than any decision that meets the target. -/
theorem one_constraint_opt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ}
    {T : ℝ → ℝ} (hT : ∀ x, T x = μ.real {ω | x < ξ ω}) (hanti : StrictAnti T) {ρ ε : ℝ}
    (hρ : T ρ = ε) (a : V n) (b : ℝ) {σ : (V n) → ℝ} {Z : Set (V n)} (hσ : ∀ z ∈ Z, 0 < σ z)
    (f : (V n) → ℝ) :
    {z | z ∈ Z ∧ ⟪a, z⟫_ℝ + ρ * σ z ≤ b} =
        {z | z ∈ Z ∧ μ.real {ω | b < ⟪a, z⟫_ℝ + σ z * ξ ω} ≤ ε} ∧
      ∀ z₀, z₀ ∈ Z → ⟪a, z₀⟫_ℝ + ρ * σ z₀ ≤ b →
        (∀ z ∈ Z, ⟪a, z⟫_ℝ + ρ * σ z ≤ b → f z₀ ≤ f z) →
        ∀ z ∈ Z, μ.real {ω | b < ⟪a, z⟫_ℝ + σ z * ξ ω} ≤ ε → f z₀ ≤ f z := by
  refine ⟨?_, fun z₀ _ _ hopt z hz h =>
    hopt z hz ((one_constraint hT hanti hρ a b (hσ z hz)).1 h)⟩
  ext z
  constructor
  · rintro ⟨hz, h⟩; exact ⟨hz, (one_constraint hT hanti hρ a b (hσ z hz)).2 h⟩
  · rintro ⟨hz, h⟩; exact ⟨hz, (one_constraint hT hanti hρ a b (hσ z hz)).1 h⟩

/-- **Proposition 5 for elliptical coefficients, also where the spread vanishes.** The constraint is
`(ā + A u)ᵀ z ≤ b`. For `0 ≤ ε < 1` the condition `σ(z) > 0` is not needed. -/
theorem one_constraint_elliptical {n m : ℕ} {J L : Type*} (P : Ell n m J L) {μ : Measure (V m)}
    [IsProbabilityMeasure μ] {T : ℝ → ℝ} (hT : Mult.IsTail μ T) (hanti : StrictAnti T) {ρ ε : ℝ}
    (hρ : T ρ = ε) (h0 : 0 ≤ ε) (h1 : ε < 1) (b : L → ℝ) (l : L) (z : V n) :
    μ.real {v | b l < ⟪P.a l, z⟫_ℝ + ⟪v, P.B l z⟫_ℝ} ≤ ε ↔
      ⟪P.a l, z⟫_ℝ + ρ * P.spread l z ≤ b l := by
  rw [Mult.prob_fail P hT]
  rcases (Mult.spread_nn P l z).eq_or_lt with h | h
  · rw [Ell.rowRisk, ite_eq_left h.symm, ← h, mul_zero, add_zero]
    split_ifs with h2
    · exact ⟨fun _ => h2, fun _ => h0⟩
    · exact ⟨fun h3 => absurd h3 (not_le.2 h1), fun h3 => absurd h3 h2⟩
  · rw [Mult.rowRisk_pos_spread P T b h, ← hρ, hanti.le_iff_ge, Mult.le_slack_iff P h]

namespace Loss
variable {L : Type*} [Fintype L]

omit [Fintype L] in
/-- Normal tails satisfy the conditions of Section 4.1 at every `s₀`. -/
lemma tails_normal (s₀ : L → ℝ) : Tails (fun _ => Mult.normalTail) s₀ :=
  ⟨fun _ => Mult.normalTail_pos _, fun _ => (Mult.normalTail_hasDeriv _).differentiableAt, fun _ => by
    rw [(Mult.normalTail_hasDeriv _).deriv]; exact neg_neg_of_pos (phi_pos _)⟩

/-- The normal tail is log-concave, as part (c) of Theorem 10 asks. -/
lemma normalTail_logConcave :
    ConcaveOn ℝ {x | 0 < Mult.normalTail x} fun x => Real.log (Mult.normalTail x) := by
  have h1 : {x | 0 < Mult.normalTail x} = Set.univ :=
    Set.eq_univ_of_forall Mult.normalTail_pos
  have h2 : ∀ x, Mult.normalTail x = Phi (-x) := fun x => by
    have := Mult.ellTail_normal.symm (-x)
    rw [neg_neg] at this
    rw [this, Mult.normalTail]; ring
  rw [h1]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := Phi_logConcave.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  simp only [h2]
  have h3 : a • -x + b • -y = -(a • x + b • y) := by simp only [smul_eq_mul]; ring
  rwa [h3] at this

/-- The tail of the exponential law that is shifted to mean zero and variance one. -/
noncomputable def expT (x : ℝ) : ℝ := if x ≤ -1 then 1 else Real.exp (-(x + 1))

omit [Fintype L] in
/-- It satisfies the conditions at every `s₀ > -1` and is exponential on `[-1, ∞)`. -/
lemma tails_exp {s₀ : L → ℝ} (hs : ∀ l, -1 < s₀ l) :
    Tails (fun _ => expT) s₀ ∧ ExpOn (fun _ => expT) s₀ fun _ => Set.Ici (-1) := by
  have hv : ∀ x, -1 ≤ x → expT x = Real.exp (-(x + 1)) := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · rw [expT, ite_eq_left h.ge, ← h]; simp
    · rw [expT, ite_eq_right (not_le.2 h)]
  have hd : ∀ x, -1 < x → HasDerivAt expT (-Real.exp (-(x + 1))) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(x + 1))) (Real.exp (-(x + 1)) * -1) x :=
      (((hasDerivAt_id x).add_const 1).neg).exp
    rw [mul_neg_one] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy using hv y hy.le
  refine ⟨⟨fun l => ?_, fun l => (hd _ (hs l)).differentiableAt, fun l => ?_⟩, fun l x hx => ?_⟩
  · rw [hv _ (hs l).le]; exact Real.exp_pos _
  · rw [(hd _ (hs l)).deriv]; exact neg_neg_of_pos (Real.exp_pos _)
  · have h1 : lam (fun _ : L => expT) s₀ l = 1 := by
      rw [lam, (hd _ (hs l)).deriv, hv _ (hs l).le, neg_neg]
      exact div_self (Real.exp_pos _).ne'
    change expT x = expT (s₀ l) * _
    rw [h1, hv x hx, hv _ (hs l).le, ← Real.exp_add]
    congr 1; ring

end Loss

/-- **Fixed prices.** If each uncertain constraint `z_l + σ_l ξ_l ≤ b_l` is the only constraint on a
variable of its own, with the cost `-r_l ≤ 0` per unit, the prices `g_l = r_l σ_l` are fixed at every
protection vector (Section 4.1, "This is the case when ..."). -/
theorem fixed_prices {n : ℕ} (P : Prob n Empty (Fin n)) (ha : ∀ l, P.a l = EuclideanSpace.single l 1)
    {r : Fin n → ℝ} (hr : ∀ l, 0 ≤ r l) (s₀ : Fin n → ℝ) :
    let c : V n := WithLp.toLp 2 fun l => -r l
    Loss.IsPrice (P.cost c) s₀ (fun l => r l * P.σ l) ∧
      ∀ s, Loss.Fixed (P.cost c) s₀ (fun l => r l * P.σ l) s := by
  intro c
  have hin : ∀ z : V n, ⟪c, z⟫_ℝ = ∑ l, -r l * z l := fun z => by
    simp [c, PiLp.inner_apply, mul_comm]
  have hrow : ∀ (l : Fin n) (z : V n), ⟪P.a l, z⟫_ℝ = z l := fun l z => by
    rw [ha, EuclideanSpace.inner_single_left]; simp
  have hcost : ∀ s, P.cost c s = ((∑ l, -r l * (P.b l - s l * P.σ l) : ℝ) : EReal) := fun s => by
    have hsol : P.Robust s c (WithLp.toLp 2 fun l => P.b l - s l * P.σ l) := by
      refine ⟨fun i => ?_, fun z hz => ?_⟩
      · rcases i with j | l
        · exact j.elim
        · change ⟪P.a l, _⟫_ℝ ≤ P.b l - s l * P.σ l
          rw [hrow]
      · rw [hin, hin]
        refine Finset.sum_le_sum fun l _ => ?_
        have h1 : ⟪P.a l, z⟫_ℝ ≤ P.b l - s l * P.σ l := hz (Sum.inr l)
        rw [hrow] at h1
        change -r l * (P.b l - s l * P.σ l) ≤ -r l * z l
        nlinarith [hr l]
    rw [Prob.cost_eq hsol, hin]
  have hfix : ∀ s, Loss.Fixed (P.cost c) s₀ (fun l => r l * P.σ l) s := fun s => by
    rw [Loss.Fixed, hcost, hcost, ← EReal.coe_add, EReal.coe_eq_coe_iff, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  exact ⟨⟨fun l => mul_nonneg (hr l) (P.σ_pos l).le, fun s => (hfix s).ge⟩, hfix⟩

end SL

#print axioms SL.one_constraint
#print axioms SL.one_constraint_opt
#print axioms SL.one_constraint_elliptical
#print axioms SL.Loss.tails_normal
#print axioms SL.Loss.normalTail_logConcave
#print axioms SL.Loss.tails_exp
#print axioms SL.fixed_prices
