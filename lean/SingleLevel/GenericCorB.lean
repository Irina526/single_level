import SingleLevel.GenericB
import SingleLevel.GenericCor

/-! Corollary 20 (`cor:generic`), uncertain cost. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L) (B₀ : (V n) →L[ℝ] (V m)) (c : V n)

lemma ext_d_costT (j : J) : ⟪(P.ext B₀ c).d j, costT n⟫_ℝ = 0 := by
  change ⟪pair (P.d j) 0, costT n⟫_ℝ = 0
  rw [inner_pair]; simp [costT]

/-- Raising the guaranteed cost `t` lowers the smooth part of the risk to first order. -/
lemma ext_partGrad_costT {T : ℝ → ℝ} (hT' : ∀ x, deriv T x < 0) {b : L → ℝ} {A : Finset L}
    {x : V (n + 1)} (h0 : 0 < ‖B₀ (prj n x)‖) :
    ⟪(P.ext B₀ c).partGrad (Finset.insertNone A) T
      (fun o => (P.ext B₀ c).slack (extB b) o x) x, costT n⟫_ℝ < 0 := by
  rw [ext_partGrad, ext_rowGrad_none]
  simp only [costT, prj_pair, pair_zero, inner_zero_right, mul_zero, add_zero, zero_sub, mul_neg,
    mul_one, neg_neg]
  exact div_neg_of_neg_of_pos (hT' _) h0

/-- If `Z` is bounded, a feasible robust problem with an uncertain cost has a solution. The smallest `t`
for a given `z` is `cᵀz + s'₀ σ₀(z)`. -/
lemma ext_exists_rcSol (hZ : Bornology.IsBounded P.Z) {s b : Option L → ℝ} {x : V (n + 1)}
    (hb : b none = 0) (h : (P.ext B₀ c).RCFeas s b x) :
    ∃ x', (P.ext B₀ c).RCSol s b (costT n) x' := by
  let F : Set (V n) := {z | P.RCFeas (fun l => s (some l)) (fun l => b (some l)) z}
  have hiff : ∀ y : V (n + 1), (P.ext B₀ c).RCFeas s b y ↔
      prj n y ∈ F ∧ ⟪c, prj n y⟫_ℝ + s none * ‖B₀ (prj n y)‖ ≤ y 0 := by
    intro y
    simp only [RCFeas, ext_mem_Z, F, Set.mem_ofPred_eq]
    rw [Option.forall, hb, ext_spread_none]
    simp only [ext_spread_some]
    have h1 : ⟪(P.ext B₀ c).a none, y⟫_ℝ = ⟪c, prj n y⟫_ℝ - y 0 := by
      simp [ext, inner_pair]; ring
    have h2 : ∀ l, ⟪(P.ext B₀ c).a (some l), y⟫_ℝ = ⟪P.a l, prj n y⟫_ℝ := fun l => by
      simp [ext, inner_pair]
    simp only [h1, h2]
    constructor
    · rintro ⟨g1, g2, g3⟩; exact ⟨⟨g1, g3⟩, by linarith⟩
    · rintro ⟨⟨g1, g3⟩, g2⟩; exact ⟨g1, by linarith, g3⟩
  have hcomp : IsCompact F :=
    Metric.isCompact_of_isClosed_isBounded (P.isClosed_rcFeas _ _) (hZ.subset fun z hz => hz.1)
  have hcont : Continuous fun z : V n => ⟪c, z⟫_ℝ + s none * ‖B₀ z‖ := by fun_prop
  obtain ⟨z', h1, h2⟩ := hcomp.exists_isMinOn ⟨_, ((hiff x).1 h).1⟩ hcont.continuousOn
  refine ⟨pair z' (⟪c, z'⟫_ℝ + s none * ‖B₀ z'‖), (hiff _).2 ?_, fun y hy => ?_⟩
  · rw [prj_pair, pair_zero]; exact ⟨h1, le_rfl⟩
  · rw [inner_costT, inner_costT, pair_zero]
    have h3 := (hiff y).1 hy
    exact (h2 h3.1).trans h3.2

/-- **Corollary 20 (`cor:generic`), uncertain cost.** The extended problem of `Ell.ext`, with the
decision `x = (z, t)` and the guaranteed cost `t = x 0`. The cost constraint and one further uncertain
constraint are tight at the decision `x₀` of one size, and all tight ones have positive spread. -/
theorem one_size_suboptimal_uncertain [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : NiceTail T) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (x₀ : V (n + 1)),
      (P.ext B₀ p.2).RCSol (fun _ => ρ) (extB p.1) (costT n) x₀ →
      (P.ext B₀ p.2).risk T (extB p.1) x₀ ≤ ε →
      (P.ext B₀ p.2).Tight ρ (extB p.1) none x₀ →
      (∃ k, (P.ext B₀ p.2).Tight ρ (extB p.1) (some k) x₀) →
      (∀ o, (P.ext B₀ p.2).Tight ρ (extB p.1) o x₀ → 0 < (P.ext B₀ p.2).spread o x₀) →
      ∃ x' ∈ (P.ext B₀ p.2).Z, ∃ s' : Option L → ℝ, x' 0 < x₀ 0 ∧
        (P.ext B₀ p.2).RCFeas s' (extB p.1) x' ∧
        (∀ x'', (P.ext B₀ p.2).RCFeas s' (extB p.1) x'' →
          (P.ext B₀ p.2).risk T (extB p.1) x'' ≤ ε) ∧
        (Bornology.IsBounded P.Z → (∃ x, (P.ext B₀ p.2).RCSol s' (extB p.1) (costT n) x) ∧
          ∀ x, (P.ext B₀ p.2).RCSol s' (extB p.1) (costT n) x →
            x 0 < x₀ 0 ∧ (P.ext B₀ p.2).risk T (extB p.1) x ≤ ε) := by
  classical
  filter_upwards [P.ae_core_b B₀ hT.smooth hT.deriv_neg ε] with p hcore ρ x₀ hsol hr ht0 ⟨k, htk⟩ hpos
  set Q := P.ext B₀ p.2 with hQ
  set b := extB p.1 with hb
  have hcalm := Q.calm_of_tight hsol.1 hpos
  have hσ0 := hpos none ht0
  have hσk := hpos (some k) htk
  have hd : ∀ j, ⟪Q.d j, costT n⟫_ℝ = 0 := P.ext_d_costT B₀ p.2
  have hex : ∃ x' ∈ Q.Z, Q.Calm b x' ∧ Q.risk T b x' < ε ∧ ⟪costT n, x'⟫_ℝ < ⟪costT n, x₀⟫_ℝ := by
    rcases hr.lt_or_eq with hlt | heq
    · refine Q.better_of_dir (p := -costT n) hsol.1.1 hcalm (fun j _ => ?_) ?_
        (Q.risk_lt_of_lt hT hcalm hlt _)
      · rw [inner_neg_right, hd]; simp
      · rw [inner_neg_right, inner_costT]; simp [costT]
    · -- total risk `ε`
      set A : Finset L := Finset.eraseNone (Q.act x₀) with hA
      have hact : Finset.insertNone A = Q.act x₀ := by
        rw [hA, Finset.insertNone_eraseNone, Finset.insert_eq_self.2 (Q.mem_act.2 hσ0)]
      have hS : ∀ j ∈ tightSet Q.d Q.δ x₀, ⟪P.d j, prj n x₀⟫_ℝ = P.δ j := by
        intro j hj
        have hj : ⟪pair (P.d j) 0, x₀⟫_ℝ = P.δ j := hj
        rwa [inner_pair, zero_mul, add_zero] at hj
      refine Q.better_of_core hT hsol.1.1 hcalm hr (fun κ => ?_) fun hmem => ?_
      · have := hcore (tightSet Q.d Q.δ x₀) A x₀ hS
          (fun o ho => by rw [hact] at ho; exact Q.mem_act.1 ho)
          ⟨k, by rw [hA, Finset.mem_eraseNone]; exact Q.mem_act.2 hσk, by
            rw [Q.slack_of_tight ht0 hσ0, Q.slack_of_tight htk hσk]⟩
          (by rw [hact, ← Q.risk_eq_part hcalm, heq]) κ
        rwa [hact] at this
      · have h1 := P.ext_partGrad_costT B₀ p.2 hT.deriv_neg (b := p.1) (A := A) (x := x₀) hσ0
        rw [hact] at h1
        exact h1.ne (Q.orth_span (w := costT n) (fun j _ => hd j) _ hmem)
  obtain ⟨x', hx', hcalm', hr', hc⟩ := hex
  rw [inner_costT, inner_costT] at hc
  obtain ⟨s', h1, h2⟩ := Q.exists_protection hT hx' hcalm' hr'
  refine ⟨x', hx', s', hc, h1, h2, fun hZ => ⟨P.ext_exists_rcSol B₀ p.2 hZ rfl h1, fun x hx => ?_⟩⟩
  have h3 := hx.2 x' h1
  rw [inner_costT, inner_costT] at h3
  exact ⟨h3.trans_lt hc, h2 x hx.1⟩

end Ell
end SL

#print axioms SL.Ell.one_size_suboptimal_uncertain
