import SingleLevel.GenericA
import SingleLevel.MultiplyShares

/-! The last clause of Theorem 19(a), `q ≠ π` for every choice of the dual prices. It uses
Theorem 17(a), proved in `MultiplyShares`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- **Theorem 19(a) (`thm:generic`), last clause.** For almost every `(b, c)`, if the decision of one size
has total risk `ε`, positive spreads and two tight uncertain constraints, then every choice `y` of its
dual prices has a positive scale `W`, and the price share differs from the risk share. The tail is
positive, which holds for every tail with `T' < 0`. -/
theorem generic_certain_shares [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (hT0 : ∀ x, 0 < T x) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (z : V n), P.RCSol (fun _ => ρ) p.1 p.2 z →
      (∀ l, 0 < P.spread l z) → P.risk T p.1 z = ε →
      (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z ∧ P.Tight ρ p.1 k z) →
      ∀ (y : L → ℝ) (ζ : V n), Mult.Dual P p.1 ρ p.2 z y ζ →
        0 < Mult.bigW P T p.1 y z ∧ Mult.qShare P T p.1 y z ≠ Mult.piShare P T p.1 z := by
  filter_upwards [P.generic_certain_one_size hT hT' ε] with p hp ρ z hsol hσ hr h2 y ζ hy
  have hfail := hp ρ z hsol hσ hr h2
  have hgood : Mult.Good P T p.1 z :=
    ⟨hσ, fun l => hT.differentiable (by norm_num) _, fun l => hT0 _, fun l => hT' _⟩
  have hw : ∀ l, 0 ≤ Mult.wt P T p.1 y z l := fun l =>
    div_nonneg (mul_nonneg (hy.nonneg l) (hσ l).le) (hgood.haz_pos l).le
  have hW : 0 < Mult.bigW P T p.1 y z := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => hw l) fun h0 => hfail ⟨0, le_rfl, ?_⟩
    have h1 : ∀ l, y l = 0 := fun l => by
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hw l).1 h0.symm l (Finset.mem_univ l)
      rcases div_eq_zero_iff.1 h3 with h4 | h4
      · exact (mul_eq_zero.1 h4).resolve_right (hσ l).ne'
      · exact absurd h4 (hgood.haz_pos l).ne'
    rw [zero_smul, sub_zero, hy.eq]
    simpa [h1] using hy.mem
  exact ⟨hW, fun hq => hfail ⟨_, Mult.shares_pass hgood hy hW hq⟩⟩

end Ell
end SL

#print axioms SL.Ell.generic_certain_shares
