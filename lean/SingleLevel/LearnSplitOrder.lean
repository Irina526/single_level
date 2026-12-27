import SingleLevel.LearnSplitGamma
import SingleLevel.LearnSplitCor

/-! Part (d) of `research_group/learnmult_theorem/theorem.tex` (version 2), put together from
`LearnSplitGamma.lean` and `LearnTrainMean.lean`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `Γ ⪰ 0`. -/
lemma Law.gam_posSemidef (hS : S.Law) : S.Gam.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg S.isHermitian_Gam fun x => ?_
  have := hS.prob
  have e1 : star x ⬝ᵥ S.Gam *ᵥ x = ∫ v, (∑ l, x l * S.psi v l) ^ 2 ∂S.μ := by
    have i1 : ∀ l k, Integrable (fun v => x l * S.psi v l * (x k * S.psi v k)) S.μ := fun l k =>
      ((S.memLp_psi l).const_mul (x l)).integrable_mul ((S.memLp_psi k).const_mul (x k))
    simp only [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => i1 l k]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun k _ => i1 l k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Gam, Matrix.of_apply, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    ring
  rw [e1]
  exact integral_nonneg fun v => sq_nonneg _

/-- **Part (d).** Let `A_l Σ A_kᵀ = 0` for `l ≠ k`, and let `(e₁, e₂)` be any orthonormal pair. Then
`Γ^tr = Γ + Γ'` with `Γ' ⪰ 0`. Let `X` and `X^tr` have the laws `N(0, 𝒜_B⁻¹ Γ_B 𝒜_B⁻¹)` and
`N(0, 𝒜_B⁻¹ Γ^tr_B 𝒜_B⁻¹)`. The limit law for trained sets is stochastically at least as large as that for
price splits, and the mean is larger by `½ tr(𝒜_B⁻¹ Γ'_B 𝒜_B⁻¹ ℋ_B) ≥ 0`, which is zero only for
`Γ'_B = 0`. -/
theorem Assumption1.theorem1d (h : S.Assumption1) (hS : S.Law) (h2 : MemLp id 2 S.μ) (hU : S.Uncorr)
    {e₁ e₂ : V m} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₂, e₁⟫_ℝ = 0) :
    S.GamTr = S.Gam + S.GamExtra (S.tau e₁ e₂) ∧ (S.GamExtra (S.tau e₁ e₂)).PosSemidef ∧
    (∀ t, (multivariateGaussian 0 (S.covX S.GamTr)).real {x | S.half x ≤ t} ≤
      (multivariateGaussian 0 (S.covX S.Gam)).real {x | S.half x ≤ t}) ∧
    ∫ x, S.half x ∂(multivariateGaussian 0 (S.covX S.GamTr)) =
      ∫ x, S.half x ∂(multivariateGaussian 0 (S.covX S.Gam)) +
        1 / 2 * (S.covX (S.GamExtra (S.tau e₁ e₂)) * S.restr S.H).trace ∧
    0 ≤ (S.covX (S.GamExtra (S.tau e₁ e₂)) * S.restr S.H).trace ∧
    ((S.covX (S.GamExtra (S.tau e₁ e₂)) * S.restr S.H).trace = 0 ↔
      S.restr (S.GamExtra (S.tau e₁ e₂)) = 0) := by
  have hp := hS.p_pos h
  have h1 := h.gamTr_eq hS h2 hU he₁ he₂ h12
  have h3 : (S.GamExtra (S.tau e₁ e₂)).PosSemidef :=
    h.gamExtra_posSemidef hp fun l => S.tau_nonneg hp _ _ l
  have h4 := compare_laws h.posDef_A h.posDef_H (restr_posSemidef (S := S) hS.gam_posSemidef)
    (restr_posSemidef (S := S) h3)
  have h5 : S.restr (S.Gam + S.GamExtra (S.tau e₁ e₂)) =
      S.restr S.Gam + S.restr (S.GamExtra (S.tau e₁ e₂)) := by
    simp only [restr, Matrix.mul_add, Matrix.add_mul]
  refine ⟨h1, h3, ?_⟩
  rw [h1]
  unfold covX
  rw [h5]
  exact h4

end Setup
end Learn
end SL

