import SingleLevel.LearnTrainEmp
import SingleLevel.LearnSplitCalc
import Mathlib.Probability.CentralLimitTheorem

/-! The central limit theorem for the score. `φ : ℝ^m → ℝ^L` is `ψ` for the price split and `ψ^tr` for
trained sets. The mean of `φ` is `g`, so `Bᵀ φ` has mean zero, and `𝒜_B⁻¹ Bᵀ φ` has the covariance
`𝒜_B⁻¹ M_B 𝒜_B⁻¹` with `M = E[φ φᵀ]`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `E[φ φᵀ]`. -/
noncomputable def second (S : Setup n m J L d) (φ : (V m) → L → ℝ) : Matrix L L ℝ :=
  Matrix.of fun l k => ∫ x, φ x l * φ x k ∂S.μ

omit [Fintype L] in
lemma Gam_eq (S : Setup n m J L d) : S.Gam = S.second S.psi := rfl
lemma GamTr_eq (S : Setup n m J L d) : S.GamTr = S.second S.psiTr := rfl

/-- The vector `𝒜_B⁻¹ Bᵀ y`. -/
noncomputable def lead (S : Setup n m J L d) (y : L → ℝ) : V d :=
  WithLp.toLp 2 ((S.restr S.A)⁻¹ *ᵥ (S.Bᵀ *ᵥ y))

lemma lead_apply (y : L → ℝ) (i : Fin d) :
    S.lead y i = ∑ l, ((S.restr S.A)⁻¹ * S.Bᵀ) i l * y l := by
  rw [lead, Matrix.mulVec_mulVec]; rfl

lemma measurable_lead : Measurable S.lead := by
  have : Continuous S.lead := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact this.measurable

lemma Assumption1.symm_A (h : S.Assumption1) : ((S.restr S.A)⁻¹)ᵀ = (S.restr S.A)⁻¹ := by
  have h1 : (S.restr S.A)ᵀ = S.restr S.A := by
    have := h.posDef_A.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.transpose_nonsing_inv, h1]

variable {φ : (V m) → L → ℝ}

/-- The mean of `𝒜_B⁻¹ Bᵀ φ` is zero because `Bᵀ g = 0`. -/
lemma Assumption1.lead_mean (h : S.Assumption1) [IsProbabilityMeasure S.μ]
    (hφ : ∀ l, MemLp (fun x => φ x l) 2 S.μ) (hmean : ∀ l, ∫ x, φ x l ∂S.μ = S.g l) (i : Fin d) :
    ∫ x, S.lead (φ x) i ∂S.μ = 0 := by
  simp only [lead_apply]
  rw [integral_finsetSum _ fun l _ => ((hφ l).integrable (by norm_num)).const_mul _]
  simp only [integral_const_mul, hmean]
  have h1 : (((S.restr S.A)⁻¹ * S.Bᵀ) *ᵥ S.g) i = 0 := by
    rw [← Matrix.mulVec_mulVec, h.Bg, Matrix.mulVec_zero]; rfl
  exact h1

/-- The second moments of `𝒜_B⁻¹ Bᵀ φ`. -/
lemma Assumption1.lead_second (h : S.Assumption1) [IsProbabilityMeasure S.μ]
    (hφ : ∀ l, MemLp (fun x => φ x l) 2 S.μ) (i j : Fin d) :
    ∫ x, S.lead (φ x) i * S.lead (φ x) j ∂S.μ = S.covX (S.second φ) i j := by
  set C := (S.restr S.A)⁻¹ * S.Bᵀ with hC
  have h1 : S.covX (S.second φ) = C * S.second φ * Cᵀ := by
    have h3 : S.restr (S.second φ) = S.Bᵀ * S.second φ * S.B := rfl
    rw [covX, h3, hC, Matrix.transpose_mul, Matrix.transpose_transpose, h.symm_A]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ x, S.lead (φ x) i * S.lead (φ x) j =
      ∑ l, ∑ k, C i l * C j k * (φ x l * φ x k) := fun x => by
    rw [lead_apply, lead_apply, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hint : ∀ l k, Integrable (fun x => C i l * C j k * (φ x l * φ x k)) S.μ := fun l k =>
    ((hφ l).integrable_mul (hφ k)).const_mul _
  simp only [h2]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hint l k, h1]
  simp only [integral_finsetSum _ fun k _ => hint _ k, integral_const_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [second, Matrix.of_apply]
  ring

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω} {Pr' : Measure Ω'}
  [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr'] {v : ℕ → Ω → V m} {X : Ω' → V d}

/-- **Central limit theorem for the leading term**, `N^{-1/2} ∑_i 𝒜_B⁻¹ Bᵀ φ(v^i) ⇒ X` with
`X ~ N(0, 𝒜_B⁻¹ M_B 𝒜_B⁻¹)` and `M = E[φ φᵀ]`. -/
theorem Assumption1.clt (h : S.Assumption1) (hv : Sample Pr S.μ v)
    (hφm : ∀ l, Measurable fun x => φ x l) (hφ : ∀ l, MemLp (fun x => φ x l) 2 S.μ)
    (hmean : ∀ l, ∫ x, φ x l ∂S.μ = S.g l)
    (hX : HasLaw X (multivariateGaussian 0 (S.covX (S.second φ))) Pr') :
    TendstoInDistribution (fun (N : ℕ) ω => (√N)⁻¹ • ∑ i ∈ Finset.range N, S.lead (φ (v i ω)))
      atTop X (fun _ => Pr) Pr' := by
  have := hv.isProbabilityMeasure
  have hφm' : Measurable φ := measurable_pi_iff.2 hφm
  have hm : Measurable fun x => S.lead (φ x) := measurable_lead.comp hφm'
  have hlaw : ∀ i, HasLaw (v i) S.μ Pr := fun i => ⟨(hv.meas i).aemeasurable, hv.law i⟩
  have hLp : MemLp (fun x => S.lead (φ x)) 2 S.μ := by
    refine MemLp.of_eval_piLp fun i => ?_
    simp only [lead_apply]
    exact memLp_finsetSum _ fun l _ => (hφ l).const_mul _
  have hLpP : MemLp (fun ω => S.lead (φ (v 0 ω))) 2 Pr := hLp.comp_measurePreserving (hv.mp 0)
  have hi : ∀ i, Measurable fun x : V m => S.lead (φ x) i := fun i =>
    ((EuclideanSpace.proj i : (V d) →L[ℝ] ℝ).measurable).comp hm
  have htr : ∀ {f : (V m) → ℝ}, Measurable f → ∫ ω, f (v 0 ω) ∂Pr = ∫ x, f x ∂S.μ := fun hf => by
    rw [← hv.law 0, integral_map (hv.meas 0).aemeasurable hf.aestronglyMeasurable]
  have hm0 : ∀ i, ∫ ω, S.lead (φ (v 0 ω)) i ∂Pr = 0 := fun i => by
    rw [htr (hi i), h.lead_mean hφ hmean i]
  refine tendstoInDistribution_inv_sqrt_smul_sum hX ?_ (fun i j => ?_) hLpP
    (hv.indep.comp (fun _ x => S.lead (φ x)) fun _ => hm) fun i => ?_
  · ext i
    have h1 := (EuclideanSpace.proj i : (V d) →L[ℝ] ℝ).integral_comp_comm
      (hLpP.integrable (by norm_num))
    have h2 : (∫ ω, S.lead (φ (v 0 ω)) ∂Pr) i = ∫ ω, S.lead (φ (v 0 ω)) i ∂Pr := h1.symm
    rw [h2, hm0]; rfl
  · rw [covariance_eq_sub (hLpP.eval_piLp i) (hLpP.eval_piLp j), hm0, hm0, mul_zero, sub_zero,
      ← h.lead_second hφ i j]
    exact htr ((hi i).mul (hi j))
  · exact ((⟨(hv.meas i).aemeasurable, (hv.meas 0).aemeasurable, by rw [hv.law i, hv.law 0]⟩ :
      IdentDistrib (v i) (v 0) Pr Pr)).comp hm

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.clt
