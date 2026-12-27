import SingleLevel.MultiplyReduction

/-! Proposition `prop:hess`, the formula. The Hessian is the Frechet derivative of the gradient, so no
second derivatives along lines are needed. The first theorem is for any tail that is twice
differentiable at the slack, the second one for the normal tail. -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The linear map `x yᵀ`. -/
noncomputable def outer (x y : V n) : (V n) →L[ℝ] (V n) := (innerSL ℝ y).smulRight x

@[simp] lemma outer_apply (x y w : V n) : outer x y w = ⟪y, w⟫_ℝ • x := by
  simp [outer]

/-- `MᵀM` with `M = Σ^{1/2} Aᵀ`. -/
noncomputable def gram (l : L) : (V n) →L[ℝ] (V n) := (adjoint (P.B l)).comp (P.B l)

lemma gram_apply (l : L) (z : V n) : gram P l z = adjoint (P.B l) (P.B l z) := rfl

lemma inner_gram (l : L) (z w : V n) : ⟪gram P l z, w⟫_ℝ = ⟪P.B l z, P.B l w⟫_ℝ := by
  rw [gram_apply, adjoint_inner_left]

/-- `η = MᵀMz/σ` is the gradient of the spread. -/
lemma gradient_spread {l : L} {z : V n} (h : 0 < P.spread l z) :
    gradient (P.spread l) z = (P.spread l z)⁻¹ • gram P l z := (hasGradientAt_spread P h).gradient

/-- The Hessian of the risk of one constraint for a tail with derivatives `T1`, `T2` at the slack, with
`η = ∇σ` and `h = ā + s η` (`atilde` in the other files). -/
noncomputable def hessT (T1 T2 : ℝ) (b : L → ℝ) (l : L) (z : V n) : (V n) →L[ℝ] (V n) :=
  ((P.spread l z ^ 2)⁻¹) • (T2 • outer (atilde P b l z) (atilde P b l z) +
    T1 • (outer (gradient (P.spread l) z) (atilde P b l z) +
      outer (atilde P b l z) (gradient (P.spread l) z) -
      P.slack b l z • (gram P l - outer (gradient (P.spread l) z) (gradient (P.spread l) z))))

/-- The Hessian for any tail that is differentiable near the slack and twice differentiable at it. -/
theorem hasFDerivAt_gradient_rowRisk {T : ℝ → ℝ} (b : L → ℝ) {l : L} {z : V n}
    (h : 0 < P.spread l z) (hT : ∀ᶠ x in 𝓝 (P.slack b l z), DifferentiableAt ℝ T x) {T2 : ℝ}
    (hT2 : HasDerivAt (deriv T) T2 (P.slack b l z)) :
    HasFDerivAt (gradient (P.rowRisk T b l)) (hessT P (deriv T (P.slack b l z)) T2 b l z) z := by
  have hs := hasGradientAt_slack P b h
  have hσ := hasGradientAt_spread P h
  have hη := gradient_spread P h
  rw [← gram_apply, ← hη] at hσ
  rw [hasGradientAt_iff_hasFDerivAt] at hs hσ
  have hcont : ContinuousAt (P.slack b l) z := hs.continuousAt
  -- the gradient near `z`
  have hev : gradient (P.rowRisk T b l) =ᶠ[𝓝 z] fun x =>
      (-deriv T (P.slack b l x) * (P.spread l x)⁻¹) •
        (P.a l + (P.slack b l x * (P.spread l x)⁻¹) • gram P l x) := by
    filter_upwards [(spread_cont P l).continuousAt.eventually (lt_mem_nhds h),
      hcont.eventually hT] with x hx hx'
    rw [(hasGradientAt_rowRisk P b hx hx').gradient, atilde, gradient_spread P hx, smul_smul,
      div_eq_mul_inv]
  have h1 := (hT2.comp_hasFDerivAt z hs).neg
  have h2 := (hasDerivAt_inv h.ne').comp_hasFDerivAt z hσ
  have h3 := (h1.mul h2).smul (((hs.mul h2).smul (gram P l).hasFDerivAt).const_add (P.a l))
  refine (h3.congr_of_eventuallyEq hev).congr_fderiv ?_
  have hh : atilde P b l z = P.a l + P.slack b l z • gradient (P.spread l) z := rfl
  have hne := h.ne'
  have hg : gram P l z = P.spread l z • gradient (P.spread l) z := by
    rw [hη, smul_smul, mul_inv_cancel₀ hne, one_smul]
  ext w i
  have hhi : atilde P b l z i = P.a l i + P.slack b l z * gradient (P.spread l) z i := by
    rw [hh]; simp
  have hgi : gram P l z i = P.spread l z * gradient (P.spread l) z i := by
    nth_rewrite 1 [hg]; simp
  simp only [hessT]
  simp
  rw [hhi, hgi]
  field_simp
  ring

/-- `h hᵀ` etc. for the normal tail, the matrix printed in `prop:hess`. -/
noncomputable def hessN (b : L → ℝ) (l : L) (z : V n) : (V n) →L[ℝ] (V n) :=
  (phi (P.slack b l z) / P.spread l z ^ 2) •
    (P.slack b l z • outer (atilde P b l z) (atilde P b l z) -
      outer (gradient (P.spread l) z) (atilde P b l z) -
      outer (atilde P b l z) (gradient (P.spread l) z) +
      P.slack b l z • (gram P l - outer (gradient (P.spread l) z) (gradient (P.spread l) z)))

lemma deriv_normalTail : deriv normalTail = fun x => -phi x :=
  funext fun x => (normalTail_hasDeriv x).deriv

lemma hasDerivAt_deriv_normalTail (x : ℝ) : HasDerivAt (deriv normalTail) (x * phi x) x := by
  rw [deriv_normalTail]
  have := (phi_hasDeriv x).neg
  rwa [neg_mul, neg_neg] at this

/-- **`prop:hess`, the formula.** For normal data the risk of constraint `l` has at every decision with a
positive spread the gradient `(φ(s)/σ) h` and the Hessian
`(φ(s)/σ²) [s h hᵀ - η hᵀ - h ηᵀ + s (MᵀM - η ηᵀ)]`. The paper also asks `s > 0`, which is not needed. -/
theorem hess_formula (b : L → ℝ) {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasGradientAt (P.rowRisk normalTail b l)
        ((phi (P.slack b l z) / P.spread l z) • atilde P b l z) z ∧
      HasFDerivAt (gradient (P.rowRisk normalTail b l)) (hessN P b l z) z := by
  constructor
  · have h1 := hasGradientAt_rowRisk P b h (normalTail_hasDeriv _).differentiableAt
    rwa [deriv_normalTail, neg_neg] at h1
  have h1 := hasFDerivAt_gradient_rowRisk P b h
    (Eventually.of_forall fun x => (normalTail_hasDeriv x).differentiableAt)
    (hasDerivAt_deriv_normalTail _)
  refine h1.congr_fderiv ?_
  rw [deriv_normalTail]
  ext w i
  simp [hessT, hessN]
  ring

/-- The quadratic form of the Hessian in the direction `w`, with `a = hᵀw` and `μ = ηᵀw`. -/
lemma inner_hessN (b : L → ℝ) (l : L) (z w : V n) :
    ⟪hessN P b l z w, w⟫_ℝ = phi (P.slack b l z) / P.spread l z ^ 2 *
      (P.slack b l z * ⟪atilde P b l z, w⟫_ℝ ^ 2 -
        2 * ⟪gradient (P.spread l) z, w⟫_ℝ * ⟪atilde P b l z, w⟫_ℝ +
        P.slack b l z * (‖P.B l w‖ ^ 2 - ⟪gradient (P.spread l) z, w⟫_ℝ ^ 2)) := by
  simp only [hessN, smul_apply, add_apply, sub_apply, outer_apply, inner_smul_left, inner_add_left,
    inner_sub_left, inner_gram, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  ring

/-- The Hessian is symmetric. -/
lemma hessN_symm (b : L → ℝ) (l : L) (z : V n) : (hessN P b l z).IsSymmetric := by
  intro x y
  simp only [hessN, coe_coe, smul_apply, add_apply, sub_apply, outer_apply, inner_smul_left,
    inner_add_left, inner_sub_left, inner_gram, RCLike.conj_to_real, inner_smul_right,
    inner_add_right, inner_sub_right]
  rw [real_inner_comm (gram P l y) x, inner_gram, real_inner_comm (P.B l x) (P.B l y),
    real_inner_comm (atilde P b l z) x, real_inner_comm (gradient (P.spread l) z) x]
  ring

end Mult
end SL

#print axioms SL.Mult.hasFDerivAt_gradient_rowRisk
#print axioms SL.Mult.hess_formula
#print axioms SL.Mult.inner_hessN
#print axioms SL.Mult.hessN_symm
