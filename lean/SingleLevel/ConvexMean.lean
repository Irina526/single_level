import SingleLevel.ConvexSegment

/-! Proposition `prop:meanonly` (a direction that changes only the mean gives a negative curvature). -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The quadratic form of the Hessian for a general tail. -/
lemma inner_hessT (T1 T2 : ℝ) (b : L → ℝ) (l : L) (z w : V n) :
    ⟪hessT P T1 T2 b l z w, w⟫_ℝ = (P.spread l z ^ 2)⁻¹ *
      (T2 * ⟪atilde P b l z, w⟫_ℝ ^ 2 +
        T1 * (2 * ⟪gradient (P.spread l) z, w⟫_ℝ * ⟪atilde P b l z, w⟫_ℝ -
          P.slack b l z * (‖P.B l w‖ ^ 2 - ⟪gradient (P.spread l) z, w⟫_ℝ ^ 2))) := by
  simp only [hessT, smul_apply, add_apply, sub_apply, outer_apply, inner_smul_left, inner_add_left,
    inner_sub_left, inner_gram, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  ring

lemma hessT_symm (T1 T2 : ℝ) (b : L → ℝ) (l : L) (z : V n) :
    (hessT P T1 T2 b l z).IsSymmetric := by
  intro x y
  simp only [hessT, coe_coe, smul_apply, add_apply, sub_apply, outer_apply, inner_smul_left,
    inner_add_left, inner_sub_left, inner_gram, RCLike.conj_to_real, inner_smul_right,
    inner_add_right, inner_sub_right]
  rw [real_inner_comm (gram P l y) x, inner_gram, real_inner_comm (P.B l x) (P.B l y),
    real_inner_comm (atilde P b l z) x, real_inner_comm (gradient (P.spread l) z) x]
  ring

/-- A symmetric map with a negative value of the quadratic form has a negative eigenvalue. -/
lemma exists_neg_eigenvalue {H : (V n) →L[ℝ] (V n)} (hs : H.IsSymmetric) {w : V n}
    (hw : ⟪H w, w⟫_ℝ < 0) : ∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (H : (V n) →ₗ[ℝ] (V n)) μ := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have : Nontrivial (V n) := ⟨w, 0, hw0⟩
  refine ⟨_, ?_, LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional hs⟩
  refine lt_of_le_of_lt (ciInf_le ⟨-‖H‖, ?_⟩ (⟨w, hw0⟩ : {x : V n // x ≠ 0})) ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    have h0 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 := (abs_le.1 (abs_real_inner_le_norm (H x) x)).1
    have h2 := mul_le_mul_of_nonneg_right (H.le_opNorm x) (norm_nonneg x)
    change -‖H‖ ≤ ⟪H x, x⟫_ℝ / ‖x‖ ^ 2
    rw [le_div_iff₀ h0]
    nlinarith
  · exact div_neg_of_neg_of_pos hw (by positivity)

/-- **`prop:meanonly`.** Any tail `T` that is differentiable near the slack, with a negative derivative
that is differentiable at the slack (so `f = -T'` is the positive and differentiable density of the
standardized constraint). If a direction `k` changes the mean of constraint `l` but not its error
(`A_lᵀ k = 0`, here `B_l k = Σ^{1/2} A_lᵀ k = 0`, and `ā_lᵀ k ≠ 0`), the Hessian of the risk has a negative
eigenvalue at every decision with a positive spread. The slack may have any sign. -/
theorem mean_only {T : ℝ → ℝ} (b : L → ℝ) {l : L} {z k : V n} (h : 0 < P.spread l z)
    (hT : ∀ᶠ x in 𝓝 (P.slack b l z), DifferentiableAt ℝ T x) (hneg : deriv T (P.slack b l z) < 0)
    (hT2 : DifferentiableAt ℝ (deriv T) (P.slack b l z)) (hk : P.B l k = 0)
    (hak : ⟪P.a l, k⟫_ℝ ≠ 0) :
    ∃ H : (V n) →L[ℝ] (V n), HasFDerivAt (gradient (P.rowRisk T b l)) H z ∧ H.IsSymmetric ∧
      ∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (H : (V n) →ₗ[ℝ] (V n)) μ := by
  refine ⟨_, hasFDerivAt_gradient_rowRisk P b h hT hT2.hasDerivAt, hessT_symm P _ _ b l z, ?_⟩
  set T1 := deriv T (P.slack b l z)
  set T2 := deriv (deriv T) (P.slack b l z)
  set σ := P.spread l z with hσ
  -- the direction `e z + y k` with `hᵀw = 1` and `T'' + 2 T' e σ = -1`
  let e : ℝ := -(T2 + 1) / (2 * T1 * σ)
  let y : ℝ := (1 - e * (⟪P.a l, z⟫_ℝ + P.slack b l z * σ)) / ⟪P.a l, k⟫_ℝ
  have hBw : P.B l (e • z + y • k) = e • P.B l z := by simp [hk]
  have h1 : ⟪gradient (P.spread l) z, e • z + y • k⟫_ℝ = e * σ := by
    rw [inner_gradient_spread P h, hBw, inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖P.B l z‖ = σ from rfl, ← hσ]
    have := h.ne'
    field_simp
  have h2 : ⟪atilde P b l z, e • z + y • k⟫_ℝ = 1 := by
    rw [atilde, inner_add_left, real_inner_smul_left, h1, inner_add_right, inner_smul_right,
      inner_smul_right]
    simp only [y]
    field_simp
    ring
  have h3 : ‖P.B l (e • z + y • k)‖ ^ 2 = (e * σ) ^ 2 := by
    rw [hBw, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]; rfl
  refine exists_neg_eigenvalue (hessT_symm P _ _ b l z) (w := e • z + y • k) ?_
  rw [inner_hessT, h1, h2, h3]
  have h4 : T2 * 1 ^ 2 + T1 * (2 * (e * σ) * 1 - P.slack b l z * ((e * σ) ^ 2 - (e * σ) ^ 2)) = -1 := by
    simp only [e]
    have := h.ne'; have := hneg.ne
    field_simp
    ring
  rw [h4]
  have : 0 < (P.spread l z ^ 2)⁻¹ := by positivity
  linarith

/-- The conditions of `mean_only` hold for normal data. -/
theorem mean_only_normal (b : L → ℝ) {l : L} {z k : V n} (h : 0 < P.spread l z)
    (hk : P.B l k = 0) (hak : ⟪P.a l, k⟫_ℝ ≠ 0) :
    ∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (hessN P b l z : (V n) →ₗ[ℝ] (V n)) μ := by
  obtain ⟨H, h1, -, h2⟩ := mean_only P (T := normalTail) b h
    (Eventually.of_forall fun x => (normalTail_hasDeriv x).differentiableAt)
    (by rw [deriv_normalTail]; exact neg_neg_of_pos (phi_pos _))
    (hasDerivAt_deriv_normalTail _).differentiableAt hk hak
  rwa [h1.unique (hess_formula P b h).2] at h2

/-- **Section 6.5 and the text after `prop:meanonly`.** The risk is then not convex on any set of decisions
that contains a neighborhood of a decision with a positive spread. -/
theorem mean_only_not_convex {T : ℝ → ℝ} (b : L → ℝ) {l : L} {z k : V n} (h : 0 < P.spread l z)
    (hT : ∀ᶠ x in 𝓝 (P.slack b l z), DifferentiableAt ℝ T x) (hneg : deriv T (P.slack b l z) < 0)
    (hT2 : DifferentiableAt ℝ (deriv T) (P.slack b l z)) (hk : P.B l k = 0)
    (hak : ⟪P.a l, k⟫_ℝ ≠ 0) {S : Set (V n)} (hS : S ∈ 𝓝 z) :
    ¬ ConvexOn ℝ S (P.rowRisk T b l) := by
  intro hc
  obtain ⟨H, h1, -, μ, hμ, hev⟩ := mean_only P b h hT hneg hT2 hk hak
  obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
  have hcs : ContinuousAt (P.slack b l) z :=
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_slack P b h)).continuousAt
  have hd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (P.rowRisk T b l) x := by
    filter_upwards [(spread_cont P l).continuousAt.eventually (lt_mem_nhds h), hcs.eventually hT]
      with x h2 h3
    exact (hasGradientAt_rowRisk P b h2 h3).differentiableAt
  have h2 := curvature_of_convexOn hc hS hd h1 w
  have h3 : H w = μ • w := hw.apply_eq_smul
  rw [h3, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  have h4 : 0 < ‖w‖ ^ 2 := by have := norm_pos_iff.2 hw.2; positivity
  nlinarith

end Mult
end SL

#print axioms SL.Mult.mean_only
#print axioms SL.Mult.mean_only_normal
#print axioms SL.Mult.mean_only_not_convex
