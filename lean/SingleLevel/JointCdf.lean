import SingleLevel.JointGauss

/-! Smoothness of the normal distribution function, see `JointGauss.lean`. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {L : Type} [Fintype L]

/-- `P(⟪w_k, v⟫ ≤ t_k for all k)` for a standard normal vector `v`. -/
noncomputable def cdf {L : Type} (w : L → Rn m) (t : L → ℝ) : ℝ :=
  (stdGaussian (Rn m)).real {v | ∀ k, ⟪w k, v⟫ ≤ t k}

/-- The adjoint as a real linear map. -/
noncomputable def adjR (m : ℕ) : ((Rn m) →L[ℝ] (Rn m)) →ₗ[ℝ] ((Rn m) →L[ℝ] (Rn m)) where
  toFun A := ContinuousLinearMap.adjoint A
  map_add' A B := map_add _ A B
  map_smul' a A := by simp

lemma contDiff_adjR (n : ℕ) : ContDiff ℝ n (adjR m) :=
  (LinearMap.toContinuousLinearMap (adjR m)).contDiff

lemma GG_eq (C : Set (Rn m)) (p : Par m) : GG C p = ∫ x in C, Real.exp (stat x p) := by
  rw [GG, ExpFam.G]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul, mul_one])

lemma image_integral (Q : (Rn m) ≃L[ℝ] (Rn m)) {C : Set (Rn m)} (hC : MeasurableSet C) (τ : Rn m)
    (f : (Rn m) → ℝ) : ∫ x in (fun x => Q (x + τ)) '' C, f x =
      |(Q : (Rn m) →L[ℝ] (Rn m)).det| * ∫ x in C, f (Q (x + τ)) := by
  have hinj : Function.Injective fun x => Q (x + τ) := fun x y hxy =>
    add_right_cancel (Q.injective hxy)
  have hder : ∀ x ∈ C, HasFDerivWithinAt (fun x => Q (x + τ)) (Q : (Rn m) →L[ℝ] (Rn m)) C x :=
    fun x _ => ((Q : (Rn m) →L[ℝ] (Rn m)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const τ)).hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hC hder hinj.injOn f
  rw [h, integral_smul, smul_eq_mul]

/-- The distribution function after a linear change of variables that sends `C` to the event. -/
lemma cdf_rep {w : L → Rn m} {t : L → ℝ} (Q : (Rn m) ≃L[ℝ] (Rn m)) {C : Set (Rn m)}
    (hC : MeasurableSet C) (τ : Rn m)
    (h : {v | ∀ k, ⟪w k, v⟫ ≤ t k} = (fun x => Q (x + τ)) '' C) :
    cdf w t = Real.exp (-(‖Q τ‖ ^ 2 / 2)) *
      GG C ((adjR m Q).comp (Q : (Rn m) →L[ℝ] (Rn m)), adjR m Q (Q τ)) /
        GG Set.univ ((adjR m Q).comp (Q : (Rn m) →L[ℝ] (Rn m)), 0) := by
  set A := (adjR m Q).comp (Q : (Rn m) →L[ℝ] (Rn m)) with hA
  have hAx : ∀ x y : Rn m, ⟪x, A y⟫ = ⟪Q x, Q y⟫ := fun x y => by
    simp only [hA, adjR, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have hAx' : ∀ x y : Rn m, ⟪x, adjR m Q y⟫ = ⟪Q x, y⟫ := fun x y => by
    simp only [adjR, LinearMap.coe_mk, AddHom.coe_mk]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have hbell : ∀ x : Rn m, bell (Q (x + τ)) =
      Real.exp (-(‖Q τ‖ ^ 2 / 2)) * Real.exp (stat x (A, adjR m Q (Q τ))) := by
    intro x
    rw [bell, ← Real.exp_add, stat_apply, hAx, hAx', map_add, norm_add_sq_real,
      real_inner_self_eq_norm_sq]
    ring_nf
  have hbell0 : ∀ x : Rn m, bell (Q (x + 0)) = Real.exp (stat x (A, 0)) := by
    intro x
    rw [bell, stat_apply, hAx, add_zero, real_inner_self_eq_norm_sq, inner_zero_right]
    ring_nf
  have e1 : ∫ x in C, bell (Q (x + τ)) =
      Real.exp (-(‖Q τ‖ ^ 2 / 2)) * GG C (A, adjR m Q (Q τ)) := by
    rw [GG_eq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => hbell x)
  have e2 : ∫ x in Set.univ, bell (Q (x + 0)) = GG Set.univ (A, 0) := by
    rw [GG_eq]
    exact integral_congr_ae (ae_of_all _ fun x => hbell0 x)
  have h1 : ∫ x in {v | ∀ k, ⟪w k, v⟫ ≤ t k}, bell x =
      |(Q : (Rn m) →L[ℝ] (Rn m)).det| * (Real.exp (-(‖Q τ‖ ^ 2 / 2)) * GG C (A, adjR m Q (Q τ))) := by
    rw [h, ← e1]; exact image_integral Q hC τ bell
  have h2 : ∫ x : Rn m, bell x = |(Q : (Rn m) →L[ℝ] (Rn m)).det| * GG Set.univ (A, 0) := by
    have hr : (fun x : Rn m => Q (x + 0)) '' Set.univ = Set.univ := by
      rw [Set.image_univ]; exact Set.range_eq_univ.2 fun y => ⟨Q.symm y, by simp⟩
    have h4 := image_integral Q MeasurableSet.univ 0 bell
    rw [hr, setIntegral_univ] at h4
    rw [h4, ← e2]
  have h3 := integral_bell_pos (m := m)
  rw [h2] at h3
  have hdet : |(Q : (Rn m) →L[ℝ] (Rn m)).det| ≠ 0 := left_ne_zero_of_mul h3.ne'
  have hG : GG Set.univ (A, 0) ≠ 0 := right_ne_zero_of_mul h3.ne'
  have hS : MeasurableSet {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  rw [cdf, real_eq hS, h1, cst, h2]
  field_simp

omit [Fintype L] in
/-- Linearly independent vectors have a dual system. -/
lemma exists_dual [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w) :
    ∃ e : L → Rn m, ∀ k l, ⟪w k, e l⟫ = if k = l then 1 else 0 := by
  have h : ∀ l, ∃ e : Rn m, ∀ k, ⟪w k, e⟫ = if k = l then 1 else 0 := by
    intro l
    obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hw).coord l)
    refine ⟨(InnerProductSpace.toDual ℝ (Rn m)).symm (LinearMap.toContinuousLinearMap g), fun k => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have h1 : g (Module.Basis.span hw k : Rn m) = (Module.Basis.span hw).coord l
      (Module.Basis.span hw k) := LinearMap.congr_fun hg (Module.Basis.span hw k)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Module.Basis.coe_span_apply] at h1
    refine Eq.trans h1 ?_
    simp only [eq_comm]
  choose e he using h
  exact ⟨e, fun k l => he l k⟩

/-- **Smoothness.** The normal distribution function is `C^n` in the vectors `w` and the limits `t`
at every `w` that is linearly independent, that is where the correlation matrix is nonsingular. -/
theorem contDiffAt_cdf {w₀ : L → Rn m} (hw : LinearIndependent ℝ w₀) (t₀ : L → ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun p : (L → Rn m) × (L → ℝ) => cdf p.1 p.2) (w₀, t₀) := by
  classical
  obtain ⟨e, he⟩ := exists_dual hw
  let N : (L → Rn m) × (L → ℝ) → ((Rn m) →L[ℝ] (Rn m)) := fun p =>
    ContinuousLinearMap.id ℝ _ + ∑ l, (innerSL ℝ (p.1 l - w₀ l)).smulRight (e l)
  let Q : (L → Rn m) × (L → ℝ) → ((Rn m) →L[ℝ] (Rn m)) := fun p => (N p).inverse
  let τ : (L → Rn m) × (L → ℝ) → Rn m := fun p => ∑ l, p.2 l • e l
  let C : Set (Rn m) := {x | ∀ k, ⟪w₀ k, x⟫ ≤ 0}
  have hNx : ∀ p x, N p x = x + ∑ l, ⟪p.1 l - w₀ l, x⟫ • e l := fun p x => by simp [N, inner_sub_left]
  have hC : MeasurableSet C := by
    simp only [C, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  have hN : ContDiff ℝ n N := by
    rw [contDiff_clm_apply_iff]
    intro x
    simp only [hNx]
    refine contDiff_const.add (ContDiff.sum fun l _ => ContDiff.fun_smul ?_ contDiff_const)
    refine ContDiff.inner ℝ ?_ contDiff_const
    exact ((contDiff_apply ℝ (fun _ : L => Rn m) l).comp contDiff_fst).sub contDiff_const
  have hN0 : N (w₀, t₀) = ((ContinuousLinearEquiv.refl ℝ (Rn m) : (Rn m) ≃L[ℝ] (Rn m)) :
      (Rn m) →L[ℝ] (Rn m)) := by
    ext1 x; simp [hNx]
  have hQ : ContDiffAt ℝ n Q (w₀, t₀) := by
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := n) (ContinuousLinearEquiv.refl ℝ (Rn m))
    rw [← hN0] at h1
    exact h1.comp (w₀, t₀) hN.contDiffAt
  have hQ0 : Q (w₀, t₀) = ContinuousLinearMap.id ℝ (Rn m) := by
    simp only [Q, hN0, ContinuousLinearMap.inverse_equiv]; rfl
  have hadj0 : adjR m (ContinuousLinearMap.id ℝ (Rn m)) = ContinuousLinearMap.id ℝ (Rn m) := by
    simp only [adjR, LinearMap.coe_mk, AddHom.coe_mk]
    exact ContinuousLinearMap.adjoint_id
  have hτ : ContDiffAt ℝ n τ (w₀, t₀) := by
    refine ContDiffAt.sum fun l _ => ContDiffAt.fun_smul ?_ contDiffAt_const
    exact ((contDiff_apply ℝ (fun _ : L => ℝ) l).comp contDiff_snd).contDiffAt
  have hQa : ContDiffAt ℝ n (fun p => adjR m (Q p)) (w₀, t₀) :=
    (contDiff_adjR n).contDiffAt.comp (w₀, t₀) hQ
  have hA : ContDiffAt ℝ n (fun p => (adjR m (Q p)).comp (Q p)) (w₀, t₀) := hQa.clm_comp hQ
  have hQτ : ContDiffAt ℝ n (fun p => Q p (τ p)) (w₀, t₀) := hQ.clm_apply hτ
  have hη : ContDiffAt ℝ n (fun p => adjR m (Q p) (Q p (τ p))) (w₀, t₀) := hQa.clm_apply hQτ
  have hA0 : (adjR m (Q (w₀, t₀))).comp (Q (w₀, t₀)) = ContinuousLinearMap.id ℝ (Rn m) := by
    rw [hQ0, hadj0]; rfl
  have hsm : ContDiffAt ℝ n (fun p => Real.exp (-(‖Q p (τ p)‖ ^ 2 / 2)) *
      GG C ((adjR m (Q p)).comp (Q p), adjR m (Q p) (Q p (τ p))) /
        GG Set.univ ((adjR m (Q p)).comp (Q p), 0)) (w₀, t₀) := by
    refine ContDiffAt.div (ContDiffAt.mul ?_ ?_) ?_ ?_
    · exact ((hQτ.norm_sq ℝ).div_const 2).neg.exp
    · refine ContDiffAt.comp (w₀, t₀) (g := GG C) ?_ (hA.prodMk hη)
      rw [hA0]; exact contDiffAt_GG C _ n
    · refine ContDiffAt.comp (w₀, t₀) (g := GG Set.univ) ?_ (hA.prodMk contDiffAt_const)
      rw [hA0]; exact contDiffAt_GG _ _ n
    · rw [hA0]; exact GG_univ_pos.ne'
  refine hsm.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p in 𝓝 (w₀, t₀), N p ∈ Set.range
      ((↑) : ((Rn m) ≃L[ℝ] (Rn m)) → ((Rn m) →L[ℝ] (Rn m))) := by
    refine hN.continuous.continuousAt.eventually ?_
    rw [hN0]
    exact ContinuousLinearEquiv.nhds _
  filter_upwards [hev] with p ⟨M, hM⟩
  have hQp : Q p = (M.symm : (Rn m) →L[ℝ] (Rn m)) := by
    simp only [Q, ← hM, ContinuousLinearMap.inverse_equiv]
  rw [hQp]
  refine cdf_rep M.symm hC (τ p) ?_
  have hMv : ∀ v k, ⟪w₀ k, M v - τ p⟫ = ⟪p.1 k, v⟫ - p.2 k := by
    intro v k
    have h1 : M v = N p v := by rw [← hM]; rfl
    rw [h1, hNx, inner_sub_right, inner_add_right, inner_sum, inner_sum]
    simp only [inner_smul_right, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, inner_sub_left]
    ring
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image, C]
  constructor
  · intro hv
    exact ⟨M v - τ p, fun k => by rw [hMv]; linarith [hv k], by simp⟩
  · rintro ⟨x, hx, rfl⟩ k
    have h1 := hx k
    have h2 := hMv (M.symm (x + τ p)) k
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel_right] at h2
    linarith

end SL.Gauss

#print axioms SL.Gauss.contDiffAt_cdf
