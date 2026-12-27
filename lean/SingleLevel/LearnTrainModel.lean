import SingleLevel.LearnSplitDet
import SingleLevel.LearnTrainFamExp
import SingleLevel.LearnTrainQuad

/-! The hinge function of a trained set as a family of `LearnTrainFam`. The error `ξ_l(z(s))` is the inner
product of `v` with the unit vector `B_l z(s) / σ_l(z(s))`, so `ξ_l(z(s)) - s_l` is the inner product of
`(v, -1)` with `(B_l z(s) / σ_l(z(s)), s_l)`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} (S : Setup n m J L d)

/-- The unit vector `B_l z / σ_l(z)`. -/
noncomputable def dirz (l : L) (z : V n) : V m := (S.P.spread l z)⁻¹ • S.P.B l z

lemma err_eq (l : L) (z : V n) (v : V m) : S.err l z v = ⟪v, S.dirz l z⟫_ℝ := by
  rw [err, dirz, real_inner_smul_right, div_eq_inv_mul]

lemma norm_dirz {l : L} {z : V n} (h : 0 < S.P.spread l z) : ‖S.dirz l z‖ = 1 := by
  rw [dirz, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
  exact inv_mul_cancel₀ h.ne'

lemma contDiffAt_dirz {l : L} {z : V n} (h : 0 < S.P.spread l z) : ContDiffAt ℝ 1 (S.dirz l) z := by
  have h0 : S.P.B l z ≠ 0 := norm_pos_iff.1 h
  have h1 : ContDiffAt ℝ 1 (fun z => S.P.B l z) z := (S.P.B l).contDiff.contDiffAt
  exact ((h1.norm ℝ h0).inv h.ne').smul h1

/-- The derivative of the unit vector at `z⋆`. -/
noncomputable def dd (l : L) : (V n) →L[ℝ] (V m) := fderiv ℝ (S.dirz l) (S.z S.s₀)

/-- The derivative of the error at `z⋆`. -/
lemma fderiv_err {l : L} (h : 0 < S.P.spread l (S.z S.s₀)) (v : V m) (x : V n) :
    fderiv ℝ (fun y => S.err l y v) (S.z S.s₀) x = ⟪v, S.dd l x⟫_ℝ := by
  have h1 : HasFDerivAt (S.dirz l) (S.dd l) (S.z S.s₀) :=
    ((S.contDiffAt_dirz h).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => S.err l y v) ((innerSL ℝ v).comp (S.dd l)) (S.z S.s₀) := by
    have := (innerSL ℝ v).hasFDerivAt.comp (S.z S.s₀) h1
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [err_eq]
  rw [h2.fderiv]; simp

/-- The derivative of a unit vector is orthogonal to it. -/
lemma inner_dd {l : L} (h : 0 < S.P.spread l (S.z S.s₀)) (x : V n) :
    ⟪S.dd l x, S.dirz l (S.z S.s₀)⟫_ℝ = 0 := by
  have h1 : HasFDerivAt (S.dirz l) (S.dd l) (S.z S.s₀) :=
    ((S.contDiffAt_dirz h).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := h1.norm_sq
  have hc : Continuous fun z => S.P.spread l z := (S.P.B l).continuous.norm
  have h3 : (fun z => ‖S.dirz l z‖ ^ 2) =ᶠ[𝓝 (S.z S.s₀)] fun _ => (1 : ℝ) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with z hz
    rw [S.norm_dirz hz]; norm_num
  have h4 := h2.unique ((hasFDerivAt_const (1 : ℝ) (S.z S.s₀)).congr_of_eventuallyEq h3)
  have h5 := congrArg (fun f : (V n) →L[ℝ] ℝ => f x) h4
  simp at h5
  rw [real_inner_comm]; exact h5

variable [Fintype L]

/-- The threshold of constraint `l` as a point `(B_l z(s) / σ_l(z(s)), s_l)`. -/
noncomputable def thr (l : L) (s : L → ℝ) : W m := pr (S.dirz l (S.z s)) (s l)

/-- Its derivative at `s⋆`. -/
noncomputable def Dthr (l : L) : (L → ℝ) →L[ℝ] W m :=
  (prL m).comp
    (((S.dd l).comp S.Y).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l))

/-- The hinge functions as a family. -/
noncomputable def fam (w : L → ℝ) : Fam (V m) (W m) (L → ℝ) L where
  y := feat
  wt := w
  w₀ := fun l => S.thr l S.s₀
  u := fun l δ => S.thr l (S.s₀ + δ) - S.thr l S.s₀
  Du := S.Dthr

lemma inner_thr (l : L) (s : L → ℝ) (v : V m) : ⟪feat v, S.thr l s⟫_ℝ = S.err l (S.z s) v - s l := by
  rw [thr, inner_feat_pr, err_eq]

lemma inner_Dthr (l : L) (δ : L → ℝ) (v : V m) :
    ⟪feat v, S.Dthr l δ⟫_ℝ = ⟪v, S.dd l (S.Y δ)⟫_ℝ - δ l := by
  rw [inner_feat]; rfl

lemma hh_eq (w : L → ℝ) (δ : L → ℝ) (v : V m) :
    (S.fam w).hh δ v = S.hinge w (S.s₀ + δ) v := by
  unfold Fam.hh hinge
  refine Finset.sum_congr rfl fun l _ => ?_
  change w l * max 0 ⟪feat v, S.thr l S.s₀ + (S.thr l (S.s₀ + δ) - S.thr l S.s₀)⟫_ℝ = _
  rw [add_sub_cancel, inner_thr]

variable {S}
variable [DecidableEq L]

lemma Assumption1.pos₀ (h : S.Assumption1) (l : L) : 0 < S.P.spread l (S.z S.s₀) :=
  h.spread_pos.self_of_nhds l

lemma Assumption1.hasFDerivAt_z (h : S.Assumption1) : HasFDerivAt S.z S.Y S.s₀ :=
  (h.smooth_z.differentiableAt (by norm_num)).hasFDerivAt

lemma Assumption1.hasFDerivAt_thr (h : S.Assumption1) (l : L) :
    HasFDerivAt (S.thr l) (S.Dthr l) S.s₀ := by
  have h1 : HasFDerivAt (S.dirz l) (S.dd l) (S.z S.s₀) :=
    ((S.contDiffAt_dirz (h.pos₀ l)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun s => S.dirz l (S.z s)) ((S.dd l).comp S.Y) S.s₀ :=
    h1.comp S.s₀ h.hasFDerivAt_z
  have h3 : HasFDerivAt (fun s : L → ℝ => s l)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l) S.s₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l).hasFDerivAt
  exact hasFDerivAt_pr h2 h3

/-- **The hinge functions of the note satisfy the conditions of the expansion.** Nothing is assumed on
the law beyond the note. -/
theorem Assumption1.fam_ok (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (w : L → ℝ) :
    (S.fam w).Ok S.μ := by
  have := hS.prob
  refine ⟨measurable_feat, memLp_feat hM.memLp, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · change S.thr l (S.s₀ + 0) - S.thr l S.s₀ = 0
    rw [add_zero, sub_self]
  · have h1 : HasFDerivAt (fun δ : L → ℝ => S.s₀ + δ) (ContinuousLinearMap.id ℝ (L → ℝ)) 0 :=
      (hasFDerivAt_id (0 : L → ℝ)).const_add S.s₀
    have h2 : HasFDerivAt (S.thr l) (S.Dthr l) (S.s₀ + 0) := by
      rw [add_zero]; exact h.hasFDerivAt_thr l
    have h3 := (HasFDerivAt.comp (0 : L → ℝ) h2 h1).sub_const (S.thr l S.s₀)
    exact h3
  · obtain ⟨C, hC, hq⟩ := quad_feat hS.spherical hM.memLp hS.tail (S.norm_dirz (h.pos₀ l))
      ((h.smooth_tail l).differentiableAt (by norm_num))
    exact ⟨C, 1 / 2, hC, by norm_num, hq⟩
  · change S.μ {v | ⟪feat v, S.thr l S.s₀⟫_ℝ = 0} = 0
    have h1 : {v : V m | ⟪feat v, S.thr l S.s₀⟫_ℝ = 0} =
        {v | ⟪v, S.dirz l (S.z S.s₀)⟫_ℝ = S.s₀ l} := by
      ext v
      simp only [Set.mem_ofPred_eq, inner_thr, err_eq, sub_eq_zero]
    rw [h1]
    refine hS.spherical.hyper _ (fun h0 => ?_) _
    have := S.norm_dirz (h.pos₀ l)
    rw [h0, norm_zero] at this
    norm_num at this

end Setup
end Learn
end SL
