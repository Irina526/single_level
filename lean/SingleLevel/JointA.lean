import SingleLevel.JointC
import SingleLevel.JointPair
import SingleLevel.MultiplyShares
import SingleLevel.GenericNormal

/-! Proposition `prop:joint` (a), the gradient of the joint violation. Nothing is assumed, Plackett's
identity is proved in `JointTurn.lean` and `JointPair.lean`. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

/-- A sum over ordered pairs as a sum over `l < k`. -/
lemma sum_pairs {L : Type} [Fintype L] [LinearOrder L] (f : L → L → ℝ) :
    ∑ l, ∑ k ∈ Finset.univ.erase l, f l k =
      ∑ p ∈ Finset.univ.filter (fun p : L × L => p.1 < p.2), (f p.1 p.2 + f p.2 p.1) := by
  have h1 : ∑ l, ∑ k ∈ Finset.univ.erase l, f l k =
      ∑ p ∈ Finset.univ.filter (fun p : L × L => p.2 ≠ p.1), f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
  have h2 : Finset.univ.filter (fun p : L × L => p.2 ≠ p.1) =
      Finset.univ.filter (fun p : L × L => p.1 < p.2) ∪
        Finset.univ.filter (fun p : L × L => p.2 < p.1) := by
    ext p; simp [ne_comm, lt_or_lt_iff_ne]
  have h3 : Disjoint (Finset.univ.filter (fun p : L × L => p.1 < p.2))
      (Finset.univ.filter (fun p : L × L => p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    exact absurd hp (not_lt.2 hp'.le)
  rw [h1, h2, Finset.sum_union h3, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp

namespace Gauss
variable {m : ℕ} {L : Type} [Fintype L] [DecidableEq L]

/-- All derivatives of the distribution function together, for unit vectors and directions that keep
them unit vectors to first order. -/
lemma fderiv_cdf_apply {w : L → Rn m} (hw : LinearIndependent ℝ w) (hu : ∀ l, ‖w l‖ = 1) (t : L → ℝ)
    {δ : L → Rn m} (hδ : ∀ l, ⟪w l, δ l⟫ = 0) (τ : L → ℝ) :
    fderiv ℝ (fun p : (L → Rn m) × (L → ℝ) => cdf p.1 p.2) (w, t) (δ, τ) =
      ∑ l, ∑ k ∈ Finset.univ.erase l, ⟪w k, δ l⟫ * pairDens w t l k +
        ∑ l, τ l * (phi (t l) * others w t l (t l)) := by
  set F : (L → Rn m) × (L → ℝ) → ℝ := fun p => cdf p.1 p.2 with hF
  have hd : HasFDerivAt F (fderiv ℝ F (w, t)) (w, t) :=
    ((contDiffAt_cdf hw t 1).differentiableAt (by norm_num)).hasFDerivAt
  have h1 : ∀ l, fderiv ℝ F (w, t) (Pi.single l (δ l), 0) =
      ∑ k ∈ Finset.univ.erase l, ⟪w k, δ l⟫ * pairDens w t l k := by
    intro l
    let c : ℝ → (L → Rn m) × (L → ℝ) := fun h => (Function.update w l (w l + h • δ l), t)
    have hc : HasDerivAt c (Pi.single l (δ l), 0) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun k => ?_) (hasDerivAt_const _ _)
      by_cases hk : k = l
      · subst hk
        simp only [Function.update_self, Pi.single_eq_same]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ k)).const_add (w k)
      · simp only [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
        exact hasDerivAt_const _ _
    have h2 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp [c])
    exact h2.unique (plackett_pair hw hu t l (hδ l))
  have h2 : ∀ l, fderiv ℝ F (w, t) (0, Pi.single l 1) = phi (t l) * others w t l (t l) := by
    intro l
    let c : ℝ → (L → Rn m) × (L → ℝ) := fun x => (w, Function.update t l x)
    have hc : HasDerivAt c (0, Pi.single l 1) (t l) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_update t l (t l))
    have h3 := hd.comp_hasDerivAt_of_eq (t l) hc (by simp [c])
    have h4 := hasDerivAt_cdf hw t l
    rw [hu l, div_one, div_one] at h4
    exact h3.unique h4
  have h3 : ((δ, τ) : (L → Rn m) × (L → ℝ)) = ∑ l, ((Pi.single l (δ l), 0) : (L → Rn m) × (L → ℝ)) +
      ∑ l, τ l • ((0, Pi.single l 1) : (L → Rn m) × (L → ℝ)) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [h3, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, h1, h2]

end Gauss

lemma normalTail_pos (x : ℝ) : 0 < normalTail x :=
  (niceTail_normal.nonneg (x + 1)).trans_lt (niceTail_normal.anti (by linarith))

lemma deriv_normalTail' (x : ℝ) : deriv normalTail x = -phi x := (normalTail_hasDeriv x).deriv

namespace Ell
variable {n m : ℕ} {J : Type*} {L : Type} (P : Ell n m J L)

/-- `φ_{lk}` of `prop:joint`, the joint density of the standardized constraints `l` and `k` at their
limits times the probability that the remaining constraints hold given both. -/
noncomputable def pair (b : L → ℝ) (z : Rn n) (l k : L) : ℝ :=
  Gauss.pairDens (P.dirs z) (fun i => P.slack b i z) l k

/-- **Proposition `prop:joint` (a), `eq:gradjoint`.** `λ_l p_l` is written with the hazard and the risk of
Theorem 17 for the normal tail, `theta` is `ϑ_l`, `pair` is `φ_{lk}` and `corr` is `K(z)`. -/
theorem hasGradientAt_jointV [Fintype L] [LinearOrder L] {b : L → ℝ} {z₀ : Rn n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hK : (P.corr z₀).det ≠ 0) :
    HasGradientAt (P.jointV b)
      (∑ l, (Mult.haz P normalTail b z₀ l * Mult.prob P normalTail b z₀ l * P.theta b z₀ l /
          P.spread l z₀) • Mult.atilde P b l z₀ -
        ∑ p ∈ Finset.univ.filter (fun p : L × L => p.1 < p.2),
          P.pair b z₀ p.1 p.2 • gradient (fun z => P.corr z p.1 p.2) z₀) z₀ := by
  have hli := (P.det_iff z₀).1 hK
  have hu : ∀ l, ‖P.dirs z₀ l‖ = 1 := fun l => P.norm_dirs (hσ l)
  -- the derivative of the standardized constraints
  have hdl : ∀ l, DifferentiableAt ℝ (fun z => P.dirs z l) z₀ := fun l =>
    ((P.hasFDerivAt_spread (hσ l)).differentiableAt.fun_inv (hσ l).ne').fun_smul
      (P.B l).differentiableAt
  let D : L → ((Rn n) →L[ℝ] (Rn m)) := fun l => fderiv ℝ (fun z => P.dirs z l) z₀
  have hD : ∀ l, HasFDerivAt (fun z => P.dirs z l) (D l) z₀ := fun l => (hdl l).hasFDerivAt
  have hinner : ∀ l k, HasFDerivAt (fun z => P.corr z l k)
      ((innerSL ℝ (P.dirs z₀ l)).comp (D k) + (innerSL ℝ (P.dirs z₀ k)).comp (D l)) z₀ := by
    intro l k
    have h1 := (hD l).inner ℝ (hD k)
    have h2 : (fun z => P.corr z l k) = fun z => ⟪P.dirs z l, P.dirs z k⟫ :=
      funext fun z => P.corr_eq z l k
    rw [h2]
    refine h1.congr_fderiv ?_
    ext x
    simp [fderivInnerCLM_apply, real_inner_comm]
  have hgrad : ∀ l k x, ⟪gradient (fun z => P.corr z l k) z₀, x⟫ =
      ⟪P.dirs z₀ l, D k x⟫ + ⟪P.dirs z₀ k, D l x⟫ := by
    intro l k x
    rw [gradient, InnerProductSpace.toDual_symm_apply, (hinner l k).fderiv]
    simp
  -- unit vectors stay unit vectors
  have horth : ∀ l x, ⟪P.dirs z₀ l, D l x⟫ = 0 := by
    intro l x
    have h1 : (fun z => P.corr z l l) =ᶠ[𝓝 z₀] fun _ => 1 := by
      filter_upwards [P.eventually_spread (hσ l)] with z hz
      rw [P.corr_eq, real_inner_self_eq_norm_sq, P.norm_dirs hz, one_pow]
    have h2 : HasFDerivAt (fun z => P.corr z l l) (0 : (Rn n) →L[ℝ] ℝ) z₀ :=
      (hasFDerivAt_const (1 : ℝ) z₀).congr_of_eventuallyEq h1
    have h3 := congrArg (fun A : (Rn n) →L[ℝ] ℝ => A x) ((hinner l l).unique h2)
    simp at h3
    linarith
  -- the chain rule
  have hS : ∀ l, HasFDerivAt (P.slack b l)
      (innerSL ℝ (-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀)) z₀ := fun l =>
    hasGradientAt_iff_hasFDerivAt.1 (Mult.hasGradientAt_slack P b (hσ l))
  let c : (Rn n) → (L → Rn m) × (L → ℝ) := fun z => (P.dirs z, fun l => P.slack b l z)
  have hc : HasFDerivAt c ((ContinuousLinearMap.pi D).prod (ContinuousLinearMap.pi fun l =>
      innerSL ℝ (-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀))) z₀ :=
    (hasFDerivAt_pi.2 fun l => hD l).prodMk (hasFDerivAt_pi.2 fun l => hS l)
  let F : (L → Rn m) × (L → ℝ) → ℝ := fun p => Gauss.cdf p.1 p.2
  have hF : HasFDerivAt F (fderiv ℝ F (c z₀)) (c z₀) :=
    ((Gauss.contDiffAt_cdf hli (fun l => P.slack b l z₀) 1).differentiableAt (by norm_num)).hasFDerivAt
  have hV : HasFDerivAt (P.jointV b) (-(fderiv ℝ F (c z₀)).comp ((ContinuousLinearMap.pi D).prod
      (ContinuousLinearMap.pi fun l =>
        innerSL ℝ (-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀)))) z₀ := by
    refine ((hF.comp z₀ hc).const_sub 1).congr_of_eventuallyEq ?_
    have : ∀ᶠ y in 𝓝 z₀, ∀ l, 0 < P.spread l y := eventually_all.2 fun l => P.eventually_spread (hσ l)
    filter_upwards [this] with y hy
    exact P.jointV_eq hy b
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hV.congr_fderiv ?_
  ext x
  have h1 := Gauss.fderiv_cdf_apply hli hu (fun l => P.slack b l z₀) (δ := fun l => D l x)
    (fun l => horth l x) (fun l => ⟪-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀, x⟫)
  have h2 : (-(fderiv ℝ F (c z₀)).comp ((ContinuousLinearMap.pi D).prod (ContinuousLinearMap.pi fun l =>
      innerSL ℝ (-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀)))) x =
      -(fderiv ℝ F (P.dirs z₀, fun l => P.slack b l z₀) (fun l => D l x,
        fun l => ⟪-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀, x⟫)) := rfl
  rw [h2, h1, sum_pairs, InnerProductSpace.toDual_apply_apply, inner_sub_left, sum_inner, sum_inner]
  have h3 : ∀ l, ⟪(Mult.haz P normalTail b z₀ l * Mult.prob P normalTail b z₀ l * P.theta b z₀ l /
      P.spread l z₀) • Mult.atilde P b l z₀, x⟫ =
      -(⟪-(P.spread l z₀)⁻¹ • Mult.atilde P b l z₀, x⟫ * (phi (P.slack b l z₀) *
        Gauss.others (P.dirs z₀) (fun l => P.slack b l z₀) l (P.slack b l z₀))) := by
    intro l
    have h4 : Mult.haz P normalTail b z₀ l * Mult.prob P normalTail b z₀ l = phi (P.slack b l z₀) := by
      rw [Mult.haz, Mult.prob, div_mul_cancel₀ _ (normalTail_pos _).ne', deriv_normalTail', neg_neg]
    rw [h4, inner_smul_left, inner_smul_left, theta]
    simp only [conj_trivial]
    ring
  have h5 : ∀ p : L × L, ⟪P.pair b z₀ p.1 p.2 • gradient (fun z => P.corr z p.1 p.2) z₀, x⟫ =
      ⟪P.dirs z₀ p.2, D p.1 x⟫ * Gauss.pairDens (P.dirs z₀) (fun l => P.slack b l z₀) p.1 p.2 +
      ⟪P.dirs z₀ p.1, D p.2 x⟫ * Gauss.pairDens (P.dirs z₀) (fun l => P.slack b l z₀) p.2 p.1 := by
    intro p
    rw [inner_smul_left, hgrad, Gauss.pairDens_symm _ _ p.2 p.1, pair]
    simp only [conj_trivial]
    ring
  simp only [h3, h5, Finset.sum_neg_distrib]
  ring

/-- **The last sentence of `prop:joint` (a).** The identity `eq:sharesid` with `V` in place of the total
risk, `p_l ϑ_l` in place of `p_l` and the additional term. It holds for every real `κ`. -/
theorem joint_shares_identity [Fintype L] [LinearOrder L] {b : L → ℝ} {ρ : ℝ} {c z₀ : Rn n}
    {y : L → ℝ} {ζ : Rn n} (hσ : ∀ l, 0 < P.spread l z₀) (hK : (P.corr z₀).det ≠ 0)
    (hy : Mult.Dual P b ρ c z₀ y ζ) (κ : ℝ) :
    -c - κ • gradient (P.jointV b) z₀ = ζ +
      ∑ l, (Mult.haz P normalTail b z₀ l / P.spread l z₀ * (Mult.wt P normalTail b y z₀ l -
        κ * (Mult.prob P normalTail b z₀ l * P.theta b z₀ l))) • Mult.atilde P b l z₀ +
      κ • ∑ p ∈ Finset.univ.filter (fun p : L × L => p.1 < p.2),
        P.pair b z₀ p.1 p.2 • gradient (fun z => P.corr z p.1 p.2) z₀ := by
  have hg : Mult.Good P normalTail b z₀ := ⟨hσ, fun l => niceTail_normal.diff _,
    fun l => normalTail_pos _, fun l => niceTail_normal.deriv_neg _⟩
  rw [(P.hasGradientAt_jointV hσ hK).gradient, hy.eq' hσ, smul_sub, Finset.smul_sum]
  have h1 : ∑ l, (Mult.haz P normalTail b z₀ l / P.spread l z₀ * (Mult.wt P normalTail b y z₀ l -
        κ * (Mult.prob P normalTail b z₀ l * P.theta b z₀ l))) • Mult.atilde P b l z₀ =
      ∑ l, y l • Mult.atilde P b l z₀ - ∑ l, κ • ((Mult.haz P normalTail b z₀ l *
        Mult.prob P normalTail b z₀ l * P.theta b z₀ l / P.spread l z₀) • Mult.atilde P b l z₀) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    have h1 := (hg.haz_pos l).ne'
    have h2 := (hσ l).ne'
    rw [Mult.wt, Mult.price]
    field_simp
  rw [h1]
  abel

end Ell
end SL

#print axioms SL.Ell.hasGradientAt_jointV
#print axioms SL.Ell.joint_shares_identity
