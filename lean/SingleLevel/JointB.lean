import SingleLevel.JointC

/-! Proposition `prop:joint` (b) and the remark on the set `U*` of Appendix `app:elliptical`. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace

namespace SL

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

namespace Gauss
variable {m : ℕ} {L : Type}

/-- The normal distribution function depends on the vectors `w` only through their inner products. -/
lemma cdf_congr_gram [Finite L] {w w' : L → Rn m} (h : ∀ l k, ⟪w l, w k⟫_ℝ = ⟪w' l, w' k⟫_ℝ)
    (t : L → ℝ) : cdf w t = cdf w' t := by
  have := Fintype.ofFinite L
  let W : (L → Rn m) → (Rn m) → EuclideanSpace ℝ L := fun w v => WithLp.toLp 2 fun l => ⟪w l, v⟫_ℝ
  have hW : ∀ w, Measurable (W w) := fun w => by simp only [W]; fun_prop
  have hlaw : (stdGaussian (Rn m)).map (W w) = (stdGaussian (Rn m)).map (W w') := by
    have h1 : ∀ w, IsProbabilityMeasure ((stdGaussian (Rn m)).map (W w)) := fun w =>
      (Measure.isProbabilityMeasure_map_iff (hW w).aemeasurable).2 inferInstance
    have h2 := h1 w
    have h3 := h1 w'
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    have h4 : ∀ w : L → Rn m, charFun ((stdGaussian (Rn m)).map (W w)) ξ =
        Complex.exp (-‖∑ l, ξ l • w l‖ ^ 2 / 2) := by
      intro w
      rw [← charFun_stdGaussian, charFun_apply, charFun_apply,
        integral_map (hW w).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [W]
      congr 3
      rw [PiLp.inner_apply, inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_smul_right, real_inner_comm (w l) v]
      simp
    rw [h4, h4]
    have h5 : ‖∑ l, ξ l • w l‖ ^ 2 = ‖∑ l, ξ l • w' l‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h]
    have h6 : ((‖∑ l, ξ l • w l‖ : ℂ)) ^ 2 = (‖∑ l, ξ l • w' l‖ : ℂ) ^ 2 := by exact_mod_cast h5
    rw [h6]
  have hS : MeasurableSet {y : EuclideanSpace ℝ L | ∀ l, y l ≤ t l} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (by fun_prop) measurable_const
  have h7 : ∀ w : L → Rn m, cdf w t = ((stdGaussian (Rn m)).map (W w)).real {y | ∀ l, y l ≤ t l} :=
    fun w => by rw [map_measureReal_apply (hW w) hS]; rfl
  rw [h7, h7, hlaw]

lemma cdf_mono (w : L → Rn m) {t t' : L → ℝ} (h : ∀ l, t l ≤ t' l) : cdf w t ≤ cdf w t' :=
  measureReal_mono fun _ hv l => (hv l).trans (h l)

/-- A single constraint. -/
lemma cdf_le_Phi [Finite L] {w : L → Rn m} (t : L → ℝ) {l : L} (h : ‖w l‖ = 1) : cdf w t ≤ Phi (t l) := by
  have hm : Measurable fun v : Rn m => ⟪w l, v⟫_ℝ := by fun_prop
  have hP : IsProbabilityMeasure ((stdGaussian (Rn m)).map fun v => ⟪w l, v⟫_ℝ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 : (stdGaussian (Rn m)).map (fun v => ⟪w l, v⟫_ℝ) = gaussianReal 0 1 := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
    have h2 := charFun_stdGaussian (E := Rn m) (ξ • w l)
    rw [charFun_apply, norm_smul, h, mul_one, Real.norm_eq_abs] at h2
    have h3 : ((|ξ| : ℝ) : ℂ) ^ 2 = (ξ : ℂ) ^ 2 := by exact_mod_cast sq_abs ξ
    rw [h3] at h2
    calc _ = _ := integral_congr_ae (ae_of_all _ fun v => by
          rw [inner_smul_right, real_inner_comm]; push_cast; ring_nf)
      _ = _ := h2
      _ = _ := by congr 1; push_cast; ring
  rw [Phi, ← h1, map_measureReal_apply hm measurableSet_Iic]
  exact measureReal_mono fun v hv => hv l

end Gauss

lemma Phi_zero_le {x : ℝ} (hx : x ≤ 0) : Phi x ≤ 1 / 2 := by
  have h1 : (gaussianReal 0 1).real (Set.Iic x) = (gaussianReal 0 1).real (Set.Ici (-x)) := by
    have h2 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h2]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]; constructor <;> intro h <;> linarith
  have h3 : (gaussianReal 0 1).real (Set.Iic x) + (gaussianReal 0 1).real (Set.Ici (-x)) ≤ 1 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h4 : (gaussianReal 0 1).real (Set.Iic x) = (gaussianReal 0 1).real (Set.Iio x) :=
      (measureReal_congr Iio_ae_eq_Iic).symm
    rw [h4, ← measureReal_union (Set.disjoint_left.2 fun y hy hy' => by
      simp only [Set.mem_Iio, Set.mem_Ici] at hy hy'; linarith) measurableSet_Ici]
    exact measureReal_le_one
  rw [Phi]; linarith

namespace Ell
variable {n m : ℕ} {J : Type*} {L : Type} (P : Ell n m J L)

/-- **Proposition `prop:joint` (b).** The correlations are the same for all decisions in `Z` and all
spreads are positive on `Z`. `z₁` is any decision in `Z` and names the common correlation matrix, so
`G(s) = Gauss.cdf (P.dirs z₁) s` is the probability that all constraints with slack vector `s` hold. -/
theorem joint_protection [Finite L] {b : L → ℝ} {ε : ℝ} (hε : ε < 1 / 2)
    (hσ : ∀ z ∈ P.Z, ∀ l, 0 < P.spread l z)
    (hK : ∀ z ∈ P.Z, ∀ z' ∈ P.Z, P.corr z = P.corr z') {z₁ : Rn n} (hz₁ : z₁ ∈ P.Z)
    {z : Rn n} (hz : z ∈ P.Z) :
    P.jointV b z ≤ ε ↔
      ∃ s : L → ℝ, (∀ l, 0 ≤ s l) ∧ 1 - Gauss.cdf (P.dirs z₁) s ≤ ε ∧ P.RCFeas s b z := by
  have h1 : P.jointV b z = 1 - Gauss.cdf (P.dirs z₁) (fun l => P.slack b l z) := by
    rw [P.jointV_eq (hσ z hz), Gauss.cdf_congr_gram fun l k => ?_]
    rw [← corr_eq, ← corr_eq, hK z hz z₁ hz₁]
  rw [h1]
  constructor
  · intro h
    refine ⟨fun l => P.slack b l z, fun l => ?_, h, hz, fun l => ?_⟩
    · by_contra hneg
      push Not at hneg
      have h2 := Gauss.cdf_le_Phi (w := P.dirs z₁) (fun l => P.slack b l z) (P.norm_dirs (hσ z₁ hz₁ l))
      have h3 := Phi_zero_le hneg.le
      linarith
    · have := (hσ z hz l).ne'
      change ⟪P.a l, z⟫_ℝ + P.slack b l z * P.spread l z ≤ b l
      rw [slack, div_mul_cancel₀ _ this]; linarith
  · rintro ⟨s, -, hs, -, hf⟩
    have h2 : ∀ l, s l ≤ P.slack b l z := fun l => by
      rw [slack, le_div_iff₀ (hσ z hz l)]; linarith [hf l]
    linarith [Gauss.cdf_mono (P.dirs z₁) h2]

/-- `V(z) = 1 - G(s(z))` at a decision `z` with the same correlation matrix as `z₁`. -/
theorem jointV_eq_of_corr [Finite L] {b : L → ℝ} {z z₁ : Rn n} (h : ∀ l, 0 < P.spread l z)
    (hK : P.corr z = P.corr z₁) :
    P.jointV b z = 1 - Gauss.cdf (P.dirs z₁) (fun l => P.slack b l z) := by
  rw [P.jointV_eq h, Gauss.cdf_congr_gram (w' := P.dirs z₁) fun l k => ?_]
  rw [← corr_eq, ← corr_eq, hK]

/-! ### The set `U*` -/

/-- The standard normal data `v` for which `z` satisfies all uncertain constraints. The set `U*` of the
paper is its image under `Σ^{1/2}`, which is one-to-one. -/
def Ustar (b : L → ℝ) (z : Rn n) : Set (Rn m) := {v | ∀ l, ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ ≤ b l}

/-- `z` is robust for the set `U` of data. -/
def RobustFor (U : Set (Rn m)) (b : L → ℝ) (z : Rn n) : Prop :=
  z ∈ P.Z ∧ ∀ v ∈ U, ∀ l, ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ ≤ b l

/-- The data fall outside `U*` with the probability of a joint violation of `z*`. -/
theorem ustar_prob (b : L → ℝ) (z : Rn n) : (stdGaussian (Rn m)).real (P.Ustar b z)ᶜ = P.jointV b z := by
  rw [jointV]; congr 1; ext v; simp [Ustar]

/-- **The remark after `prop:joint` and the text of `app:elliptical`.** `z*` is robust for `U*`, every
decision that is robust for `U*` fails only outside `U*` and so has at most the joint violation of `z*`,
and every solution of the robust problem of `U*` costs at most as much as `z*`. No condition on the
spreads or the correlations is needed. -/
theorem ustar_optimal {b : L → ℝ} {zs : Rn n} (hz : zs ∈ P.Z) :
    P.RobustFor (P.Ustar b zs) b zs ∧
    (∀ z, P.RobustFor (P.Ustar b zs) b z →
      {v | ∃ l, b l < ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ} ⊆ (P.Ustar b zs)ᶜ ∧
        P.jointV b z ≤ P.jointV b zs) ∧
    ∀ c z, P.RobustFor (P.Ustar b zs) b z →
      (∀ z', P.RobustFor (P.Ustar b zs) b z' → ⟪c, z⟫_ℝ ≤ ⟪c, z'⟫_ℝ) → ⟪c, z⟫_ℝ ≤ ⟪c, zs⟫_ℝ := by
  have h0 : P.RobustFor (P.Ustar b zs) b zs := ⟨hz, fun v hv => hv⟩
  have h1 : ∀ z, P.RobustFor (P.Ustar b zs) b z →
      {v | ∃ l, b l < ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ} ⊆ (P.Ustar b zs)ᶜ := by
    rintro z hr v ⟨l, hl⟩ hv
    exact absurd (hr.2 v hv l) (not_le.2 hl)
  refine ⟨h0, fun z hr => ⟨h1 z hr, ?_⟩, fun c z _ hopt => hopt zs h0⟩
  rw [← ustar_prob P b zs]
  exact measureReal_mono (h1 z hr)

/-- If `Z` is bounded, the robust problem of `U*` has a solution, so the last claim is not empty. -/
theorem ustar_exists {b : L → ℝ} {zs : Rn n} (hz : zs ∈ P.Z) (hZ : Bornology.IsBounded P.Z) (c : Rn n) :
    ∃ z, P.RobustFor (P.Ustar b zs) b z ∧
      ∀ z', P.RobustFor (P.Ustar b zs) b z' → ⟪c, z⟫_ℝ ≤ ⟪c, z'⟫_ℝ := by
  have hcl : IsClosed {z | P.RobustFor (P.Ustar b zs) b z} := by
    have : {z | P.RobustFor (P.Ustar b zs) b z} = (⋂ j, {z | ⟪P.d j, z⟫_ℝ ≤ P.δ j}) ∩
        ⋂ v ∈ P.Ustar b zs, ⋂ l, {z | ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ ≤ b l} := by
      ext z; simp [RobustFor, Z, Feas]
    rw [this]
    refine (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun l =>
        isClosed_le (by fun_prop) continuous_const)
  have hcomp : IsCompact {z | P.RobustFor (P.Ustar b zs) b z} :=
    Metric.isCompact_of_isClosed_isBounded hcl (hZ.subset fun z hz => hz.1)
  obtain ⟨z, h1, h2⟩ := hcomp.exists_isMinOn ⟨zs, P.ustar_optimal (b := b) hz |>.1⟩
    (by fun_prop : Continuous fun z : Rn n => ⟪c, z⟫_ℝ).continuousOn
  exact ⟨z, h1, fun y hy => h2 hy⟩

end Ell
end SL

#print axioms SL.Ell.joint_protection
#print axioms SL.Ell.ustar_optimal
#print axioms SL.Ell.ustar_exists
