import SingleLevel.LearnSplitInst
import SingleLevel.ConvexHess
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Exponential

/-! Laws for the instance of `LearnSplitInst.lean`. With standard normal data all hypotheses of Theorem 1
hold. With the two-sided exponential law on `ℝ` all hypotheses of Corollary 2 hold, and `ε = 0`. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-! Normal data. -/

lemma contDiff_normalTail : ContDiff ℝ 2 Mult.normalTail := by
  have h1 : ContDiff ℝ 1 (deriv Mult.normalTail) := by
    have h2 : deriv Mult.normalTail = fun x => -((√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
      funext x; rw [(Mult.normalTail_hasDeriv x).deriv, phi_eq]
    rw [h2]; fun_prop
  have h3 : ContDiff ℝ (1 + 1) Mult.normalTail :=
    contDiff_succ_iff_deriv.2 ⟨fun x => (Mult.normalTail_hasDeriv x).differentiableAt, by simp, h1⟩
  exact h3.of_le (by norm_num)

lemma normalTail_deriv₂ : deriv (deriv Mult.normalTail) 1 = phi 1 := by
  have h2 : deriv Mult.normalTail = fun x => -phi x :=
    funext fun x => (Mult.normalTail_hasDeriv x).deriv
  have h3 : HasDerivAt (fun x => -phi x) (-(-1 * phi 1)) 1 := (phi_hasDeriv 1).neg
  rw [h2, h3.deriv]; ring

lemma moments_normal {n m d : ℕ} {J L : Type*} (S : Setup n m J L d) (h : S.μ = stdGaussian (V m)) :
    S.Moments := by
  have hG : IsGaussian S.μ := by rw [h]; infer_instance
  have h2 : MemLp id 2 S.μ := IsGaussian.memLp_two_id
  refine ⟨h2, by rw [h]; exact integral_id_stdGaussian, fun x y => ?_⟩
  have h3 := covarianceBilin_apply_eq_cov h2 x y
  have h4 : covarianceBilin S.μ x y = ⟪x, y⟫_ℝ := by rw [h, covarianceBilin_stdGaussian]; rfl
  rw [← h4, h3]
  congr 1 <;> funext v <;> exact real_inner_comm _ _

/-- Standard normal data and orthogonal directions. -/
noncomputable def instN : Setup 2 2 (Fin 0) (Fin 2) 1 :=
  inst (fun l => EuclideanSpace.single l 1) (stdGaussian (V 2)) Mult.normalTail

/-- **All hypotheses of Theorem 1 hold for an instance with normal data and uncorrelated constraints.** -/
theorem instN_ok : instN.Assumption1 ∧ instN.Law ∧ instN.Moments ∧ instN.Uncorr := by
  refine ⟨?_, ⟨?_, Mult.spherical_stdGaussian, Mult.isTail_normal⟩, moments_normal _ rfl, ?_⟩
  · refine inst_assumption1 (fun l => by simp) contDiff_normalTail.contDiffAt ?_ ?_
      (Mult.normalTail_pos 1)
    · rw [(Mult.normalTail_hasDeriv 1).deriv]; exact neg_neg_of_pos (phi_pos 1)
    · rw [normalTail_deriv₂]; exact (phi_pos 1).le
  · change IsProbabilityMeasure (stdGaussian (V 2)); infer_instance
  · exact inst_uncorr (by simp [EuclideanSpace.inner_single_left])

/-- Data with a given law exist. -/
theorem exists_sample {m : ℕ} (μ : Measure (V m)) [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (v : ℕ → Ω → V m),
      IsProbabilityMeasure Pr ∧ IsSample μ v Pr := by
  obtain ⟨Ω, hΩ, Pr, v, -, h1, h2, h3⟩ := exists_iid ℕ μ
  exact ⟨Ω, hΩ, Pr, v, h3, h1, h2⟩

/-- **Theorem 1(a) for the instance, with nothing assumed.** For normal data there are price splits, and
the loss of these has the limit law of the note. -/
theorem instN_limit : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Pr : Measure Ω) (v : ℕ → Ω → V 2)
    (_ : IsProbabilityMeasure Pr) (𝒩 : Set (Fin 2 → ℝ)) (ρ : ℕ → ℝ) (ŝ : ℕ → Ω → Fin 2 → ℝ),
    IsSample (stdGaussian (V 2)) v Pr ∧ 𝒩 ∈ 𝓝 instN.s₀ ∧ Tendsto ρ atTop (𝓝 0) ∧
      instN.IsPriceSplit instN.haz ρ 𝒩 v Pr ŝ ∧
        TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (instN.cost (ŝ N ω) - instN.cost instN.s₀))
          atTop instN.half (fun _ => Pr) (multivariateGaussian 0 (instN.covX instN.Gam)) := by
  obtain ⟨Ω, hΩ, Pr, v, hPr, hv⟩ := exists_sample (stdGaussian (V 2))
  obtain ⟨h1, h2, -, -⟩ := instN_ok
  obtain ⟨𝒰, h𝒰, h3⟩ := h1.theorem1a h2 hv (X := id) (Pr' := multivariateGaussian 0
    (instN.covX instN.Gam)) HasLaw.id
  obtain ⟨⟨ρ, -, hρ, h4⟩, h5⟩ := h3 𝒰 h𝒰 le_rfl
  obtain ⟨ŝ, -, hm, h6⟩ := h4 ρ (Eventually.of_forall fun _ => le_rfl)
  exact ⟨Ω, hΩ, Pr, v, hPr, 𝒰, ρ, ŝ, hv, h𝒰, hρ, h6, h5 ρ hρ ŝ h6 fun N => (hm N).aemeasurable⟩

/-! The two-sided exponential law on `V 1`. -/

/-- The unit vector of `V 1`. -/
noncomputable def e₁ : V 1 := EuclideanSpace.single 0 1

lemma norm_e₁ : ‖e₁‖ = 1 := by simp [e₁]

/-- With probability one half `t e₁` and with probability one half `-t e₁`, for `t` exponential. -/
noncomputable def lap : Measure (V 1) :=
  (1 / 2 : ℝ≥0∞) • (expMeasure 1).map (fun t => t • e₁) +
    (1 / 2 : ℝ≥0∞) • (expMeasure 1).map (fun t => -(t • e₁))

lemma lap_apply {s : Set (V 1)} (hs : MeasurableSet s) :
    lap s = 1 / 2 * expMeasure 1 {t | t • e₁ ∈ s} + 1 / 2 * expMeasure 1 {t | -(t • e₁) ∈ s} := by
  rw [lap, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
  rfl

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

instance : IsProbabilityMeasure lap := ⟨by
  rw [lap_apply MeasurableSet.univ]
  simp [ENNReal.inv_two_add_inv_two]⟩

lemma expMeasure_singleton (x : ℝ) : expMeasure 1 {x} = 0 := by
  have : expMeasure 1 ≪ volume := withDensity_absolutelyContinuous _ _
  exact this (by simp)

lemma eq_smul_e₁ (v : V 1) : v = ⟪v, e₁⟫_ℝ • e₁ := by
  ext i; fin_cases i; simp [e₁, EuclideanSpace.inner_single_right]

theorem spherical_lap : Mult.Spherical lap := by
  refine ⟨fun R => ?_, fun e he x => ?_⟩
  · have h1 : R e₁ = e₁ ∨ R e₁ = -e₁ := by
      have h2 := eq_smul_e₁ (R e₁)
      have h3 : |⟪R e₁, e₁⟫_ℝ| = 1 := by
        have h4 := congrArg norm h2
        rw [R.norm_map, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs] at h4
        exact h4.symm
      rcases (abs_eq (by norm_num)).1 h3 with h4 | h4 <;> rw [h4] at h2
      · left; rw [h2]; simp
      · right; rw [h2]; simp
    ext s hs
    have hm : Measurable R := R.continuous.measurable
    rw [Measure.map_apply hm hs, lap_apply (hm hs), lap_apply hs]
    simp only [Set.mem_preimage, map_neg, map_smul]
    rcases h1 with h1 | h1 <;> rw [h1]
    simp only [smul_neg, neg_neg]
    exact add_comm _ _
  · have hc : ⟪e₁, e⟫_ℝ ≠ 0 := fun h0 => he (by
      rw [eq_smul_e₁ e, real_inner_comm, h0, zero_smul])
    rw [lap_apply (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    have h1 : {t : ℝ | t • e₁ ∈ {v : V 1 | ⟪v, e⟫_ℝ = x}} = {x / ⟪e₁, e⟫_ℝ} := by
      ext t
      simp only [Set.mem_ofPred_eq, real_inner_smul_left, Set.mem_singleton_iff]
      exact (eq_div_iff hc).symm
    have h2 : {t : ℝ | -(t • e₁) ∈ {v : V 1 | ⟪v, e⟫_ℝ = x}} = {-x / ⟪e₁, e⟫_ℝ} := by
      ext t
      simp only [Set.mem_ofPred_eq, inner_neg_left, real_inner_smul_left, Set.mem_singleton_iff]
      rw [eq_div_iff hc]
      constructor <;> intro h <;> linarith
    rw [h1, h2, expMeasure_singleton, expMeasure_singleton]; simp

/-- The tail of the law. -/
noncomputable def lapTail (x : ℝ) : ℝ := lap.real {v | x < ⟪v, e₁⟫_ℝ}

lemma isTail_lap : Mult.IsTail lap lapTail := spherical_lap.isTail norm_e₁

lemma lapTail_eq {x : ℝ} (hx : 0 < x) : lapTail x = 1 / 2 * Real.exp (-1 * x) := by
  have h1 : ∀ t : ℝ, ⟪t • e₁, e₁⟫_ℝ = t := fun t => by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e₁]; ring
  have h2 : (expMeasure 1).real {t : ℝ | x < t} = Real.exp (-1 * x) := by
    have h3 := probReal_compl_eq_one_sub (μ := expMeasure 1) (measurableSet_Iic (a := x))
    have h4 := cdf_expMeasure_eq one_pos x
    rw [cdf_eq_real, ite_eq_left hx.le] at h4
    rw [h4, Set.compl_Iic] at h3
    change (expMeasure 1).real (Set.Ioi x) = _
    rw [h3]; ring_nf
  have h5 : expMeasure 1 {t : ℝ | x < -t} = 0 := by
    have h4 := cdf_expMeasure_eq one_pos 0
    rw [cdf_eq_real, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self, measureReal_eq_zero_iff]
      at h4
    exact measure_mono_null (fun t (ht : x < -t) => by
      change t ≤ 0; linarith) h4
  have hs : MeasurableSet {v : V 1 | x < ⟪v, e₁⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  rw [lapTail, measureReal_def, lap_apply hs]
  simp only [Set.mem_ofPred_eq, inner_neg_left, h1, h5, mul_zero, add_zero]
  rw [ENNReal.toReal_mul, ← measureReal_def, h2]; simp

/-- One constraint fails for large `v`, the other one for large `-v`. -/
noncomputable def instE : Setup 2 1 (Fin 0) (Fin 2) 1 := inst ![e₁, -e₁] lap lapTail

lemma norm_dirs (l : Fin 2) : ‖(![e₁, -e₁] : Fin 2 → V 1) l‖ = 1 := by
  fin_cases l <;> simp [norm_e₁]

/-- **All hypotheses of Corollary 2 hold for an instance with an exponential tail.** -/
theorem instE_ok : instE.Assumption1 ∧ instE.Law ∧ instE.ExpTail 1 := by
  have h1 : lapTail =ᶠ[𝓝 1] fun x => 1 / 2 * Real.exp (-1 * x) := by
    filter_upwards [lt_mem_nhds one_pos] with x hx using lapTail_eq hx
  have hT : instE.ExpTail 1 := fun _ => ⟨1 / 2, h1⟩
  have hp : 0 < lapTail 1 := by rw [lapTail_eq one_pos]; positivity
  obtain ⟨h2, h3⟩ := hT.derivs 0
  change deriv lapTail 1 = -1 * lapTail 1 at h2
  change deriv (deriv lapTail) 1 = 1 ^ 2 * lapTail 1 at h3
  refine ⟨?_, ⟨inferInstanceAs (IsProbabilityMeasure lap), spherical_lap, isTail_lap⟩, hT⟩
  refine inst_assumption1 norm_dirs ?_ (by rw [h2]; linarith) (by rw [h3]; linarith) hp
  exact ContDiffAt.congr_of_eventuallyEq (by fun_prop) h1

lemma instE_failSet (l : Fin 2) :
    instE.failSet l instE.s₀ = {v | 1 < ⟪v, (![e₁, -e₁] : Fin 2 → V 1) l⟫_ℝ} := by
  ext v
  have hv : vf 1 = 2 := by norm_num [vf]
  have h1 : instE.err l (instE.z instE.s₀) v = ⟪v, (![e₁, -e₁] : Fin 2 → V 1) l⟫_ℝ := by
    have h2 : (instE.z instE.s₀) l = 2 := hv
    have h3 : instE.P.B l (instE.z instE.s₀) = (![e₁, -e₁] : Fin 2 → V 1) l := by
      change (1 / 2 : ℝ) • (⟪EuclideanSpace.single l (1 : ℝ), instE.z instE.s₀⟫_ℝ •
        (![e₁, -e₁] : Fin 2 → V 1) l) = _
      rw [inner_e, h2, smul_smul]; norm_num
    rw [Setup.err, h3, instE, inst_spread norm_dirs]
    change _ / (|(instE.z instE.s₀) l| / 2) = _
    rw [h2]; norm_num
  change 1 < instE.err l (instE.z instE.s₀) v ↔ _
  rw [h1]; rfl

open scoped Matrix.Norms.L2Operator in
/-- In this instance `ε = 0`, because the two constraints never fail together. -/
theorem instE_eps : instE.eps = 0 := by
  have h0 : instE.failSet 0 instE.s₀ ∩ instE.failSet 1 instE.s₀ = ∅ := by
    rw [instE_failSet, instE_failSet]
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    simp at h1 h2
    linarith
  have h1 : instE.olap = 0 := by
    ext l k
    rw [Setup.olap, Matrix.of_apply]
    fin_cases l <;> fin_cases k <;> simp [h0, Set.inter_comm (instE.failSet 1 instE.s₀)]
  rw [Setup.eps, h1]; exact norm_zero

end Learn
end SL

