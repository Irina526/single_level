import SingleLevel.JointCdf
import SingleLevel.Normal

/-! The derivative of the normal distribution function in one limit is the density of this constraint
at its limit times the probability that the other constraints hold given that it is at its limit. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {L : Type}

/-- The coordinate of a standard normal vector along a unit vector `u` can be redrawn. So
`v - ⟪u, v⟫ u + r u` with `v` standard normal is the law of the vector given that its coordinate
along `u` is `r`. -/
lemma redraw {u : Rn m} (hu : ‖u‖ = 1) :
    ((stdGaussian (Rn m)).prod (gaussianReal 0 1)).map
      (fun q => q.1 - ⟪u, q.1⟫ • u + q.2 • u) = stdGaussian (Rn m) := by
  have hm : Measurable fun q : (Rn m) × ℝ => q.1 - ⟪u, q.1⟫ • u + q.2 • u := by fun_prop
  have : IsProbabilityMeasure (((stdGaussian (Rn m)).prod (gaussianReal 0 1)).map
      (fun q => q.1 - ⟪u, q.1⟫ • u + q.2 • u)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ q : (Rn m) × ℝ, Complex.exp (⟪q.1 - ⟪u, q.1⟫ • u + q.2 • u, ξ⟫ * Complex.I) =
      Complex.exp (⟪q.1, ξ - ⟪u, ξ⟫ • u⟫ * Complex.I) * Complex.exp ((⟪u, ξ⟫ : ℝ) * q.2 * Complex.I) := by
    intro q
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, real_inner_comm u q.1]
    simp only [conj_trivial]
    push_cast; ring
  simp_rw [h1]
  rw [integral_prod_mul (f := fun v : Rn m => Complex.exp (⟪v, ξ - ⟪u, ξ⟫ • u⟫ * Complex.I))
    (g := fun r : ℝ => Complex.exp ((⟪u, ξ⟫ : ℝ) * r * Complex.I)), ← charFun_apply,
    ← charFun_apply_real, charFun_stdGaussian, charFun_stdGaussian, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have h2 : ‖ξ - ⟪u, ξ⟫ • u‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪u, ξ⟫ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hu, real_inner_comm, mul_one,
      Real.norm_eq_abs, sq_abs]; ring
  have h3 : ((‖ξ - ⟪u, ξ⟫ • u‖ : ℂ)) ^ 2 = (‖ξ‖ : ℂ) ^ 2 - (⟪u, ξ⟫ : ℂ) ^ 2 := by exact_mod_cast h2
  rw [h3]; push_cast; ring

/-- The unit vector of constraint `l`. -/
noncomputable def unit (w : L → Rn m) (l : L) : Rn m := ‖w l‖⁻¹ • w l

/-- The probability that all constraints except `l` hold given that the standardized constraint `l` has
the value `r`. -/
noncomputable def others (w : L → Rn m) (t : L → ℝ) (l : L) (r : ℝ) : ℝ :=
  (stdGaussian (Rn m)).real
    {v | ∀ k, k ≠ l → ⟪w k, v - ⟪unit w l, v⟫ • unit w l + r • unit w l⟫ ≤ t k}

lemma norm_unit {w : L → Rn m} {l : L} (h : w l ≠ 0) : ‖unit w l‖ = 1 := by
  rw [unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The other constraints form a problem of the same kind. -/
lemma others_eq (w : L → Rn m) (t : L → ℝ) (l : L) (r : ℝ) : others w t l r =
    cdf (fun k : {k // k ≠ l} => w k - ⟪w k, unit w l⟫ • unit w l)
      (fun k => t k - r * ⟪w k, unit w l⟫) := by
  rw [others, cdf]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Subtype.forall]
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_left,
    inner_smul_left]
  simp only [conj_trivial]
  constructor <;> intro h <;> linarith [mul_comm ⟪w k, unit w l⟫ ⟪unit w l, v⟫]

/-- Removing the component along one of them keeps the other vectors linearly independent. -/
lemma li_others {w : L → Rn m} (hw : LinearIndependent ℝ w) (l : L) :
    LinearIndependent ℝ fun k : {k // k ≠ l} => w k - ⟪w k, unit w l⟫ • unit w l := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h1 := linearIndependent_iff'.1 hw (insert l (s.map (Function.Embedding.subtype _)))
    (fun k => if h : k ≠ l then g ⟨k, h⟩ else
      -(∑ j ∈ s, g j * ⟪w j, unit w l⟫) * ‖w l‖⁻¹) ?_ i ?_
  · simpa [i.2] using h1
  · have hl : l ∉ s.map (Function.Embedding.subtype _) := by simp
    rw [Finset.sum_insert hl, Finset.sum_map]
    simp only [ne_eq, not_true_eq_false, dite_false, Function.Embedding.subtype_apply]
    have h2 : ∀ j ∈ s, (if h : ¬ (j : L) = l then g ⟨j, h⟩ else
        -(∑ j ∈ s, g j * ⟪w j, unit w l⟫) * ‖w l‖⁻¹) • w j = g j • w j := fun j _ => by
      simp [j.2]
    rw [Finset.sum_congr rfl h2, ← hg]
    simp only [smul_sub, Finset.sum_sub_distrib, neg_mul, neg_smul]
    have h3 : ∑ j ∈ s, g j • ⟪w j, unit w l⟫ • unit w l =
        ((∑ j ∈ s, g j * ⟪w j, unit w l⟫) * ‖w l‖⁻¹) • w l := by
      rw [Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [unit, smul_smul, smul_smul]
    rw [h3]; abel
  · simp only [ne_eq, Finset.mem_insert, Finset.mem_map]
    exact Or.inr ⟨i, hi, rfl⟩

/-- Integration over the value of constraint `l`. -/
lemma cdf_slice [Finite L] {w : L → Rn m} {t : L → ℝ} {l : L} (h : w l ≠ 0) :
    cdf w t = ∫ r in Set.Iic (t l / ‖w l‖), phi r * others w t l r := by
  have hu := norm_unit h
  have hpos : 0 < ‖w l‖ := norm_pos_iff.2 h
  set S : Set (Rn m) := {v | ∀ k, ⟪w k, v⟫ ≤ t k} with hSdef
  have hS : MeasurableSet S := by
    rw [hSdef, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  let f : (Rn m) × ℝ → Rn m := fun q => q.1 - ⟪unit w l, q.1⟫ • unit w l + q.2 • unit w l
  have hf : Measurable f := by simp only [f]; fun_prop
  have hwl : ∀ q, ⟪w l, f q⟫ = ‖w l‖ * q.2 := by
    intro q
    have h1 : w l = ‖w l‖ • unit w l := by rw [unit, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    conv_lhs => rw [h1]
    simp only [f]
    rw [inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    simp
  have h1 : cdf w t = ((stdGaussian (Rn m)).prod (gaussianReal 0 1)).real (f ⁻¹' S) := by
    rw [← map_measureReal_apply hf hS]
    exact congrArg (fun μ : Measure (Rn m) => μ.real S) (redraw hu).symm
  have h2 : ∀ r : ℝ, (stdGaussian (Rn m)).real ((fun v => (v, r)) ⁻¹' (f ⁻¹' S)) =
      (Set.Iic (t l / ‖w l‖)).indicator (fun r => others w t l r) r := by
    intro r
    by_cases hr : r ∈ Set.Iic (t l / ‖w l‖)
    · rw [Set.indicator_of_mem hr, others]
      congr 1
      ext v
      simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq]
      refine forall_congr' fun k => ⟨fun h _ => h, fun h => ?_⟩
      by_cases hk : k = l
      · subst hk
        rw [hwl]
        have := (le_div_iff₀ hpos).1 hr
        linarith
      · exact h hk
    · rw [Set.indicator_of_notMem hr]
      have : (fun v => (v, r)) ⁻¹' (f ⁻¹' S) = ∅ := by
        ext v
        simp only [Set.mem_preimage, hSdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        have h3 := hv l
        rw [hwl] at h3
        exact hr ((le_div_iff₀ hpos).2 (by linarith))
      rw [this, measureReal_empty]
  rw [h1, measureReal_def, Measure.prod_apply_symm (hf hS),
    ← integral_toReal ?_ (ae_of_all _ fun r => measure_lt_top _ _)]
  swap
  · exact (measurable_measure_prodMk_right (hf hS)).aemeasurable
  have h4 : ∀ r : ℝ, ((stdGaussian (Rn m)) ((fun v => (v, r)) ⁻¹' (f ⁻¹' S))).toReal =
      (Set.Iic (t l / ‖w l‖)).indicator (fun r => others w t l r) r := h2
  simp_rw [h4]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : r ∈ Set.Iic (t l / ‖w l‖)
  · simp only [Set.indicator_of_mem hr, smul_eq_mul]; rfl
  · simp only [Set.indicator_of_notMem hr, smul_zero]

/-- The probability of the other constraints is continuous in the value of constraint `l`. -/
lemma continuous_others [Fintype L] {w : L → Rn m} (hw : LinearIndependent ℝ w) (t : L → ℝ) (l : L) :
    Continuous (others w t l) := by
  classical
  rw [continuous_iff_continuousAt]
  intro r
  have h1 := (contDiffAt_cdf (li_others hw l) (fun k => t k - r * ⟪w k, unit w l⟫) 0).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => ((fun k : {k // k ≠ l} => w k - ⟪w k, unit w l⟫ • unit w l),
      fun k : {k // k ≠ l} => t k - r * ⟪w k, unit w l⟫)) r := by fun_prop
  have h3 := ContinuousAt.comp (f := fun r : ℝ =>
    ((fun k : {k // k ≠ l} => w k - ⟪w k, unit w l⟫ • unit w l),
      fun k : {k // k ≠ l} => t k - r * ⟪w k, unit w l⟫)) (x := r) h1 h2
  exact h3.congr (Eventually.of_forall fun r => (others_eq w t l r).symm)

/-- Linearly independent constraints hold together with positive probability. -/
lemma cdf_pos [Fintype L] {w : L → Rn m} (hw : LinearIndependent ℝ w) (t : L → ℝ) : 0 < cdf w t := by
  classical
  obtain ⟨e, he⟩ := exists_dual hw
  have hopen : IsOpen {v : Rn m | ∀ k, ⟪w k, v⟫ < t k} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  refine (real_pos_of_isOpen hopen ⟨∑ l, (t l - 1) • e l, fun k => ?_⟩).trans_le
    (measureReal_mono fun v hv k => (hv k).le)
  rw [inner_sum]
  simp [inner_smul_right, he]

lemma others_pos [Fintype L] {w : L → Rn m} (hw : LinearIndependent ℝ w) (t : L → ℝ) (l : L) (r : ℝ) :
    0 < others w t l r := by
  classical
  rw [others_eq]; exact cdf_pos (li_others hw l) _

lemma others_congr {w : L → Rn m} {t t' : L → ℝ} {l : L} (h : ∀ k, k ≠ l → t k = t' k) (r : ℝ) :
    others w t l r = others w t' l r := by
  rw [others, others]
  congr 1
  ext v
  exact forall_congr' fun k => imp_congr_right fun hk => by rw [h k hk]

lemma others_le_one (w : L → Rn m) (t : L → ℝ) (l : L) (r : ℝ) : others w t l r ≤ 1 :=
  measureReal_le_one

/-- The derivative of an integral up to a moving limit. -/
lemma hasDerivAt_Iic {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (fun x => ∫ r in Set.Iic x, f r) (f x) x := by
  have h : (fun x => ∫ r in Set.Iic x, f r) =
      fun x => (∫ r in Set.Iic (0 : ℝ), f r) + ∫ t in (0 : ℝ)..x, f t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _

/-- **The derivative in one limit.** It is the density of constraint `l` at its limit times the
probability that all other constraints hold given that constraint `l` is at its limit. -/
theorem hasDerivAt_cdf [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t : L → ℝ) (l : L) : HasDerivAt (fun x => cdf w (Function.update t l x))
      (phi (t l / ‖w l‖) * others w t l (t l / ‖w l‖) / ‖w l‖) (t l) := by
  have hwl : w l ≠ 0 := hw.ne_zero l
  have hpos : 0 < ‖w l‖ := norm_pos_iff.2 hwl
  have h1 : (fun x => cdf w (Function.update t l x)) =
      fun x => ∫ r in Set.Iic (x / ‖w l‖), phi r * others w t l r := by
    funext x
    rw [cdf_slice hwl, Function.update_self]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [others_congr (t' := t) fun k hk => Function.update_of_ne hk _ _]
  have hc : Continuous fun r => phi r * others w t l r := phi_cont.mul (continuous_others hw t l)
  have hi : Integrable fun r => phi r * others w t l r := by
    refine phi_int.mono' hc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (phi_pos r) (others_pos hw t l r))]
    exact mul_le_of_le_one_right (phi_pos r).le (others_le_one w t l r)
  rw [h1]
  have h2 := (hasDerivAt_Iic hc hi (t l / ‖w l‖)).comp (t l) ((hasDerivAt_id (t l)).div_const ‖w l‖)
  rw [mul_one_div] at h2
  exact h2

end SL.Gauss

#print axioms SL.Gauss.hasDerivAt_cdf
