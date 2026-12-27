import SingleLevel.GradientsNL

/-! The conditions of `lem:gradV` and `lem:gradNL` can hold. The standard normal density satisfies condition
(iii) of `lem:gradV` and the moment condition in (i), and the constraint `‖u‖² ≤ z` with normal data
satisfies all conditions of `lem:gradNL`. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The normalizing constant `(2π)^(-d/2)`. -/
noncomputable def gc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  ((2 * Real.pi) ^ ((finrank ℝ E : ℝ) / 2))⁻¹

lemma gc_pos : 0 < gc E := inv_pos.2 (Real.rpow_pos_of_pos (by positivity) _)

/-- The radial part of the standard normal density. -/
noncomputable def gb (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) : ℝ :=
  gc E * Real.exp (-(1 / 2) * r ^ 2)

/-- The standard normal density. -/
noncomputable def gauss (u : E) : ℝ := gb E ‖u‖

lemma gauss_pos (u : E) : 0 < gauss u := mul_pos gc_pos (Real.exp_pos _)

lemma continuous_gauss : Continuous (gauss : E → ℝ) := by unfold gauss gb; fun_prop

lemma integral_exp_norm {b : ℝ} (hb : 0 < b) :
    ∫ u : E, Real.exp (-b * ‖u‖ ^ 2) = (Real.pi / b) ^ ((finrank ℝ E : ℝ) / 2) :=
  GaussianFourier.integral_rexp_neg_mul_sq_norm hb

lemma integrable_exp_norm {b : ℝ} (hb : 0 < b) : Integrable fun u : E => Real.exp (-b * ‖u‖ ^ 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_norm hb]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

lemma integral_gauss : ∫ u : E, gauss u = 1 := by
  unfold gauss gb
  rw [integral_const_mul, integral_exp_norm (by norm_num), gc, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne'

lemma integrable_gauss : Integrable (gauss : E → ℝ) := (integrable_exp_norm (by norm_num)).const_mul _

instance prob_gauss : IsProbabilityMeasure (law (gauss : E → ℝ)) := ⟨by
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_gauss (Eventually.of_forall fun u => (gauss_pos u).le),
    integral_gauss, ENNReal.ofReal_one]⟩

/-- The standard normal density satisfies condition (iii) of `lem:gradV`. -/
theorem radialBound_gauss : RadialBound (gauss : E → ℝ) (gb E) where
  meas := continuous_gauss.measurable
  nonneg u := (gauss_pos u).le
  anti := by
    intro r hr s _ hrs
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) gc_pos.le
    have : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr hrs 2
    linarith
  le u := le_rfl
  int := by
    have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := ((finrank ℝ E - 1 : ℕ) : ℝ)) (by have : (0:ℝ) ≤ ((finrank ℝ E - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                                             linarith)).const_mul (gc E)
    refine h.congr (Eventually.of_forall fun r => ?_)
    simp only [gb, Real.rpow_natCast]; ring

/-- The standard normal law has a finite first moment. -/
theorem moment_gauss : Integrable (fun u : E => ‖u‖) (law gauss) := by
  rw [law, integrable_withDensity_iff_integrable_smul₀' (f := fun u => ENNReal.ofReal (gauss u))
    (ENNReal.measurable_ofReal.comp continuous_gauss.measurable).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_exp_norm (E := E) (b := 1 / 4) (by norm_num)).const_mul (gc E)).mono'
    ?_ (Eventually.of_forall fun u => ?_)
  · exact ((ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp
      continuous_gauss.measurable)).smul measurable_norm).aestronglyMeasurable
  · rw [ENNReal.toReal_ofReal (gauss_pos u).le, smul_eq_mul, Real.norm_of_nonneg
      (mul_nonneg (gauss_pos u).le (norm_nonneg u)), gauss, gb, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ gc_pos.le
    have h1 : ‖u‖ ≤ Real.exp (1 / 4 * ‖u‖ ^ 2) := by
      have := Real.add_one_le_exp (1 / 4 * ‖u‖ ^ 2)
      nlinarith [sq_nonneg (‖u‖ / 2 - 1)]
    calc _ ≤ Real.exp (-(1 / 2) * ‖u‖ ^ 2) * Real.exp (1 / 4 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

/-- For normal data `lem:gradV` needs only (i) without the moment and (ii). -/
theorem gradVHyp_gauss {L : ℕ} {d : Fin L → Z → E} {e : Fin L → Z → ℝ} {z₀ : Z}
    (hd : ∀ l, DifferentiableAt ℝ (d l) z₀) (he : ∀ l, DifferentiableAt ℝ (e l) z₀)
    (h1 : ∀ l, d l z₀ ≠ 0 ∨ (d l z₀ = 0 ∧ e l z₀ ≠ 0))
    (h2 : ∀ l k, l ≠ k → d l z₀ ≠ 0 → d k z₀ ≠ 0 → Hyp (d l) (e l) z₀ ≠ Hyp (d k) (e k) z₀) :
    GradVHyp d e gauss (gb E) z₀ where
  prob := prob_gauss
  diff_d := hd
  diff_e := he
  notTight := h1
  moment _ := moment_gauss
  differ := h2
  bound := radialBound_gauss
  cont _ _ := Eventually.of_forall fun _ => continuous_gauss.continuousAt

/-- The constraint `‖u‖² ≤ z`. -/
def ball (z : ℝ) (u : E) : ℝ := ‖u‖ ^ 2 - z

lemma bdry_ball : bdry (ball (E := E)) 1 = Metric.sphere 0 1 := by
  ext u
  simp only [bdry, ball, mem_ofPred_eq, mem_sphere_iff_norm, sub_zero]
  constructor
  · intro h
    have : ‖u‖ ^ 2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 this
  · intro h; rw [h]; norm_num

lemma gradient_ball (u : E) : gradient (ball 1) u = (2 : ℝ) • u := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.sub_const 1
  refine h.congr_fderiv ?_
  ext v; simp

/-- The constraint `‖u‖² ≤ z` with standard normal data satisfies all conditions of `lem:gradNL`. -/
theorem gradNLHyp_ball : GradNLHyp (ball (E := E)) gauss 1 where
  prob := prob_gauss
  meas := continuous_gauss.measurable
  nonneg u := (gauss_pos u).le
  cont := by unfold ball; fun_prop
  compact := by rw [bdry_ball]; exact isCompact_sphere 0 1
  smooth u _ := by
    have : ContDiff ℝ 1 fun p : ℝ × E => ball p.1 p.2 :=
      ((contDiff_norm_sq ℝ).comp contDiff_snd).sub contDiff_fst
    exact this.contDiffAt
  grad_ne u hu := by
    rw [bdry_ball, mem_sphere_iff_norm, sub_zero] at hu
    rw [gradient_ball]
    refine smul_ne_zero two_ne_zero ?_
    rintro rfl; simp at hu
  bdd := ⟨gc E, Eventually.of_forall fun u => by
    refine mul_le_of_le_one_right gc_pos.le (Real.exp_le_one_iff.2 ?_)
    nlinarith [sq_nonneg ‖u‖]⟩
  ae_cont := Eventually.of_forall fun _ => continuous_gauss.continuousAt
  away O hO := by
    have hK : IsCompact (Metric.closedBall (0 : E) 2 \ interior O) :=
      (isCompact_closedBall 0 2).diff isOpen_interior
    have hc : Continuous fun u : E => |ball 1 u| := by unfold ball; fun_prop
    have hO' : bdry (ball (E := E)) 1 ⊆ interior O := subset_interior_iff_mem_nhdsSet.2 hO
    have hout : ∀ u : E, u ∉ Metric.closedBall (0 : E) 2 → 1 ≤ |ball 1 u| := by
      intro u hu
      rw [mem_closedBall_zero_iff, not_le] at hu
      refine le_trans ?_ (le_abs_self _)
      unfold ball; nlinarith
    rcases (Metric.closedBall (0 : E) 2 \ interior O).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun u hu => hout u fun h => ?_⟩
      have : u ∈ Metric.closedBall (0 : E) 2 \ interior O := ⟨h, fun h' => hu (interior_subset h')⟩
      rw [he] at this; exact this
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
      have hx0 : 0 < |ball 1 x| := abs_pos.2 fun h => hx.2 (hO' h)
      refine ⟨min 1 |ball 1 x|, lt_min one_pos hx0, fun u hu => ?_⟩
      by_cases h : u ∈ Metric.closedBall (0 : E) 2
      · exact (min_le_right _ _).trans (hmin ⟨h, fun h' => hu (interior_subset h')⟩)
      · exact (min_le_left _ _).trans (hout u h)
  unif O _ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hε] with z hz u _
    rw [Metric.mem_ball] at hz
    rw [Real.dist_eq] at hz ⊢
    simp only [ball]
    rwa [show ‖u‖ ^ 2 - 1 - (‖u‖ ^ 2 - z) = z - 1 by ring]

#print axioms gradVHyp_gauss
#print axioms gradNLHyp_ball

end SL.Grad
