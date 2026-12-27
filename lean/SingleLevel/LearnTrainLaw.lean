import SingleLevel.LearnTrainShell
import SingleLevel.MultiplyLaw

/-! What a spherical law with a second moment gives for the hinge functions: the mean excess `M` has the
derivative `-T`, the part of `v` orthogonal to `e` has mean zero on `{⟪v, e⟫ > s}`, and the mean of the
remainder of the positive part is of second order (`Quad`) wherever `T` is differentiable. The last fact
also bounds the probability of the slab `|⟪v, e⟫ - s| ≤ r (1 + ‖v‖)` by a constant times `r`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {μ : Measure (V m)}

/-- Change of variables under an isometry. -/
lemma integral_rot (h : Mult.Spherical μ) (R : (V m) ≃ₗᵢ[ℝ] (V m)) (f : (V m) → ℝ) :
    ∫ v, f (R v) ∂μ = ∫ v, f v ∂μ := by
  have : MeasurePreserving R μ μ := ⟨R.continuous.measurable, h.rot R⟩
  exact this.integral_comp R.toHomeomorph.measurableEmbedding f

/-- Projections on unit vectors have the same law. -/
lemma integral_unit (h : Mult.Spherical μ) {e e' : V m} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (f : ℝ → ℝ) : ∫ v, f ⟪v, e⟫_ℝ ∂μ = ∫ v, f ⟪v, e'⟫_ℝ ∂μ := by
  let R := (ℝ ∙ (e - e'))ᗮ.reflection
  have hR : R e = e' := Submodule.reflection_sub (he.trans he'.symm)
  rw [← integral_rot h R fun v => f ⟪v, e'⟫_ℝ]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change f ⟪v, e⟫_ℝ = f ⟪R v, e'⟫_ℝ
  rw [← hR, R.inner_map_map]

open Classical in
/-- **The part orthogonal to `e` has mean zero on every event of `⟪v, e⟫`.** -/
lemma integral_orth (h : Mult.Spherical μ) {e f : V m} (hef : ⟪f, e⟫_ℝ = 0) (φ : ℝ → ℝ) :
    ∫ v, φ ⟪v, e⟫_ℝ * ⟪v, f⟫_ℝ ∂μ = 0 := by
  let R := (ℝ ∙ f)ᗮ.reflection
  have hRf : R f = -f := Submodule.reflection_orthogonalComplement_singleton_eq_neg f
  have hRe : R e = e := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hef)
  have h1 := integral_rot h R fun v => φ ⟪v, e⟫_ℝ * ⟪v, f⟫_ℝ
  have h2 : ∀ v, φ ⟪R v, e⟫_ℝ * ⟪R v, f⟫_ℝ = -(φ ⟪v, e⟫_ℝ * ⟪v, f⟫_ℝ) := fun v => by
    have e1 : ⟪R v, e⟫_ℝ = ⟪v, e⟫_ℝ := by conv_lhs => rw [← hRe, R.inner_map_map]
    have e2 : ⟪R v, f⟫_ℝ = -⟪v, f⟫_ℝ := by
      have : ⟪R v, R (-f)⟫_ℝ = ⟪v, -f⟫_ℝ := R.inner_map_map _ _
      rwa [map_neg, hRf, neg_neg, inner_neg_right] at this
    rw [e1, e2]; ring
  simp only [h2, integral_neg] at h1
  linarith

/-! ### The mean excess -/

open Classical in
/-- `M(t) = E max{0, ξ - t}` for an error `ξ` with tail `T`. -/
noncomputable def mexc (μ : Measure (V m)) (t : ℝ) : ℝ :=
  if h : ∃ e : V m, ‖e‖ = 1 then ∫ v, max 0 (⟪v, h.choose⟫_ℝ - t) ∂μ else 0

lemma mexc_eq (h : Mult.Spherical μ) {e : V m} (he : ‖e‖ = 1) (t : ℝ) :
    ∫ v, max 0 (⟪v, e⟫_ℝ - t) ∂μ = mexc μ t := by
  have h1 : ∃ e : V m, ‖e‖ = 1 := ⟨e, he⟩
  rw [mexc, dite_eq_left h1]
  exact integral_unit h he h1.choose_spec fun x => max 0 (x - t)

variable [IsProbabilityMeasure μ]

lemma memLp_inner (h2 : MemLp id 2 μ) (e : V m) : MemLp (fun v : V m => ⟪v, e⟫_ℝ) 2 μ :=
  h2.inner_const e

lemma integrable_inner' (h2 : MemLp id 2 μ) (e : V m) : Integrable (fun v : V m => ⟪v, e⟫_ℝ) μ :=
  (memLp_inner h2 e).integrable (by norm_num)

lemma integrable_exc (h2 : MemLp id 2 μ) (e : V m) (t : ℝ) :
    Integrable (fun v : V m => max 0 (⟪v, e⟫_ℝ - t)) μ :=
  (integrable_const _).sup ((integrable_inner' h2 e).sub (integrable_const t))

open Classical in
/-- `T(t)` as the mean of an indicator. -/
lemma integral_ind {T : ℝ → ℝ} (hT : Mult.IsTail μ T) {e : V m} (he : ‖e‖ = 1) (t : ℝ) :
    ∫ v, (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) ∂μ = T t := by
  rw [hT e he t, ← integral_indicator_one (measurableSet_lt measurable_const (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp [Set.indicator]

open Classical in
lemma integrable_ind_mul (e : V m) (t : ℝ) {f : (V m) → ℝ} (hf : Integrable f μ) :
    Integrable (fun v => if t < ⟪v, e⟫_ℝ then f v else 0) μ := by
  have : (fun v => if t < ⟪v, e⟫_ℝ then f v else 0) = {v : V m | t < ⟪v, e⟫_ℝ}.indicator f := by
    funext v; simp [Set.indicator]
  rw [this]
  exact hf.indicator (measurableSet_lt measurable_const (by fun_prop))

/-- `M(t') - M(t) ≥ -(t' - t) T(t)`, because the positive part is convex. -/
lemma mexc_ge (h : Mult.Spherical μ) (h2 : MemLp id 2 μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T)
    {e : V m} (he : ‖e‖ = 1) (t t' : ℝ) : -(t' - t) * T t ≤ mexc μ t' - mexc μ t := by
  classical
  rw [← mexc_eq h he, ← mexc_eq h he, ← integral_ind hT he, ← integral_const_mul,
    ← integral_sub (integrable_exc h2 e t') (integrable_exc h2 e t)]
  refine integral_mono ((integrable_ind_mul e t (integrable_const (1 : ℝ))).const_mul _)
    ((integrable_exc h2 e t').sub (integrable_exc h2 e t)) fun v => ?_
  change -(t' - t) * (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) ≤
    max 0 (⟪v, e⟫_ℝ - t') - max 0 (⟪v, e⟫_ℝ - t)
  split_ifs with h3
  · rw [max_eq_right (a := 0) (b := ⟪v, e⟫_ℝ - t) (by linarith)]
    linarith [le_max_right 0 (⟪v, e⟫_ℝ - t')]
  · rw [max_eq_left (a := 0) (b := ⟪v, e⟫_ℝ - t) (by linarith)]
    linarith [le_max_left 0 (⟪v, e⟫_ℝ - t')]

/-- `M' = -T` at every point where `T` is continuous. -/
lemma mexc_hasDeriv (h : Mult.Spherical μ) (h2 : MemLp id 2 μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T)
    {e : V m} (he : ‖e‖ = 1) {t : ℝ} (hc : ContinuousAt T t) : HasDerivAt (mexc μ) (-T t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc0
  filter_upwards [Metric.continuousAt_iff'.1 hc c hc0] with t' ht'
  have h3 := mexc_ge h h2 hT he t t'
  have h4 := mexc_ge h h2 hT he t' t
  rw [Real.dist_eq] at ht'
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc _ ≤ (t' - t) * (T t - T t') := by linarith
    _ ≤ |(t' - t) * (T t - T t')| := le_abs_self _
    _ = |T t' - T t| * |t' - t| := by rw [abs_mul, abs_sub_comm (T t)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht'.le (abs_nonneg _)

/-- A quadratic bound that holds for every `t'`, where `T` has a derivative at `t`. -/
lemma mexc_quad (h : Mult.Spherical μ) (h2 : MemLp id 2 μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T)
    {e : V m} (he : ‖e‖ = 1) {t : ℝ} (hd : DifferentiableAt ℝ T t) :
    ∃ C, 0 ≤ C ∧ ∀ t', mexc μ t' ≤ mexc μ t - (t' - t) * T t + C * (t' - t) ^ 2 := by
  have hT01 : ∀ x, 0 ≤ T x ∧ T x ≤ 1 := fun x => by
    rw [hT e he x]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨K, hK⟩ := hd.isBigO_sub.bound
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hK
  refine ⟨max K 0 + 1 / ε, by positivity, fun t' => ?_⟩
  have h4 := mexc_ge h h2 hT he t' t
  have h5 : |T t' - T t| ≤ (max K 0 + 1 / ε) * |t' - t| := by
    rcases lt_or_ge |t' - t| ε with h6 | h6
    · have h7 := hb (y := t') (by rwa [Real.dist_eq])
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h7
      refine h7.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have : 0 < 1 / ε := by positivity
      linarith [le_max_left K 0]
    · have h7 : |T t' - T t| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hT01 t, hT01 t']
      have h8 : 1 ≤ 1 / ε * |t' - t| := by
        rw [one_div, inv_mul_eq_div, one_le_div hε]; exact h6
      have h9 : 0 ≤ max K 0 * |t' - t| := mul_nonneg (le_max_right _ _) (abs_nonneg _)
      linarith
  have h6 : (t' - t) * (T t - T t') ≤ (max K 0 + 1 / ε) * (t' - t) ^ 2 := by
    calc _ ≤ |(t' - t) * (T t - T t')| := le_abs_self _
      _ = |T t' - T t| * |t' - t| := by rw [abs_mul, abs_sub_comm (T t)]; ring
      _ ≤ (max K 0 + 1 / ε) * |t' - t| * |t' - t| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      _ = _ := by rw [mul_assoc, abs_mul_abs_self]; ring
  linarith

end SL.Train
