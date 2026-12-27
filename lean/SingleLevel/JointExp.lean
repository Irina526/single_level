import Mathlib

/-! Integrals of an exponential family, `p ↦ ∫ exp (T x p) • g x`, are smooth in the parameter `p`. This
gives the smoothness of the normal distribution function in its limits and its correlation matrix. -/

open MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace SL.ExpFam

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]

/-- The exponential integral exists near `p`. -/
def Good (μ : Measure X) (T : X → E →L[ℝ] ℝ) (p : E) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Integrable (fun x => Real.exp (T x p + r * ‖T x‖)) μ

/-- `g` grows more slowly than every exponential of the statistic. -/
def Slow {F : Type} [NormedAddCommGroup F] (T : X → E →L[ℝ] ℝ) (g : X → F) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C * Real.exp (r * ‖T x‖)

/-- The integral. -/
noncomputable def G {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X)
    (T : X → E →L[ℝ] ℝ) (g : X → F) (p : E) : F := ∫ x, Real.exp (T x p) • g x ∂μ

variable {μ : Measure X} {T : X → E →L[ℝ] ℝ}

lemma apply_le (x : X) (p q : E) : T x q ≤ T x p + ‖q - p‖ * ‖T x‖ := by
  have h1 : T x q = T x p + T x (q - p) := by rw [map_sub]; ring
  have h2 := (le_abs_self _).trans ((T x).le_opNorm (q - p))
  rw [h1]; linarith

lemma meas_exp (hT : AEStronglyMeasurable T μ) (p : E) (r : ℝ) :
    AEStronglyMeasurable (fun x => Real.exp (T x p + r * ‖T x‖)) μ :=
  Real.continuous_exp.comp_aestronglyMeasurable
    ((hT.apply_continuousLinearMap p).add (hT.norm.const_mul r))

lemma Good.eventually (hT : AEStronglyMeasurable T μ) {p : E} (h : Good μ T p) :
    ∀ᶠ q in 𝓝 p, Good μ T q := by
  obtain ⟨r, hr, hint⟩ := h
  filter_upwards [Metric.ball_mem_nhds p (half_pos hr)] with q hq
  rw [mem_ball_iff_norm] at hq
  refine ⟨r / 2, half_pos hr, hint.mono' (meas_exp hT q _) (ae_of_all _ fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.2 ?_
  have := apply_le (T := T) x p q
  nlinarith [mul_le_mul_of_nonneg_right hq.le (norm_nonneg (T x))]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Slow.next {g : X → F} (hg : Slow T g) : Slow T fun x => (T x).smulRight (g x) := by
  intro r hr
  obtain ⟨C, hC⟩ := hg (r / 2) (half_pos hr)
  refine ⟨2 / r * |C|, fun x => ?_⟩
  have h1 : ‖T x‖ ≤ 2 / r * Real.exp (r / 2 * ‖T x‖) := by
    have h2 := Real.add_one_le_exp (r / 2 * ‖T x‖)
    have h3 : ‖T x‖ = 2 / r * (r / 2 * ‖T x‖) := by field_simp
    calc ‖T x‖ = 2 / r * (r / 2 * ‖T x‖) := h3
      _ ≤ 2 / r * Real.exp (r / 2 * ‖T x‖) := by gcongr; linarith
  have h4 : ‖g x‖ ≤ |C| * Real.exp (r / 2 * ‖T x‖) :=
    (hC x).trans (by gcongr; exact le_abs_self C)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  calc ‖T x‖ * ‖g x‖ ≤ (2 / r * Real.exp (r / 2 * ‖T x‖)) * (|C| * Real.exp (r / 2 * ‖T x‖)) := by
        gcongr
    _ = 2 / r * |C| * Real.exp (r * ‖T x‖) := by
        rw [show r * ‖T x‖ = r / 2 * ‖T x‖ + r / 2 * ‖T x‖ by ring, Real.exp_add]; ring

lemma meas_next (hT : AEStronglyMeasurable T μ) {g : X → F} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x => (T x).smulRight (g x)) μ := by
  have hc : Continuous fun q : (E →L[ℝ] ℝ) × F => q.1.smulRight q.2 :=
    isBoundedBilinearMap_smulRight.continuous
  exact hc.comp_aestronglyMeasurable (hT.prodMk hg)

lemma integrable (hT : AEStronglyMeasurable T μ) {g : X → F} (hg : AEStronglyMeasurable g μ)
    (hs : Slow T g) {p : E} (hp : Good μ T p) : Integrable (fun x => Real.exp (T x p) • g x) μ := by
  obtain ⟨r, hr, hint⟩ := hp
  obtain ⟨C, hC⟩ := hs r hr
  refine (hint.const_mul C).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (Real.continuous_exp.comp_aestronglyMeasurable (hT.apply_continuousLinearMap p)).smul hg
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add]
    calc Real.exp (T x p) * ‖g x‖ ≤ Real.exp (T x p) * (C * Real.exp (r * ‖T x‖)) := by
          gcongr; exact hC x
      _ = _ := by ring

/-- The derivative has the same form, with the statistic as a further factor. -/
lemma hasFDerivAt (hT : AEStronglyMeasurable T μ) {g : X → F} (hg : AEStronglyMeasurable g μ)
    (hs : Slow T g) {p : E} (hp : Good μ T p) :
    HasFDerivAt (G μ T g) (G μ T (fun x => (T x).smulRight (g x)) p) p := by
  have hp' := hp
  obtain ⟨r, hr, hint⟩ := hp
  obtain ⟨C, hC⟩ := hs.next (r / 2) (half_pos hr)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun p x => Real.exp (T x p) • g x)
    (F' := fun p x => Real.exp (T x p) • (T x).smulRight (g x))
    (bound := fun x => C * Real.exp (T x p + r * ‖T x‖))
    (Metric.ball_mem_nhds p (half_pos hr)) ?_ (integrable hT hg hs hp') ?_ ?_ (hint.const_mul C) ?_
  · exact Eventually.of_forall fun q =>
      (Real.continuous_exp.comp_aestronglyMeasurable (hT.apply_continuousLinearMap q)).smul hg
  · exact (Real.continuous_exp.comp_aestronglyMeasurable (hT.apply_continuousLinearMap p)).smul
      (meas_next hT hg)
  · refine ae_of_all _ fun x q hq => ?_
    rw [mem_ball_iff_norm] at hq
    have h1 : T x q ≤ T x p + r / 2 * ‖T x‖ := (apply_le x p q).trans (by gcongr)
    have h2 : 0 ≤ C * Real.exp (r / 2 * ‖T x‖) := (norm_nonneg _).trans (hC x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (T x q) * ‖(T x).smulRight (g x)‖
        ≤ Real.exp (T x p + r / 2 * ‖T x‖) * (C * Real.exp (r / 2 * ‖T x‖)) := by
          gcongr; exact hC x
      _ = C * Real.exp (T x p + r * ‖T x‖) := by
          rw [show T x p + r * ‖T x‖ = (T x p + r / 2 * ‖T x‖) + r / 2 * ‖T x‖ by ring,
            Real.exp_add (T x p + r / 2 * ‖T x‖)]; ring
  · refine ae_of_all _ fun x q _ => ?_
    have h1 : HasFDerivAt (fun p => Real.exp (T x p)) (Real.exp (T x q) • T x) q :=
      (T x).hasFDerivAt.exp
    convert h1.smul_const (g x) using 1
    ext v; simp [mul_smul]

/-- **Smoothness.** All derivatives exist where the exponential integral exists near the parameter. -/
theorem contDiffAt (hT : AEStronglyMeasurable T μ) (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : X → F}, AEStronglyMeasurable g μ → Slow T g → ∀ {p : E}, Good μ T p →
    ContDiffAt ℝ n (G μ T g) p := by
  induction n with
  | zero =>
    intro F _ _ g hg hs p hp
    refine contDiffAt_zero.2 ⟨{q | Good μ T q}, hp.eventually hT, fun q hq =>
      (hasFDerivAt hT hg hs hq).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    intro F _ _ g hg hs p hp
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, hp.eventually hT, fun q hq =>
      hasFDerivAt hT hg hs hq⟩, ih (meas_next hT hg) hs.next hp⟩

lemma slow_const (c : F) : Slow T fun _ => c := fun r hr => ⟨‖c‖, fun x =>
  le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩

end SL.ExpFam

#print axioms SL.ExpFam.contDiffAt
