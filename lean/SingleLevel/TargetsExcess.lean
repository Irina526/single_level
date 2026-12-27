import SingleLevel.TargetsTest
import SingleLevel.GenericNormal
import SingleLevel.MultiplyLaw

/-! Appendix `app:targets`, Remark `rem:excess`, for one normal constraint `a(z) + σ(z) ξ ≤ 0` and the
excess with threshold zero. -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace

namespace SL.Targets

lemma normalTail_atTop : Tendsto normalTail atTop (𝓝 0) := by
  have h1 := (tendsto_cdf_atTop (gaussianReal 0 1)).const_sub 1
  rw [sub_self] at h1
  exact h1.congr fun x => by rw [normalTail, Phi, cdf_eq_real]

lemma phi_atTop : Tendsto phi atTop (𝓝 0) := by
  have h1 := phi_tendsto.comp tendsto_neg_atTop_atBot
  exact h1.congr fun x => by simp [phi_eq]

/-- `∫_{x > ρ} (a + b x) φ(x) dx = a T(ρ) + b φ(ρ)` if `a + b x ≥ 0` for `x ≥ ρ`. -/
lemma integral_linear_phi {a b ρ : ℝ} (h : ∀ x ∈ Ioi ρ, 0 ≤ a + b * x) :
    ∫ x in Ioi ρ, (a + b * x) * phi x = a * normalTail ρ + b * phi ρ := by
  have hd : ∀ x, HasDerivAt (fun x => -(a * normalTail x + b * phi x)) ((a + b * x) * phi x) x := by
    intro x
    have := (((normalTail_hasDeriv x).const_mul a).add ((phi_hasDeriv x).const_mul b)).neg
    convert this using 1; ring
  have hl : Tendsto (fun x => -(a * normalTail x + b * phi x)) atTop (𝓝 0) := by
    have := ((normalTail_atTop.const_mul a).add (phi_atTop.const_mul b)).neg
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
    (fun x hx => mul_nonneg (h x hx) (phi_pos x).le) hl]
  ring

/-- The excess of a normal constraint, `E (a + b ξ)⁺ = a T(-a/b) + b φ(-a/b)`. -/
theorem excess_normal {a b : ℝ} (hb : 0 < b) :
    ∫ x, max (a + b * x) 0 ∂(gaussianReal 0 1) = a * normalTail (-a / b) + b * phi (-a / b) := by
  have h0 : ∀ x, x ∈ Ioi (-a / b) ↔ 0 < a + b * x := fun x => by
    rw [mem_Ioi, div_lt_iff₀ hb]; constructor <;> intro h <;> linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_linear_phi (ρ := -a / b) fun x hx => ((h0 x).1 hx).le,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioi (-a / b)
  · simp only [indicator_of_mem hx, max_eq_left ((h0 x).1 hx).le, smul_eq_mul, phi]; ring
  · have : a + b * x ≤ 0 := not_lt.1 fun h => hx ((h0 x).2 h)
    simp only [indicator_of_notMem hx, max_eq_right this, smul_zero]

/-- **Remark `rem:excess`, the scenario.** The mean of `ξ` given a failure is `φ(ρ)/T(ρ)`, which is
larger than `ρ`. -/
theorem mean_given_failure (ρ : ℝ) : ρ < phi ρ / normalTail ρ ∧ (0 < ρ →
    (∫ x in Ioi ρ, x ∂(gaussianReal 0 1)) / (gaussianReal 0 1).real (Ioi ρ) = phi ρ / normalTail ρ) := by
  have hT : ∀ x, 0 < normalTail x := fun x => Mult.normalTail_pos x
  constructor
  · have hd : ∀ x, HasDerivAt (fun x => phi x - x * normalTail x) (-normalTail x) x := fun x => by
      have := (phi_hasDeriv x).sub ((hasDerivAt_id x).mul (normalTail_hasDeriv x))
      refine (this.congr_deriv ?_)
      simp only [id]; ring
    have hanti : StrictAnti fun x => phi x - x * normalTail x := strictAnti_of_deriv_neg fun x => by
      rw [(hd x).deriv]; exact neg_neg_of_pos (hT x)
    have h1 := hanti (lt_add_one ρ)
    have h2 := mills (-(ρ + 1))
    have h3 : Phi (-(ρ + 1)) = normalTail (ρ + 1) := by
      have := Mult.ellTail_normal.symm (ρ + 1)
      have h4 : Mult.normalTail (-(ρ + 1)) = 1 - Phi (-(ρ + 1)) := rfl
      have h5 : Mult.normalTail (ρ + 1) = normalTail (ρ + 1) := rfl
      rw [h4, h5] at this; linarith
    have h4 : phi (-(ρ + 1)) = phi (ρ + 1) := by simp only [phi_eq, even_two.neg_pow]
    rw [h3, h4] at h2
    rw [lt_div_iff₀ (hT ρ)]
    simp only at h1
    linarith
  · intro hρ
    rw [← normalTail_eq, ← integral_indicator measurableSet_Ioi,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1
    have h1 := integral_linear_phi (a := 0) (b := 1) (ρ := ρ) fun x hx => by
      have : ρ < x := hx
      linarith
    rw [zero_mul, zero_add, one_mul] at h1
    rw [← h1, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioi ρ
    · simp only [indicator_of_mem hx, smul_eq_mul, phi]; ring
    · simp only [indicator_of_notMem hx, smul_zero]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **`eq:gradV` for the excess of one normal constraint.** At a tight constraint `a + ρ σ = 0` the
gradient is `T(ρ) (∇a + φ(ρ)/T(ρ) ∇σ)`, the gradient of the constraint at the mean of the data given a
failure. -/
theorem gradient_excess {a σ : E → ℝ} {z₀ : E} {ρ : ℝ} (ha : DifferentiableAt ℝ a z₀)
    (hσ : DifferentiableAt ℝ σ z₀) (h0 : 0 < σ z₀) (htight : a z₀ + ρ * σ z₀ = 0) :
    gradient (fun z => ∫ x, max (a z + σ z * x) 0 ∂(gaussianReal 0 1)) z₀ =
      normalTail ρ • (gradient a z₀ + (phi ρ / normalTail ρ) • gradient σ z₀) := by
  have hT : normalTail ρ ≠ 0 := (Mult.normalTail_pos ρ).ne'
  have hr : -a z₀ / σ z₀ = ρ := by rw [div_eq_iff h0.ne']; linarith
  have h1 : (fun z => ∫ x, max (a z + σ z * x) 0 ∂(gaussianReal 0 1)) =ᶠ[𝓝 z₀]
      fun z => a z * normalTail (-a z / σ z) + σ z * phi (-a z / σ z) := by
    filter_upwards [hσ.continuousAt.eventually (lt_mem_nhds h0)] with z hz using excess_normal hz
  -- the inner derivative cancels
  obtain ⟨r', hr'⟩ : ∃ r' : E →L[ℝ] ℝ, HasFDerivAt (fun z => -a z / σ z) r' z₀ := by
    have h2 : DifferentiableAt ℝ (fun z => -a z * (σ z)⁻¹) z₀ := ha.neg.mul (hσ.inv h0.ne')
    exact ⟨_, h2.hasFDerivAt⟩
  have d1 : HasFDerivAt (fun z => normalTail (-a z / σ z)) (-phi ρ • r') z₀ := by
    have h2 : HasDerivAt normalTail (-phi ρ) (-a z₀ / σ z₀) := by rw [hr]; exact normalTail_hasDeriv ρ
    exact HasDerivAt.comp_hasFDerivAt (h₂ := normalTail) (f := fun z => -a z / σ z) z₀ h2 hr'
  have d2 : HasFDerivAt (fun z => phi (-a z / σ z)) ((-ρ * phi ρ) • r') z₀ := by
    have h2 : HasDerivAt phi (-ρ * phi ρ) (-a z₀ / σ z₀) := by rw [hr]; exact phi_hasDeriv ρ
    exact h2.comp_hasFDerivAt z₀ hr'
  have d := (ha.hasFDerivAt.mul d1).add (hσ.hasFDerivAt.mul d2)
  have h2 : fderiv ℝ (fun z => ∫ x, max (a z + σ z * x) 0 ∂(gaussianReal 0 1)) z₀ =
      normalTail ρ • fderiv ℝ a z₀ + phi ρ • fderiv ℝ σ z₀ := by
    rw [h1.fderiv_eq]
    refine d.fderiv.trans ?_
    ext v
    simp only [hr, add_apply, smul_apply, smul_eq_mul]
    have : a z₀ = -(ρ * σ z₀) := by linarith
    rw [this]; ring
  have h3 : ∀ c d : ℝ, ∀ f g : E →L[ℝ] ℝ, (InnerProductSpace.toDual ℝ E).symm (c • f + d • g) =
      c • (InnerProductSpace.toDual ℝ E).symm f + d • (InnerProductSpace.toDual ℝ E).symm g := by
    intro c d f g
    rw [map_add, map_smulₛₗ, map_smulₛₗ]; simp
  rw [gradient, h2, h3, smul_add, smul_smul, mul_div_cancel₀ _ hT]
  rfl

/-- **Remark `rem:excess`, the failed test.** One tight constraint with a positive dual price `y`, a
goal without average cost (`h = t`), and `m = φ(ρ)/T(ρ)`. If one size passes the test for the excess, a
nontrivial combination of `∇a` and `∇σ` is a difference of two regular normals. So one size fails the
test unless such a combination lies in the span of the normal cone. -/
theorem excess_fails {Z : Set E} {t V : E → ℝ} {z₀ ga gσ ζ : E} {ρ m y ω κ : ℝ} (hy : 0 < y)
    (hm : ρ < m) (hζ : ζ ∈ RegNormal Z z₀) (hkkt : -gradient t z₀ = y • (ga + ρ • gσ) + ζ)
    (hV : gradient V z₀ = ω • (ga + m • gσ)) (htest : Test Z t V κ z₀) :
    ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ ∃ v ∈ RegNormal Z z₀, ∃ w ∈ RegNormal Z z₀,
      c₁ • ga + c₂ • gσ = v - w := by
  refine ⟨y - κ * ω, y * ρ - κ * ω * m, ?_, _, htest, ζ, hζ, ?_⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : κ * ω = y := by linarith
    rw [h3] at h2
    have h4 : y * (m - ρ) = 0 := by linarith
    exact (mul_pos hy (sub_pos.2 hm)).ne' h4
  · rw [hkkt, hV]; module

end

end SL.Targets

#print axioms SL.Targets.mean_given_failure
#print axioms SL.Targets.gradient_excess
#print axioms SL.Targets.excess_fails
