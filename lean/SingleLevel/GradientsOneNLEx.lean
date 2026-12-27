import SingleLevel.GradientsOneNL
import SingleLevel.GradientsExampleV
import SingleLevel.GradientsNL

/-! Theorem `thm:oneNL` with the gradient of `lem:gradNL` inserted, and Example `ex:parabola` as an instance
of `thm:oneNL`, which shows that the hypotheses of the theorem can hold together. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory SL.Targets Set

namespace SL.Grad

/-- **Theorem `thm:oneNL` with Lemma `lem:gradNL`.** Under the conditions of the lemma the gradient of the
violation is not a hypothesis, and `a^crit` is the mean of `∇_z ψ` over the boundary. -/
theorem oneNL_crit {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    {Z : Set E} {ψ : E → D → ℝ} {φ : D → ℝ} {μ : Measure D} {t : E → ℝ} {ε : ℝ} {z₀ ζ : E} {y : ℝ}
    (H : GradNLHyp ψ φ z₀) (hω : 0 < omegaNL ψ φ z₀)
    (C : CondA Z t (violNL ψ φ) ε z₀) (hz₀ : z₀ ∈ Z) (hε : violNL ψ φ z₀ ≤ ε)
    (hkkt : -gradient t z₀ = y • awc ψ z₀ μ + ζ)
    (hζ : ζ ∈ RegNormal Z z₀) (hy : 0 < y) {N : Submodule ℝ E} (hN : (N : Set E) = RegNormal Z z₀)
    (hind : ∀ α β : ℝ, α • awc ψ z₀ μ + β • acritNL ψ φ z₀ ∈ N → α = 0 ∧ β = 0) :
    ∃ z ∈ Z, violNL ψ φ z ≤ ε ∧ t z < t z₀ :=
  oneNL C hz₀ hε (gradNL_crit H hω).gradient hkkt hζ hy hN hind

/-- At an interior point the only regular normal is zero. -/
lemma regNormal_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Z : Set E} {z₀ : E}
    (h : Z ∈ 𝓝 z₀) : ((⊥ : Submodule ℝ E) : Set E) = RegNormal Z z₀ := by
  ext v
  constructor
  · intro hv
    have : v = 0 := by simpa using hv
    rw [this]; exact RegNormal.zero Z z₀
  · intro hv
    by_contra hv0
    have hv0 : v ≠ 0 := fun h' => hv0 (by simp [h'])
    have hn := norm_pos_iff.2 hv0
    have h1 := hv (‖v‖ / 2) (half_pos hn)
    rw [nhdsWithin_eq_nhds.2 h] at h1
    have h2 : Tendsto (fun s : ℝ => z₀ + s • v) (𝓝[>] 0) (𝓝 z₀) := by
      have : Continuous fun s : ℝ => z₀ + s • v := by fun_prop
      have h3 := this.tendsto 0
      rw [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨s, hs, hs0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have hs0 : 0 < s := hs0
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hs0.le] at hs
    nlinarith [mul_pos hs0 (mul_pos hn hn)]

namespace Parabola

/-- The plane of decisions with its inner product. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The two entries of the decision. -/
noncomputable def ent : Pl →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

@[simp] lemma ent_apply (z : Pl) : ent z = (z 0, z 1) := rfl

/-- The constraint function of the example. -/
noncomputable def psi (z : Pl) (v : ℝ × ℝ) : ℝ := v.1 + z 1 / 2 * v.2 ^ 2 - z 0

lemma inner_two (x y : Pl) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

lemma gradient_psi (z : Pl) (v : ℝ × ℝ) : gradient (fun z => psi z v) z = !₂[-1, v.2 ^ 2 / 2] := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun z : Pl => psi z v)
      ((v.2 ^ 2 / 2) • (EuclideanSpace.proj 1 : Pl →L[ℝ] ℝ) - (EuclideanSpace.proj 0 : Pl →L[ℝ] ℝ)) z := by
    have h1 := (((EuclideanSpace.proj 1 : Pl →L[ℝ] ℝ).hasFDerivAt (x := z)).const_mul (v.2 ^ 2 / 2)).sub
      ((EuclideanSpace.proj 0 : Pl →L[ℝ] ℝ).hasFDerivAt (x := z))
    refine (h1.const_add v.1).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [psi]; ring
  refine h.congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply, inner_two]; simp; ring

lemma gradient_cost (z : Pl) : HasGradientAt (fun z => cost (ent z)) !₂[1, -(3 / 4)] z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun z : Pl => cost (ent z))
      ((EuclideanSpace.proj 0 : Pl →L[ℝ] ℝ) - (3 / 4 : ℝ) • (EuclideanSpace.proj 1 : Pl →L[ℝ] ℝ)) z :=
    ((EuclideanSpace.proj 0 : Pl →L[ℝ] ℝ).hasFDerivAt (x := z)).sub
      (((EuclideanSpace.proj 1 : Pl →L[ℝ] ℝ).hasFDerivAt (x := z)).const_mul (3 / 4))
  refine h.congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply, inner_two]; simp; ring

lemma gradient_viol (z : Pl) :
    HasGradientAt (fun z => viol (ent z)) (om (ent z) • !₂[-1, crit (ent z)]) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((viol_hasFDerivAt (ent z)).comp z ent.hasFDerivAt).congr_fderiv ?_
  ext w
  rw [InnerProductSpace.toDual_apply_apply, inner_two]; simp; ring

/-- **Example `ex:parabola` is an instance of `thm:oneNL`.** For `ρ² > 15/4` all conditions of the theorem
hold at the decision of the size `ρ` with `Z = {z₂ ≥ 0}`, `y = 1`, `ζ = 0`, the measure `μ` at one worst-case
point, `a^wc = (-1, 0.75)` and the target equal to the violation of this decision. -/
theorem parabola_instance {ρ : ℝ} (h : 15 / 4 < ρ ^ 2) :
    ∃ z ∈ {z : Pl | 0 ≤ z 1}, viol (ent z) ≤ viol (dec ρ) ∧ cost (ent z) < cost (dec ρ) := by
  have hq : 3 / 2 < ρ ^ 2 := by linarith
  let z₀ : Pl := !₂[(dec ρ).1, (dec ρ).2]
  have he : ent z₀ = dec ρ := by simp [z₀]
  have hz2 : 0 < z₀ 1 := by
    have h1 : 0 < (dec ρ).2 := inv_pos.2 (root_pos hq)
    simpa [z₀] using h1
  have hZ : {z : Pl | 0 ≤ z 1} ∈ 𝓝 z₀ := by
    have hc : Continuous fun z : Pl => z 1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz2)] with z hz using le_of_lt hz
  have hV := gradient_viol z₀
  rw [he] at hV
  have hω := om_pos (dec ρ)
  have hc := crit_gt h
  have haw : awc psi z₀ (Measure.dirac ((root ρ, √(3 / 2)) : ℝ × ℝ)) = !₂[-1, 3 / 4] := by
    rw [awc, integral_dirac, gradient_psi, Real.sq_sqrt (by norm_num)]; norm_num
  have C : CondA {z : Pl | 0 ≤ z 1} (fun z => cost (ent z)) (fun z => viol (ent z)) (viol (dec ρ)) z₀ := by
    refine ⟨(gradient_cost z₀).differentiableAt, hV.differentiableAt, fun _ => ⟨0, 0, Fin.elim0, Fin.elim0,
      fun j => j.elim0, fun j => j.elim0, ?_, linearIndependent_empty_type, !₂[1, 0], fun j => j.elim0, ?_,
      fun j => j.elim0⟩⟩
    · filter_upwards [hZ] with z hz
      exact ⟨fun _ => ⟨fun j => j.elim0, fun j => j.elim0⟩, fun _ => hz⟩
    · rw [hV.gradient, inner_two]; simp [hω]
  have hfin := oneNL (ψ := psi) (μ := Measure.dirac ((root ρ, √(3 / 2)) : ℝ × ℝ)) (y := 1) (ζ := 0) C
    (mem_of_mem_nhds hZ) (by rw [he]) hV.gradient
    (by rw [(gradient_cost z₀).gradient, haw]; ext i; fin_cases i <;> simp) (RegNormal.zero _ _) one_pos
    (regNormal_interior hZ) (by
      intro α β hab
      rw [haw, Submodule.mem_bot] at hab
      have h0 := congrArg (fun z : Pl => z 0) hab
      have h1 := congrArg (fun z : Pl => z 1) hab
      simp at h0 h1
      have h2 : α * (3 / 4 - crit (dec ρ)) = 0 := by
        have : β = -α := by linarith
        rw [this] at h1; linarith
      have h3 : α = 0 := (mul_eq_zero.1 h2).resolve_right (by linarith)
      exact ⟨h3, by linarith⟩)
  simpa only [he] using hfin

#print axioms oneNL_crit
#print axioms parabola_instance

end Parabola

end SL.Grad
