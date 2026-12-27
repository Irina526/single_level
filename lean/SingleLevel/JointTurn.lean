import SingleLevel.JointPlackett

/-! Turning one vector of the normal distribution function, see `JointPlackett.lean`. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {L : Type}

/-- The statistic of the map `y ↦ y - s ⟪δ, y⟫ e`, with parameters `(s, s²)`. -/
noncomputable def turnStat (δ e y : Rn m) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (⟪y, δ⟫ * ⟪y, e⟫) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma turnStat_apply (δ e y : Rn m) (p : ℝ × ℝ) : turnStat δ e y p =
    ⟪y, δ⟫ * ⟪y, e⟫ * p.1 - ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2 * p.2 := by simp [turnStat]

lemma continuous_turnStat (δ e : Rn m) : Continuous (turnStat δ e) := by
  refine continuous_clm_apply.2 fun p => ?_
  simp only [turnStat_apply]; fun_prop

lemma norm_turnStat (δ e y : Rn m) :
    ‖turnStat δ e y‖ ≤ (‖δ‖ * ‖e‖ + ‖δ‖ ^ 2 * ‖e‖ ^ 2) * ‖y‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [turnStat_apply, Real.norm_eq_abs]
  have h1 : |⟪y, δ⟫| ≤ ‖y‖ * ‖δ‖ := abs_real_inner_le_norm _ _
  have h2 : |⟪y, e⟫| ≤ ‖y‖ * ‖e‖ := abs_real_inner_le_norm _ _
  have h3 : |p.1| ≤ ‖p‖ := le_max_left _ _
  have h4 : |p.2| ≤ ‖p‖ := le_max_right _ _
  have h5 : ⟪y, δ⟫ ^ 2 ≤ (‖y‖ * ‖δ‖) ^ 2 := by rw [← sq_abs]; gcongr
  calc |⟪y, δ⟫ * ⟪y, e⟫ * p.1 - ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2 * p.2|
      ≤ |⟪y, δ⟫ * ⟪y, e⟫ * p.1| + |⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2 * p.2| := abs_sub _ _
    _ = |⟪y, δ⟫| * |⟪y, e⟫| * |p.1| + ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2 * |p.2| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (a := ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 / 2) (by positivity)]
    _ ≤ (‖y‖ * ‖δ‖) * (‖y‖ * ‖e‖) * ‖p‖ + (‖y‖ * ‖δ‖) ^ 2 * ‖e‖ ^ 2 * ‖p‖ := by
        gcongr
        have : 0 ≤ (‖y‖ * ‖δ‖) ^ 2 * ‖e‖ ^ 2 := by positivity
        have h6 : ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 ≤ (‖y‖ * ‖δ‖) ^ 2 * ‖e‖ ^ 2 := by gcongr
        linarith [show 0 ≤ ⟪y, δ⟫ ^ 2 * ‖e‖ ^ 2 by positivity]
    _ = _ := by ring

lemma good_turn (δ e : Rn m) (C : Set (Rn m)) :
    ExpFam.Good ((stdGaussian (Rn m)).restrict C) (turnStat δ e) (0 : ℝ × ℝ) := by
  set D := ‖δ‖ * ‖e‖ + ‖δ‖ ^ 2 * ‖e‖ ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 / (4 * (D + 1)), by positivity, integrable_std_exp ?_ 0 (fun y => ?_) C⟩
  · exact ((continuous_turnStat δ e).clm_apply continuous_const).add
      (continuous_const.mul (continuous_turnStat δ e).norm)
  · rw [map_zero, zero_add, add_zero]
    calc 1 / (4 * (D + 1)) * ‖turnStat δ e y‖ ≤ 1 / (4 * (D + 1)) * (D * ‖y‖ ^ 2) := by
          gcongr; exact norm_turnStat δ e y
      _ ≤ 1 / (4 * (D + 1)) * ((D + 1) * ‖y‖ ^ 2) := by gcongr; linarith
      _ = 1 / 4 * ‖y‖ ^ 2 := by field_simp

/-- The integral of the turned density. -/
noncomputable def turnInt (δ e : Rn m) (C : Set (Rn m)) (p : ℝ × ℝ) : ℝ :=
  ExpFam.G ((stdGaussian (Rn m)).restrict C) (turnStat δ e) (fun _ => (1 : ℝ)) p

lemma turnInt_zero (δ e : Rn m) (C : Set (Rn m)) :
    turnInt δ e C 0 = (stdGaussian (Rn m)).real C := by
  simp [turnInt, ExpFam.G]

lemma hasDerivAt_turnInt (δ e : Rn m) (C : Set (Rn m)) :
    HasDerivAt (fun s : ℝ => turnInt δ e C (s, s ^ 2))
      (∫ y in C, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m))) 0 := by
  have hm : AEStronglyMeasurable (turnStat δ e) ((stdGaussian (Rn m)).restrict C) :=
    (continuous_turnStat δ e).aestronglyMeasurable
  have h1 := ExpFam.hasFDerivAt hm aestronglyMeasurable_const (ExpFam.slow_const (1 : ℝ))
    (good_turn δ e C)
  have hc : HasDerivAt (fun s : ℝ => ((s, s ^ 2) : ℝ × ℝ)) (1, 0) 0 := by
    have h2 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_pow 2 (0 : ℝ))
    simpa using h2
  have h3 : HasDerivAt (fun s : ℝ => turnInt δ e C (s, s ^ 2)) _ 0 :=
    h1.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp; rfl)
  have h4 : ExpFam.G ((stdGaussian (Rn m)).restrict C) (turnStat δ e)
      (fun y => (turnStat δ e y).smulRight (1 : ℝ)) (0 : ℝ × ℝ) (1, 0) =
        ∫ y in C, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m)) := by
    rw [ExpFam.G, ContinuousLinearMap.integral_apply (ExpFam.integrable hm
      (ExpFam.meas_next hm aestronglyMeasurable_const) (ExpFam.slow_const (1 : ℝ)).next
      (good_turn δ e C))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp [turnStat_apply]; ring
  rwa [h4] at h3

/-- The covariance of the normal law. -/
lemma integral_inner_inner (δ e : Rn m) :
    ∫ y, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m)) = ⟪δ, e⟫ := by
  have h1 := congrArg (fun B => B e δ) (covarianceBilin_stdGaussian (E := Rn m))
  have h0 : ∫ x, id x ∂(stdGaussian (Rn m)) = 0 := integral_id_stdGaussian
  simp only at h1
  rw [covarianceBilin_apply IsGaussian.memLp_two_id, h0] at h1
  simp only [sub_zero] at h1
  change _ = ⟪e, δ⟫ at h1
  rw [real_inner_comm e δ, ← h1]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [real_inner_comm])

/-- The turned distribution function as a quotient of two integrals. The turn is
`s / (1 - s ⟪δ, e⟫)`, which has derivative one at zero. -/
lemma turn_quot [Fintype L] [DecidableEq L] {w : L → Rn m} (t : L → ℝ) (l : L) {e : Rn m}
    (he : ∀ k, ⟪w k, e⟫ = if k = l then 1 else 0) (δ : Rn m) :
    ∀ᶠ s in 𝓝 (0 : ℝ), cdf (Function.update w l (w l + (s / (1 - s * ⟪δ, e⟫)) • δ)) t =
      turnInt δ e {v | ∀ k, ⟪w k, v⟫ ≤ t k} (s, s ^ 2) / turnInt δ e Set.univ (s, s ^ 2) := by
  set C := {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k} with hCdef
  have hC : MeasurableSet C := measurable_event' w t
  set κ := ⟪δ, e⟫ with hκ
  let φ : ℝ → ℝ := fun s => s / (1 - s * κ)
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), 1 - s * κ ≠ 0 := by
    have : ContinuousAt (fun s : ℝ => 1 - s * κ) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  filter_upwards [h1] with s hs
  let Q₁ : (Rn m) →L[ℝ] (Rn m) := ContinuousLinearMap.id ℝ _ - s • (innerSL ℝ δ).smulRight e
  let Q₂ : (Rn m) →L[ℝ] (Rn m) := ContinuousLinearMap.id ℝ _ + φ s • (innerSL ℝ δ).smulRight e
  have hQ₁ : ∀ y, Q₁ y = y - (s * ⟪δ, y⟫) • e := fun y => by simp [Q₁, smul_smul]
  have hQ₂ : ∀ y, Q₂ y = y + (φ s * ⟪δ, y⟫) • e := fun y => by simp [Q₂, smul_smul]
  have h21 : Function.LeftInverse Q₂ Q₁ := by
    intro y
    rw [hQ₂, hQ₁, inner_sub_right, inner_smul_right, ← hκ, sub_add, ← sub_smul]
    have : s * ⟪δ, y⟫ - φ s * (⟪δ, y⟫ - s * ⟪δ, y⟫ * κ) = 0 := by
      simp only [φ]; field_simp; ring
    rw [this, zero_smul, sub_zero]
  have h12 : Function.RightInverse Q₂ Q₁ := by
    intro y
    rw [hQ₁, hQ₂, inner_add_right, inner_smul_right, ← hκ, add_sub_assoc, ← sub_smul]
    have : φ s * ⟪δ, y⟫ - s * (⟪δ, y⟫ + φ s * ⟪δ, y⟫ * κ) = 0 := by
      simp only [φ]; field_simp; ring
    rw [this, zero_smul, add_zero]
  let Q : (Rn m) ≃L[ℝ] (Rn m) := ContinuousLinearEquiv.ofContinuousLinearMap Q₁ Q₂
    (ContinuousLinearMap.ext h12) (ContinuousLinearMap.ext h21)
  have hQ : ∀ y, Q (y + 0) = y - (s * ⟪δ, y⟫) • e := fun y => by rw [add_zero]; exact hQ₁ y
  have hbell : ∀ y, bell (Q (y + 0)) = bell y * Real.exp (turnStat δ e y (s, s ^ 2)) := by
    intro y
    rw [hQ, bell, bell, ← Real.exp_add, turnStat_apply, norm_sub_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm δ y]
    congr 1; ring
  have hset : {v : Rn m | ∀ k, ⟪Function.update w l (w l + φ s • δ) k, v⟫ ≤ t k} =
      (fun y => Q (y + 0)) '' C := by
    have hin : ∀ y k, ⟪Function.update w l (w l + φ s • δ) k, Q (y + 0)⟫ = ⟪w k, y⟫ := by
      intro y k
      rw [hQ]
      by_cases hk : k = l
      · subst hk
        rw [Function.update_self, inner_sub_right, inner_smul_right, inner_add_left,
          inner_add_left, inner_smul_left, inner_smul_left, he, ite_eq_left rfl, ← hκ]
        simp only [conj_trivial, φ]
        field_simp; ring
      · rw [Function.update_of_ne hk, inner_sub_right, inner_smul_right, he, ite_eq_right hk]; ring
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, hCdef]
    constructor
    · intro h
      have h3 : Q (Q.symm v + 0) = v := by rw [add_zero]; simp
      exact ⟨Q.symm v, fun k => by rw [← hin, h3]; exact h k, h3⟩
    · rintro ⟨y, hy, rfl⟩ k
      rw [hin]; exact hy k
  have hint : ∀ S : Set (Rn m), MeasurableSet S →
      (stdGaussian (Rn m)).real ((fun y => Q (y + 0)) '' S) =
        |(Q : (Rn m) →L[ℝ] (Rn m)).det| * turnInt δ e S (s, s ^ 2) := by
    intro S hS
    have hS' : MeasurableSet ((fun y => Q (y + 0)) '' S) := by
      have : (fun y => Q (y + 0)) = Q.toHomeomorph := by funext y; simp
      rw [this]
      exact Q.toHomeomorph.measurableEmbedding.measurableSet_image.2 hS
    rw [real_eq hS', image_integral Q hS 0 bell, turnInt, ExpFam.G, setIntegral_std hS]
    have : ∫ y in S, bell (Q (y + 0)) =
        ∫ y in S, bell y * Real.exp (turnStat δ e y (s, s ^ 2)) • (1 : ℝ) :=
      integral_congr_ae (ae_of_all _ fun y => by simp only [hbell, smul_eq_mul, mul_one])
    rw [this]; ring
  have h3 := hint C hC
  have h4 := hint Set.univ MeasurableSet.univ
  have h5 : (fun y => Q (y + 0)) '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact Set.range_eq_univ.2 fun y => ⟨Q.symm y, by simp⟩
  rw [h5, probReal_univ] at h4
  rw [cdf, hset, h3]
  have h6 : |(Q : (Rn m) →L[ℝ] (Rn m)).det| ≠ 0 := left_ne_zero_of_mul (h4 ▸ one_ne_zero)
  have h7 : turnInt δ e Set.univ (s, s ^ 2) ≠ 0 := right_ne_zero_of_mul (h4 ▸ one_ne_zero)
  rw [eq_div_iff h7]
  linear_combination (-turnInt δ e C (s, s ^ 2)) * h4

lemma differentiableAt_turn [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t : L → ℝ) (l : L) (δ : Rn m) :
    DifferentiableAt ℝ (fun h : ℝ => cdf (Function.update w l (w l + h • δ)) t) 0 := by
  let F : (L → Rn m) × (L → ℝ) → ℝ := fun p => cdf p.1 p.2
  let c : ℝ → (L → Rn m) × (L → ℝ) := fun h => (Function.update w l (w l + h • δ), t)
  have h3 : c 0 = (w, t) := by simp [c]
  have h1 : DifferentiableAt ℝ F (c 0) := by
    rw [h3]; exact (contDiffAt_cdf hw t 1).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ c 0 := by
    refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun k => ?_) (differentiableAt_const _)
    by_cases hk : k = l
    · subst hk; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hk]; fun_prop
  exact h1.comp (0 : ℝ) h2

/-- **Turning `w_l` in the direction `δ`.** -/
lemma hasDerivAt_turn [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t : L → ℝ) (l : L) {e : Rn m} (he : ∀ k, ⟪w k, e⟫ = if k = l then 1 else 0) (δ : Rn m) :
    HasDerivAt (fun h : ℝ => cdf (Function.update w l (w l + h • δ)) t)
      ((∫ y in {v | ∀ k, ⟪w k, v⟫ ≤ t k}, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m))) -
        ⟪δ, e⟫ * cdf w t) 0 := by
  set C := {v : Rn m | ∀ k, ⟪w k, v⟫ ≤ t k} with hCdef
  set κ := ⟪δ, e⟫ with hκ
  let φ : ℝ → ℝ := fun s => s / (1 - s * κ)
  have hquot := turn_quot t l he δ
  rw [← hCdef, ← hκ] at hquot
  -- the derivative of the quotient
  have hD : HasDerivAt (fun s : ℝ => cdf (Function.update w l (w l + φ s • δ)) t)
      ((∫ y in C, ⟪y, e⟫ * ⟪y, δ⟫ ∂(stdGaussian (Rn m))) - κ * cdf w t) 0 := by
    have hz : ((0 : ℝ), (0 : ℝ) ^ 2) = (0 : ℝ × ℝ) := by simp
    have hu1 : turnInt δ e Set.univ ((0 : ℝ), (0 : ℝ) ^ 2) = 1 := by
      rw [hz, turnInt_zero, probReal_univ]
    have h1 := (hasDerivAt_turnInt δ e C).div (hasDerivAt_turnInt δ e Set.univ)
      (by rw [hu1]; exact one_ne_zero)
    rw [hu1, hz, turnInt_zero, Measure.restrict_univ, integral_inner_inner] at h1
    refine HasDerivAt.congr_of_eventuallyEq ?_ hquot
    convert h1 using 1
    rw [← hκ]
    simp only [one_pow, div_one, mul_one]
    rw [mul_comm κ]; rfl
  -- change of the parameter
  have hcd := differentiableAt_turn hw t l δ
  have hφ : HasDerivAt φ 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * κ) (-(1 * κ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const κ).const_sub 1
    have h2 : HasDerivAt φ ((1 * (1 - 0 * κ) - 0 * -(1 * κ)) / (1 - 0 * κ) ^ 2) 0 :=
      (hasDerivAt_id (0 : ℝ)).div h1 (by simp)
    have h3 : (1 * (1 - 0 * κ) - 0 * -(1 * κ)) / (1 - 0 * κ) ^ 2 = 1 := by simp
    rwa [h3] at h2
  have h1 := hcd.hasDerivAt.comp_of_eq (0 : ℝ) hφ (by simp [φ])
  rw [mul_one] at h1
  have h2 := h1.unique hD
  rw [← h2]; exact hcd.hasDerivAt

/-- **Plackett's identity.** Turning the vector of constraint `l` in the direction `δ` changes the normal
distribution function at the rate of its mixed second derivative, once in limit `l` (`dl w l`) and
once along the limits `(⟪w_k, δ⟫)_k`. -/
theorem plackett [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t : L → ℝ) (l : L) (δ : Rn m) : ∃ D : ℝ,
    HasDerivAt (fun h : ℝ => cdf (Function.update w l (w l + h • δ)) t) D 0 ∧
    HasDerivAt (fun α : ℝ => dl w l fun k => t k + α * ⟪w k, δ⟫) D 0 := by
  obtain ⟨e, he⟩ := exists_dual hw
  exact ⟨_, hasDerivAt_turn hw t l (fun k => he k l) δ, hasDerivAt_dl hw t l (fun k => he k l) δ⟩

end SL.Gauss

#print axioms SL.Gauss.plackett
