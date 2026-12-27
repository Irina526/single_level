import SingleLevel.DataUpperOneSize

/-! The number `M` of errors above `τ`, over all observations and constraints, for independent errors:
its first three moments and its generating function. Used for Proposition `prop:onesizedata`(b). -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

section moments
variable {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Second and third moments of a sum of independent bounded variables with mean zero. -/
theorem moments_sum {Z : ι → Ω → ℝ} (hind : iIndepFun Z ν) (hm : ∀ i, Measurable (Z i)) {C : ℝ}
    (hC : ∀ i ω, |Z i ω| ≤ C) (h0 : ∀ i, ∫ ω, Z i ω ∂ν = 0) (s : Finset ι) :
    ∫ ω, ∑ i ∈ s, Z i ω ∂ν = 0 ∧
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 2 ∂ν = ∑ i ∈ s, ∫ ω, Z i ω ^ 2 ∂ν ∧
    ∫ ω, (∑ i ∈ s, Z i ω) ^ 3 ∂ν = ∑ i ∈ s, ∫ ω, Z i ω ^ 3 ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨e1, e2, e3⟩ := ih
    set S : Ω → ℝ := fun ω => ∑ i ∈ s, Z i ω with hS
    have hSm : Measurable S := Finset.measurable_sum _ fun i _ => hm i
    have hSC : ∀ ω, |S ω| ≤ s.card * C := fun ω => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hC i ω).trans ?_)
      simp
    have hXS : IndepFun (Z a) S ν := by
      have := (hind.indepFun_finsetSum_of_notMem hm ha).symm
      have e : (∑ j ∈ s, Z j) = S := by funext ω; simp [hS]
      rwa [e] at this
    -- everything is bounded, hence integrable
    have ib : ∀ (F : Ω → ℝ) (B : ℝ), Measurable F → (∀ ω, |F ω| ≤ B) → Integrable F ν :=
      fun F B hF hB => Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hB)
    have ip : ∀ p r : ℕ, Integrable (fun ω => Z a ω ^ p * S ω ^ r) ν := fun p r => by
      refine ib _ (C ^ p * (s.card * C) ^ r) (((hm a).pow_const p).mul (hSm.pow_const r)) fun ω => ?_
      rw [abs_mul, abs_pow, abs_pow]
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ω)
      gcongr
      · exact hC a ω
      · exact hSC ω
    have im : ∀ p r : ℕ, ∫ ω, Z a ω ^ p * S ω ^ r ∂ν = (∫ ω, Z a ω ^ p ∂ν) * ∫ ω, S ω ^ r ∂ν :=
      fun p r => (hXS.comp (measurable_id.pow_const p)
        (measurable_id.pow_const r)).integral_fun_mul_eq_mul_integral
          ((hm a).pow_const p).aestronglyMeasurable (hSm.pow_const r).aestronglyMeasurable
    have i10 := ip 1 0
    have i01 := ip 0 1
    simp only [Finset.sum_insert ha]
    refine ⟨?_, ?_, ?_⟩
    · have : (fun ω => Z a ω + S ω) = fun ω => Z a ω ^ 1 * S ω ^ 0 + Z a ω ^ 0 * S ω ^ 1 := by
        funext ω; ring
      change ∫ ω, (Z a ω + S ω) ∂ν = 0
      rw [this, integral_add i10 i01, im 1 0, im 0 1]
      simp [h0 a, e1]
    · have : (fun ω => (Z a ω + S ω) ^ 2) = fun ω =>
          (Z a ω ^ 2 * S ω ^ 0 + 2 * (Z a ω ^ 1 * S ω ^ 1)) + Z a ω ^ 0 * S ω ^ 2 := by
        funext ω; ring
      change ∫ ω, (Z a ω + S ω) ^ 2 ∂ν = _
      have j1 : Integrable (fun ω => Z a ω ^ 2 * S ω ^ 0 + 2 * (Z a ω ^ 1 * S ω ^ 1)) ν :=
        (ip 2 0).add ((ip 1 1).const_mul 2)
      rw [this, integral_add j1 (ip 0 2),
        integral_add (ip 2 0) ((ip 1 1).const_mul 2), integral_const_mul, im 2 0, im 1 1, im 0 2]
      simp only [h0 a, pow_one, pow_zero, integral_const, probReal_univ, one_smul]
      rw [e2]; ring
    · have : (fun ω => (Z a ω + S ω) ^ 3) = fun ω =>
          (Z a ω ^ 3 * S ω ^ 0 + 3 * (Z a ω ^ 2 * S ω ^ 1)) +
            (3 * (Z a ω ^ 1 * S ω ^ 2) + Z a ω ^ 0 * S ω ^ 3) := by
        funext ω; ring
      change ∫ ω, (Z a ω + S ω) ^ 3 ∂ν = _
      have j1 : Integrable (fun ω => Z a ω ^ 3 * S ω ^ 0 + 3 * (Z a ω ^ 2 * S ω ^ 1)) ν :=
        (ip 3 0).add ((ip 2 1).const_mul 3)
      have j2 : Integrable (fun ω => 3 * (Z a ω ^ 1 * S ω ^ 2) + Z a ω ^ 0 * S ω ^ 3) ν :=
        ((ip 1 2).const_mul 3).add (ip 0 3)
      rw [this, integral_add j1 j2,
        integral_add (ip 3 0) ((ip 2 1).const_mul 3), integral_add ((ip 1 2).const_mul 3) (ip 0 3),
        integral_const_mul, integral_const_mul, im 3 0, im 2 1, im 1 2, im 0 3]
      have e1' : ∫ ω, S ω ∂ν = 0 := e1
      simp only [h0 a, e1', pow_one, pow_zero, integral_const, probReal_univ, one_smul]
      rw [e3]; ring
end moments

variable {L : Type*} [Fintype L] {N : ℕ} {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {τ : ℝ}

/-- One if error `l` exceeds `τ`, zero otherwise. -/
noncomputable def exceeds (τ : ℝ) (l : L) (ξ : L → ℝ) : ℝ := if τ < ξ l then 1 else 0

/-- `M`, the number of errors in the data that exceed `τ`, over all observations and constraints. -/
noncomputable def countAll (τ : ℝ) (D : Fin N → L → ℝ) : ℕ := ∑ i, ∑ l, if τ < D i l then 1 else 0

theorem countAll_cast (D : Fin N → L → ℝ) :
    (countAll τ D : ℝ) = ∑ i, ∑ l, exceeds τ l (D i) := by
  unfold countAll exceeds; push_cast; rfl

theorem measurable_exceeds (l : L) : Measurable (exceeds τ l) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply l)) measurable_const
    measurable_const

theorem measurable_countAll : Measurable fun D : Fin N → L → ℝ => (countAll τ D : ℝ) := by
  simp only [countAll_cast]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
    (measurable_exceeds l).comp (measurable_pi_apply i)

theorem mean_exceeds (l : L) :
    Integrable (exceeds τ l) μ ∧ ∫ ξ, exceeds τ l ξ ∂μ = errTail μ l τ := by
  have hms : MeasurableSet {ξ : L → ℝ | τ < ξ l} :=
    measurableSet_lt measurable_const (measurable_pi_apply l)
  have e : exceeds τ l = {ξ : L → ℝ | τ < ξ l}.indicator 1 := by
    funext ξ
    by_cases h : τ < ξ l
    · simp [exceeds, h]
    · simp [exceeds, h]
  rw [e]
  exact ⟨(integrable_const (1 : ℝ)).indicator hms, integral_indicator_one hms⟩

/-- The centered number of violations of one observation. -/
noncomputable def rowDev (μ : Measure (L → ℝ)) (τ : ℝ) (ξ : L → ℝ) : ℝ :=
  ∑ l, (exceeds τ l ξ - errTail μ l τ)

theorem abs_exceeds_sub (l : L) (ξ : L → ℝ) : |exceeds τ l ξ - errTail μ l τ| ≤ 1 := by
  have h0 := errTail_nonneg (μ := μ) l τ
  have h1 := errTail_le_one (μ := μ) l τ
  unfold exceeds
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem measurable_rowDev : Measurable (rowDev μ τ) :=
  Finset.measurable_sum _ fun l _ => (measurable_exceeds l).sub measurable_const

theorem abs_rowDev (ξ : L → ℝ) : |rowDev μ τ ξ| ≤ Fintype.card L := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun l _ => abs_exceeds_sub l ξ).trans ?_)
  simp

/-- Moments of the violations of one observation. The errors are independent. -/
theorem moments_row (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ) :
    ∫ ξ, rowDev μ τ ξ ∂μ = 0 ∧
    ∫ ξ, rowDev μ τ ξ ^ 2 ∂μ = ∑ l, errTail μ l τ * (1 - errTail μ l τ) ∧
    ∫ ξ, rowDev μ τ ξ ^ 3 ∂μ
      = ∑ l, errTail μ l τ * (1 - errTail μ l τ) * (1 - 2 * errTail μ l τ) := by
  have hZ : iIndepFun (fun (l : L) (ξ : L → ℝ) => exceeds τ l ξ - errTail μ l τ) μ :=
    hind.comp (fun l x => (if τ < x then 1 else 0) - errTail μ l τ) fun l =>
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub measurable_const
  have h0 : ∀ l, ∫ ξ, (exceeds τ l ξ - errTail μ l τ) ∂μ = 0 := fun l => by
    rw [integral_sub (mean_exceeds l).1 (integrable_const _), (mean_exceeds l).2]; simp
  obtain ⟨a1, a2, a3⟩ := moments_sum hZ
    (fun l => (measurable_exceeds l).sub measurable_const) (abs_exceeds_sub (μ := μ)) h0
    Finset.univ
  refine ⟨a1, a2.trans (Finset.sum_congr rfl fun l _ => ?_),
    a3.trans (Finset.sum_congr rfl fun l _ => ?_)⟩
  · have e : (fun ξ : L → ℝ => (exceeds τ l ξ - errTail μ l τ) ^ 2)
        = fun ξ => (1 - 2 * errTail μ l τ) * exceeds τ l ξ + errTail μ l τ ^ 2 := by
      funext ξ; unfold exceeds; split_ifs <;> ring
    rw [e, integral_add ((mean_exceeds l).1.const_mul _) (integrable_const _), integral_const_mul,
      (mean_exceeds l).2]
    simp; ring
  · have e : (fun ξ : L → ℝ => (exceeds τ l ξ - errTail μ l τ) ^ 3)
        = fun ξ => (1 - 3 * errTail μ l τ + 3 * errTail μ l τ ^ 2) * exceeds τ l ξ
          - errTail μ l τ ^ 3 := by
      funext ξ; unfold exceeds; split_ifs <;> ring
    rw [e, integral_sub ((mean_exceeds l).1.const_mul _) (integrable_const _), integral_const_mul,
      (mean_exceeds l).2]
    simp; ring

theorem countAll_sub (D : Fin N → L → ℝ) :
    (countAll τ D : ℝ) - N * riskAt μ τ = ∑ i, rowDev μ τ (D i) := by
  rw [countAll_cast]
  simp only [rowDev, Finset.sum_sub_distrib]
  simp [riskAt]

/-- The first three central moments of `M`. -/
theorem moments_countAll (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ) :
    ∫ D, ((countAll τ D : ℝ) - N * riskAt μ τ) ∂dataLaw μ N = 0 ∧
    ∫ D, ((countAll τ D : ℝ) - N * riskAt μ τ) ^ 2 ∂dataLaw μ N
      = N * ∑ l, errTail μ l τ * (1 - errTail μ l τ) ∧
    ∫ D, ((countAll τ D : ℝ) - N * riskAt μ τ) ^ 3 ∂dataLaw μ N
      = N * ∑ l, errTail μ l τ * (1 - errTail μ l τ) * (1 - 2 * errTail μ l τ) := by
  obtain ⟨r1, r2, r3⟩ := moments_row (τ := τ) hind
  have hZ : iIndepFun (fun (i : Fin N) (D : Fin N → L → ℝ) => rowDev μ τ (D i)) (dataLaw μ N) :=
    iIndepFun_pi (X := fun _ => rowDev μ τ) fun _ => measurable_rowDev.aemeasurable
  have hev : ∀ (i : Fin N) (F : (L → ℝ) → ℝ), Measurable F →
      ∫ D, F (D i) ∂dataLaw μ N = ∫ ξ, F ξ ∂μ := fun i F hF => by
    have h := (measurePreserving_eval (fun _ : Fin N => μ) i)
    have h2 := integral_map (μ := dataLaw μ N) h.measurable.aemeasurable
      (f := F) hF.aestronglyMeasurable
    rw [h.map_eq] at h2
    exact h2.symm
  obtain ⟨a1, a2, a3⟩ := moments_sum hZ (fun i => measurable_rowDev.comp (measurable_pi_apply i))
    (fun i D => abs_rowDev (D i)) (fun i => (hev i _ measurable_rowDev).trans r1) Finset.univ
  simp only [countAll_sub]
  refine ⟨a1, a2.trans ?_, a3.trans ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => (hev i _ (measurable_rowDev.pow_const 2)).trans r2]
    simp
  · rw [Finset.sum_congr rfl fun i _ => (hev i _ (measurable_rowDev.pow_const 3)).trans r3]
    simp

/-- `E[x^M] ≤ exp(-E[M] (1 - x))` for `0 ≤ x`. -/
theorem genFun_countAll (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ D, x ^ countAll τ D ∂dataLaw μ N ≤ Real.exp (-(N * riskAt μ τ) * (1 - x)) := by
  have hrow : ∫ ξ, ∏ l, (if τ < ξ l then x else 1) ∂μ
      = ∏ l, (1 - errTail μ l τ * (1 - x)) := by
    have h := hind.integral_fun_prod_comp (f := fun _ y => if τ < y then x else 1)
      (fun l => (measurable_pi_apply l).aemeasurable) fun l =>
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable
    rw [h]
    refine Finset.prod_congr rfl fun l _ => ?_
    have e : (fun ξ : L → ℝ => if τ < ξ l then x else 1) = fun ξ => 1 - (1 - x) * exceeds τ l ξ := by
      funext ξ; unfold exceeds; split_ifs <;> ring
    rw [e, integral_sub (integrable_const _) ((mean_exceeds l).1.const_mul _), integral_const_mul,
      (mean_exceeds l).2]
    simp; ring
  have e : (fun D : Fin N → L → ℝ => x ^ countAll τ D)
      = fun D => ∏ i, ∏ l, (if τ < D i l then x else 1) := by
    funext D
    unfold countAll
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun l _ => ?_
    split_ifs <;> simp
  rw [e, integral_fintype_prod_eq_prod (μ := fun _ : Fin N => μ)
    (fun _ (ξ : L → ℝ) => ∏ l, (if τ < ξ l then x else 1))]
  simp only [hrow]
  have hb : ∏ l, (1 - errTail μ l τ * (1 - x)) ≤ Real.exp (-(riskAt μ τ) * (1 - x)) := by
    have : -(riskAt μ τ) * (1 - x) = ∑ l, -(errTail μ l τ * (1 - x)) := by
      unfold riskAt; rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; ring
    rw [this, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun l _ => ?_) fun l _ => ?_
    · nlinarith [errTail_nonneg (μ := μ) l τ, errTail_le_one (μ := μ) l τ,
        mul_nonneg (errTail_nonneg (μ := μ) l τ) hx]
    · linarith [Real.add_one_le_exp (-(errTail μ l τ * (1 - x)))]
  have h0 : 0 ≤ ∏ l, (1 - errTail μ l τ * (1 - x)) := Finset.prod_nonneg fun l _ => by
    nlinarith [errTail_nonneg (μ := μ) l τ, errTail_le_one (μ := μ) l τ,
        mul_nonneg (errTail_nonneg (μ := μ) l τ) hx]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (pow_le_pow_left₀ h0 hb N).trans_eq ?_
  rw [← Real.exp_natCast_mul]; congr 1; ring
end SL

#print axioms SL.moments_countAll
#print axioms SL.genFun_countAll
