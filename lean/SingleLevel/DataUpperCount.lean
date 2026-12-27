import SingleLevel.DataUpperMoments

/-! Proposition `prop:onesizedata`(b): one size calibrated on the number of violations of `τ`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

/-- `log x ≤ (x-1) - (x-1)²/2 + (x-1)³/3` for all `x > 0`. -/
theorem log_le_cubic {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ (x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 := by
  let h : ℝ → ℝ := fun x => (x - 1) - (x - 1) ^ 2 / 2 + (x - 1) ^ 3 / 3 - Real.log x
  have hd : ∀ y, 0 < y → HasDerivAt h ((y - 1) ^ 3 / y) y := fun y hy => by
    have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have h2 := ((h1.sub ((h1.pow 2).div_const 2)).add ((h1.pow 3).div_const 3)).sub
      (Real.hasDerivAt_log hy.ne')
    refine h2.congr_deriv ?_
    field_simp; ring
  have h1 : h 1 = 0 := by simp [h]
  have key : 0 ≤ h x := by
    rw [← h1]
    rcases le_total x 1 with hx1 | hx1
    · have hanti : AntitoneOn h (Icc x 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 1)
          (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
          (fun y hy => ?_) fun y hy => ?_
        · rw [interior_Icc] at hy
          exact (hd y (hx.trans hy.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hy
          have hy0 := hx.trans hy.1
          rw [(hd y hy0).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ hy0.le
          exact Odd.pow_nonpos (by decide) (by linarith [hy.2])
      exact hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    · have hmono : MonotoneOn h (Icc 1 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
          (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => ?_) fun y hy => ?_
        · rw [interior_Icc] at hy
          exact (hd y (by linarith [hy.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hy
          rw [(hd y (by linarith [hy.1])).deriv]
          exact div_nonneg (pow_nonneg (by linarith [hy.1]) 3) (by linarith [hy.1])
      exact hmono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
  simp only [h] at key; linarith

variable {L : Type*} [Fintype L] {N : ℕ} {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {τ : ℝ}

theorem measurable_countAll_nat : Measurable fun D : Fin N → L → ℝ => countAll τ D := by
  unfold countAll
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply l).comp (measurable_pi_apply i))) measurable_const measurable_const

theorem countAll_le (D : Fin N → L → ℝ) : countAll τ D ≤ N * Fintype.card L := by
  unfold countAll
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
    (show (if τ < D i l then 1 else 0) ≤ 1 by split_ifs <;> simp)).trans ?_
  simp

/-- Every function of `M` has a mean. -/
theorem integrable_fun_countAll (G : ℕ → ℝ) :
    Integrable (fun D => G (countAll τ D)) (dataLaw μ N) := by
  refine Integrable.of_bound ((measurable_of_countable G).comp
    measurable_countAll_nat).aestronglyMeasurable
    (∑ j ∈ Finset.range (N * Fintype.card L + 1), |G j|) (ae_of_all _ fun D => ?_)
  exact Finset.single_le_sum (f := fun j => |G j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (countAll_le D)))

/-- `E[1/(M+1)] ≤ 1/E[M]`. -/
theorem mean_inv_countAll (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ)
    (hmu : 0 < N * riskAt μ τ) :
    ∫ D, 1 / ((countAll τ D : ℝ) + 1) ∂dataLaw μ N ≤ 1 / (N * riskAt μ τ) := by
  set mu := N * riskAt μ τ with hmu_def
  have e : ∀ D : Fin N → L → ℝ, 1 / ((countAll τ D : ℝ) + 1)
      = ∫ x in (0 : ℝ)..1, x ^ countAll τ D := fun D => by rw [integral_pow]; simp
  simp only [e]
  have hint : Integrable (Function.uncurry fun (x : ℝ) (D : Fin N → L → ℝ) => x ^ countAll τ D)
      ((volume.restrict (uIoc 0 1)).prod (dataLaw μ N)) := by
    have hfin : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le zero_le_one]; simp⟩
    refine Integrable.of_bound (Measurable.aestronglyMeasurable
      (measurable_fst.pow (measurable_countAll_nat.comp measurable_snd))) 1 ?_
    have h1 : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) 1), x ∈ Ioc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.1.le _)]
    exact pow_le_one₀ hp.1.le hp.2
  rw [← intervalIntegral_integral_swap hint]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.exp (-mu * (1 - x)) / mu)
      (Real.exp (-mu * (1 - x))) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => -mu * (1 - x)) mu x := by
      simpa using ((hasDerivAt_id x).const_sub 1).const_mul (-mu)
    refine (h1.exp.div_const mu).congr_deriv ?_
    field_simp
  have hcont : Continuous fun x : ℝ => Real.exp (-mu * (1 - x)) := by fun_prop
  have hle : ∫ x in (0 : ℝ)..1, ∫ D, x ^ countAll τ D ∂dataLaw μ N
      ≤ ∫ x in (0 : ℝ)..1, Real.exp (-mu * (1 - x)) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ (hcont.intervalIntegrable _ _)
      fun x hx => genFun_countAll hind hx.1
    rw [intervalIntegrable_iff]
    exact hint.integral_prod_left
  refine hle.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have : 0 < Real.exp (-mu * (1 - 0)) / mu := by positivity
  simp only [sub_self, mul_zero, Real.exp_zero]
  linarith

theorem phiFn_mono {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) : phiFn r ≤ phiFn s := by
  have hr0 : 0 < r := by linarith
  have h := phiFn_tangent hr0 (hr0.trans_le hrs)
  have h2 : 0 ≤ (s - r) * (1 - 1 / r) :=
    mul_nonneg (by linarith) (sub_nonneg.2 ((div_le_one hr0).2 hr))
  linarith

/-- The Chernoff bound: `P(M < m) ≤ exp(-m φ(1+η))` if `(1+η) m ≤ E[M]`. -/
theorem prob_countAll_lt (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ) {m η : ℝ}
    (hm : 0 < m) (hη : 0 ≤ η) (hmu : (1 + η) * m ≤ N * riskAt μ τ) :
    (dataLaw μ N).real {D | (countAll τ D : ℝ) < m} ≤ Real.exp (-m * phiFn (1 + η)) := by
  set mu := N * riskAt μ τ with hmu_def
  have hmu0 : 0 < mu := lt_of_lt_of_le (by positivity) hmu
  have hx0 : 0 < m / mu := by positivity
  have hx1 : m / mu ≤ 1 := (div_le_one hmu0).2 (by nlinarith)
  have h := mul_meas_ge_le_integral_of_nonneg (μ := dataLaw μ N)
    (ae_of_all _ fun D : Fin N → L → ℝ => pow_nonneg hx0.le (countAll τ D))
    (integrable_fun_countAll fun j => (m / mu) ^ j) ((m / mu) ^ m)
  have h2 := h.trans (genFun_countAll hind hx0.le)
  have hsub : (dataLaw μ N).real {D | (countAll τ D : ℝ) < m}
      ≤ (dataLaw μ N).real {D : Fin N → L → ℝ | (m / mu) ^ m ≤ (m / mu) ^ countAll τ D} := by
    refine measureReal_mono fun D (hD : (countAll τ D : ℝ) < m) => ?_
    show (m / mu) ^ m ≤ (m / mu) ^ countAll τ D
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hD.le
  have hpos : 0 < (m / mu) ^ m := Real.rpow_pos_of_pos hx0 m
  have h3 : (m / mu) ^ m * (dataLaw μ N).real {D | (countAll τ D : ℝ) < m}
      ≤ (m / mu) ^ m * Real.exp (-m * phiFn (mu / m)) := by
    refine ((mul_le_mul_of_nonneg_left hsub hpos.le).trans h2).trans_eq ?_
    rw [← hmu_def, Real.rpow_def_of_pos hx0, ← Real.exp_add]
    congr 1
    unfold phiFn
    rw [Real.log_div hm.ne' hmu0.ne', Real.log_div hmu0.ne' hm.ne']
    field_simp; ring
  refine (le_of_mul_le_mul_left h3 hpos).trans (Real.exp_le_exp.2 ?_)
  have h4 : phiFn (1 + η) ≤ phiFn (mu / m) :=
    phiFn_mono (by linarith) ((le_div_iff₀ hm).2 hmu)
  nlinarith

/-- `E[log((M+1)/E[M])] ≤ (1+t̄)/(2μ) + 5/(6μ²) + 1/(3μ³)` with `μ = E[M]`. -/
theorem mean_log_countAll (hind : iIndepFun (fun (l : L) (ξ : L → ℝ) => ξ l) μ) {tbar : ℝ}
    (ht : ∀ l, errTail μ l τ ≤ tbar) (hmu : 0 < N * riskAt μ τ) :
    ∫ D, Real.log (((countAll τ D : ℝ) + 1) / (N * riskAt μ τ)) ∂dataLaw μ N
      ≤ (1 + tbar) / (2 * (N * riskAt μ τ)) + 5 / (6 * (N * riskAt μ τ) ^ 2)
        + 1 / (3 * (N * riskAt μ τ) ^ 3) := by
  obtain ⟨e1, e2, e3⟩ := moments_countAll (N := N) (τ := τ) hind
  set mu := N * riskAt μ τ with hmu_def
  set v := N * ∑ l, errTail μ l τ * (1 - errTail μ l τ) with hv
  set κ := N * ∑ l, errTail μ l τ * (1 - errTail μ l τ) * (1 - 2 * errTail μ l τ) with hκ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hv1 : (1 - tbar) * mu ≤ v := by
    have : ∑ l, errTail μ l τ * (1 - tbar) ≤ ∑ l, errTail μ l τ * (1 - errTail μ l τ) :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (by linarith [ht l]) (errTail_nonneg l _)
    rw [← Finset.sum_mul] at this
    have h2 := mul_le_mul_of_nonneg_left this hN0
    rw [hmu_def, hv]; unfold riskAt; linarith
  have hv2 : v ≤ mu := by
    have : ∑ l, errTail μ l τ * (1 - errTail μ l τ) ≤ ∑ l, errTail μ l τ :=
      Finset.sum_le_sum fun l _ => by nlinarith [errTail_nonneg (μ := μ) l τ]
    exact mul_le_mul_of_nonneg_left this hN0
  have hκ1 : κ ≤ v := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hN0
    have h0 := errTail_nonneg (μ := μ) l τ
    have h1 := errTail_le_one (μ := μ) l τ
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) h0]
  -- the cubic bound, in powers of `M - mu`
  have hpt : ∀ D : Fin N → L → ℝ, Real.log (((countAll τ D : ℝ) + 1) / mu)
      ≤ (1 / mu - 1 / (2 * mu ^ 2) + 1 / (3 * mu ^ 3))
        + (1 / mu - 1 / mu ^ 2 + 1 / mu ^ 3) * ((countAll τ D : ℝ) - mu)
        + (-(1 / (2 * mu ^ 2)) + 1 / mu ^ 3) * ((countAll τ D : ℝ) - mu) ^ 2
        + 1 / (3 * mu ^ 3) * ((countAll τ D : ℝ) - mu) ^ 3 := fun D => by
    refine (log_le_cubic (by positivity)).trans_eq ?_
    field_simp; ring
  have i1 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j => (j : ℝ) - mu
  have i2 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j => ((j : ℝ) - mu) ^ 2
  have i3 := integrable_fun_countAll (μ := μ) (N := N) (τ := τ) fun j => ((j : ℝ) - mu) ^ 3
  have j1 := (integrable_const (μ := dataLaw μ N)
    (1 / mu - 1 / (2 * mu ^ 2) + 1 / (3 * mu ^ 3))).add
    (i1.const_mul (1 / mu - 1 / mu ^ 2 + 1 / mu ^ 3))
  have j2 := j1.add (i2.const_mul (-(1 / (2 * mu ^ 2)) + 1 / mu ^ 3))
  have j3 := j2.add (i3.const_mul (1 / (3 * mu ^ 3)))
  have h1 := integral_mono (integrable_fun_countAll fun j => Real.log (((j : ℝ) + 1) / mu)) j3 hpt
  refine h1.trans ?_
  rw [integral_add' j2 (i3.const_mul _), integral_add' j1 (i2.const_mul _),
    integral_add' (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, e1, e2, e3]
  simp only [integral_const, probReal_univ, one_smul]
  have h3 : 0 < 1 / (3 * mu ^ 3) := by positivity
  have h4 : 0 < 1 / mu ^ 3 := by positivity
  have h5 : 0 < 1 / (2 * mu ^ 2) := by positivity
  have k1 := mul_le_mul_of_nonneg_left (hκ1.trans hv2) h3.le
  have k2 := mul_le_mul_of_nonneg_left hv2 h4.le
  have k3 := mul_le_mul_of_nonneg_left hv1 h5.le
  have t1 : 1 / (3 * mu ^ 3) * mu = 1 / (3 * mu ^ 2) := by field_simp
  have t2 : 1 / mu ^ 3 * mu = 1 / mu ^ 2 := by field_simp
  have t3 : 1 / (2 * mu ^ 2) * ((1 - tbar) * mu) = (1 - tbar) / (2 * mu) := by field_simp
  rw [t1] at k1; rw [t2] at k2; rw [t3] at k3
  have t4 : (1 + tbar) / (2 * mu) + 5 / (6 * mu ^ 2) + 1 / (3 * mu ^ 3)
      = (1 / mu - 1 / (2 * mu ^ 2) + 1 / (3 * mu ^ 3)) - (1 - tbar) / (2 * mu)
        + 1 / mu ^ 2 + 1 / (3 * mu ^ 2) := by field_simp; ring
  rw [t4]; linarith
end SL

#print axioms SL.mean_inv_countAll
#print axioms SL.prob_countAll_lt
#print axioms SL.mean_log_countAll
