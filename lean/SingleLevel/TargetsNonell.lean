import SingleLevel.TargetsTheil

/-! Appendix `app:targets`, Example `ex:nonell` (data that are not elliptical). -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace SL.Targets.Nonell

/-- The cost `z(u₁ - 1) + (1 - z)(1 - u₂)`. -/
def cost (z : ℝ) (u : ℝ × ℝ) : ℝ := z * (u.1 - 1) + (1 - z) * (1 - u.2)

/-- Two independent exponential variables of mean one. -/
noncomputable def law : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
instance : IsProbabilityMeasure law := by unfold law; infer_instance

lemma exp_Ioi {c : ℝ} (hc : 0 ≤ c) : expMeasure 1 (Ioi c) = ENNReal.ofReal (Real.exp (-c)) := by
  have h1 := tail_eq (ν := expMeasure 1) c
  rw [cdf_expMeasure_eq one_pos, ite_eq_left hc, tail] at h1
  rw [← ofReal_measureReal, h1]
  congr 1; ring_nf

lemma ae_nonneg : ∀ᵐ y ∂(expMeasure 1), 0 ≤ y := by
  rw [ae_iff]
  have h1 : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by ext y; simp
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h1, h2, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

/-- **The violation.** For `0 < z ≤ 1` and `t ≥ 1 - 2z` it is `z exp(-(t + 2z - 1)/z)`. -/
theorem violation {z t : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (ht : 1 - 2 * z ≤ t) :
    law.real {u | t < cost z u} = z * Real.exp (-(t + 2 * z - 1) / z) := by
  set a : ℝ := t + 2 * z - 1 with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hm : MeasurableSet {u : ℝ × ℝ | t < cost z u} := by
    refine measurableSet_lt measurable_const ?_
    unfold cost; fun_prop
  have h1 : ∀ y, 0 ≤ y → (expMeasure 1) ((fun x => (x, y)) ⁻¹' {u : ℝ × ℝ | t < cost z u}) =
      ENNReal.ofReal (Real.exp (-(a + (1 - z) * y) / z)) := by
    intro y hy
    have h2 : (fun x : ℝ => (x, y)) ⁻¹' {u : ℝ × ℝ | t < cost z u} = Ioi ((a + (1 - z) * y) / z) := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, cost, mem_Ioi]
      rw [div_lt_iff₀ hz, ha]
      constructor <;> intro h <;> nlinarith
    rw [h2, exp_Ioi (div_nonneg (add_nonneg ha0 (mul_nonneg (by linarith) hy)) hz.le), neg_div]
  have h3 : law {u | t < cost z u} = ENNReal.ofReal (z * Real.exp (-a / z)) := by
    rw [law, Measure.prod_apply_symm hm, lintegral_congr_ae (ae_nonneg.mono h1)]
    have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
    have hpm : ∀ r, Measurable (exponentialPDF r) := fun r =>
      (measurable_exponentialPDFReal r).ennreal_ofReal
    rw [h2, lintegral_withDensity_eq_lintegral_mul _ (hpm 1) (by fun_prop)]
    have h4 : ∀ y, (exponentialPDF 1 * fun y => ENNReal.ofReal (Real.exp (-(a + (1 - z) * y) / z))) y =
        ENNReal.ofReal (z * Real.exp (-a / z)) * exponentialPDF (1 / z) y := by
      intro y
      rw [Pi.mul_apply]
      rcases lt_or_ge y 0 with hy | hy
      · rw [exponentialPDF_of_neg hy, exponentialPDF_of_neg hy, zero_mul, mul_zero]
      · rw [exponentialPDF_of_nonneg hy, exponentialPDF_of_nonneg hy,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [one_mul, one_mul, ← Real.exp_add]
        have h5 : z * Real.exp (-a / z) * (1 / z * Real.exp (-(1 / z * y))) =
            Real.exp (-a / z) * Real.exp (-(1 / z * y)) := by field_simp
        rw [h5, ← Real.exp_add]
        congr 1
        field_simp
        ring
    rw [lintegral_congr h4, lintegral_const_mul _ (hpm _),
      lintegral_exponentialPDF_eq_one (by positivity), mul_one]
  rw [measureReal_def, h3, ENNReal.toReal_ofReal (by positivity)]

/-- The lowest guaranteed cost that meets the target of `5%` is `1 - 2z + z log(20 z)` for every
decision `1/20 < z ≤ 1`. -/
theorem guaranteed {z : ℝ} (hz : 1 / 20 < z) (hz1 : z ≤ 1) :
    IsLeast {t | law.real {u | t < cost z u} ≤ 1 / 20} (1 - 2 * z + z * Real.log (20 * z)) := by
  have hz0 : 0 < z := by linarith
  have hlog : 0 < Real.log (20 * z) := Real.log_pos (by linarith)
  have hv := violation hz0 hz1 (t := 1 - 2 * z + z * Real.log (20 * z))
    (by nlinarith [mul_pos hz0 hlog])
  have h1 : -(1 - 2 * z + z * Real.log (20 * z) + 2 * z - 1) / z = -Real.log (20 * z) := by
    field_simp; ring
  have h2 : z * Real.exp (-Real.log (20 * z)) = 1 / 20 := by
    rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  rw [h1, h2] at hv
  refine ⟨hv.le, fun t ht => ?_⟩
  have ht : law.real {u | t < cost z u} ≤ 1 / 20 := ht
  by_contra hcon
  rw [not_le] at hcon
  rcases le_total (1 - 2 * z) t with h | h
  · rw [violation hz0 hz1 h, ← h2] at ht
    have h3 := le_of_mul_le_mul_left ht hz0
    rw [Real.exp_le_exp, div_le_iff₀ hz0] at h3
    linarith
  · have h3 : law.real {u | 1 - 2 * z < cost z u} ≤ law.real {u | t < cost z u} :=
      measureReal_mono fun u (hu : 1 - 2 * z < cost z u) => lt_of_le_of_lt h hu
    rw [violation hz0 hz1 le_rfl] at h3
    have h4 : -(1 - 2 * z + 2 * z - 1) / z = 0 := by ring
    rw [h4, Real.exp_zero, mul_one] at h3
    linarith

/-- **The numbers of the example.** `z = 0.5` guarantees `log(10)/2 = 1.151` and `z = 0.136` guarantees
`0.728 + 0.136 log(2.72) = 0.864`. -/
theorem numbers :
    (IsLeast {t | law.real {u | t < cost (1 / 2) u} ≤ 1 / 20} (Real.log 10 / 2) ∧
      1.1512 < Real.log 10 / 2 ∧ Real.log 10 / 2 < 1.1514) ∧
    IsLeast {t | law.real {u | t < cost 0.136 u} ≤ 1 / 20} (0.728 + 0.136 * Real.log 2.72) ∧
      0.864 < 0.728 + 0.136 * Real.log 2.72 ∧ 0.728 + 0.136 * Real.log 2.72 < 0.8642 := by
  have h1 := guaranteed (z := 1 / 2) (by norm_num) (by norm_num)
  have h2 := guaranteed (z := 0.136) (by norm_num) (by norm_num)
  have e1 : (1 : ℝ) - 2 * (1 / 2) + 1 / 2 * Real.log (20 * (1 / 2)) = Real.log 10 / 2 := by
    norm_num; ring
  have e2 : (1 : ℝ) - 2 * 0.136 + 0.136 * Real.log (20 * 0.136) =
      0.728 + 0.136 * Real.log 2.72 := by norm_num
  rw [e1] at h1
  rw [e2] at h2
  have l1 : 3 * Real.log 10 = 10 * Real.log 2 + Real.log (1000 / 1024) := by
    have h3 : (10 : ℝ) ^ 3 = 2 ^ 10 * (1000 / 1024) := by norm_num
    have h4 := congrArg Real.log h3
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h4
    exact_mod_cast h4
  have l2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 1024 by norm_num)
  have l3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1000 / 1024 by norm_num)
  have l4 := Real.log_two_gt_d9
  have l5 := Real.log_two_lt_d9
  have l6 : 1 < Real.log 2.72 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have l7 : Real.log 2.72 < 1.001 := by
    have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2.72 / Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h3
    have h4 : 2.72 / Real.exp 1 < 1.001 := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_one_gt_d9]
    linarith
  norm_num at l2 l3
  refine ⟨⟨h1, by linarith, by linarith⟩, h2, by linarith, by linarith⟩

/-! ### Mean, spread and the robust problem -/

lemma meas_pdf : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma integral_exp1 (g : ℝ → ℝ) : ∫ y, g y ∂(expMeasure 1) = ∫ y in Ioi 0, Real.exp (-y) * g y := by
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h2, integral_withDensity_eq_integral_toReal_smul
    meas_pdf
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : 0 ≤ y
  · simp only [indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy), exponentialPDF_of_nonneg hy, one_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · simp only [indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy),
      exponentialPDF_of_neg (not_le.1 hy), ENNReal.toReal_zero, zero_smul]

lemma integrable_exp1 {g : ℝ → ℝ} (h : IntegrableOn (fun y => Real.exp (-y) * g y) (Ioi 0)) :
    Integrable g (expMeasure 1) := by
  have h2 : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [h2, integrable_withDensity_iff_integrable_smul'
    meas_pdf
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integrableOn_Ici_iff_integrableOn_Ioi, ← integrable_indicator_iff measurableSet_Ici] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : 0 ≤ y
  · simp only [indicator_of_mem (show y ∈ Ici (0 : ℝ) from hy), exponentialPDF_of_nonneg hy, one_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  · simp only [indicator_of_notMem (show y ∉ Ici (0 : ℝ) from hy),
      exponentialPDF_of_neg (not_le.1 hy), ENNReal.toReal_zero, zero_smul]

/-- The first two moments of the exponential law. -/
lemma moments : Integrable (fun y => y) (expMeasure 1) ∧ Integrable (fun y => y ^ 2) (expMeasure 1) ∧
    ∫ y, y ∂(expMeasure 1) = 1 ∧ ∫ y, y ^ 2 ∂(expMeasure 1) = 2 := by
  have e1 : ∀ y ∈ Ioi (0 : ℝ), Real.exp (-y) * y ^ ((2 : ℝ) - 1) = Real.exp (-y) * y := fun y _ => by
    norm_num
  have e2 : ∀ y ∈ Ioi (0 : ℝ), Real.exp (-y) * y ^ ((3 : ℝ) - 1) = Real.exp (-y) * y ^ 2 :=
    fun y _ => by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨integrable_exp1 ?_, integrable_exp1 ?_, ?_, ?_⟩
  · exact (integrableOn_congr_fun e1 measurableSet_Ioi).1 (Real.GammaIntegral_convergent two_pos)
  · exact (integrableOn_congr_fun e2 measurableSet_Ioi).1 (Real.GammaIntegral_convergent three_pos)
  · rw [integral_exp1, ← setIntegral_congr_fun measurableSet_Ioi e1, ← Real.Gamma_eq_integral two_pos,
      Real.Gamma_two]
  · rw [integral_exp1, ← setIntegral_congr_fun measurableSet_Ioi e2, ← Real.Gamma_eq_integral three_pos]
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two, mul_one]

lemma mean_spread_aux {ν : Measure ℝ} [IsProbabilityMeasure ν] (i1 : Integrable (fun y => y) ν)
    (i2 : Integrable (fun y => y ^ 2) ν) (m1 : ∫ y, y ∂ν = 1) (m2 : ∫ y, y ^ 2 ∂ν = 2) (z : ℝ) :
    ∫ u, cost z u ∂(ν.prod ν) = 0 ∧ ∫ u, cost z u ^ 2 ∂(ν.prod ν) = z ^ 2 + (1 - z) ^ 2 := by
  have ia : Integrable (fun y : ℝ => y - 1) ν := i1.sub (integrable_const _)
  have ib : Integrable (fun y : ℝ => 1 - y) ν := (integrable_const _).sub i1
  have ma : ∫ y, (y - 1) ∂ν = 0 := by
    rw [integral_sub i1 (integrable_const _), m1]; simp
  have mb : ∫ y, (1 - y) ∂ν = 0 := by
    rw [integral_sub (integrable_const _) i1, m1]; simp
  have isq : Integrable (fun y : ℝ => (y - 1) ^ 2) ν := by
    have : (fun y : ℝ => (y - 1) ^ 2) = fun y => y ^ 2 - 2 * y + 1 := by ext y; ring
    rw [this]; exact (i2.sub (i1.const_mul 2)).add (integrable_const _)
  have msq : ∫ y, (y - 1) ^ 2 ∂ν = 1 := by
    have h1 : (fun y : ℝ => (y - 1) ^ 2) = fun y => (y ^ 2 - 2 * y) + 1 := by ext y; ring
    have h2 : Integrable (fun y : ℝ => y ^ 2 - 2 * y) ν := i2.sub (i1.const_mul 2)
    rw [h1, integral_add h2 (integrable_const _), integral_sub i2 (i1.const_mul 2),
      integral_const_mul, m1, m2]
    norm_num
  have isq' : Integrable (fun y : ℝ => (1 - y) ^ 2) ν := by
    refine isq.congr (Eventually.of_forall fun y => ?_); ring
  have msq' : ∫ y, (1 - y) ^ 2 ∂ν = 1 := by
    have h1 : (fun y : ℝ => (1 - y) ^ 2) = fun y => (y - 1) ^ 2 := by ext y; ring
    rw [h1, msq]
  have p1 : Integrable (fun u : ℝ × ℝ => z * (u.1 - 1)) (ν.prod ν) :=
    (ia.comp_fst _).const_mul z
  have p2 : Integrable (fun u : ℝ × ℝ => (1 - z) * (1 - u.2)) (ν.prod ν) :=
    (ib.comp_snd _).const_mul _
  constructor
  · simp only [cost]
    rw [integral_add p1 p2, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun y => y - 1), integral_fun_snd (fun y => 1 - y), ma, mb]
    simp
  · have q1 : Integrable (fun u : ℝ × ℝ => z ^ 2 * (u.1 - 1) ^ 2) (ν.prod ν) :=
      (isq.comp_fst _).const_mul _
    have q2 : Integrable (fun u : ℝ × ℝ => (1 - z) ^ 2 * (1 - u.2) ^ 2) (ν.prod ν) :=
      (isq'.comp_snd _).const_mul _
    have q3 : Integrable (fun u : ℝ × ℝ => 2 * z * (1 - z) * ((u.1 - 1) * (1 - u.2))) (ν.prod ν) :=
      (ia.mul_prod ib).const_mul _
    have h1 : ∀ u, cost z u ^ 2 = (z ^ 2 * (u.1 - 1) ^ 2 + (1 - z) ^ 2 * (1 - u.2) ^ 2) +
        2 * z * (1 - z) * ((u.1 - 1) * (1 - u.2)) := fun u => by rw [cost]; ring
    simp_rw [h1]
    have q4 : Integrable (fun u : ℝ × ℝ => z ^ 2 * (u.1 - 1) ^ 2 + (1 - z) ^ 2 * (1 - u.2) ^ 2)
        (ν.prod ν) := q1.add q2
    rw [integral_add q4 q3, integral_add q1 q2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_fun_fst (fun y => (y - 1) ^ 2),
      integral_fun_snd (fun y => (1 - y) ^ 2),
      integral_prod_mul (fun y => y - 1) (fun y => 1 - y), msq, msq', ma, mb]
    simp

/-- The cost has mean zero and the spread `√(z² + (1 - z)²)`. -/
theorem mean_spread (z : ℝ) : ∫ u, cost z u ∂law = 0 ∧
    ∫ u, cost z u ^ 2 ∂law = z ^ 2 + (1 - z) ^ 2 :=
  mean_spread_aux moments.1 moments.2.1 moments.2.2.1 moments.2.2.2 z

/-- The worst cost over the ball of radius `ρ` around the mean `(1, 1)` is `ρ √(z² + (1 - z)²)`. -/
theorem worst_cost {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    IsGreatest (cost z '' {u | (u.1 - 1) ^ 2 + (u.2 - 1) ^ 2 ≤ ρ ^ 2})
      (ρ * √(z ^ 2 + (1 - z) ^ 2)) := by
  have hpos : 0 < z ^ 2 + (1 - z) ^ 2 := by nlinarith [sq_nonneg (2 * z - 1)]
  set N := √(z ^ 2 + (1 - z) ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 hpos
  have hNs : N ^ 2 = z ^ 2 + (1 - z) ^ 2 := Real.sq_sqrt hpos.le
  constructor
  · refine ⟨(1 + ρ * z / N, 1 - ρ * (1 - z) / N), ?_, ?_⟩
    · change (1 + ρ * z / N - 1) ^ 2 + (1 - ρ * (1 - z) / N - 1) ^ 2 ≤ ρ ^ 2
      refine le_of_eq ?_
      field_simp
      rw [hNs]; ring
    · change z * (1 + ρ * z / N - 1) + (1 - z) * (1 - (1 - ρ * (1 - z) / N)) = ρ * N
      field_simp
      rw [hNs]; ring
  · rintro _ ⟨u, hu, rfl⟩
    have hu : (u.1 - 1) ^ 2 + (u.2 - 1) ^ 2 ≤ ρ ^ 2 := hu
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hNs, cost]
    nlinarith [sq_nonneg (z * (1 - u.2) - (1 - z) * (u.1 - 1)), mul_le_mul_of_nonneg_right hu hpos.le]

/-- **The robust problem of every size `ρ > 0` returns `z = 0.5` only.** -/
theorem robust {ρ : ℝ} (hρ : 0 < ρ) {z : ℝ} (hz : z ≠ 1 / 2) :
    ρ * √((1 / 2) ^ 2 + (1 - 1 / 2) ^ 2) < ρ * √(z ^ 2 + (1 - z) ^ 2) := by
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) ?_) hρ
  have := sq_pos_of_ne_zero (sub_ne_zero.2 hz)
  nlinarith

end SL.Targets.Nonell

#print axioms SL.Targets.Nonell.violation
#print axioms SL.Targets.Nonell.numbers
#print axioms SL.Targets.Nonell.mean_spread
#print axioms SL.Targets.Nonell.worst_cost
#print axioms SL.Targets.Nonell.robust
