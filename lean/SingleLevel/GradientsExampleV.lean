import SingleLevel.GradientsExample

/-! Example `ex:parabola`, second part. The gradient of the violation, by differentiation under the
expectation as the paper says, and the comparison of the two gradients. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL.Grad.Parabola

/-- The density of `v₁` at the boundary times the density of `v₂`, that is the weight
`φ / ‖∇ψ‖ dS` of `lem:gradNL` in the coordinate `s = v₂`. -/
noncomputable def wgt (z : ℝ × ℝ) (s : ℝ) : ℝ := phi (z.1 - z.2 / 2 * s ^ 2) * phi s

lemma wgt_pos (z : ℝ × ℝ) (s : ℝ) : 0 < wgt z s := mul_pos (phi_pos _) (phi_pos _)

lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  rw [phi_eq]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

lemma pow_phi_int (k : ℕ) : Integrable fun s : ℝ => s ^ k * phi s := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := k)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).const_mul (√(2 * Real.pi))⁻¹
  refine h.congr (Eventually.of_forall fun s => ?_)
  simp only [phi_eq, Real.rpow_natCast]
  rw [show -s ^ 2 / 2 = -(1 / 2) * s ^ 2 by ring]; ring

lemma wgt_cont (z : ℝ × ℝ) : Continuous (wgt z) := by
  unfold wgt; exact (phi_cont.comp (by fun_prop)).mul phi_cont

lemma pow_wgt_int (z : ℝ × ℝ) (k : ℕ) : Integrable fun s : ℝ => s ^ k * wgt z s := by
  refine (pow_phi_int k).norm.mono' ((continuous_pow k).mul (wgt_cont z)).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  rw [norm_mul, norm_mul, wgt, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (phi_pos (z.1 - z.2 / 2 * s ^ 2)).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (phi_le_one _)

/-- The moments of the weight. -/
noncomputable def mom (z : ℝ × ℝ) (k : ℕ) : ℝ := ∫ s : ℝ, s ^ k * wgt z s

/-- `ω`, the integral of the weight. -/
noncomputable def om (z : ℝ × ℝ) : ℝ := ∫ s : ℝ, wgt z s

/-- The second entry of `a^crit = (-1, ·)`, the mean of `v₂²/2` given that the constraint is at its limit. -/
noncomputable def crit (z : ℝ × ℝ) : ℝ := (om z)⁻¹ * ∫ s : ℝ, s ^ 2 / 2 * wgt z s

lemma mom_zero (z : ℝ × ℝ) : mom z 0 = om z := by simp [mom, om]
lemma om_pos (z : ℝ × ℝ) : 0 < om z := by
  have hi : Integrable (wgt z) := by simpa using pow_wgt_int z 0
  rw [om, integral_pos_iff_support_of_nonneg (fun s => (wgt_pos z s).le) hi]
  have h : Function.support (wgt z) = univ := eq_univ_of_forall fun s => (wgt_pos z s).ne'
  rw [h]; simp

lemma crit_eq (z : ℝ × ℝ) : crit z * om z = mom z 2 / 2 := by
  rw [crit, mom, mul_comm, mul_inv_cancel_left₀ (om_pos z).ne', ← integral_div]
  congr 1; ext s; ring

/-- The violation as an expectation over `v₂`. -/
lemma viol_eq (z : ℝ × ℝ) : viol z = ∫ s, Mult.normalTail (z.1 - z.2 / 2 * s ^ 2) ∂(gaussianReal 0 1) := by
  have hm : MeasurableSet {v : ℝ × ℝ | z.1 < v.1 + z.2 / 2 * v.2 ^ 2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [viol, measureReal_def, γ2, Measure.prod_apply_symm hm,
    ← integral_toReal (measurable_measure_prodMk_right hm).aemeasurable
      (Eventually.of_forall fun s => measure_lt_top _ _)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Mult.normalTail, Phi]
  rw [← probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def]
  congr 2
  ext x
  simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le]
  constructor <;> intro h <;> linarith

/-- **Differentiation under the expectation.** The violation is differentiable at every decision, with the
gradient `ω (-1, a)` where `a` is the mean of `v₂²/2` given that the constraint is at its limit. This is
the formula of `lem:gradNL` on the parabola, which is not compact. -/
theorem viol_hasFDerivAt (z : ℝ × ℝ) :
    HasFDerivAt viol (om z • (-ContinuousLinearMap.fst ℝ ℝ ℝ + crit z • ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have hv : viol = fun z : ℝ × ℝ => ∫ s, Mult.normalTail (z.1 - z.2 / 2 * s ^ 2) ∂(gaussianReal 0 1) :=
    funext viol_eq
  let F' : ℝ × ℝ → ℝ → ℝ × ℝ →L[ℝ] ℝ := fun z s =>
    (-phi (z.1 - z.2 / 2 * s ^ 2)) • (ContinuousLinearMap.fst ℝ ℝ ℝ -
      (s ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd : ∀ (z : ℝ × ℝ) (s : ℝ), HasFDerivAt (fun z : ℝ × ℝ => Mult.normalTail (z.1 - z.2 / 2 * s ^ 2))
      (F' z s) z := by
    intro z s
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1 - z.2 / 2 * s ^ 2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ - (s ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul (s ^ 2 / 2))
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact (Mult.normalTail_hasDeriv _).comp_hasFDerivAt z h1
  have hγ : (gaussianReal 0 1) = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hsq : Integrable (fun s : ℝ => 1 + s ^ 2 / 2) (gaussianReal 0 1) := by
    have h1 := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    have h2 : Integrable (fun s : ℝ => s ^ 2) (gaussianReal 0 1) := by simpa using h1.integrable_sq
    exact (integrable_const 1).add (h2.div_const 2)
  have hcont : ∀ z, Continuous (F' z) := by
    intro z
    have h1 : Continuous fun s : ℝ => -phi (z.1 - z.2 / 2 * s ^ 2) :=
      (phi_cont.comp (by fun_prop)).neg
    exact h1.smul (by fun_prop)
  have hTc : Continuous Mult.normalTail :=
    continuous_iff_continuousAt.2 fun x => (Mult.normalTail_hasDeriv x).continuousAt
  have main := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gaussianReal 0 1) (𝕜 := ℝ)
    (F := fun (z : ℝ × ℝ) s => Mult.normalTail (z.1 - z.2 / 2 * s ^ 2)) (F' := F') (x₀ := z)
    (s := univ) (bound := fun s => 1 + s ^ 2 / 2) Filter.univ_mem
    (Eventually.of_forall fun z => (hTc.comp (by fun_prop)).aestronglyMeasurable)
    (by
      refine Integrable.mono' (integrable_const 1) (hTc.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (Mult.normalTail_pos _).le]
      have := Phi_pos (z.1 - z.2 / 2 * s ^ 2)
      simp only [Mult.normalTail]; linarith)
    (hcont z).aestronglyMeasurable
    (Eventually.of_forall fun s z _ => by
      simp only [F']
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (phi_pos _).le]
      have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ - (s ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ 1 + s ^ 2 / 2 := by
        refine (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
      exact (mul_le_of_le_one_left (norm_nonneg _) (phi_le_one _)).trans h1)
    hsq (Eventually.of_forall fun s z _ => hd z s)
  rw [← hv] at main
  convert main using 1
  have hFi : Integrable (F' z) (gaussianReal 0 1) := by
    refine hsq.mono' (hcont z).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    simp only [F']
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (phi_pos _).le]
    have h1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ - (s ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ 1 + s ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
    exact (mul_le_of_le_one_left (norm_nonneg _) (phi_le_one _)).trans h1
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.integral_apply hFi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e1 : ∀ s : ℝ, gaussianPDFReal 0 1 s • (F' z s) w
      = (-w.1) * wgt z s + w.2 * (s ^ 2 / 2 * wgt z s) := by
    intro s
    change phi s * (-phi (z.1 - z.2 / 2 * s ^ 2) * (w.1 - s ^ 2 / 2 * w.2)) = _
    unfold wgt; ring
  simp only [e1]
  have i0 : Integrable (wgt z) := by simpa using pow_wgt_int z 0
  have i2 : Integrable fun s : ℝ => s ^ 2 / 2 * wgt z s := by
    refine ((pow_wgt_int z 2).div_const 2).congr (Eventually.of_forall fun s => ?_)
    simp only; ring
  rw [integral_add (i0.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have e2 : ∫ s : ℝ, s ^ 2 / 2 * wgt z s = om z * crit z := by
    rw [crit, mul_inv_cancel_left₀ (om_pos z).ne']
  rw [e2, ← om]
  change om z * (-w.1 + crit z * w.2) = _
  ring

/-! ### The mean of `v₂²/2` at the limit is above `0.75` -/

/-- `z₁ z₂ - 1`. -/
noncomputable def al (z : ℝ × ℝ) : ℝ := z.1 * z.2 - 1
/-- `z₂²/2`. -/
noncomputable def be (z : ℝ × ℝ) : ℝ := z.2 ^ 2 / 2

lemma wgt_hasDeriv (z : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (wgt z) (s * (al z - be z * s ^ 2) * wgt z s) s := by
  have h1 : HasDerivAt (fun s : ℝ => z.1 - z.2 / 2 * s ^ 2) (-(z.2 * s)) s := by
    have := ((hasDerivAt_pow 2 s).const_mul (z.2 / 2)).const_sub z.1
    convert this using 1; norm_num; ring
  have h2 := ((phi_hasDeriv (z.1 - z.2 / 2 * s ^ 2)).comp s h1).mul (phi_hasDeriv s)
  convert h2 using 1
  · rfl
  · simp only [wgt, al, be, Function.comp]; ring

/-- Integration by parts, `E[1 + α s² - β s⁴] = 0`. -/
lemma parts1 (z : ℝ × ℝ) : mom z 0 + al z * mom z 2 = be z * mom z 4 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => s ^ 1 * wgt z s)
      (s ^ 0 * wgt z s + al z * (s ^ 2 * wgt z s) - be z * (s ^ 4 * wgt z s)) s := by
    intro s
    have := (hasDerivAt_pow 1 s).mul (wgt_hasDeriv z s)
    convert this using 1
    simp; ring
  have hi : Integrable fun s : ℝ =>
      s ^ 0 * wgt z s + al z * (s ^ 2 * wgt z s) - be z * (s ^ 4 * wgt z s) :=
    ((pow_wgt_int z 0).add ((pow_wgt_int z 2).const_mul _)).sub ((pow_wgt_int z 4).const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd hi (pow_wgt_int z 1)
  have h1 : Integrable fun s : ℝ => s ^ 0 * wgt z s + al z * (s ^ 2 * wgt z s) :=
    (pow_wgt_int z 0).add ((pow_wgt_int z 2).const_mul _)
  rw [integral_sub h1 ((pow_wgt_int z 4).const_mul _),
    integral_add (pow_wgt_int z 0) ((pow_wgt_int z 2).const_mul _), integral_const_mul,
    integral_const_mul] at h
  simp only [mom]; linarith

/-- Integration by parts, `E[3 s² + α s⁴ - β s⁶] = 0`. -/
lemma parts2 (z : ℝ × ℝ) : 3 * mom z 2 + al z * mom z 4 = be z * mom z 6 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => s ^ 3 * wgt z s)
      (3 * (s ^ 2 * wgt z s) + al z * (s ^ 4 * wgt z s) - be z * (s ^ 6 * wgt z s)) s := by
    intro s
    have := (hasDerivAt_pow 3 s).mul (wgt_hasDeriv z s)
    convert this using 1
    simp; ring
  have h1 : Integrable fun s : ℝ => 3 * (s ^ 2 * wgt z s) + al z * (s ^ 4 * wgt z s) :=
    ((pow_wgt_int z 2).const_mul _).add ((pow_wgt_int z 4).const_mul _)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (h1.sub ((pow_wgt_int z 6).const_mul _)) (pow_wgt_int z 3)
  rw [integral_sub h1 ((pow_wgt_int z 6).const_mul _),
    integral_add ((pow_wgt_int z 2).const_mul _) ((pow_wgt_int z 4).const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  simp only [mom]; linarith

/-- The inequality of Cauchy and Schwarz for `s²` and `s⁴`. -/
lemma cauchy (z : ℝ × ℝ) : mom z 4 ^ 2 ≤ mom z 2 * mom z 6 := by
  have h : ∀ x : ℝ, 0 ≤ mom z 2 * (x * x) + (-2 * mom z 4) * x + mom z 6 := by
    intro x
    have h1 : 0 ≤ ∫ s : ℝ, s ^ 2 * (s ^ 2 - x) ^ 2 * wgt z s :=
      integral_nonneg fun s => mul_nonneg (by positivity) (wgt_pos z s).le
    have e : ∀ s : ℝ, s ^ 2 * (s ^ 2 - x) ^ 2 * wgt z s
        = x * x * (s ^ 2 * wgt z s) + (-2 * x) * (s ^ 4 * wgt z s) + s ^ 6 * wgt z s := by
      intro s; ring
    simp only [e] at h1
    have h2 : Integrable fun s : ℝ => x * x * (s ^ 2 * wgt z s) + (-2 * x) * (s ^ 4 * wgt z s) :=
      ((pow_wgt_int z 2).const_mul _).add ((pow_wgt_int z 4).const_mul _)
    rw [integral_add h2 (pow_wgt_int z 6),
      integral_add ((pow_wgt_int z 2).const_mul _) ((pow_wgt_int z 4).const_mul _),
      integral_const_mul, integral_const_mul] at h1
    simp only [mom]; linarith
  have := discrim_le_zero h
  rw [discrim] at this; linarith

/-- For `ρ² > 15/4` the mean of `v₂²/2` at the limit is above `0.75`, so the two gradients of
`thm:oneNL` are linearly independent. For the size of the paper the number is `1.04` (not proved). -/
theorem crit_gt {ρ : ℝ} (h : 15 / 4 < ρ ^ 2) : 3 / 4 < crit (dec ρ) := by
  have hq : 3 / 2 < ρ ^ 2 := by linarith
  have hs := root_pos hq
  have hs2 := root_sq hq
  set z := dec ρ with hz
  set R := root ρ with hR
  have ha : al z = 3 / 4 * (R⁻¹) ^ 2 := by
    simp only [al, hz, dec, ← hR]; field_simp; ring
  have hb : be z = (R⁻¹) ^ 2 / 2 := by simp only [be, hz, dec, ← hR]
  set q := (R⁻¹) ^ 2 with hq'
  have hq0 : 0 < q := by positivity
  have hqR : q * R ^ 2 = 1 := by rw [hq']; field_simp
  have hq1 : q < 4 / 9 := by
    have : 9 / 4 < R ^ 2 := by rw [hs2]; linarith
    nlinarith
  have h1 := parts1 z
  have h2 := parts2 z
  have h3 := cauchy z
  rw [mom_zero] at h1
  rw [ha, hb] at h1 h2
  have h4 : mom z 2 = 2 * (crit z * om z) := by rw [crit_eq]; ring
  have h0 := om_pos z
  have h5 : 0 ≤ mom z 2 := by
    refine integral_nonneg fun s => mul_nonneg (by positivity) (wgt_pos z s).le
  by_contra hcon
  push Not at hcon
  set A := mom z 2
  set Q := mom z 4
  set S := mom z 6
  set w := om z
  have h6 : A ≤ 3 / 2 * w := by rw [h4]; nlinarith
  -- `Q q / 2 = w + 3/4 q A` and `S q / 2 = 3 A + 3/4 q Q`
  have hQ : q * Q = 2 * w + 3 / 2 * q * A := by linarith
  have hS : q * S = 6 * A + 3 / 2 * q * Q := by linarith
  have h7 : (q * Q) ^ 2 ≤ q * A * (q * S) := by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg q)]
  rw [hS, show 3 / 2 * q * Q = 3 / 2 * (q * Q) by ring, hQ] at h7
  -- `(2w + 1.5 q A) 2 w ≤ 6 q A²`
  have h8 : (2 * w + 3 / 2 * q * A) * (2 * w) ≤ 6 * q * A ^ 2 := by nlinarith
  have h9 : A * A ≤ 3 / 2 * w * A := mul_le_mul_of_nonneg_right h6 h5
  have h10 : 0 ≤ w * (3 / 2 * w - A) := mul_nonneg h0.le (by linarith)
  nlinarith [mul_nonneg hq0.le h10, mul_le_mul_of_nonneg_left h9 hq0.le, mul_pos h0 h0,
    mul_lt_mul_of_pos_right hq1 (mul_pos h0 h0)]

/-- **Example `ex:parabola`, one size is not optimal.** Let `ε` be the violation of the decision of the size
`ρ`. Some decision has a violation below `ε` and a lower cost. -/
theorem one_size_not_optimal {ρ : ℝ} (h : 15 / 4 < ρ ^ 2) :
    ∃ z : ℝ × ℝ, 0 ≤ z.2 ∧ viol z < viol (dec ρ) ∧ cost z < cost (dec ρ) := by
  have hq : 3 / 2 < ρ ^ 2 := by linarith
  set z := dec ρ with hz
  have hc := crit_gt h
  rw [← hz] at hc
  -- the direction `-((c + 0.75)/2, 1)`
  let w : ℝ × ℝ := (-((crit z + 3 / 4) / 2), -1)
  have h1 : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    have h0 : HasDerivAt (fun t : ℝ => t • w) ((1 : ℝ) • w) 0 := (hasDerivAt_id (0 : ℝ)).smul_const w
    rw [one_smul] at h0
    exact h0.const_add z
  have h2 : HasDerivAt (fun t : ℝ => viol (z + t • w)) (om z * ((3 / 4 - crit z) / 2)) 0 := by
    have h3 : HasFDerivAt viol (om z • (-ContinuousLinearMap.fst ℝ ℝ ℝ +
        crit z • ContinuousLinearMap.snd ℝ ℝ ℝ)) (z + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact viol_hasFDerivAt z
    have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) h3 h1
    refine h4.congr_deriv ?_
    change om z * (-(-((crit z + 3 / 4) / 2)) + crit z * (-1)) = _
    ring
  have hneg : om z * ((3 / 4 - crit z) / 2) < 0 := mul_neg_of_pos_of_neg (om_pos z) (by linarith)
  have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), viol (z + t • w) < viol z := by
    have h6 := hasDerivAt_iff_tendsto_slope.1 h2
    have h7 := (h6.mono_left (nhdsWithin_mono (0 : ℝ) (t := {0}ᶜ) (s := Ioi 0)
      (fun x (hx : 0 < x) => (ne_of_gt hx : x ≠ 0)))).eventually
      (gt_mem_nhds hneg)
    filter_upwards [h7, self_mem_nhdsWithin] with t ht ht0
    have ht0 : (0 : ℝ) < t := ht0
    simp only [slope, sub_zero, zero_smul, add_zero, vsub_eq_sub, smul_eq_mul] at ht
    have := (inv_mul_lt_iff₀ ht0).1 ht
    linarith
  have hz2 : 0 < z.2 := inv_pos.2 (root_pos hq)
  obtain ⟨t, ht, ht0, htz⟩ := (h5.and (Ioo_mem_nhdsGT hz2)).exists
  refine ⟨z + t • w, ?_, ht, ?_⟩
  · change 0 ≤ z.2 + t * (-1); linarith
  · change z.1 + t * (-((crit z + 3 / 4) / 2)) - 3 / 4 * (z.2 + t * (-1)) < z.1 - 3 / 4 * z.2
    nlinarith

#print axioms dec_optimal
#print axioms worst_case
#print axioms numbers
#print axioms viol_hasFDerivAt
#print axioms crit_gt
#print axioms one_size_not_optimal

end SL.Grad.Parabola
