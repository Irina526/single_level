import SingleLevel.DataUpperExample

/-! The loss of the learned split can have the mean minus infinity under the assumptions of Theorem
`thm:data`(a). One constraint, one observation, `P = 1/2`, and the tail `exp(1/s)` for `s < 0`, zero for
`s ≥ 0`. Its logarithm is concave, and it approaches one so slowly on the left that the error has no
mean. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

/-- The law of `1 / log V` for a uniform `V`, as a law on vectors with one entry. -/
noncomputable def slowLaw : Measure (Unit → ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun v _ => (Real.log v)⁻¹

theorem measurable_slow : Measurable fun (v : ℝ) (_ : Unit) => (Real.log v)⁻¹ :=
  measurable_pi_iff.2 fun _ => Real.measurable_log.inv

instance : IsProbabilityMeasure slowLaw := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff measurable_slow.aemeasurable).2 inferInstance

theorem slow_tail (s : ℝ) : errTail slowLaw () s = expNegInvGlue (-s) := by
  have hms : MeasurableSet {ξ : Unit → ℝ | s < ξ ()} :=
    measurableSet_lt measurable_const (measurable_pi_apply ())
  unfold errTail slowLaw
  rw [map_measureReal_apply measurable_slow hms,
    measureReal_restrict_apply (measurable_slow hms)]
  have hneg : ∀ v ∈ Ioo (0 : ℝ) 1, (Real.log v)⁻¹ < 0 := fun v hv =>
    inv_lt_zero.2 (Real.log_neg hv.1 hv.2)
  rcases le_or_gt 0 s with hs | hs
  · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
    have : (fun (v : ℝ) (_ : Unit) => (Real.log v)⁻¹) ⁻¹' {ξ | s < ξ ()} ∩ Ioo 0 1 = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h hv
      linarith [hneg v hv]
    rw [this, measureReal_empty]
  · have e : (fun (v : ℝ) (_ : Unit) => (Real.log v)⁻¹) ⁻¹' {ξ | s < ξ ()} ∩ Ioo 0 1
        = Ioo 0 (Real.exp s⁻¹) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioo]
      constructor
      · rintro ⟨h, hv0, hv1⟩
        refine ⟨hv0, (Real.log_lt_iff_lt_exp hv0).1 ?_⟩
        have h2 := (inv_lt_inv_of_neg (hneg v ⟨hv0, hv1⟩) hs).2 h
        rwa [inv_inv] at h2
      · rintro ⟨hv0, hv⟩
        have h3 := (Real.log_lt_iff_lt_exp hv0).2 hv
        have hs' : s⁻¹ < 0 := inv_lt_zero.2 hs
        have hv1 : v < 1 := by
          have : Real.exp s⁻¹ < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hs'
          linarith
        refine ⟨?_, hv0, hv1⟩
        have h4 := (inv_lt_inv_of_neg hs' (Real.log_neg hv0 hv1)).2 h3
        rwa [inv_inv] at h4
    rw [e, Real.volume_real_Ioo_of_le (Real.exp_pos _).le, sub_zero]
    have : ¬ -s ≤ 0 := by linarith
    simp only [expNegInvGlue, this, ite_false]
    congr 1; rw [inv_neg, neg_neg]

theorem concaveOn_inv_neg : ConcaveOn ℝ (Iio (0 : ℝ)) fun s => s⁻¹ := by
  refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : x < 0 := hx
  have hy' : y < 0 := hy
  have hz : a • x + b • y < 0 := convex_Iio (0 : ℝ) hx hy ha hb hab
  simp only [smul_eq_mul] at *
  have h1 : a * x⁻¹ + b * y⁻¹ = (a * y + b * x) / (x * y) := by
    have hx0 := hx'.ne
    have hy0 := hy'.ne
    field_simp
  rw [h1, inv_eq_one_div, div_le_iff₀ (mul_pos_of_neg_of_neg hx' hy'), one_div,
    ← div_eq_inv_mul, le_div_iff_of_neg hz]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- `1 / log v` is not integrable on the unit interval, because of its behavior near one. -/
theorem not_integrable_inv_log : ¬ IntegrableOn (fun v : ℝ => (Real.log v)⁻¹) (Ioo (0 : ℝ) 1) := by
  intro h
  have h1 : IntegrableOn (fun v : ℝ => (Real.log v)⁻¹) (Ioo (1 / 2 : ℝ) 1) :=
    h.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have h2 : IntegrableOn (fun v : ℝ => (v - 1)⁻¹) (Ioo (1 / 2 : ℝ) 1) := by
    refine Integrable.mono' (h1.norm.const_mul 2) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun v hv => ?_)
    have hv0 : 0 < v := by linarith [hv.1]
    have hlog : Real.log v < 0 := Real.log_neg hv0 hv.2
    have h3 : 1 - v⁻¹ ≤ Real.log v := Real.one_sub_inv_le_log_of_pos hv0
    have h4 : v⁻¹ ≤ 2 := by rw [inv_le_comm₀ hv0 two_pos]; linarith [hv.1]
    have h5 : 1 - v⁻¹ = (v - 1) * v⁻¹ := by field_simp
    have h6 : -Real.log v ≤ 2 * (1 - v) := by nlinarith [hv.2]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_neg hlog,
      abs_of_neg (by linarith [hv.2] : v - 1 < 0)]
    have h7 : 0 < -Real.log v := by linarith
    have h8 : 0 < 1 - v := by linarith [hv.2]
    rw [show -(v - 1) = 1 - v by ring, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h8 h7]
    linarith
  have h3 : IntervalIntegrable (fun v : ℝ => (v - 1)⁻¹) volume (1 / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 h2
  rcases intervalIntegrable_sub_inv_iff.1 h3 with h4 | h4
  · norm_num at h4
  · exact h4 (by rw [uIcc_of_le (by norm_num)]; exact ⟨by norm_num, le_rfl⟩)

/-- **The loss of Theorem `thm:data`(a) need not have a finite mean.** The law `slowLaw` with `L = 1`,
`N = 1`, `P = 1/2` and `k = 1` satisfies every assumption of the theorem, but the loss is not integrable.
Its positive part is integrable (`learned_loss_majorant`), so its mean is minus infinity. -/
theorem loss_without_mean : ∃ (g lam sstar q : Unit → ℝ) (W : ℝ),
    PricedSplit slowLaw (1 / 2) g lam sstar q W ∧
    (∀ l, (((fun _ => 1 : Unit → ℕ) l : ℕ) : ℝ) = (((1 : ℕ) : ℝ) + 1) * (1 / 2) * q l) ∧
    ¬ Integrable (fun D : Fin 1 → Unit → ℝ =>
      ∑ l, g l * (learnedSplit (fun _ => 1) D l - sstar l)) (dataLaw slowLaw 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htail : ∀ s < 0, errTail slowLaw () s = Real.exp s⁻¹ := fun s hs => by
    rw [slow_tail]
    have : ¬ -s ≤ 0 := by linarith
    simp only [expNegInvGlue, this, ite_false]
    congr 1; rw [inv_neg, neg_neg]
  have hset : {s | 0 < errTail slowLaw () s} = Iio 0 := by
    ext s
    simp only [mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra hs
      rw [slow_tail, expNegInvGlue.zero_of_nonpos (by linarith [not_lt.1 hs])] at h
      exact lt_irrefl _ h
    · intro hs; rw [htail s hs]; exact Real.exp_pos _
  set s₀ : ℝ := -(Real.log 2)⁻¹ with hs₀
  have hs0 : s₀ < 0 := by rw [hs₀]; have := inv_pos.2 hlog2; linarith
  have hinv : s₀⁻¹ = -Real.log 2 := by rw [hs₀, inv_neg, inv_inv]
  refine ⟨fun _ => Real.log 2 ^ 2, fun _ => Real.log 2 ^ 2, fun _ => s₀, fun _ => 1, 1, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun l => ?_, fun _ => by positivity, fun _ => by positivity,
      ?_, fun _ => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
    · have : errTail slowLaw l = fun s => expNegInvGlue (-s) := funext slow_tail
      rw [this]; exact (expNegInvGlue.contDiff (n := 0)).continuous.comp continuous_neg
    · simp [hlog2.ne']
    · field_simp
    · change errTail slowLaw () s₀ = _
      rw [htail _ hs0, hinv, Real.exp_neg, Real.exp_log two_pos]; norm_num
    · change ConcaveOn ℝ {s | 0 < errTail slowLaw () s} _
      rw [hset]
      refine concaveOn_inv_neg.congr fun s hs => ?_
      change s⁻¹ = Real.log (errTail slowLaw () s)
      rw [htail s hs, Real.log_exp]
    · have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-Real.log 2 ^ 2) s₀ := by
        have := hasDerivAt_inv hs0.ne
        refine this.congr_deriv ?_
        rw [← inv_pow, hinv]; ring
      refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds hs0] with s hs
      change Real.log (errTail slowLaw () s) = s⁻¹
      rw [htail s hs, Real.log_exp]
  · intro _; norm_num
  · intro h
    have e : (fun D : Fin 1 → Unit → ℝ => ∑ l : Unit, Real.log 2 ^ 2 *
        (learnedSplit (fun _ => 1) D l - s₀)) = fun D => Real.log 2 ^ 2 * (D 0 () - s₀) := by
      funext D
      obtain ⟨i, hi⟩ := kthLargest_mem_range (k := 1) le_rfl le_rfl fun i : Fin 1 => D i ()
      simp only [Finset.univ_unique, Finset.sum_singleton]
      change Real.log 2 ^ 2 * (kthLargest 1 (fun i => D i ()) - s₀) = _
      rw [hi, Subsingleton.elim i 0]
    simp only at h
    rw [e] at h
    have h1 : Integrable (fun D : Fin 1 → Unit → ℝ => D 0 ()) (dataLaw slowLaw 1) := by
      have h2 := (h.const_mul (Real.log 2 ^ 2)⁻¹).add (integrable_const s₀)
      refine h2.congr (ae_of_all _ fun D => ?_)
      simp only [Pi.add_apply]
      have : Real.log 2 ^ 2 ≠ 0 := by positivity
      field_simp; ring
    have hmp := measurePreserving_eval (fun _ : Fin 1 => slowLaw) 0
    have h2 : Integrable (fun ξ : Unit → ℝ => ξ ()) slowLaw := by
      rw [← hmp.map_eq]
      exact (integrable_map_measure (measurable_pi_apply ()).aestronglyMeasurable
        hmp.measurable.aemeasurable).2 h1
    have h3 : Integrable (fun v : ℝ => (Real.log v)⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (integrable_map_measure (measurable_pi_apply ()).aestronglyMeasurable
        measurable_slow.aemeasurable).1 h2
    exact not_integrable_inv_log h3
end SL

#print axioms SL.loss_without_mean
