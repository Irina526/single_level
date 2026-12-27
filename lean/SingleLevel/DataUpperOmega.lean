import Mathlib

/-! The functions `ω(x) = log x - Γ'(x)/Γ(x)` and `φ(r) = r - 1 - log r` of Appendix "Two facts on
beta laws" (first half of Lemma `lem:omega`). The paper uses the integral representation of `ω`.
Here everything follows from the convexity of `log Γ` (Bohr-Mollerup, in Mathlib) and the series
`ω(x) = ∑ [1/(x+n) - log (1 + 1/(x+n))]`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

/-- `ω(x) = log x - Γ'(x)/Γ(x)`. -/
noncomputable def omegaFn (x : ℝ) : ℝ := Real.log x - logDeriv Real.Gamma x
/-- `φ(r) = r - 1 - log r`. -/
noncomputable def phiFn (r : ℝ) : ℝ := r - 1 - Real.log r

section phi

theorem phiFn_one : phiFn 1 = 0 := by simp [phiFn]

theorem phiFn_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ phiFn r := by
  have := Real.log_le_sub_one_of_pos hr
  unfold phiFn; linarith

theorem phiFn_pos {r : ℝ} (hr : 0 < r) (h1 : r ≠ 1) : 0 < phiFn r := by
  have := Real.log_lt_sub_one_of_pos hr h1
  unfold phiFn; linarith

theorem phiFn_tangent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    phiFn r + (s - r) * (1 - 1 / r) ≤ phiFn s := by
  have h := Real.log_le_sub_one_of_pos (div_pos hs hr)
  rw [Real.log_div hs.ne' hr.ne'] at h
  have e : phiFn r + (s - r) * (1 - 1 / r) = s - 1 - (Real.log r + (s / r - 1)) := by
    unfold phiFn; field_simp; ring
  rw [e]; unfold phiFn; linarith

theorem phiFn_convexOn : ConvexOn ℝ (Ioi 0) phiFn := by
  have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) fun r : ℝ => r + (-1) :=
    (convexOn_id (convex_Ioi 0)).add_const (-1)
  have := h1.sub strictConcaveOn_log_Ioi.concaveOn
  refine this.congr fun r _ => ?_
  simp [phiFn, sub_eq_add_neg]
end phi

section digamma

theorem hasDerivAt_log_Gamma {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => Real.log (Real.Gamma x)) (logDeriv Real.Gamma x) x := by
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    (Real.differentiableOn_Gamma_Ioi x hx).differentiableAt (Ioi_mem_nhds hx)
  have := hd.hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  simpa [logDeriv_apply] using this

theorem log_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1)) = Real.log x + Real.log (Real.Gamma x) := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

theorem logDeriv_Gamma_add_one {x : ℝ} (hx : 0 < x) :
    logDeriv Real.Gamma (x + 1) = logDeriv Real.Gamma x + 1 / x := by
  have h1 : HasDerivAt (fun y => Real.log (Real.Gamma (y + 1))) (logDeriv Real.Gamma (x + 1)) x := by
    have := hasDerivAt_log_Gamma (show 0 < x + 1 by linarith)
    exact this.comp_add_const x 1
  have h2 : HasDerivAt (fun y => Real.log y + Real.log (Real.Gamma y))
      (x⁻¹ + logDeriv Real.Gamma x) x := (Real.hasDerivAt_log hx.ne').add (hasDerivAt_log_Gamma hx)
  have h3 : (fun y => Real.log (Real.Gamma (y + 1))) =ᶠ[𝓝 x]
      fun y => Real.log y + Real.log (Real.Gamma y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using log_Gamma_add_one hy
  rw [h1.unique (h2.congr_of_eventuallyEq h3)]; ring

/-- `Γ'(x)/Γ(x) ≤ log x`, from the convexity of `log Γ`. -/
theorem logDeriv_Gamma_le_log {x : ℝ} (hx : 0 < x) : logDeriv Real.Gamma x ≤ Real.log x := by
  have h := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (x := x) (y := x + 1) hx
    (show (0 : ℝ) < x + 1 by linarith) (by linarith) (hasDerivAt_log_Gamma hx)
  simpa [slope_def_field, log_Gamma_add_one hx] using h

theorem log_le_logDeriv_Gamma {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ logDeriv Real.Gamma (x + 1) := by
  have h1 : (0 : ℝ) < x + 1 := by linarith
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (x := x) (y := x + 1) hx
    h1 (by linarith) (hasDerivAt_log_Gamma h1)
  simpa [slope_def_field, log_Gamma_add_one hx] using h

theorem omegaFn_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ omegaFn x :=
  sub_nonneg.2 (logDeriv_Gamma_le_log hx)

/-- The paper states this for `x ≥ 1`. It holds for all `x > 0`. -/
theorem omegaFn_le_inv {x : ℝ} (hx : 0 < x) : omegaFn x ≤ 1 / x := by
  have := log_le_logDeriv_Gamma hx
  rw [logDeriv_Gamma_add_one hx] at this
  unfold omegaFn; linarith

theorem omegaFn_tendsto : Tendsto omegaFn atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using omegaFn_nonneg hx
  · filter_upwards [eventually_gt_atTop 0] with x hx using omegaFn_le_inv hx

/-- One step of the series of `ω`: `ω(x) - ω(x+1) = 1/x - log(x+1) + log x`. -/
noncomputable def omegaStep (x : ℝ) : ℝ := 1 / x - Real.log (x + 1) + Real.log x

theorem omegaFn_sub_add_one {x : ℝ} (hx : 0 < x) : omegaFn x - omegaFn (x + 1) = omegaStep x := by
  unfold omegaFn omegaStep; rw [logDeriv_Gamma_add_one hx]; ring

theorem omegaFn_eq_sum {x : ℝ} (hx : 0 < x) (N : ℕ) :
    omegaFn x = ∑ n ∈ Finset.range N, omegaStep (x + n) + omegaFn (x + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← omegaFn_sub_add_one (by positivity), ih]
    push_cast; rw [add_assoc x]; ring

theorem omegaFn_shift_tendsto (x : ℝ) : Tendsto (fun N : ℕ => omegaFn (x + N)) atTop (𝓝 0) :=
  omegaFn_tendsto.comp (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)

theorem omegaFn_series {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, omegaStep (x + n)) atTop (𝓝 (omegaFn x)) := by
  have h := (tendsto_const_nhds (x := omegaFn x)).sub (omegaFn_shift_tendsto x)
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [omegaFn_eq_sum hx N]; ring

theorem omegaStep_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt omegaStep (-(1 / (x ^ 2 * (x + 1)))) x := by
  have h1 : x + 1 ≠ 0 := by positivity
  have h := (((hasDerivAt_id x).fun_inv hx.ne').sub
    (((hasDerivAt_id x).add_const 1).log h1)).add (Real.hasDerivAt_log hx.ne')
  have e : omegaStep = ((fun y : ℝ => (id y)⁻¹) - fun y => Real.log (id y + 1)) + Real.log := by
    funext y; simp [omegaStep]
  rw [e]
  convert h using 1
  simp only [id]
  field_simp; ring

theorem omegaStep_convexOn : ConvexOn ℝ (Ioi 0) omegaStep := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt omegaStep (-(1 / (x ^ 2 * (x + 1)))) x :=
    fun x hx => omegaStep_hasDerivAt hx
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    gcongr

theorem omegaStep_strictAntiOn : StrictAntiOn omegaStep (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt omegaStep (-(1 / (x ^ 2 * (x + 1)))) x :=
    fun x hx => omegaStep_hasDerivAt hx
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  intro x hx
  have hx' : (0 : ℝ) < x := hx
  rw [(hd x hx).deriv]
  have : 0 < 1 / (x ^ 2 * (x + 1)) := by positivity
  linarith

/-- **Lemma `lem:omega`.** `ω` is decreasing. -/
theorem omegaFn_strictAntiOn : StrictAntiOn omegaFn (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have h := (omegaFn_series hx').sub (omegaFn_series hy')
  have h0 : omegaStep y < omegaStep x := omegaStep_strictAntiOn hx hy hxy
  have : omegaStep x - omegaStep y ≤ omegaFn x - omegaFn y := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← Finset.sum_sub_distrib]
    have := Finset.single_le_sum (s := Finset.range N)
      (f := fun n : ℕ => omegaStep (x + n) - omegaStep (y + n)) (fun n _ => ?_)
      (Finset.mem_range.2 (show 0 < N by omega))
    · simpa using this
    · refine sub_nonneg.2 (omegaStep_strictAntiOn.antitoneOn ?_ ?_ (by linarith))
      · show (0 : ℝ) < x + n; positivity
      · show (0 : ℝ) < y + n; positivity
  linarith

/-- **Lemma `lem:omega`.** `ω` is convex. -/
theorem omegaFn_convexOn : ConvexOn ℝ (Ioi 0) omegaFn := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have hz : (0 : ℝ) < a • x + b • y := convex_Ioi (0 : ℝ) hx hy ha hb hab
  refine le_of_tendsto_of_tendsto' (omegaFn_series hz)
    (((omegaFn_series hx').const_smul a).add ((omegaFn_series hy').const_smul b)) fun N => ?_
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have hxn : x + n ∈ Ioi (0 : ℝ) := by show (0 : ℝ) < x + n; positivity
  have hyn : y + n ∈ Ioi (0 : ℝ) := by show (0 : ℝ) < y + n; positivity
  have := omegaStep_convexOn.2 hxn hyn ha hb hab
  convert this using 2
  simp only [smul_eq_mul]
  linear_combination -(n : ℝ) * hab

/-- A function with a negative derivative on `x > 0` that tends to zero is positive. -/
theorem pos_of_deriv {D D' : ℝ → ℝ} (hD : ∀ x, 0 < x → HasDerivAt D (D' x) x)
    (hneg : ∀ x, 0 < x → D' x < 0) (h0 : Tendsto D atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < D x := by
  have hanti : StrictAntiOn D (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx => (hD x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro x hx
    rw [(hD x hx).deriv]; exact hneg x hx
  have h1 : 0 ≤ D (x + 1) := by
    refine le_of_tendsto h0 ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn (show (0 : ℝ) < x + 1 by linarith) (show (0 : ℝ) < y by linarith) hy
  have h2 : D (x + 1) < D x := hanti hx (show (0 : ℝ) < x + 1 by linarith) (by linarith)
  linarith

theorem omegaStep_tendsto : Tendsto omegaStep atTop (𝓝 0) := by
  have h := omegaFn_tendsto.sub
    (omegaFn_tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using omegaFn_sub_add_one hx

theorem hasDerivAt_half_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-(1 / (2 * x ^ 2))) x := by
  have h := (hasDerivAt_inv hx.ne').const_mul (1 / 2 : ℝ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only; ring
  · field_simp

theorem hasDerivAt_twelfth_inv_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => 1 / (12 * x ^ 2)) (-(1 / (6 * x ^ 3))) x := by
  have h := ((hasDerivAt_pow 2 x).fun_inv (pow_ne_zero 2 hx.ne')).const_mul (1 / 12 : ℝ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only; ring
  · push_cast; field_simp; norm_num

theorem tendsto_half_inv : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)

theorem tendsto_twelfth_inv_sq : Tendsto (fun x : ℝ => 1 / (12 * x ^ 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))

theorem omegaStep_lower {x : ℝ} (hx : 0 < x) :
    1 / (2 * x) - 1 / (2 * (x + 1)) < omegaStep x := by
  have hs : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  have h := pos_of_deriv (D := fun x => omegaStep x - (1 / (2 * x) - 1 / (2 * (x + 1))))
    (D' := fun x => -(1 / (2 * x ^ 2 * (x + 1) ^ 2))) (fun y hy => by
      refine ((omegaStep_hasDerivAt hy).sub ((hasDerivAt_half_inv hy).sub
        ((hasDerivAt_half_inv (show 0 < y + 1 by linarith)).comp_add_const y 1))).congr_deriv ?_
      field_simp; ring)
    (fun y hy => by
      have : 0 < 1 / (2 * y ^ 2 * (y + 1) ^ 2) := by positivity
      linarith)
    (by simpa using omegaStep_tendsto.sub (tendsto_half_inv.sub (tendsto_half_inv.comp hs))) hx
  linarith

theorem omegaStep_upper {x : ℝ} (hx : 0 < x) :
    omegaStep x < (1 / (2 * x) + 1 / (12 * x ^ 2))
      - (1 / (2 * (x + 1)) + 1 / (12 * (x + 1) ^ 2)) := by
  have hs : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
  have h := pos_of_deriv (D := fun x => ((1 / (2 * x) + 1 / (12 * x ^ 2))
      - (1 / (2 * (x + 1)) + 1 / (12 * (x + 1) ^ 2))) - omegaStep x)
    (D' := fun x => -(1 / (6 * x ^ 3 * (x + 1) ^ 3))) (fun y hy => by
      have hy1 : 0 < y + 1 := by linarith
      refine ((((hasDerivAt_half_inv hy).add (hasDerivAt_twelfth_inv_sq hy)).sub
        (((hasDerivAt_half_inv hy1).comp_add_const y 1).add
          ((hasDerivAt_twelfth_inv_sq hy1).comp_add_const y 1))).sub
          (omegaStep_hasDerivAt hy)).congr_deriv ?_
      field_simp; ring)
    (fun y hy => by
      have : 0 < 1 / (6 * y ^ 3 * (y + 1) ^ 3) := by positivity
      linarith)
    (by simpa using ((tendsto_half_inv.add tendsto_twelfth_inv_sq).sub
      ((tendsto_half_inv.comp hs).add (tendsto_twelfth_inv_sq.comp hs))).sub omegaStep_tendsto) hx
  linarith

/-- If `D(x+1) < D(x)` for all `x > 0` and `D → 0`, then `D > 0`. -/
theorem pos_of_step {D : ℝ → ℝ} (hD : ∀ x, 0 < x → D (x + 1) < D x) (h0 : Tendsto D atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : 0 < D x := by
  have ha : ∀ N : ℕ, D (x + 1 + N) ≤ D (x + 1) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have := hD (x + 1 + N) (by positivity)
      push_cast; rw [← add_assoc]; linarith
  have h1 : 0 ≤ D (x + 1) := le_of_tendsto'
    (h0.comp (tendsto_atTop_add_const_left _ (x + 1) tendsto_natCast_atTop_atTop)) ha
  linarith [hD x hx]

/-- **Lemma `lem:omega`**, lower bound. -/
theorem omegaFn_lower {x : ℝ} (hx : 0 < x) : 1 / (2 * x) < omegaFn x := by
  have h := pos_of_step (D := fun x => omegaFn x - 1 / (2 * x)) (fun y hy => by
    have h1 := omegaStep_lower hy
    rw [← omegaFn_sub_add_one hy] at h1
    linarith) (by
    simpa using omegaFn_tendsto.sub tendsto_half_inv) hx
  linarith

/-- **Lemma `lem:omega`**, upper bound. -/
theorem omegaFn_upper {x : ℝ} (hx : 0 < x) : omegaFn x < 1 / (2 * x) + 1 / (12 * x ^ 2) := by
  have h := pos_of_step (D := fun x => 1 / (2 * x) + 1 / (12 * x ^ 2) - omegaFn x) (fun y hy => by
    have h1 := omegaStep_upper hy
    rw [← omegaFn_sub_add_one hy] at h1
    linarith) (by
    simpa using (tendsto_half_inv.add tendsto_twelfth_inv_sq).sub omegaFn_tendsto) hx
  linarith

theorem omegaFn_pos {x : ℝ} (hx : 0 < x) : 0 < omegaFn x :=
  lt_trans (by positivity) (omegaFn_lower hx)
end digamma

end SL

#print axioms SL.omegaFn_strictAntiOn
#print axioms SL.omegaFn_convexOn
#print axioms SL.omegaFn_lower
#print axioms SL.omegaFn_upper
