import SingleLevel.DataUpperOrder

/-! The tail probability at the `k`-th largest of `N` independent observations has the beta law with
parameters `k` and `N + 1 - k`, for every law with a continuous tail. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SL

section betacdf

theorem beta_const {N k : ℕ} (h1 : 1 ≤ k) (hN : k ≤ N) :
    1 / beta (k : ℝ) (N + 1 - k) = k * (N.choose k : ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + 1 + b := ⟨N - (a + 1), by omega⟩
  have e1 : ((a + 1 + b : ℕ) : ℝ) + 1 - ((a + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
  have e2 : ((a + 1 : ℕ) : ℝ) + ((b : ℝ) + 1) = ((a + 1 + b : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e1, beta, e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  rw [show ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have h := Nat.choose_mul_factorial_mul_factorial hN
  rw [show a + 1 + b - (a + 1) = b by omega] at h
  have h' : ((a + 1 + b).choose (a + 1) : ℝ) * (((a : ℝ) + 1) * (a.factorial : ℝ)) * (b.factorial : ℝ)
      = ((a + 1 + b).factorial : ℝ) := by
    rw [← h, Nat.factorial_succ]; push_cast; ring
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hab : ((a + 1 + b).factorial : ℝ) ≠ 0 := by positivity
  rw [one_div_div, div_eq_iff (by positivity), ← h']; ring

/-- The distribution function of the beta law with integer parameters is a binomial tail. -/
theorem beta_cdf {N k : ℕ} (h1 : 1 ≤ k) (hN : k ≤ N) {t : ℝ} (h0 : 0 ≤ t) (ht : t < 1) :
    betaMeasure (k : ℝ) (N + 1 - k) (Iic t) = ENNReal.ofReal (binTail N k t) := by
  let q : ℝ → ℝ := fun x => k * (N.choose k : ℝ) * (x ^ (k - 1) * (1 - x) ^ (N - k))
  have hq : Continuous q := by fun_prop
  rw [← lintegral_indicator_one measurableSet_Iic,
    lintegral_betaMeasure (measurable_one.indicator measurableSet_Iic)]
  have e1 : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / beta (k : ℝ) (N + 1 - k) * x ^ ((k : ℝ) - 1) *
      (1 - x) ^ ((N : ℝ) + 1 - k - 1)) * (Iic t).indicator 1 x
      = (Iic t).indicator (fun x => ENNReal.ofReal (q x)) x := fun x hx => by
    by_cases hxt : x ∈ Iic t
    · rw [indicator_of_mem hxt, indicator_of_mem hxt, Pi.one_apply, mul_one, beta_const h1 hN,
        show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub h1]; simp,
        show (N : ℝ) + 1 - k - 1 = ((N - k : ℕ) : ℝ) by rw [Nat.cast_sub hN]; ring,
        Real.rpow_natCast, Real.rpow_natCast, mul_assoc]
    · rw [indicator_of_notMem hxt, indicator_of_notMem hxt, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioo e1, setLIntegral_indicator measurableSet_Iic]
  have e2 : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h, h2, _⟩; exact ⟨h2, h⟩
    · rintro ⟨h, h2⟩; exact ⟨h2, h, by linarith⟩
  rw [e2, ← ofReal_integral_eq_lintegral_ofReal
    (hq.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_]
  · congr 1
    rw [← intervalIntegral.integral_of_le h0, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := binTail N k) (fun x _ => binTail_hasDerivAt x (N + 1 - k) k (by omega))
      (hq.intervalIntegrable _ _), binTail_zero h1, sub_zero]
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => ?_)
    have h2 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 := hx.1.le
    show 0 ≤ q x
    positivity
end betacdf

section pit
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {T : ℝ → ℝ}

theorem tail_antitone (hT : ∀ s, T s = μ.real {ω | s < X ω}) : Antitone T := fun s t hst => by
  rw [hT, hT]; exact measureReal_mono fun ω hω => lt_of_le_of_lt hst hω

theorem tail_eq_one_sub_cdf (hX : Measurable X) (hT : ∀ s, T s = μ.real {ω | s < X ω}) (s : ℝ) :
    T s = 1 - cdf (μ.map X) s := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hX.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic, hT,
    ← probReal_compl_eq_one_sub (hX measurableSet_Iic)]
  congr 1; ext ω; simp

/-- A continuous tail has no jumps, so `P(X ≥ a) = P(X > a)`. -/
theorem tail_ge (hT : ∀ s, T s = μ.real {ω | s < X ω}) (hc : Continuous T) (a : ℝ) :
    μ.real {ω | a ≤ X ω} = T a := by
  refine le_antisymm ?_ (by rw [hT]; exact measureReal_mono fun ω (hω : a < X ω) => show a ≤ X ω from hω.le)
  have h : Tendsto T (𝓝[<] a) (𝓝 (T a)) := (hc.tendsto a).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun s hs => ?_)
  rw [hT]; exact measureReal_mono fun ω (hω : a ≤ X ω) => show s < X ω from lt_of_lt_of_le hs hω

/-- `T(X)` is uniform on `[0,1]`. -/
theorem tail_uniform (hX : Measurable X) (hT : ∀ s, T s = μ.real {ω | s < X ω})
    (hc : Continuous T) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : μ.real {ω | T (X ω) ≤ t} = t := by
  have hanti := tail_antitone hT
  have hbot : Tendsto T atBot (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atBot (μ.map X))
    rw [sub_zero] at this
    exact this.congr fun s => (tail_eq_one_sub_cdf hX hT s).symm
  have htop : Tendsto T atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (μ.map X))
    rw [sub_self] at this
    exact this.congr fun s => (tail_eq_one_sub_cdf hX hT s).symm
  let E : Set ℝ := {s | T s ≤ t}
  have hEc : IsClosed E := isClosed_le hc continuous_const
  obtain ⟨s0, hs0⟩ := (hbot.eventually (lt_mem_nhds h1)).exists
  have hbdd : BddBelow E := ⟨s0, fun s hs => by
    by_contra hlt
    exact absurd (hs0.trans_le (hanti (not_le.1 hlt).le)) (not_lt.2 hs)⟩
  by_cases hE : E.Nonempty
  · have ha : sInf E ∈ E := hEc.csInf_mem hE hbdd
    have hset : {ω | T (X ω) ≤ t} = {ω | sInf E ≤ X ω} := by
      ext ω; exact ⟨fun h => csInf_le hbdd h, fun h => (hanti h).trans ha⟩
    rw [hset, tail_ge hT hc]
    refine le_antisymm ha ?_
    have h : Tendsto T (𝓝[<] sInf E) (𝓝 (T (sInf E))) :=
      (hc.tendsto _).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h (eventually_mem_nhdsWithin.mono fun s hs => ?_)
    by_contra hlt
    exact absurd (csInf_le hbdd (show s ∈ E from (not_le.1 hlt).le)) (not_le.2 hs)
  · have ht0 : t = 0 := by
      by_contra hne
      obtain ⟨s, hs⟩ := (htop.eventually (gt_mem_nhds (lt_of_le_of_ne h0 (Ne.symm hne)))).exists
      exact hE ⟨s, hs.le⟩
    have : {ω | T (X ω) ≤ t} = ∅ := by
      ext ω; simp only [mem_empty_iff_false, iff_false]; exact fun h => hE ⟨X ω, h⟩
    rw [this, measureReal_empty, ht0]

/-- **The learned risk has a beta law.** `D` are `N` independent observations and `T` is the
(continuous) tail of `X`. Then `T` at the `k`-th largest of the values `X (D i)` has the beta law with
parameters `k` and `N + 1 - k`. -/
theorem map_tail_kthLargest (hX : Measurable X) (hT : ∀ s, T s = μ.real {ω | s < X ω})
    (hc : Continuous T) {N k : ℕ} (h1 : 1 ≤ k) (hN : k ≤ N) :
    Measure.map (fun D : Fin N → Ω => T (kthLargest k fun i => X (D i)))
      (Measure.pi fun _ : Fin N => μ) = betaMeasure (k : ℝ) (N + 1 - k) := by
  classical
  have hm : Measurable fun D : Fin N → Ω => T (kthLargest k fun i => X (D i)) :=
    hc.measurable.comp (measurable_kthLargest.comp
      (measurable_pi_iff.2 fun i => hX.comp (measurable_pi_apply i)))
  have hk : (0 : ℝ) < k := by exact_mod_cast h1
  have hb : (0 : ℝ) < N + 1 - k := by
    have : (k : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have := isProbabilityMeasureBeta hk hb
  have := (Measure.isProbabilityMeasure_map_iff
    (μ := Measure.pi fun _ : Fin N => μ) hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic]
  rcases lt_or_ge t 0 with h0 | h0
  · have e1 : (fun D : Fin N → Ω => T (kthLargest k fun i => X (D i))) ⁻¹' Iic t = ∅ := by
      ext D; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      refine h0.trans_le ?_
      rw [hT]; exact measureReal_nonneg
    rw [e1, measure_empty]
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).symm
    filter_upwards [beta_ae_mem] with x hx h
    exact absurd (hx.1.trans_le h) (not_lt.2 h0.le)
  rcases lt_or_ge t 1 with ht | ht
  · rw [beta_cdf h1 hN h0 ht]
    have hA : MeasurableSet {ω | T (X ω) ≤ t} := measurableSet_le (hc.measurable.comp hX)
      measurable_const
    have hset : (fun D : Fin N → Ω => T (kthLargest k fun i => X (D i))) ⁻¹' Iic t
        = {D | k ≤ (Finset.univ.filter fun i => D i ∈ {ω | T (X ω) ≤ t}).card} := by
      ext D
      exact kthLargest_mem_iff h1 hN (fun i => X (D i)) (A := {s | T s ≤ t})
        fun a b hab ha => (tail_antitone hT hab).trans ha
    rw [hset, ← ofReal_measureReal, count_prob μ hA, tail_uniform hX hT hc h0 ht]
  · have e1 : (fun D : Fin N → Ω => T (kthLargest k fun i => X (D i))) ⁻¹' Iic t = univ := by
      ext D; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      refine le_trans ?_ ht
      rw [hT]; exact measureReal_le_one
    rw [e1, measure_univ]
    refine ((prob_compl_eq_zero_iff measurableSet_Iic).1 (measure_eq_zero_iff_ae_notMem.2 ?_)).symm
    filter_upwards [beta_ae_mem] with x hx h
    exact h (hx.2.le.trans ht)
end pit

end SL

#print axioms SL.map_tail_kthLargest
