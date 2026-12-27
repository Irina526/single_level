import SingleLevel.DataLowerModel

/-! Theorem 15(b), Step 3: facts on the beta law that the posterior calculation needs. Conjugacy (the
likelihood times a beta law is a multiple of a beta law) and the mean residual life of a beta law with
both parameters at least one. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

lemma betaPDFReal_nonneg' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) : 0 ≤ betaPDFReal a b s := by
  by_cases h : 0 < s ∧ s < 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, h]

lemma integral_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ s, f s ∂(betaMeasure a b) = ∫ s, betaPDFReal a b s * f s := by
  unfold betaMeasure
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [betaPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (betaPDFReal_nonneg' ha hb s)]

lemma integrable_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    Integrable f (betaMeasure a b) ↔ Integrable fun s => betaPDFReal a b s * f s := by
  unfold betaMeasure
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [betaPDF, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (betaPDFReal_nonneg' ha hb s)]

/-- **Conjugacy.** The likelihood `t^k (1-t)^(N-k)` times the density of the beta law `(a, b)` is a
multiple of the density of the beta law `(a + k, b + N - k)`. -/
lemma pdf_mul_lik {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N k : ℕ} (hk : k ≤ N) (s : ℝ) :
    betaPDFReal a b s * lik N k s
      = beta (a + k) (b + (N - k)) / beta a b * betaPDFReal (a + k) (b + (N - k)) s := by
  by_cases h : 0 < s ∧ s < 1
  · have h1 : 0 < beta a b := beta_pos ha hb
    have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
    have h2 : 0 < beta (a + k) (b + (N - k)) := beta_pos (by positivity) (by linarith)
    have h3 : 0 < 1 - s := by linarith [h.2]
    simp only [betaPDFReal, h, and_self, ite_true]
    have e1 : s ^ (a + k - 1) = s ^ (a - 1) * s ^ k := by
      rw [show a + k - 1 = (a - 1) + (k : ℝ) by ring, Real.rpow_add_natCast h.1.ne']
    have e2 : (1 - s) ^ (b + (N - k : ℝ) - 1) = (1 - s) ^ (b - 1) * (1 - s) ^ (N - k) := by
      rw [show b + (N - k : ℝ) - 1 = (b - 1) + ((N - k : ℕ) : ℝ) by push_cast [hk]; ring,
        Real.rpow_add_natCast h3.ne']
    rw [e1, e2]
    unfold lik
    field_simp
  · simp [betaPDFReal, h]

/-- Conjugacy for integrals. -/
lemma integral_lik {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N k : ℕ} (hk : k ≤ N) (f : ℝ → ℝ) :
    ∫ s, lik N k s * f s ∂(betaMeasure a b)
      = beta (a + k) (b + (N - k)) / beta a b * ∫ s, f s ∂(betaMeasure (a + k) (b + (N - k))) := by
  have hNk : (0 : ℝ) ≤ N - k := sub_nonneg.2 (Nat.cast_le.2 hk)
  rw [integral_betaMeasure ha hb, integral_betaMeasure (by positivity) (by linarith),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [← mul_assoc, pdf_mul_lik ha hb hk, mul_assoc]

/-- The ratio of the shifted density to the density decreases, in the form without division. -/
lemma pdf_shift {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 < u)
    (huv : u ≤ v) (hv : v + c < 1) :
    betaPDFReal a b (v + c) * betaPDFReal a b u ≤ betaPDFReal a b (u + c) * betaPDFReal a b v := by
  have h1 : 0 < beta a b := beta_pos (by linarith) (by linarith)
  have hv0 : 0 < v := by linarith
  simp only [betaPDFReal, show 0 < v + c ∧ v + c < 1 from ⟨by linarith, hv⟩,
    show 0 < u ∧ u < 1 from ⟨hu, by linarith⟩, show 0 < u + c ∧ u + c < 1 from
    ⟨by linarith, by linarith⟩, show 0 < v ∧ v < 1 from ⟨hv0, by linarith⟩, and_self, ite_true]
  have e1 : (v + c) ^ (a - 1) * u ^ (a - 1) ≤ (u + c) ^ (a - 1) * v ^ (a - 1) := by
    rw [← Real.mul_rpow (by linarith) hu.le, ← Real.mul_rpow (by linarith) hv0.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have e2 : (1 - (v + c)) ^ (b - 1) * (1 - u) ^ (b - 1)
      ≤ (1 - (u + c)) ^ (b - 1) * (1 - v) ^ (b - 1) := by
    rw [← Real.mul_rpow (by linarith) (by linarith), ← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (mul_nonneg (by linarith) (by linarith)) (by nlinarith) (by linarith)
  have p1 : 0 ≤ (1 - (v + c)) ^ (b - 1) * (1 - u) ^ (b - 1) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have p2 : 0 ≤ (u + c) ^ (a - 1) * v ^ (a - 1) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  have e3 := mul_le_mul e1 e2 p1 p2
  have h4 : 0 ≤ (1 / beta a b) * (1 / beta a b) := by positivity
  calc _ = (1 / beta a b) * (1 / beta a b) * ((v + c) ^ (a - 1) * u ^ (a - 1)
        * ((1 - (v + c)) ^ (b - 1) * (1 - u) ^ (b - 1))) := by ring
    _ ≤ (1 / beta a b) * (1 / beta a b) * ((u + c) ^ (a - 1) * v ^ (a - 1)
        * ((1 - (u + c)) ^ (b - 1) * (1 - v) ^ (b - 1))) := mul_le_mul_of_nonneg_left e3 h4
    _ = _ := by ring

/-- **The mean residual life of a beta law with parameters at least one is at most its mean**, also
if the law is cut at `hi`: `E[X - lo; lo ≤ X ≤ hi] ≤ E[X] Prob(lo ≤ X ≤ hi)`. The paper gets this from
the log-concave density. Here it is the inequality `(u - m) w(u) ≤ (u - m) w(m)` for the decreasing
ratio `w` of the shifted density to the density. -/
theorem mrl {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1) :
    ∫ s in Icc lo hi, (s - lo) ∂(betaMeasure a b)
      ≤ a / (a + b) * (betaMeasure a b).real (Icc lo hi) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hprob := isProbabilityMeasureBeta ha0 hb0
  set m := a / (a + b) with hm
  have hm0 : 0 < m := by positivity
  have hm1 : m < 1 := by rw [hm, div_lt_one (by positivity)]; linarith
  set d := betaPDFReal a b with hd
  have hdm : 0 < d m := betaPDFReal_pos hm0 hm1 ha0 hb0
  have hd0 : ∀ s, 0 ≤ d s := betaPDFReal_nonneg' ha0 hb0
  -- integrability
  have i1 : Integrable d := by
    have := (integrable_betaMeasure ha0 hb0 (fun _ => (1 : ℝ))).1 (integrable_const _)
    simpa using this
  have i2 : Integrable fun s => d s * s := (integrable_betaMeasure ha0 hb0 _).1
    (beta_integrable_id ha0 hb0)
  have i3 : Integrable fun s => (Icc lo hi).indicator (fun s => d s * (s - lo - m)) s := by
    refine Integrable.indicator ?_ measurableSet_Icc
    have := i2.sub (i1.mul_const (lo + m))
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply]; ring
  -- the claim as an integral of one function
  have h1 : ∫ s in Icc lo hi, (s - lo) ∂(betaMeasure a b) - m * (betaMeasure a b).real (Icc lo hi)
      = ∫ s, (Icc lo hi).indicator (fun s => d s * (s - lo - m)) s := by
    have j1 : ∫ s in Icc lo hi, (s - lo) ∂(betaMeasure a b)
        = ∫ s, d s * (Icc lo hi).indicator (fun s => s - lo) s := by
      rw [← integral_indicator measurableSet_Icc, integral_betaMeasure ha0 hb0]
    have j2 : (betaMeasure a b).real (Icc lo hi)
        = ∫ s, d s * (Icc lo hi).indicator (fun _ => 1) s := by
      rw [← integral_indicator_one measurableSet_Icc, integral_betaMeasure ha0 hb0]; rfl
    have k1 : Integrable fun s => d s * (Icc lo hi).indicator (fun s => s - lo) s := by
      have : Integrable fun s => (Icc lo hi).indicator (fun s => d s * s - d s * lo) s :=
        (i2.sub (i1.mul_const lo)).indicator measurableSet_Icc
      refine this.congr (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Icc lo hi <;> simp [hs]; ring
    have k2 : Integrable fun s => d s * (Icc lo hi).indicator (fun _ => 1) s := by
      have : Integrable fun s => (Icc lo hi).indicator d s := i1.indicator measurableSet_Icc
      refine this.congr (Filter.Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Icc lo hi <;> simp [hs]
    rw [j1, j2, ← integral_const_mul, ← integral_sub k1 (k2.const_mul m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc lo hi <;> simp [hs]; ring
  -- shift by `lo`
  have h2 : ∫ s, (Icc lo hi).indicator (fun s => d s * (s - lo - m)) s
      = ∫ u, (Icc lo hi).indicator (fun s => d s * (s - lo - m)) (u + lo) :=
    (integral_add_right_eq_self _ lo).symm
  -- compare with a multiple of the density
  set K := (if m + lo ≤ hi then d (m + lo) else 0) / d m with hK
  have hK0 : 0 ≤ K := div_nonneg (by split_ifs; exacts [hd0 _, le_rfl]) hdm.le
  have hKm : K * d m = if m + lo ≤ hi then d (m + lo) else 0 := div_mul_cancel₀ _ hdm.ne'
  have h3 : ∀ u, (Icc lo hi).indicator (fun s => d s * (s - lo - m)) (u + lo)
      ≤ K * (d u * u - m * d u) := by
    intro u
    by_cases hu : u + lo ∈ Icc lo hi
    · rw [indicator_of_mem hu]
      have hu0 : 0 ≤ u := by linarith [hu.1]
      have e : u + lo - lo - m = u - m := by ring
      rw [e]
      rcases hu0.eq_or_lt with rfl | hu0
      · have : d 0 = 0 := by simp [hd, betaPDFReal]
        rw [this]
        have := mul_nonneg (hd0 (0 + lo)) hm0.le
        linarith
      rcases le_total u m with hum | hum
      · -- `w(m) ≤ w(u)`
        have k : K * d u ≤ d (u + lo) := by
          refine le_of_mul_le_mul_right ?_ hdm
          have e1 : K * d u * d m = (if m + lo ≤ hi then d (m + lo) else 0) * d u := by
            rw [← hKm]; ring
          rw [e1]
          split_ifs with hml
          · exact pdf_shift ha hb hlo.le hu0 hum (hml.trans_lt hhi)
          · rw [zero_mul]; exact mul_nonneg (hd0 _) (hd0 _)
        nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 hum)]
      · have hml : m + lo ≤ hi := by linarith [hu.2]
        have k : d (u + lo) ≤ K * d u := by
          refine le_of_mul_le_mul_right ?_ hdm
          have e1 : K * d u * d m = d (m + lo) * d u := by
            rw [ite_eq_left hml] at hKm; rw [← hKm]; ring
          rw [e1]
          exact pdf_shift ha hb hlo.le hm0 hum (hu.2.trans_lt hhi)
        nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 hum)]
    · rw [indicator_of_notMem hu]
      rcases lt_or_ge u 0 with hu0 | hu0
      · have : d u = 0 := by simp [hd, betaPDFReal, not_lt.2 hu0.le]
        simp [this]
      · have hu1 : hi < u + lo := by
          by_contra hcon; exact hu ⟨by linarith, not_lt.1 hcon⟩
        rcases le_total u m with hum | hum
        · have hml : ¬ (m + lo ≤ hi) := by linarith
          have : K = 0 := by rw [hK, ite_eq_right hml, zero_div]
          simp [this]
        · have := mul_nonneg hK0 (mul_nonneg (hd0 u) (sub_nonneg.2 hum))
          linarith
  have h4 : ∫ u, K * (d u * u - m * d u) = 0 := by
    rw [integral_const_mul, integral_sub i2 (i1.const_mul m), integral_const_mul]
    have e1 : ∫ u, d u * u = m := by
      rw [← integral_betaMeasure ha0 hb0 (fun s => s)]; exact beta_mean ha0 hb0
    have e2 : ∫ u, d u = 1 := by
      have := integral_betaMeasure ha0 hb0 (fun _ => (1 : ℝ))
      simpa using this.symm
    rw [e1, e2]; ring
  have h5 : ∫ u, (Icc lo hi).indicator (fun s => d s * (s - lo - m)) (u + lo) ≤ 0 := by
    rw [← h4]
    exact integral_mono (i3.comp_add_right lo) ((i2.sub (i1.const_mul m)).const_mul K) h3
  linarith

end SL.DL

#print axioms SL.DL.mrl
