import SingleLevel.DataUpperLoss

/-! Appendix "Proof of Theorem `thm:data`(a)", paragraph "Other values of `k_l`". If
`(N+1) P q_l = k + f` with an integer `k ≥ 1` and `0 ≤ f < 1`, take the `(k+1)`-th largest error with
probability `f` and the `k`-th largest otherwise. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

variable {L : Type*} [Fintype L] {N : ℕ}

/-- A uniform random number on `[0,1]`. -/
noncomputable abbrev coin : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure coin := ⟨by simp⟩

/-- The randomized split, a function of the data and of one independent uniform number `u`. -/
noncomputable def randomSplit (k : L → ℕ) (f : L → ℝ) (Du : (Fin N → L → ℝ) × ℝ) (l : L) : ℝ :=
  if Du.2 < f l then learnedSplit (fun l => k l + 1) Du.1 l else learnedSplit k Du.1 l

theorem coin_lt {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) : coin.real (Iio f) = f := by
  rw [measureReal_restrict_apply measurableSet_Iio]
  have : Iio f ∩ Icc (0 : ℝ) 1 = Ico 0 f := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans h1⟩⟩
  rw [this, Real.volume_real_Ico_of_le h0, sub_zero]

/-- The mean of a choice between two functions of the data. -/
theorem mean_choice {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {G₀ G₁ : Ω → ℝ} (h₀ : Integrable G₀ ν) (h₁ : Integrable G₁ ν) {f : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    Integrable (fun p : Ω × ℝ => if p.2 < f then G₁ p.1 else G₀ p.1) (ν.prod coin) ∧
    ∫ p, (if p.2 < f then G₁ p.1 else G₀ p.1) ∂ν.prod coin
      = f * ∫ x, G₁ x ∂ν + (1 - f) * ∫ x, G₀ x ∂ν := by
  have e : (fun p : Ω × ℝ => if p.2 < f then G₁ p.1 else G₀ p.1) =
      fun p => G₁ p.1 * (Iio f).indicator 1 p.2 + G₀ p.1 * (Iio f)ᶜ.indicator 1 p.2 := by
    funext p
    by_cases h : p.2 < f
    · simp [h]
    · simp [h, not_lt.1 h]
  have i1 : Integrable ((Iio f).indicator (1 : ℝ → ℝ)) coin :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have i2 : Integrable ((Iio f)ᶜ.indicator (1 : ℝ → ℝ)) coin :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio.compl
  have j1 := h₁.mul_prod i1
  have j2 := h₀.mul_prod i2
  rw [e]
  refine ⟨j1.add j2, ?_⟩
  rw [integral_add j1 j2, integral_prod_mul, integral_prod_mul, integral_indicator_one
    measurableSet_Iio, integral_indicator_one measurableSet_Iio.compl,
    probReal_compl_eq_one_sub measurableSet_Iio, coin_lt hf hf1]
  ring

variable {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {k : L → ℕ} {f : L → ℝ}

theorem errTail_randomSplit (l : L) : (fun Du : (Fin N → L → ℝ) × ℝ =>
    errTail μ l (randomSplit k f Du l)) = fun Du => if Du.2 < f l
      then errTail μ l (learnedSplit (fun l => k l + 1) Du.1 l)
      else errTail μ l (learnedSplit k Du.1 l) := by
  funext Du; unfold randomSplit; split_ifs <;> rfl

/-- **"Other values of `k_l`", the risk.** The randomized split has expected total risk exactly `P`.
It needs `(N+1) P q_l ≤ N`, which the paper does not say: if `k = N` and `f > 0`, there is no
`(k+1)`-th largest error. -/
theorem random_risk (hc : ∀ l, Continuous (errTail μ l)) {P : ℝ} {q : L → ℝ}
    (hq1 : ∑ l, q l = 1) (h1 : ∀ l, 1 ≤ k l) (hf : ∀ l, 0 ≤ f l) (hf1 : ∀ l, f l < 1)
    (hk : ∀ l, (N + 1) * P * q l = k l + f l) (hkN : ∀ l, (N + 1) * P * q l ≤ N) :
    Integrable (fun Du => totRisk μ (randomSplit k f Du)) ((dataLaw μ N).prod coin) ∧
    ∫ Du, totRisk μ (randomSplit k f Du) ∂(dataLaw μ N).prod coin = P := by
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN : ∀ l, k l ≤ N := fun l => by
    have h2 : (k l : ℝ) ≤ N := by linarith [hk l, hkN l, hf l]
    exact_mod_cast h2
  have hm := fun l => mean_choice (ν := dataLaw μ N)
    (integrable_errTail_learned (k := k) l (hc l))
    (integrable_errTail_learned (k := fun l => k l + 1) l (hc l)) (hf l) (hf1 l).le
  have hint : ∀ l ∈ Finset.univ, Integrable (fun Du => errTail μ l (randomSplit k f Du l))
      ((dataLaw μ N).prod coin) := fun l _ => by
    rw [errTail_randomSplit]; exact (hm l).1
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  unfold totRisk
  rw [integral_finsetSum _ hint]
  calc _ = ∑ l, P * q l := Finset.sum_congr rfl fun l _ => by
        rw [errTail_randomSplit, (hm l).2, mean_errTail_learned l (hc l) (h1 l) (hN l)]
        have e : P * q l = (k l + f l) / (N + 1) := by rw [← hk l]; field_simp
        rcases (hf l).eq_or_lt with h0 | h0
        · rw [e, ← h0]; ring
        · have h3 : k l + 1 ≤ N := by
            have h2 : (k l : ℝ) < N := by linarith [hk l, hkN l]
            exact_mod_cast h2
          rw [mean_errTail_learned (k := fun l => k l + 1) l (hc l) (by omega) h3, e]
          push_cast; ring
    _ = P := by rw [← Finset.mul_sum, hq1, mul_one]

variable [Nonempty L] {P W : ℝ} {g lam sstar q : L → ℝ}

/-- **"Other values of `k_l`", the loss.** The term `ω(k_l)` of `eq:learnedloss` is replaced by at most
`ω(k)` with `k` the integer part of `(N+1) P q_l`. The loss is almost surely at most a variable `Y` with
this mean. If every error has a mean, the loss itself has a mean and it obeys the bound. -/
theorem random_loss (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l) (hf : ∀ l, 0 ≤ f l)
    (hf1 : ∀ l, f l < 1) (hk : ∀ l, (N + 1) * P * q l = k l + f l)
    (hkN : ∀ l, (N + 1) * P * q l ≤ N) :
    (∃ Y : (Fin N → L → ℝ) × ℝ → ℝ, Integrable Y ((dataLaw μ N).prod coin) ∧
      (∀ᵐ Du ∂(dataLaw μ N).prod coin, ∑ l, g l * (randomSplit k f Du l - sstar l) ≤ Y Du) ∧
      ∫ Du, Y Du ∂(dataLaw μ N).prod coin ≤ W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1))) ∧
    ((∀ l, Integrable (fun ξ : L → ℝ => ξ l) μ) →
      Integrable (fun Du => ∑ l, g l * (randomSplit k f Du l - sstar l)) ((dataLaw μ N).prod coin) ∧
      ∫ Du, ∑ l, g l * (randomSplit k f Du l - sstar l) ∂(dataLaw μ N).prod coin
        ≤ W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1))) := by
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN : ∀ l, k l ≤ N := fun l => by
    have h2 : (k l : ℝ) ≤ N := by linarith [hk l, hkN l, hf l]
    exact_mod_cast h2
  have hN' : ∀ l, 0 < f l → k l + 1 ≤ N := fun l h0 => by
    have h2 : (k l : ℝ) < N := by linarith [hk l, hkN l]
    exact_mod_cast h2
  let k' : L → ℕ := fun l => k l + 1
  -- the logarithm of the risk, set to zero if the `(k+1)`-th largest error is never used
  let G₁ : L → (Fin N → L → ℝ) → ℝ := fun l D =>
    if 0 < f l then Real.log (errTail μ l (learnedSplit k' D l)) else 0
  let G₀ : L → (Fin N → L → ℝ) → ℝ := fun l D => Real.log (errTail μ l (learnedSplit k D l))
  have i₀ : ∀ l, Integrable (G₀ l) (dataLaw μ N) := fun l =>
    integrable_log_learned l (h.cont l) (h1 l) (hN l)
  have i₁ : ∀ l, Integrable (G₁ l) (dataLaw μ N) := fun l => by
    by_cases h0 : 0 < f l
    · simp only [G₁, h0, ite_true]
      exact integrable_log_learned (k := k') l (h.cont l) (by simp [k']) (hN' l h0)
    · simp only [G₁, h0, ite_false]; exact integrable_const _
  have hm := fun l => mean_choice (i₀ l) (i₁ l) (hf l) (hf1 l).le
  let Y : (Fin N → L → ℝ) × ℝ → ℝ := fun Du =>
    W * ∑ l, q l * (Real.log (P * q l) - if Du.2 < f l then G₁ l Du.1 else G₀ l Du.1)
  have hYi : ∀ l ∈ Finset.univ, Integrable (fun Du : (Fin N → L → ℝ) × ℝ => q l *
      (Real.log (P * q l) - if Du.2 < f l then G₁ l Du.1 else G₀ l Du.1))
      ((dataLaw μ N).prod coin) := fun l _ => ((integrable_const _).sub (hm l).1).const_mul _
  have hY : Integrable Y ((dataLaw μ N).prod coin) := (integrable_finsetSum _ hYi).const_mul _
  -- positive risk, and `u ≥ 0`
  have hpos : ∀ᵐ Du ∂(dataLaw μ N).prod coin, (∀ l, 0 < errTail μ l (learnedSplit k Du.1 l)) ∧
      (∀ l, 0 < f l → 0 < errTail μ l (learnedSplit k' Du.1 l)) := by
    have h2 : ∀ᵐ D ∂dataLaw μ N, (∀ l, 0 < errTail μ l (learnedSplit k D l)) ∧
        (∀ l, 0 < f l → 0 < errTail μ l (learnedSplit k' D l)) :=
      (ae_all_iff.2 fun l => errTail_learned_pos l (h.cont l) (h1 l) (hN l)).and
        (ae_all_iff.2 fun l => by
          by_cases h0 : 0 < f l
          · filter_upwards [errTail_learned_pos (k := k') l (h.cont l) (by simp [k']) (hN' l h0)]
              with D hD _ using hD
          · exact ae_of_all _ fun D h2 => absurd h2 h0)
    exact Measure.quasiMeasurePreserving_fst.ae h2
  have hu : ∀ᵐ Du ∂(dataLaw μ N).prod coin, 0 ≤ Du.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun u hu => hu.1))
  have hle : ∀ᵐ Du ∂(dataLaw μ N).prod coin,
      ∑ l, g l * (randomSplit k f Du l - sstar l) ≤ Y Du := by
    filter_upwards [hpos, hu] with Du hD hu
    simp only [Y]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [h.g_eq l]
    have hw := (mul_pos h.W_pos (h.q_pos l)).le
    unfold randomSplit
    by_cases hlt : Du.2 < f l
    · have h0 : 0 < f l := hu.trans_lt hlt
      have := mul_le_mul_of_nonneg_left (h.tangent l (hD.2 l h0)) hw
      simp only [hlt, ite_true, G₁, h0]
      linarith
    · have := mul_le_mul_of_nonneg_left (h.tangent l (hD.1 l)) hw
      simp only [hlt, ite_false, G₀]
      linarith
  have hmean : ∫ Du, Y Du ∂(dataLaw μ N).prod coin
      ≤ W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1)) := by
    simp only [Y]
    rw [integral_const_mul, integral_finsetSum _ hYi]
    refine mul_le_mul_of_nonneg_left ?_ h.W_pos.le
    have : ∑ l, q l * omegaFn (k l) - omegaFn (N + 1)
        = ∑ l, q l * (omegaFn (k l) - omegaFn (N + 1)) := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.q_sum, one_mul]
    rw [this]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (h.q_pos l).le
    rw [integral_sub (integrable_const _) (hm l).1, integral_const, probReal_univ, one_smul,
      (hm l).2]
    have hk0 : (0 : ℝ) < k l := by exact_mod_cast h1 l
    have e : P * q l = (k l + f l) / (N + 1) := by rw [← hk l]; field_simp
    have hlog : Real.log (k l + f l) ≤ Real.log (k l) + f l / k l := by
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k l + f l) / k l by
        have := hf l; positivity)
      rw [Real.log_div (by have := hf l; positivity) hk0.ne'] at h2
      have : (k l + f l) / k l - 1 = f l / k l := by field_simp; ring
      linarith
    have m₀ : ∫ D, G₀ l D ∂dataLaw μ N
        = Real.log (k l / (N + 1)) - (omegaFn (k l) - omegaFn (N + 1)) :=
      mean_log_learned l (h.cont l) (h1 l) (hN l)
    rw [m₀, e, Real.log_div (by have := hf l; positivity) hN0.ne', Real.log_div hk0.ne' hN0.ne']
    rcases (hf l).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have m₁ : ∫ D, G₁ l D ∂dataLaw μ N
          = Real.log ((k l + 1) / (N + 1)) - (omegaFn (k l + 1) - omegaFn (N + 1)) := by
        simp only [G₁, h0, ite_true]
        have := mean_log_learned (k := k') (μ := μ) l (h.cont l) (by simp [k']) (hN' l h0)
        simpa [k'] using this
      have hs := logDeriv_Gamma_add_one hk0
      rw [m₁, Real.log_div (by positivity) hN0.ne']
      unfold omegaFn at *
      rw [hs]
      have : f l * (1 / (k l : ℝ)) = f l / k l := by ring
      nlinarith
  refine ⟨⟨Y, hY, hle, hmean⟩, fun hi => ?_⟩
  have hint : Integrable (fun Du => ∑ l, g l * (randomSplit k f Du l - sstar l))
      ((dataLaw μ N).prod coin) := by
    refine integrable_finsetSum _ fun l _ => Integrable.const_mul ?_ _
    refine Integrable.sub ?_ (integrable_const _)
    have h2 : Integrable (fun D => learnedSplit k' D l) (dataLaw μ N) := by
      by_cases h0 : k' l ≤ N
      · exact integrable_learnedSplit (hi l) (by simp [k']) h0
      · have : (fun D : Fin N → L → ℝ => learnedSplit k' D l) = fun _ => 0 := by
          funext D; simp [learnedSplit, kthLargest, h0]
        rw [this]; exact integrable_const _
    exact (mean_choice (integrable_learnedSplit (k := k) (hi l) (h1 l) (hN l)) h2 (hf l)
      (hf1 l).le).1
  exact ⟨hint, (integral_mono_ae hint hY hle).trans hmean⟩

end SL

#print axioms SL.random_risk
#print axioms SL.random_loss
