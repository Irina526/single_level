import SingleLevel.DataUpperSizeB

/-! Two warnings about Section 5.

1. `plain_split_unbounded`. In the class `𝓕` nothing bounds the saving of the learned split from below:
where a protection falls below `τ`, the tail can be much flatter there. So "replacing one size by the
learned split pays only if `KL(q‖π) > d/(2m)`" is false for the learned split itself. It is true for
the split of Proposition `prop:onesizedata`(c), whose protections are raised to at least `τ`.
2. `loss_without_mean` in `DataUpperMean.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SL

set_option linter.unusedSectionVars false

/-- The error with tail `min {1, t e^{-λ(s-τ)}}` above `τ` and the flatter `min {1, t e^{-λ'(s-τ)}}`
below `τ`, as a function of a uniform number `v`. -/
noncomputable def bentErr (τ lam lam' t v : ℝ) : ℝ :=
  τ - Real.log (v / t) / (if v ≤ t then lam else lam')

/-- The logarithm of that tail. -/
noncomputable def bentLog (τ lam lam' t s : ℝ) : ℝ :=
  min 0 (Real.log t + min (-lam * (s - τ)) (-lam' * (s - τ)))

theorem bentLog_concave (τ lam lam' t : ℝ) : ConcaveOn ℝ univ (bentLog τ lam lam' t) := by
  have haff : ∀ c : ℝ, ConcaveOn ℝ univ fun s : ℝ => c * (s - τ) := fun c =>
    ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul]; linear_combination (-c * τ) * hab)⟩
  have h1 := ((haff (-lam)).inf (haff (-lam'))).add_const (Real.log t)
  refine ((concaveOn_const (0 : ℝ) convex_univ).inf h1).congr fun s _ => ?_
  show min 0 (min (-lam * (s - τ)) (-lam' * (s - τ)) + Real.log t) = _
  rw [add_comm]; rfl

theorem measurable_bentErr (τ lam lam' t : ℝ) : Measurable (bentErr τ lam lam' t) := by
  unfold bentErr
  refine measurable_const.sub (Measurable.div
    (Real.measurable_log.comp (measurable_id.div_const t)) ?_)
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- The law of one error. -/
noncomputable def bentLaw (τ lam lam' t : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map (bentErr τ lam lam' t)

instance (τ lam lam' t : ℝ) : IsProbabilityMeasure (bentLaw τ lam lam' t) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_bentErr τ lam lam' t).aemeasurable).2
    inferInstance

theorem bentErr_gt_iff {τ lam lam' t : ℝ} (hl' : 0 < lam') (hll : lam' ≤ lam) (ht : 0 < t)
    {v : ℝ} (hv : 0 < v) (s : ℝ) : s < bentErr τ lam lam' t v ↔
      Real.log v < Real.log t + min (-lam * (s - τ)) (-lam' * (s - τ)) := by
  have hl : 0 < lam := hl'.trans_le hll
  unfold bentErr
  rw [Real.log_div hv.ne' ht.ne']
  rw [lt_sub_comm]
  rcases le_or_gt v t with h | h
  · have h1 : Real.log v ≤ Real.log t := Real.log_le_log hv h
    simp only [h, ite_true]
    rw [div_lt_iff₀ hl]
    rcases le_or_gt s τ with h2 | h2
    · have e : min (-lam * (s - τ)) (-lam' * (s - τ)) = -lam' * (s - τ) :=
        min_eq_right (by nlinarith)
      rw [e]
      rcases h1.eq_or_lt with h3 | h3 <;> rcases h2.eq_or_lt with h4 | h4
      · subst h4; simp [h3]
      · constructor <;> intro _ <;> nlinarith [mul_pos hl (sub_pos.2 h4), mul_pos hl' (sub_pos.2 h4)]
      · subst h4; simp [h3]
      · constructor <;> intro _ <;> nlinarith [mul_pos hl (sub_pos.2 h4), mul_pos hl' (sub_pos.2 h4)]
    · have e : min (-lam * (s - τ)) (-lam' * (s - τ)) = -lam * (s - τ) :=
        min_eq_left (by nlinarith)
      rw [e]; constructor <;> intro _ <;> linarith
  · have h1 : Real.log t < Real.log v := Real.log_lt_log ht h
    simp only [not_le.2 h, ite_false]
    rw [div_lt_iff₀ hl']
    rcases le_or_gt s τ with h2 | h2
    · have e : min (-lam * (s - τ)) (-lam' * (s - τ)) = -lam' * (s - τ) :=
        min_eq_right (by nlinarith)
      rw [e]; constructor <;> intro _ <;> linarith
    · have e : min (-lam * (s - τ)) (-lam' * (s - τ)) = -lam * (s - τ) :=
        min_eq_left (by nlinarith)
      rw [e]
      constructor <;> intro _ <;> nlinarith [mul_pos hl (sub_pos.2 h2), mul_pos hl' (sub_pos.2 h2)]

theorem bentLaw_Ioi {τ lam lam' t : ℝ} (hl' : 0 < lam') (hll : lam' ≤ lam) (ht : 0 < t) (s : ℝ) :
    (bentLaw τ lam lam' t).real (Ioi s) = Real.exp (bentLog τ lam lam' t s) := by
  have hm := measurable_bentErr τ lam lam' t
  set c := Real.log t + min (-lam * (s - τ)) (-lam' * (s - τ)) with hc
  unfold bentLaw
  rw [map_measureReal_apply hm measurableSet_Ioi,
    measureReal_restrict_apply (hm measurableSet_Ioi)]
  have e : bentErr τ lam lam' t ⁻¹' Ioi s ∩ Ioo 0 1 = Ioo 0 (min 1 (Real.exp c)) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, h3, (Real.log_lt_iff_lt_exp h2).1 ((bentErr_gt_iff hl' hll ht h2 s).1 h1)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(bentErr_gt_iff hl' hll ht h1 s).2 ((Real.log_lt_iff_lt_exp h1).2 h3), h1, h2⟩
  rw [e, Real.volume_real_Ioo_of_le (le_min zero_le_one (Real.exp_pos _).le), sub_zero]
  have e2 : bentLog τ lam lam' t s = min 0 c := rfl
  rw [e2, Real.exp_monotone.map_min, Real.exp_zero]

theorem beta_Ioi_pos {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (h0 : 0 < t) (h1 : t < 1) :
    0 < ∫ x, max (Real.log (x / t)) 0 ∂betaMeasure α β := by
  have := isProbabilityMeasureBeta hα hβ
  have hint : Integrable (fun x => max (Real.log (x / t)) 0) (betaMeasure α β) := by
    have h2 : Integrable (fun x => Real.log (x / t)) (betaMeasure α β) := by
      refine ((beta_integrable_log hα hβ).sub (integrable_const (Real.log t))).congr ?_
      filter_upwards [beta_ae_mem] with x hx
      simp only [Pi.sub_apply]
      rw [Real.log_div hx.1.ne' h0.ne']
    exact h2.sup (integrable_const 0)
  refine lt_of_le_of_ne (integral_nonneg fun x => le_max_right _ _) fun h => ?_
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => le_max_right _ _) hint).1 h.symm
  have hle : ∀ᵐ x ∂betaMeasure α β, x ≤ t := by
    filter_upwards [hz, beta_ae_mem] with x hx hx2
    by_contra hlt
    have h3 : 0 < Real.log (x / t) := Real.log_pos ((one_lt_div h0).2 (not_le.1 hlt))
    have h4 : max (Real.log (x / t)) 0 = 0 := hx
    rw [max_eq_left h3.le] at h4; exact h3.ne' h4
  have hzero : betaMeasure α β (Ioi t) = 0 := by
    rw [ae_iff] at hle; convert hle using 2; ext x; simp
  rw [← lintegral_indicator_one measurableSet_Ioi,
    lintegral_betaMeasure (measurable_one.indicator measurableSet_Ioi)] at hzero
  have hb := beta_pos hα hβ
  have hpos : 0 < ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / beta α β * x ^ (α - 1) *
      (1 - x) ^ (β - 1)) * (Ioi t).indicator 1 x := by
    refine lt_of_lt_of_le ?_ (lintegral_mono_set (show Ioo t 1 ⊆ Ioo 0 1 from
      Ioo_subset_Ioo_left h0.le))
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (1 / beta α β * x ^ (α - 1) *
        (1 - x) ^ (β - 1)) * (Ioi t).indicator (1 : ℝ → ℝ≥0∞) x :=
      Measurable.mul (by fun_prop) (measurable_one.indicator measurableSet_Ioi)
    rw [setLIntegral_pos_iff hmeas]
    have : Ioo t 1 ⊆ Function.support (fun x => ENNReal.ofReal (1 / beta α β * x ^ (α - 1) *
      (1 - x) ^ (β - 1)) * (Ioi t).indicator (1 : ℝ → ℝ≥0∞) x) ∩ Ioo t 1 := fun x hx => by
      refine ⟨?_, hx⟩
      have hx0 : 0 < x := h0.trans hx.1
      have hx1 : 0 < 1 - x := by linarith [hx.2]
      rw [Function.mem_support, indicator_of_mem (show x ∈ Ioi t from hx.1), Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono this)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
  exact hpos.ne' hzero

variable {L : Type*} [Fintype L] {N : ℕ}

theorem pi_bent_tail {τ lam lam' : ℝ} {t : L → ℝ} (hl' : 0 < lam') (hll : lam' ≤ lam)
    (ht : ∀ l, 0 < t l) (l : L) (s : ℝ) :
    errTail (Measure.pi fun l => bentLaw τ lam lam' (t l)) l s
      = Real.exp (bentLog τ lam lam' (t l) s) := by
  have h1 := measurePreserving_eval (fun l => bentLaw τ lam lam' (t l)) l
  rw [← bentLaw_Ioi hl' hll (ht l), ← h1.map_eq, map_measureReal_apply h1.measurable measurableSet_Ioi]
  rfl

theorem bentLog_ge {τ lam lam' t s : ℝ} (hll : lam' ≤ lam) (ht : 0 < t) (ht1 : t < 1) (hs : τ ≤ s)
    (hl' : 0 < lam') : bentLog τ lam lam' t s = Real.log t - lam * (s - τ) := by
  have h1 := Real.log_neg ht ht1
  have h2 : 0 ≤ s - τ := by linarith
  have h3 : 0 < lam := hl'.trans_le hll
  unfold bentLog
  rw [min_eq_left (a := -lam * (s - τ)) (by nlinarith), min_eq_right (by nlinarith)]
  ring

theorem bent_classF {P τ lam lam' : ℝ} {q t : L → ℝ} (hl' : 0 < lam') (hll : lam' ≤ lam)
    (ht : ∀ l, 0 < t l) (ht1 : ∀ l, t l < 1) (htq : ∀ l, P * q l ≤ t l) :
    DL.ClassF P q lam τ (Measure.pi fun l => bentLaw τ lam lam' (t l)) ∧
      ∀ l, errTail (Measure.pi fun l => bentLaw τ lam lam' (t l)) l τ = t l := by
  have hτ : ∀ l, errTail (Measure.pi fun l => bentLaw τ lam lam' (t l)) l τ = t l := fun l => by
    rw [pi_bent_tail hl' hll ht, bentLog_ge hll (ht l) (ht1 l) le_rfl hl', sub_self, mul_zero,
      sub_zero, Real.exp_log (ht l)]
  refine ⟨⟨inferInstance, iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id, fun l => ?_,
    fun l s hs => ?_, fun l => ?_⟩, hτ⟩
  · simp only [errTail_eq, pi_bent_tail hl' hll ht, Real.log_exp]
    exact bentLog_concave _ _ _ _
  · rw [errTail_eq, errTail_eq, hτ, pi_bent_tail hl' hll ht, bentLog_ge hll (ht l) (ht1 l) hs hl',
      sub_eq_add_neg, Real.exp_add, Real.exp_log (ht l), neg_mul]
  · rw [errTail_eq, hτ]; exact htq l

/-- **The learned split itself can be arbitrarily cheap in `𝓕`.** For every number of observations, every
target, every price share and every choice of the risks `t_l = T_l(τ) ≥ P q_l`, so for every value of
`KL(q‖π)` and every margin, and for every `C`, some law in `𝓕` gives the learned split a loss of at most
`-C`. By `oneSize_lower` every size `ρ̂ ≥ τ` that meets the target loses at least `W KL(q‖π) ≥ 0` under
the same law. So the necessary condition of Section 5.2, `KL(q‖π) > d/(2m)` up to smaller terms, does
not hold for the learned split. It holds for the split whose protections are raised to at least `τ`. -/
theorem plain_split_unbounded [Nonempty L] {P lam τ W : ℝ} {q t : L → ℝ} (hP : 0 < P) (hP1 : P < 1)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hlam : 0 < lam) (hW : 0 < W) {k : L → ℕ}
    (h1 : ∀ l, 1 ≤ k l) (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) (htq : ∀ l, P * q l ≤ t l)
    (ht1 : ∀ l, t l < 1) (C : ℝ) :
    ∃ μ : Measure (L → ℝ), DL.ClassF P q lam τ μ ∧ (∀ l, errTail μ l τ = t l) ∧
      ∫ D, totRisk μ (learnedSplit k D) ∂dataLaw μ N = P ∧
      Integrable (fun D => ∑ l, W * (q l * lam) * (learnedSplit k D l - DL.sStar P q lam τ μ l))
        (dataLaw μ N) ∧
      ∫ D, ∑ l, W * (q l * lam) * (learnedSplit k D l - DL.sStar P q lam τ μ l) ∂dataLaw μ N
        ≤ -C := by
  have hPq : ∀ l, 0 < P * q l := fun l => mul_pos hP (hq l)
  have ht : ∀ l, 0 < t l := fun l => (hPq l).trans_le (htq l)
  have hN : ∀ l, k l ≤ N := fun l => le_of_share hP hP1 hq hq1 (hk l)
  let e : L → ℝ := fun l => ∫ x, max (Real.log (x / t l)) 0 ∂betaMeasure (k l : ℝ) (N + 1 - k l)
  have he : ∀ l, 0 < e l := fun l =>
    beta_Ioi_pos (natParam (h1 l) (hN l)).1 (natParam (h1 l) (hN l)).2 (ht l) (ht1 l)
  have hE : 0 < W * ∑ l, q l * e l :=
    mul_pos hW (Finset.sum_pos (fun l _ => mul_pos (hq l) (he l)) Finset.univ_nonempty)
  set E := W * ∑ l, q l * e l with hE_def
  set M₀ := W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1)) with hM₀
  -- the ratio of the two hazards
  obtain ⟨r, hr1, hr⟩ : ∃ r : ℝ, 1 ≤ r ∧ M₀ - (r - 1) * E ≤ -C := by
    refine ⟨1 + max 0 ((M₀ + C) / E), by linarith [le_max_left 0 ((M₀ + C) / E)], ?_⟩
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 ((M₀ + C) / E)) hE.le
    rw [div_mul_cancel₀ _ hE.ne'] at h2
    linarith
  have hr0 : 0 < r := by linarith
  have hl' : 0 < lam / r := by positivity
  have hll : lam / r ≤ lam := div_le_self hlam.le hr1
  obtain ⟨hF, hτ⟩ := bent_classF (P := P) (q := q) (τ := τ) hl' hll ht ht1 htq
  set μ : Measure (L → ℝ) := Measure.pi fun l => bentLaw τ lam (lam / r) (t l) with hμ
  have hprob := hF.prob
  have hc := fun l => (classF_continuous hF hPq l).2
  have hpr := classF_pricedSplit hF hP hP1 hq hq1 hlam hW
  refine ⟨μ, hF, hτ, (learned_risk hc hP hP1 hq hq1 h1 hk).2, ?_⟩
  let ex : L → (Fin N → L → ℝ) → ℝ := fun l D =>
    max (Real.log (errTail μ l (learnedSplit k D l) / t l)) 0
  have hUm := fun l => (measurable_errTail_learned (N := N) (μ := μ) (k := k) l (hc l)).aemeasurable
    (μ := dataLaw μ N)
  have hU : ∀ᵐ D ∂dataLaw μ N, ∀ l, errTail μ l (learnedSplit k D l) ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.2 fun l => by
      have h := beta_ae_mem (α := (k l : ℝ)) (β := N + 1 - k l)
      rw [← map_errTail_learned l (hc l) (h1 l) (hN l)] at h
      exact ae_of_ae_map (hUm l) h
  have hexi : ∀ l, Integrable (ex l) (dataLaw μ N) := fun l => by
    have h2 : Integrable (fun D => Real.log (errTail μ l (learnedSplit k D l) / t l))
        (dataLaw μ N) := by
      refine ((integrable_log_learned l (hc l) (h1 l) (hN l)).sub
        (integrable_const (Real.log (t l)))).congr ?_
      filter_upwards [hU] with D hD
      simp only [Pi.sub_apply]
      rw [Real.log_div (hD l).1.ne' (ht l).ne']
    exact h2.sup (integrable_const 0)
  have hexm : ∀ l, ∫ D, ex l D ∂dataLaw μ N = e l := fun l => by
    have hms : Measurable fun x : ℝ => max (Real.log (x / t l)) 0 :=
      (Real.measurable_log.comp (measurable_id.div_const (t l))).max measurable_const
    have h2 := integral_map (hUm l) (f := fun x : ℝ => max (Real.log (x / t l)) 0)
      hms.aestronglyMeasurable
    rw [map_errTail_learned l (hc l) (h1 l) (hN l)] at h2
    exact h2.symm
  have hpt : (fun D => lossMajorant μ P W q (learnedSplit k D) - (r - 1) * (W * ∑ l, q l * ex l D))
      =ᵐ[dataLaw μ N] fun D => ∑ l, W * (q l * lam) * (learnedSplit k D l - DL.sStar P q lam τ μ l) := by
    filter_upwards [hU] with D hD
    unfold lossMajorant
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hs : lam * (τ - DL.sStar P q lam τ μ l) = Real.log (P * q l) - Real.log (t l) := by
      unfold DL.sStar
      rw [errTail_eq, hτ, Real.log_div (ht l).ne' (hPq l).ne']; field_simp; ring
    have hlogU : Real.log (errTail μ l (learnedSplit k D l)) - Real.log (t l)
        = min (-lam * (learnedSplit k D l - τ)) (-(lam / r) * (learnedSplit k D l - τ)) := by
      have h3 := Real.log_neg (hD l).1 (hD l).2
      rw [hμ, pi_bent_tail hl' hll ht, Real.log_exp] at h3 ⊢
      unfold bentLog at h3 ⊢
      have h4 := (min_lt_iff.1 h3).resolve_left (lt_irrefl 0)
      rw [min_eq_right h4.le]; ring
    have hex : ex l D = max (Real.log (errTail μ l (learnedSplit k D l)) - Real.log (t l)) 0 := by
      simp only [ex]; rw [Real.log_div (hD l).1.ne' (ht l).ne']
    have key : lam * (learnedSplit k D l - DL.sStar P q lam τ μ l)
        = Real.log (P * q l) - Real.log (errTail μ l (learnedSplit k D l)) - (r - 1) * ex l D := by
      set a := learnedSplit k D l - τ with ha
      have e1 : learnedSplit k D l - DL.sStar P q lam τ μ l
          = a + (τ - DL.sStar P q lam τ μ l) := by rw [ha]; ring
      rw [e1, mul_add, hs, hex, hlogU]
      have hrr : lam / r * r = lam := div_mul_cancel₀ _ hr0.ne'
      rcases le_total 0 a with h5 | h5
      · have e2 : min (-lam * a) (-(lam / r) * a) = -lam * a := min_eq_left (by nlinarith)
        rw [e2] at hlogU ⊢
        rw [max_eq_right (by nlinarith)]; linarith
      · have e2 : min (-lam * a) (-(lam / r) * a) = -(lam / r) * a := min_eq_right (by nlinarith)
        rw [e2] at hlogU ⊢
        rw [max_eq_left (by nlinarith)]
        linear_combination hlogU + (-a) * hrr
    calc _ = W * q l * (Real.log (P * q l) - Real.log (errTail μ l (learnedSplit k D l))
          - (r - 1) * ex l D) := by ring
      _ = _ := by rw [← key]; ring
  have hi1 := integrable_majorant (P := P) (W := W) (q := q) hc h1 hN
  have hi2 : ∀ l ∈ Finset.univ, Integrable (fun D => q l * ex l D) (dataLaw μ N) :=
    fun l _ => (hexi l).const_mul _
  have hi3 : Integrable (fun D => (r - 1) * (W * ∑ l, q l * ex l D)) (dataLaw μ N) :=
    ((integrable_finsetSum _ hi2).const_mul _).const_mul _
  refine ⟨(hi1.sub hi3).congr hpt, ?_⟩
  rw [← integral_congr_ae hpt, integral_sub hi1 hi3, mean_majorant hpr h1 hk, integral_const_mul,
    integral_const_mul, integral_finsetSum _ hi2]
  simp only [integral_const_mul, hexm]
  exact hr

end SL

#print axioms SL.plain_split_unbounded
