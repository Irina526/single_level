import SingleLevel.DataLowerStein

/-! Theorem 15(b), Step 1, sufficiency of the counts. The law of the data under the hard law `t` has
a density `∏_l t_l^{M_l} (1 - t_l)^{N - M_l}` with respect to a measure that does not depend on `t`,
where `M_l` counts the observations with `ξ_l > τ`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

/-! ### Product measures and densities -/

/-- A product of measures with densities has the product density. -/
lemma pi_withDensity_ofReal {K : Type*} [Fintype K] {X : K → Type*} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, X i → ℝ)
    (hf : ∀ i, Integrable (f i) (ν i)) (h0 : ∀ i x, 0 ≤ f i x) :
    Measure.pi (fun i => (ν i).withDensity fun x => ENNReal.ofReal (f i x))
      = (Measure.pi ν).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  have hfin : ∀ i, IsFiniteMeasure ((ν i).withDensity fun x => ENNReal.ofReal (f i x)) :=
    fun i => isFiniteMeasure_withDensity_ofReal (hf i).2
  refine (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hfs : ∀ i, Integrable (f i) ((ν i).restrict (s i)) := fun i => (hf i).restrict
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hfs)
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => h0 i _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (h0 i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hfs i)
    (Filter.Eventually.of_forall (h0 i))]

/-! ### The likelihood -/

/-- `t^k (1 - t)^(N - k)`. -/
def lik (N k : ℕ) (t : ℝ) : ℝ := t ^ k * (1 - t) ^ (N - k)

lemma lik_nonneg {N k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ lik N k t :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _)

lemma lik_pos {N k : ℕ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < lik N k t :=
  mul_pos (pow_pos h0 _) (pow_pos (sub_pos.2 h1) _)

lemma lik_le_one {N k : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : lik N k t ≤ 1 :=
  (mul_le_mul (pow_le_one₀ h0 h1) (pow_le_one₀ (sub_nonneg.2 h1) (by linarith))
    (pow_nonneg (sub_nonneg.2 h1) _) zero_le_one).trans (by norm_num)

lemma continuous_lik (N k : ℕ) : Continuous (lik N k) := by unfold lik; fun_prop

section counts
variable {ι : Type*} [Fintype ι]

/-- `M_l`, the number of observations with `ξ_l > τ`. -/
noncomputable def cnt (τ : ℝ) {N : ℕ} (x : Fin N → ι → ℝ) (l : ι) : ℕ :=
  (Finset.univ.filter fun i => τ < x i l).card

omit [Fintype ι] in
lemma cnt_le (τ : ℝ) {N : ℕ} (x : Fin N → ι → ℝ) (l : ι) : cnt τ x l ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

omit [Fintype ι] in
lemma measurable_cnt (τ : ℝ) {N : ℕ} (l : ι) :
    Measurable (fun x : Fin N → ι → ℝ => cnt τ x l) := by
  unfold cnt
  simp_rw [Finset.card_filter]
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_lt measurable_const ((measurable_pi_apply l).comp (measurable_pi_apply i))

/-- The measure that dominates all hard laws of one error. -/
noncomputable def base1 (τ lam γ p : ℝ) : Measure ℝ := aboveLaw τ lam + belowLaw τ lam γ p

instance (τ lam γ p : ℝ) : IsFiniteMeasure (base1 τ lam γ p) := by unfold base1; infer_instance

/-- The density of the hard law of one error. -/
noncomputable def dens1 (τ t y : ℝ) : ℝ := if τ < y then t else 1 - t

lemma measurable_dens1 (τ t : ℝ) : Measurable (dens1 τ t) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

lemma dens1_nonneg {τ t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : ℝ) : 0 ≤ dens1 τ t y := by
  unfold dens1; split_ifs <;> linarith

lemma dens1_le {τ t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : ℝ) : dens1 τ t y ≤ 1 := by
  unfold dens1; split_ifs <;> linarith

lemma hardLaw_eq_withDensity {τ lam γ p t : ℝ} (h : Ok γ p) (hl : 0 < lam) :
    hardLaw τ lam γ p t
      = (base1 τ lam γ p).withDensity fun y => ENNReal.ofReal (dens1 τ t y) := by
  have hm : Measurable fun y => ENNReal.ofReal (dens1 τ t y) := (measurable_dens1 τ t).ennreal_ofReal
  unfold hardLaw base1
  rw [withDensity_add_measure]
  congr 1
  · rw [← withDensity_const]
    refine withDensity_congr_ae ?_
    have h1 : ∀ᵐ y ∂aboveLaw τ lam, y ∈ Ioi τ := by
      rw [ae_iff]; convert aboveLaw_Iic (τ := τ) hl using 2; ext y; simp
    filter_upwards [h1] with y hy
    simp [dens1, mem_Ioi.1 hy]
  · rw [← withDensity_const]
    refine withDensity_congr_ae ?_
    have h1 : ∀ᵐ y ∂belowLaw τ lam γ p, y ∈ Iic τ := by
      rw [ae_iff]; convert belowLaw_Ioi_tau (τ := τ) h hl using 2; ext y; simp
    filter_upwards [h1] with y hy
    simp [dens1, not_lt.2 (mem_Iic.1 hy)]

/-- The measure on the data that dominates all hard laws. -/
noncomputable def baseData (τ lam γ P : ℝ) (q : ι → ℝ) (N : ℕ) : Measure (Fin N → ι → ℝ) :=
  Measure.pi fun _ => Measure.pi fun l => base1 τ lam γ (P * q l)

instance (τ lam γ P : ℝ) (q : ι → ℝ) (N : ℕ) : IsFiniteMeasure (baseData τ lam γ P q N) := by
  unfold baseData; infer_instance

/-- The likelihood is a function of `t` and the counts. -/
lemma prod_dens1 (τ : ℝ) {N : ℕ} (t : ι → ℝ) (x : Fin N → ι → ℝ) :
    ∏ i, ∏ l, dens1 τ (t l) (x i l) = ∏ l, lik N (cnt τ x l) (t l) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ => ?_
  unfold dens1 lik cnt
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  simp

/-- **Sufficiency of the counts (factorization).** The law of the data under the hard law `t` has the
density `∏ t_l^{M_l} (1 - t_l)^{N - M_l}` with respect to a measure that does not depend on `t`. -/
theorem dataLaw_hardVec {τ lam γ P : ℝ} {q : ι → ℝ} (N : ℕ) (hok : ∀ l, Ok γ (P * q l))
    (hl : 0 < lam) {t : ι → ℝ} (h0 : ∀ l, 0 ≤ t l) (h1 : ∀ l, t l ≤ 1) :
    dataLaw (hardVec τ lam γ P q t) N = (baseData τ lam γ P q N).withDensity
      fun x => ENNReal.ofReal (∏ l, lik N (cnt τ x l) (t l)) := by
  have hi : ∀ l, Integrable (dens1 τ (t l)) (base1 τ lam γ (P * q l)) := fun l =>
    Integrable.of_bound (measurable_dens1 _ _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (dens1_nonneg (h0 l) (h1 l) y)]; exact dens1_le (h0 l) (h1 l) y)
  have e1 : hardVec τ lam γ P q t = (Measure.pi fun l => base1 τ lam γ (P * q l)).withDensity
      fun y => ENNReal.ofReal (∏ l, dens1 τ (t l) (y l)) := by
    unfold hardVec
    simp_rw [fun l => hardLaw_eq_withDensity (τ := τ) (t := t l) (hok l) hl]
    exact pi_withDensity_ofReal _ _ hi fun l => dens1_nonneg (h0 l) (h1 l)
  unfold dataLaw baseData
  rw [e1]
  have := pi_withDensity_ofReal (K := Fin N) (fun _ => Measure.pi fun l => base1 τ lam γ (P * q l))
    (fun _ y => ∏ l, dens1 τ (t l) (y l)) (fun _ => Integrable.fintype_prod_dep hi)
    (fun _ y => Finset.prod_nonneg fun l _ => dens1_nonneg (h0 l) (h1 l) _)
  rw [this]
  simp_rw [prod_dens1]

end counts

end SL.DL

#print axioms SL.DL.dataLaw_hardVec
