import SingleLevel.DataLowerBayes

/-! Theorem 15(b), Steps 1 and 3. The counts are binomial, and the Bayes step for the data of the
model: the mean of `φ(t_j / a)` under a prior on the box is at least a sum over the count. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

section
variable {ι : Type*} [Fintype ι] {U : Type*} [MeasurableSpace U]

/-- **Step 1: the count `M_j` is binomial** with parameters `N` and `T_j(τ)`. -/
theorem lintegral_cnt (η : Measure (ι → ℝ)) [IsProbabilityMeasure η] (τ : ℝ) (N : ℕ) (j : ι)
    (H : ℕ → ℝ≥0∞) :
    ∫⁻ x, H (cnt τ x j) ∂(dataLaw η N)
      = ∑ k ∈ Finset.range (N + 1),
          ENNReal.ofReal (N.choose k * lik N k (tail η j τ)) * H k := by
  classical
  set T := tail η j τ with hT
  have hT0 : 0 ≤ T := measureReal_nonneg
  have hT1 : T ≤ 1 := measureReal_le_one
  set F : (Fin N → ι → ℝ) → Finset (Fin N) := fun x => Finset.univ.filter fun i => τ < x i j with hF
  -- the event that exactly the observations in `S` exceed `τ`
  have hset : ∀ S : Finset (Fin N), F ⁻¹' {S} = Set.univ.pi fun i => {y : ι → ℝ | i ∈ S ↔ τ < y j} := by
    intro S; ext x
    simp only [hF, mem_preimage, mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_univ_pi, mem_ofPred_eq]
    exact forall_congr' fun i => iff_comm
  have hm1 : MeasurableSet {y : ι → ℝ | τ < y j} :=
    measurableSet_lt measurable_const (measurable_pi_apply j)
  have hms : ∀ (S : Finset (Fin N)) i, MeasurableSet {y : ι → ℝ | i ∈ S ↔ τ < y j} := by
    intro S i
    by_cases h : i ∈ S
    · simpa [h] using hm1
    · have e : {y : ι → ℝ | i ∈ S ↔ τ < y j} = {y : ι → ℝ | τ < y j}ᶜ := by
        ext y; simp [h]
      rw [e]; exact hm1.compl
  have hFm : ∀ S, MeasurableSet (F ⁻¹' {S}) := fun S => by
    rw [hset]; exact MeasurableSet.univ_pi (hms S)
  have hprob : ∀ S : Finset (Fin N), dataLaw η N (F ⁻¹' {S}) = ENNReal.ofReal (lik N S.card T) := by
    intro S
    have h1 : ∀ i, η {y : ι → ℝ | i ∈ S ↔ τ < y j} = ENNReal.ofReal (if i ∈ S then T else 1 - T) := by
      intro i
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      congr 1
      by_cases h : i ∈ S
      · simp only [h, true_iff, ite_true]; rfl
      · simp only [h, false_iff, ite_false]
        exact probReal_compl_eq_one_sub hm1
    unfold dataLaw
    rw [hset, Measure.pi_pi]
    simp_rw [h1]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split_ifs <;> linarith)]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    unfold lik
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp
  have h2 : ∀ x : Fin N → ι → ℝ, H (cnt τ x j)
      = ∑ S : Finset (Fin N), (F ⁻¹' {S}).indicator (fun _ => H S.card) x := by
    intro x
    rw [Finset.sum_eq_single (F x)]
    · simp [cnt, hF]
    · intro S _ hS
      exact indicator_of_notMem (by simpa [eq_comm] using hS) _
    · simp
  simp_rw [h2]
  rw [lintegral_finsetSum _ fun S _ => measurable_const.indicator (hFm S)]
  simp_rw [lintegral_indicator_const (hFm _), hprob]
  have h3 := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin N)))
    (fun k => H k * ENNReal.ofReal (lik N k T))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, nsmul_eq_mul]
  ring

/-- **Step 3, first inequality of `eq:posterior`, for the data of the model.** Under a product prior
on the box, the mean of `φ(t_j / a)` for an estimate `a` that is any measurable positive function of
the data and of an independent random element is at least its value for the posterior mean given the
count `M_j`, which is a sum over the binomial count. -/
theorem model_lower {τ lam γ P : ℝ} {q : ι → ℝ} (N : ℕ) (hok : ∀ l, Ok γ (P * q l)) (hl : 0 < lam)
    (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)]
    (hρ : ∀ l, ∀ᵐ s ∂ρ l, s ∈ Icc (tm γ (P * q l)) (tp γ (P * q l)))
    (κ : Measure U) [IsProbabilityMeasure κ] (j : ι)
    {a : (Fin N → ι → ℝ) × U → ℝ} (ha : Measurable a) (ha0 : ∀ z, 0 < a z) :
    ∫⁻ s, ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (N.choose k * lik N k s)
        * ENNReal.ofReal (phiFn (s / pmean (ρ j) N k)) ∂(ρ j)
      ≤ ∫⁻ t, ∫⁻ z, ENNReal.ofReal (phiFn (t j / a z))
          ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) ∂(Measure.pi ρ) := by
  classical
  set ν := (baseData τ lam γ P q N).prod κ with hν
  have hbox : ∀ᵐ t ∂Measure.pi ρ, t ∈ Box γ P q := by
    have : ∀ᵐ t ∂Measure.pi ρ, ∀ l, t l ∈ Icc (tm γ (P * q l)) (tp γ (P * q l)) := by
      rw [ae_all_iff]
      exact fun l => (Measure.quasiMeasurePreserving_eval ρ l).ae (hρ l)
    exact this
  have hlikm : ∀ t : ι → ℝ, Measurable fun x : Fin N → ι → ℝ =>
      ENNReal.ofReal (∏ l, lik N (cnt τ x l) (t l)) := fun t =>
    (Finset.measurable_prod _ fun l _ => (measurable_from_top (f := fun k : ℕ => lik N k (t l))).comp
      (measurable_cnt τ l)).ennreal_ofReal
  -- the law of the data and the random element has the likelihood as density
  have hden : ∀ t ∈ Box γ P q, ∀ b : (Fin N → ι → ℝ) × U → ℝ, Measurable b →
      ∫⁻ z, ENNReal.ofReal (phiFn (t j / b z)) ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ)
      = ∫⁻ z, ENNReal.ofReal (∏ l, lik N (cnt τ z.1 l) (t l))
          * ENNReal.ofReal (phiFn (t j / b z)) ∂ν := by
    intro t ht b hb
    rw [dataLaw_hardVec N hok hl (fun l => (Box.mem01 hok ht l).1.le)
      (fun l => by linarith [(Box.mem01 hok ht l).2]), prod_withDensity_left (hlikm t)]
    exact lintegral_withDensity_eq_lintegral_mul _ ((hlikm t).comp measurable_fst)
      (measurable_phiFn.comp (measurable_const.div hb)).ennreal_ofReal
  have hpm : Measurable fun z : (Fin N → ι → ℝ) × U => pmean (ρ j) N (cnt τ z.1 j) :=
    (measurable_from_top (f := fun k : ℕ => pmean (ρ j) N k)).comp
      ((measurable_cnt τ j).comp measurable_fst)
  have hstep := bayes_step ρ hρ (fun l => (hok l).tm_pos) (fun l => by linarith [(hok l).htp]) ν N
    (fun z l => cnt τ z.1 l) (fun l => (measurable_cnt τ l).comp measurable_fst) j ha ha0
  rw [lintegral_congr_ae (hbox.mono fun t ht => (hden t ht _ hpm).symm),
    lintegral_congr_ae (hbox.mono fun t ht => (hden t ht _ ha).symm)] at hstep
  refine le_trans (le_of_eq ?_) hstep
  -- the left side is a sum over the count
  have hleft : ∀ t ∈ Box γ P q,
      ∫⁻ z, ENNReal.ofReal (phiFn (t j / pmean (ρ j) N (cnt τ z.1 j)))
        ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ)
      = ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (N.choose k * lik N k (t j))
        * ENNReal.ofReal (phiFn (t j / pmean (ρ j) N k)) := by
    intro t ht
    have hp := (hardVec_classF (τ := τ) hok hl ht).prob
    have hp2 : IsProbabilityMeasure (dataLaw (hardVec τ lam γ P q t) N) := by
      unfold dataLaw; infer_instance
    set H : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (phiFn (t j / pmean (ρ j) N k))
    have hHm : Measurable fun x : Fin N → ι → ℝ => H (cnt τ x j) :=
      (measurable_from_top (f := H)).comp (measurable_cnt τ j)
    have h1 := lintegral_cnt (hardVec τ lam γ P q t) τ N j H
    rw [hardVec_tail hok hl ht, hardTail_tau] at h1
    rw [← h1]
    exact (measurePreserving_fst (μ := dataLaw (hardVec τ lam γ P q t) N) (ν := κ)).lintegral_comp hHm
  rw [lintegral_congr_ae (hbox.mono fun t ht => hleft t ht)]
  refine ((measurePreserving_eval ρ j).lintegral_comp ?_).symm
  refine Finset.measurable_sum _ fun k _ => ?_
  exact (((continuous_lik N k).measurable.const_mul _).ennreal_ofReal).mul
    (measurable_phiFn.comp (measurable_id.div_const _)).ennreal_ofReal

end

end SL.DL

#print axioms SL.DL.lintegral_cnt
#print axioms SL.DL.model_lower
