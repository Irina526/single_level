import SingleLevel.DataLowerModel

/-! Theorem 15(b), Step 3, the Bayes step. The best estimate of `t_l` under a product prior is the
posterior mean, which depends on the data only through the count `M_l`. The estimate may be any
measurable function of the whole data set and of an independent random element. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

lemma measurable_phiFn : Measurable phiFn := by unfold phiFn; fun_prop

/-- A bounded measurable function is integrable for a finite measure on an interval. -/
lemma integrable_of_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ s ∈ Icc lo hi, |f s| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C (hm.mono fun s hs => hC s hs)

lemma integrable_id_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) (hlo : 0 < lo) : Integrable (fun s => s) m :=
  integrable_of_Icc hm measurable_id (C := hi) fun s hs => by
    rw [abs_of_pos (hlo.trans_le hs.1)]; exact hs.2

lemma integrable_log_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) (hlo : 0 < lo) : Integrable (fun s => Real.log s) m := by
  refine integrable_of_Icc hm Real.measurable_log (C := |Real.log lo| + |Real.log hi|)
    fun s hs => ?_
  have h1 := Real.log_le_log hlo hs.1
  have h2 := Real.log_le_log (hlo.trans_le hs.1) hs.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log lo), abs_nonneg (Real.log hi)]
  · linarith [le_abs_self (Real.log hi), abs_nonneg (Real.log lo)]

lemma integrable_phi_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) (hlo : 0 < lo) {a : ℝ} (ha : 0 < a) :
    Integrable (fun s => phiFn (s / a)) m := by
  have h1 : (fun s => phiFn (s / a)) =ᵐ[m] fun s => s / a - 1 - Real.log s + Real.log a := by
    filter_upwards [hm] with s hs
    unfold phiFn
    rw [Real.log_div (hlo.trans_le hs.1).ne' ha.ne']; ring
  rw [integrable_congr h1]
  exact ((((integrable_id_Icc hm hlo).div_const a).sub (integrable_const 1)).sub
    (integrable_log_Icc hm hlo)).add (integrable_const _)

lemma integral_phi_Icc {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) (hlo : 0 < lo) {a : ℝ} (ha : 0 < a) :
    ∫ s, phiFn (s / a) ∂m = (∫ s, s ∂m) / a - m.real univ - ∫ s, Real.log s ∂m
      + m.real univ * Real.log a := by
  have h1 : (fun s => phiFn (s / a)) =ᵐ[m] fun s => s / a - 1 - Real.log s + Real.log a := by
    filter_upwards [hm] with s hs
    unfold phiFn
    rw [Real.log_div (hlo.trans_le hs.1).ne' ha.ne']; ring
  have i1 := (integrable_id_Icc hm hlo).div_const a
  have i2 := i1.sub (integrable_const (1 : ℝ))
  have i3 := i2.sub (integrable_log_Icc hm hlo)
  rw [integral_congr_ae h1]
  have e := integral_add i3 (integrable_const (Real.log a))
  simp only [Pi.sub_apply] at e
  rw [e]
  have e2 := integral_sub i2 (integrable_log_Icc hm hlo)
  simp only [Pi.sub_apply] at e2
  rw [e2, integral_sub i1 (integrable_const _), integral_div]
  simp

/-- **The best estimate is the mean.** For a finite measure `m` on `[lo, hi]`, `lo > 0`, the integral
of `φ(s / a)` is smallest at `a = ∫ s dm / m(ℝ)`. -/
theorem bayes_one {m : Measure ℝ} [IsFiniteMeasure m] {lo hi : ℝ}
    (hm : ∀ᵐ s ∂m, s ∈ Icc lo hi) (hlo : 0 < lo) {a : ℝ} (ha : 0 < a) :
    ∫⁻ s, ENNReal.ofReal (phiFn (s / ((∫ s, s ∂m) / m.real univ))) ∂m
      ≤ ∫⁻ s, ENNReal.ofReal (phiFn (s / a)) ∂m := by
  rcases eq_or_ne m 0 with rfl | hne
  · simp
  have : NeZero m := ⟨hne⟩
  have hM : 0 < m.real univ := measureReal_univ_pos
  have hmean : 0 < (∫ s, s ∂m) := by
    have h1 : ∫ _s, lo ∂m ≤ ∫ s, s ∂m :=
      integral_mono_ae (integrable_const _) (integrable_id_Icc hm hlo) (hm.mono fun s hs => hs.1)
    have h2 : ∫ _s, lo ∂m = m.real univ * lo := by simp
    rw [h2] at h1
    exact (mul_pos hM hlo).trans_le h1
  have he : 0 < (∫ s, s ∂m) / m.real univ := div_pos hmean hM
  have hnn : ∀ b, 0 < b → 0 ≤ᵐ[m] fun s => phiFn (s / b) := fun b hb => by
    filter_upwards [hm] with s hs
    exact phiFn_nonneg (div_pos (hlo.trans_le hs.1) hb)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_phi_Icc hm hlo he) (hnn _ he),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_phi_Icc hm hlo ha) (hnn _ ha)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_phi_Icc hm hlo he, integral_phi_Icc hm hlo ha]
  have h3 := phiFn_nonneg (div_pos he ha)
  unfold phiFn at h3
  rw [Real.log_div he.ne' ha.ne'] at h3
  have h4 := mul_nonneg hM.le h3
  have e1 : (∫ s, s ∂m) / ((∫ s, s ∂m) / m.real univ) = m.real univ := by
    field_simp
  have e2 : m.real univ * ((∫ s, s ∂m) / m.real univ / a) = (∫ s, s ∂m) / a := by
    field_simp
  rw [e1]
  nlinarith

/-- The posterior mean of `t` given that the count is `k`, for the prior `ρ`. -/
noncomputable def pmean (ρ : Measure ℝ) (N k : ℕ) : ℝ :=
  (∫ s, lik N k s * s ∂ρ) / ∫ s, lik N k s ∂ρ

/-- An integral of one coordinate over a product of finite measures. -/
lemma lintegral_pi_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → Measure ℝ)
    [∀ l, IsFiniteMeasure (m l)] (j : ι) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (t j) ∂(Measure.pi m) = (∏ i ∈ Finset.univ.erase j, m i univ) * ∫⁻ s, g s ∂(m j) := by
  have h1 : ∫⁻ t, g (t j) ∂(Measure.pi m) = ∫⁻ s, g s ∂((Measure.pi m).map (Function.eval j)) :=
    (lintegral_map hg (measurable_pi_apply j)).symm
  rw [h1, Measure.pi_map_eval, lintegral_smul_measure, smul_eq_mul]

section step
variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- **The Bayes step.** `ρ` is a product prior, the data `ω` have the density
`∏_l t_l^{M_l(ω)} (1 - t_l)^{N - M_l(ω)}` with respect to `ν`. No estimate `a` of `t_j` does better
than the posterior mean of `t_j` given the count `M_j`. -/
theorem bayes_step (ρ : ι → Measure ℝ) [∀ l, IsProbabilityMeasure (ρ l)] {lo hi : ι → ℝ}
    (hρ : ∀ l, ∀ᵐ s ∂ρ l, s ∈ Icc (lo l) (hi l)) (hlo : ∀ l, 0 < lo l) (hhi : ∀ l, hi l < 1)
    (ν : Measure Ω) [SFinite ν] (N : ℕ) (M : Ω → ι → ℕ) (hM : ∀ l, Measurable fun ω => M ω l)
    (j : ι) {a : Ω → ℝ} (ha : Measurable a) (ha0 : ∀ ω, 0 < a ω) :
    ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (∏ l, lik N (M ω l) (t l))
        * ENNReal.ofReal (phiFn (t j / pmean (ρ j) N (M ω j))) ∂ν ∂(Measure.pi ρ)
      ≤ ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (∏ l, lik N (M ω l) (t l))
        * ENNReal.ofReal (phiFn (t j / a ω)) ∂ν ∂(Measure.pi ρ) := by
  classical
  have hlikm : Measurable fun z : (ι → ℝ) × Ω => ENNReal.ofReal (∏ l, lik N (M z.2 l) (z.1 l)) := by
    refine (Finset.measurable_prod _ fun l _ => ?_).ennreal_ofReal
    have h1 : Measurable fun z : (ι → ℝ) × Ω => z.1 l := (measurable_pi_apply l).comp measurable_fst
    have h2 : Measurable fun z : (ι → ℝ) × Ω => M z.2 l := (hM l).comp measurable_snd
    unfold lik
    exact (h1.pow h2).mul ((h1.const_sub 1).pow (h2.const_sub N))
  have hphim : ∀ b : Ω → ℝ, Measurable b →
      Measurable fun z : (ι → ℝ) × Ω => ENNReal.ofReal (phiFn (z.1 j / b z.2)) := fun b hb =>
    (measurable_phiFn.comp (((measurable_pi_apply j).comp measurable_fst).div
      (hb.comp measurable_snd))).ennreal_ofReal
  have hpm : Measurable fun ω => pmean (ρ j) N (M ω j) :=
    (measurable_from_top (f := fun k : ℕ => pmean (ρ j) N k)).comp (hM j)
  have hswap : ∀ b : Ω → ℝ, Measurable b →
      ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (∏ l, lik N (M ω l) (t l))
        * ENNReal.ofReal (phiFn (t j / b ω)) ∂ν ∂(Measure.pi ρ)
      = ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (∏ l, lik N (M ω l) (t l))
        * ENNReal.ofReal (phiFn (t j / b ω)) ∂(Measure.pi ρ) ∂ν := fun b hb =>
    lintegral_lintegral_swap (hlikm.mul (hphim _ hb)).aemeasurable
  rw [hswap _ hpm, hswap _ ha]
  refine lintegral_mono fun ω => ?_
  -- the measures `lik dρ_l`, with a likelihood that is cut at `[0,1]`
  set m : ι → Measure ℝ := fun l => (ρ l).withDensity
    fun s => ENNReal.ofReal (max (lik N (M ω l) s) 0) with hm
  have hρ01 : ∀ l, ∀ᵐ s ∂ρ l, 0 < s ∧ s < 1 := fun l => (hρ l).mono fun s hs =>
    ⟨(hlo l).trans_le hs.1, hs.2.trans_lt (hhi l)⟩
  have hi1 : ∀ l, Integrable (fun s => max (lik N (M ω l) s) 0) (ρ l) := fun l => by
    refine Integrable.of_bound (((continuous_lik _ _).measurable.max
      measurable_const).aestronglyMeasurable) 1 ((hρ01 l).mono fun s hs => ?_)
    rw [max_eq_left (lik_nonneg hs.1.le hs.2.le), Real.norm_of_nonneg (lik_nonneg hs.1.le hs.2.le)]
    exact lik_le_one hs.1.le hs.2.le
  have hmf : ∀ l, IsFiniteMeasure (m l) := fun l => isFiniteMeasure_withDensity_ofReal (hi1 l).2
  have hpi : (Measure.pi ρ).withDensity (fun t => ENNReal.ofReal (∏ l, lik N (M ω l) (t l)))
      = Measure.pi m := by
    rw [hm, pi_withDensity_ofReal ρ (fun l s => max (lik N (M ω l) s) 0) hi1
      (fun l s => le_max_right _ _)]
    refine withDensity_congr_ae ?_
    have h1 : ∀ᵐ t ∂Measure.pi ρ, ∀ l, 0 < t l ∧ t l < 1 := by
      rw [ae_all_iff]
      exact fun l => (Measure.quasiMeasurePreserving_eval ρ l).ae (hρ01 l)
    filter_upwards [h1] with t ht
    congr 1
    exact Finset.prod_congr rfl fun l _ =>
      (max_eq_left (lik_nonneg (ht l).1.le (ht l).2.le)).symm
  have hred : ∀ b : ℝ, ∫⁻ t, ENNReal.ofReal (∏ l, lik N (M ω l) (t l))
        * ENNReal.ofReal (phiFn (t j / b)) ∂(Measure.pi ρ)
      = (∏ i ∈ Finset.univ.erase j, m i univ) * ∫⁻ s, ENNReal.ofReal (phiFn (s / b)) ∂(m j) := by
    intro b
    have hg : Measurable fun s : ℝ => ENNReal.ofReal (phiFn (s / b)) :=
      (measurable_phiFn.comp (measurable_id.div_const b)).ennreal_ofReal
    have hl' : Measurable fun t : ι → ℝ => ENNReal.ofReal (∏ l, lik N (M ω l) (t l)) :=
      (Finset.measurable_prod _ fun l _ =>
        (continuous_lik N (M ω l)).measurable.comp (measurable_pi_apply l)).ennreal_ofReal
    have h1 := lintegral_withDensity_eq_lintegral_mul (Measure.pi ρ) hl'
      (hg.comp (measurable_pi_apply j))
    simp only [Pi.mul_apply, Function.comp_apply] at h1
    rw [← h1, hpi]
    exact lintegral_pi_eval m j hg
  rw [hred, hred]
  refine mul_le_mul_right ?_ _
  have hmm : Measurable fun s => ENNReal.ofReal (max (lik N (M ω j) s) 0) :=
    ((continuous_lik _ _).measurable.max measurable_const).ennreal_ofReal
  have hmIcc : ∀ᵐ s ∂(m j), s ∈ Icc (lo j) (hi j) :=
    (withDensity_absolutelyContinuous _ _).ae_le (hρ j)
  have hmean : ∀ f : ℝ → ℝ, ∫ s, f s ∂(m j) = ∫ s, lik N (M ω j) s * f s ∂(ρ j) := by
    intro f
    rw [hm]
    simp only
    rw [integral_withDensity_eq_integral_toReal_smul hmm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hρ01 j] with s hs
    rw [ENNReal.toReal_ofReal (le_max_right _ _), max_eq_left (lik_nonneg hs.1.le hs.2.le),
      smul_eq_mul]
  have e1 : pmean (ρ j) N (M ω j) = (∫ s, s ∂(m j)) / (m j).real univ := by
    have h1 : (m j).real univ = ∫ _s, (1 : ℝ) ∂(m j) := by simp
    unfold pmean
    rw [h1, hmean, hmean]
    simp
  rw [e1]
  exact bayes_one hmIcc (hlo j) (ha0 ω)

end step

end SL.DL

#print axioms SL.DL.bayes_step
