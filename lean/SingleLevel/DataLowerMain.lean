import SingleLevel.DataLowerBound

/-! Theorem 15(b), end of Step 3 (`eq:bound`): the mean loss of every method under the prior `Π'` is
at least `W b(ν, γ)`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

section
variable {ι : Type*} [Fintype ι] {U : Type*} [MeasurableSpace U]

/-- The values of `ν` and `γ` that the proof allows: `γ > 1`, `ν > 0` and for every constraint
`α_l = ν q_l ≥ 1`, `t⁺_l ≤ 1/2`, `γ_l > 1`. -/
structure Allowed (P : ℝ) (q : ι → ℝ) (ν γ : ℝ) : Prop where
  hγ : 1 < γ
  hν : 0 < ν
  alpha : ∀ l, 1 ≤ ν * q l
  htp : ∀ l, tp γ (P * q l) ≤ 1 / 2
  hgl : ∀ l, 1 < gl γ (P * q l)

omit [Fintype ι] in
lemma Allowed.ok {P : ℝ} {q : ι → ℝ} {ν γ : ℝ} (h : Allowed P q ν γ) (hP : 0 < P)
    (hq : ∀ l, 0 < q l) (l : ι) : Ok γ (P * q l) :=
  ⟨mul_pos hP (hq l), h.hγ, h.htp l, h.hgl l⟩

/-- `b(ν, γ)` as printed in `eq:bound`, with `m = N P`. -/
noncomputable def bFun (P : ℝ) (q : ι → ℝ) (N : ℕ) (ν γ : ℝ) : ℝ :=
  (Fintype.card ι - 2 * γ * P) / (2 * (γ * (N * P) + ν))
    - ∑ l, q l * errOne γ (P * q l) (ν * q l)

/-- The prior `Π'`: independent beta laws with parameters `ν q_l` and `N₀ - ν q_l`, `N₀ = ν/(γ P)`,
conditioned on the box. -/
noncomputable def priorVec (P : ℝ) (q : ι → ℝ) (ν γ : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun l => priorBox γ (P * q l) (ν * q l)

lemma priorVec_prob {P : ℝ} {q : ι → ℝ} {ν γ : ℝ} (h : Allowed P q ν γ) (hP : 0 < P)
    (hq : ∀ l, 0 < q l) : IsProbabilityMeasure (priorVec P q ν γ) := by
  have : ∀ l, IsProbabilityMeasure (priorBox γ (P * q l) (ν * q l)) := fun l =>
    priorBox_prob (h.ok hP hq l) (mul_pos h.hν (hq l))
  unfold priorVec; infer_instance

lemma priorVec_box {P : ℝ} {q : ι → ℝ} {ν γ : ℝ} (h : Allowed P q ν γ) (hP : 0 < P)
    (hq : ∀ l, 0 < q l) : ∀ᵐ t ∂(priorVec P q ν γ), t ∈ Box γ P q := by
  have : ∀ l, IsProbabilityMeasure (priorBox γ (P * q l) (ν * q l)) := fun l =>
    priorBox_prob (h.ok hP hq l) (mul_pos h.hν (hq l))
  have h1 : ∀ᵐ t ∂(priorVec P q ν γ), ∀ l, t l ∈ Icc (tm γ (P * q l)) (tp γ (P * q l)) := by
    rw [ae_all_iff]
    exact fun l => (Measure.quasiMeasurePreserving_eval _ l).ae (priorBox_mem γ (P * q l) (ν * q l))
  exact h1

/-- The main terms of `b(ν, γ)` add up to the printed ones. -/
lemma sum_main {P : ℝ} {q : ι → ℝ} {N : ℕ} {ν γ : ℝ} (h : Allowed P q ν γ) (hP : 0 < P)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) :
    ∑ l, q l * (1 / (2 * (ν * q l + N * (γ * (P * q l)))) - 1 / (ν * q l / (γ * (P * q l)) + N)
        - errOne γ (P * q l) (ν * q l)) = bFun P q N ν γ := by
  have hγ : 0 < γ := by linarith [h.hγ]
  have hν := h.hν
  have hD : 0 < γ * (N * P) + ν := by positivity
  have h1 : ∀ l, q l * (1 / (2 * (ν * q l + N * (γ * (P * q l))))
      - 1 / (ν * q l / (γ * (P * q l)) + N) - errOne γ (P * q l) (ν * q l))
      = 1 / (2 * (γ * (N * P) + ν)) - q l * (γ * P / (γ * (N * P) + ν))
        - q l * errOne γ (P * q l) (ν * q l) := by
    intro l
    have hl := hq l
    have e1 : ν * q l + N * (γ * (P * q l)) = q l * (γ * (N * P) + ν) := by ring
    have e2 : ν * q l / (γ * (P * q l)) + N = (γ * (N * P) + ν) / (γ * P) := by field_simp; ring
    rw [e1, e2]
    have e3 : q l * (1 / (2 * (q l * (γ * (N * P) + ν)))) = 1 / (2 * (γ * (N * P) + ν)) := by
      field_simp
    have e4 : 1 / ((γ * (N * P) + ν) / (γ * P)) = γ * P / (γ * (N * P) + ν) := by
      rw [one_div_div]
    rw [mul_sub, mul_sub, e3, e4]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1]
  unfold bFun
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  field_simp

/-- Lower integrals are superadditive, also without measurability. -/
lemma sum_lintegral_le {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : Finset J)
    (f : J → Ω → ℝ≥0∞) : ∑ j ∈ S, ∫⁻ ω, f j ω ∂μ ≤ ∫⁻ ω, ∑ j ∈ S, f j ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

lemma ofReal_sum_le' {J : Type*} (S : Finset J) (f : J → ℝ) :
    ENNReal.ofReal (∑ j ∈ S, f j) ≤ ∑ j ∈ S, ENNReal.ofReal (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- **Step 3 for all constraints.** No positive estimate `a` of the vector `t`, a function of all data
and of an independent random element, has a mean of `W ∑ q_l φ(t_l / a_l)` below `W b(ν, γ)` under the
prior `Π'`. -/
theorem bayes_bound {P W lam τ γ ν : ℝ} {q : ι → ℝ} (N : ℕ) (κ : Measure U) [IsProbabilityMeasure κ]
    (h : Allowed P q ν γ) (hP : 0 < P) (hW : 0 < W) (hl : 0 < lam) (hq : ∀ l, 0 < q l)
    (hq1 : ∑ l, q l = 1) {a : (Fin N → ι → ℝ) × U → ι → ℝ} (ha : Measurable a)
    (ha0 : ∀ z l, 0 < a z l) :
    ENNReal.ofReal (W * bFun P q N ν γ)
      ≤ ∫⁻ t, ∫⁻ z, ENNReal.ofReal (W * ∑ l, q l * phiFn (t l / a z l))
          ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) ∂(priorVec P q ν γ) := by
  have hok := h.ok hP hq
  have hpr : ∀ l, IsProbabilityMeasure (priorBox γ (P * q l) (ν * q l)) := fun l =>
    priorBox_prob (hok l) (mul_pos h.hν (hq l))
  -- one constraint
  have h1 : ∀ j, ENNReal.ofReal (1 / (2 * (ν * q j + N * (γ * (P * q j))))
      - 1 / (ν * q j / (γ * (P * q j)) + N) - errOne γ (P * q j) (ν * q j))
      ≤ ∫⁻ t, ∫⁻ z, ENNReal.ofReal (phiFn (t j / a z j))
          ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) ∂(priorVec P q ν γ) := fun j =>
    (one_lower_box (hok j) (h.alpha j) N).trans
      (model_lower N hok hl _ (fun l => priorBox_mem γ (P * q l) (ν * q l)) κ j
        ((measurable_pi_apply j).comp ha) (fun z => ha0 z j))
  rw [← sum_main h hP hq hq1, Finset.mul_sum]
  refine (ofReal_sum_le' _ _).trans ?_
  calc ∑ j, ENNReal.ofReal (W * (q j * (1 / (2 * (ν * q j + N * (γ * (P * q j))))
        - 1 / (ν * q j / (γ * (P * q j)) + N) - errOne γ (P * q j) (ν * q j))))
      ≤ ∑ j, ∫⁻ t, ∫⁻ z, ENNReal.ofReal (W * q j) * ENNReal.ofReal (phiFn (t j / a z j))
          ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) ∂(priorVec P q ν γ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hW.le (hq j).le)]
        refine (mul_le_mul_right (h1 j) _).trans ?_
        refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun t => ?_)
        exact lintegral_const_mul_le _ _
    _ ≤ ∫⁻ t, ∫⁻ z, ∑ j, ENNReal.ofReal (W * q j) * ENNReal.ofReal (phiFn (t j / a z j))
          ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) ∂(priorVec P q ν γ) :=
        (sum_lintegral_le _ _ _).trans (lintegral_mono fun t => sum_lintegral_le _ _ _)
    _ ≤ _ := by
        refine lintegral_mono_ae ((priorVec_box h hP hq).mono fun t ht => lintegral_mono fun z => ?_)
        have hphi : ∀ j, 0 ≤ phiFn (t j / a z j) := fun j =>
          phiFn_nonneg (div_pos (Box.mem01 hok ht j).1 (ha0 z j))
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg hW.le (mul_nonneg (hq j).le (hphi j))]
        refine Finset.sum_le_sum fun j _ => le_of_eq ?_
        rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hW.le (hq j).le)]

/-- **`eq:bound`.** For allowed `(ν, γ)`, every method that meets the target on `𝓕` and respects the
floor `τ - 1/(2λP)` has mean loss at least `W b(ν, γ)` under the prior `Π'` on the hard laws. The
method is any measurable function of the data and of an independent random element. The mean is taken
in `(-∞, ∞]`. -/
theorem mean_loss_ge {P W lam τ γ ν : ℝ} {q g : ι → ℝ} (N : ℕ) (κ : Measure U)
    [IsProbabilityMeasure κ] (h : Allowed P q ν γ) (hP : 0 < P) (hW : 0 < W) (hl : 0 < lam)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hg : ∀ l, g l = W * lam * q l)
    {sh : (Fin N → ι → ℝ) × U → ι → ℝ} (hsm : Measurable sh)
    (htarget : MeetsTarget P q lam τ N κ sh) (hfloor : ∀ z l, τ - 1 / (2 * lam * P) ≤ sh z l) :
    ((W * bFun P q N ν γ : ℝ) : EReal)
      ≤ emean (priorVec P q ν γ) (fun t => meanLoss g P q lam τ N κ sh (hardVec τ lam γ P q t)) := by
  have hok := h.ok hP hq
  have hest : Measurable fun z => fun l => est τ lam (P * q l) (sh z l) := by
    refine Measurable.of_eval fun l => ?_
    unfold est
    have : Measurable fun z => sh z l := (measurable_pi_apply l).comp hsm
    exact (((this.max measurable_const).sub_const τ).const_mul lam).exp.const_mul _
  have h1 := bayes_bound (τ := τ) N κ h hP hW hl hq hq1 hest (fun z l => est_pos (hok l).hp)
  -- under each hard law the loss is at least a nonnegative number
  have h2 : ∀ᵐ t ∂(priorVec P q ν γ),
      ((∫⁻ z, ENNReal.ofReal (W * ∑ l, q l * phiFn (t l / est τ lam (P * q l) (sh z l)))
        ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) : ℝ≥0∞) : EReal)
      ≤ meanLoss g P q lam τ N κ sh (hardVec τ lam γ P q t) :=
    (priorVec_box h hP hq).mono fun t ht => steinloss hP hW hl hq hq1 hg hok hsm htarget hfloor ht
  have h3 : ∫⁻ t, (-meanLoss g P q lam τ N κ sh (hardVec τ lam γ P q t)).toENNReal
      ∂(priorVec P q ν γ) = 0 := by
    rw [lintegral_congr_ae (g := fun _ => 0) (h2.mono fun t ht => ?_)]
    · simp
    · refine EReal.toENNReal_of_nonpos ?_
      rw [EReal.neg_le, neg_zero]
      exact (EReal.coe_ennreal_nonneg _).trans ht
  have h4 : ENNReal.ofReal (W * bFun P q N ν γ)
      ≤ ∫⁻ t, (meanLoss g P q lam τ N κ sh (hardVec τ lam γ P q t)).toENNReal
        ∂(priorVec P q ν γ) := by
    refine h1.trans (lintegral_mono_ae (h2.mono fun t ht => ?_))
    have := EReal.toENNReal_le_toENNReal ht
    rwa [EReal.toENNReal_coe] at this
  unfold emean
  rw [h3, EReal.coe_ennreal_zero, sub_zero]
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 h4)
  rw [EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.2 (le_max_left _ _)

end

end SL.DL

#print axioms SL.DL.mean_loss_ge
