import SingleLevel.DataLowerAttain

/-! **Theorem 15(b)** (`thm:data`(b)) of the paper, the lower bound for every method, without the
limit statement, which is in `DataLowerLimit.lean`. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

section
variable {ι : Type*} [Fintype ι]

/-- The hard law depends measurably on its parameter, so that a prior on the parameters is a
probability distribution on laws. -/
theorem measurable_hardVec {P lam τ γ : ℝ} {q : ι → ℝ} (hok : ∀ l, Ok γ (P * q l)) (hl : 0 < lam) :
    Measurable (hardVec τ lam γ P q) := by
  set f : ι → ℝ → ℝ → ℝ := fun _ t y => max (dens1 τ t y) 0 with hf
  have hfm : ∀ l, Measurable fun z : ℝ × ℝ => f l z.1 z.2 := fun l => by
    refine Measurable.max ?_ measurable_const
    unfold dens1
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_fst
      (measurable_fst.const_sub 1)
  have h1 : ∀ t : ι → ℝ, hardVec τ lam γ P q t
      = (Measure.pi fun l => base1 τ lam γ (P * q l)).withDensity
        fun y => ENNReal.ofReal (∏ l, f l (t l) (y l)) := by
    intro t
    have e1 : ∀ l, hardLaw τ lam γ (P * q l) (t l)
        = (base1 τ lam γ (P * q l)).withDensity fun y => ENNReal.ofReal (f l (t l) y) := by
      intro l
      rw [hardLaw_eq_withDensity (hok l) hl]
      congr 1; funext y
      simp only [hf]
      rcases le_total (dens1 τ (t l) y) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    unfold hardVec
    simp_rw [e1]
    refine pi_withDensity_ofReal _ (fun l => f l (t l)) (fun l => ?_) fun l x => le_max_right _ _
    refine Integrable.of_bound ((hfm l).comp measurable_prodMk_left).aestronglyMeasurable
      (|t l| + 1) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    unfold dens1
    split_ifs
    · linarith [le_abs_self (t l)]
    · linarith [neg_abs_le (t l)]
  have hFm : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (∏ l, f l (z.1 l) (z.2 l)) := by
    refine (Finset.measurable_prod _ fun l _ => ?_).ennreal_ofReal
    have h1 : Measurable fun z : (ι → ℝ) × (ι → ℝ) => z.1 l := by fun_prop
    have h2 : Measurable fun z : (ι → ℝ) × (ι → ℝ) => z.2 l := by fun_prop
    exact (hfm l).comp (h1.prodMk h2)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h2 : ∀ t : ι → ℝ, hardVec τ lam γ P q t s
      = ∫⁻ y in s, ENNReal.ofReal (∏ l, f l (t l) (y l))
        ∂(Measure.pi fun l => base1 τ lam γ (P * q l)) := fun t => by
    rw [h1 t, withDensity_apply _ hs]
  simp_rw [h2]
  exact hFm.lintegral_prod_right'

/-- **Step 5: an allowed `γ` exists if `P max q ≤ 0.08`.** The value `γ = 3` works for all constraints. -/
lemma ok_three {p : ℝ} (hp : 0 < p) (hsmall : p ≤ 0.08) : Ok 3 p := by
  refine ⟨hp, by norm_num, ?_, ?_⟩
  · unfold tp; linarith
  · unfold gl tp; linarith

/-- `Δ_m = (d + 1)/(2m)` with `d + 1 = L` constraints. -/
noncomputable def deltaM (ι : Type*) [Fintype ι] (m : ℝ) : ℝ := Fintype.card ι / (2 * m)

/-- `Δ Δ_m / (Δ + Δ_m)` with `m = N P`. -/
noncomputable def rate (ι : Type*) [Fintype ι] (P : ℝ) (N : ℕ) (Δ : ℝ) : ℝ :=
  Δ * deltaM ι (N * P) / (Δ + deltaM ι (N * P))

/-- `δ`, defined by `eq:delta`: `(1 - δ) Δ Δ_m/(Δ + Δ_m) = max {0, max {b(ν, γ) | K(ν, γ) ≤ Δ}}`. -/
noncomputable def deltaErr (P : ℝ) (q : ι → ℝ) (N : ℕ) (Δ : ℝ) : ℝ := 1 - bBest P q N Δ / rate ι P N Δ

lemma rate_pos [Nonempty ι] {P Δ : ℝ} {N : ℕ} (hP : 0 < P) (hN : 0 < N) (hΔ : 0 < Δ) :
    0 < rate ι P N Δ := by
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  unfold rate deltaM; positivity

/-- `eq:delta` as printed. -/
lemma eq_delta [Nonempty ι] {P Δ : ℝ} {q : ι → ℝ} {N : ℕ} (hP : 0 < P) (hN : 0 < N) (hΔ : 0 < Δ) :
    (1 - deltaErr P q N Δ) * rate ι P N Δ = bBest P q N Δ := by
  have := rate_pos (ι := ι) hP hN hΔ
  unfold deltaErr; field_simp; ring

/-- `δ ≤ 1`. -/
lemma deltaErr_le_one [Nonempty ι] {P Δ : ℝ} {q : ι → ℝ} {N : ℕ} (hP : 0 < P) (hN : 0 < N)
    (hΔ : 0 < Δ) (hq : ∀ l, 0 < q l) : deltaErr P q N Δ ≤ 1 := by
  have h1 := rate_pos (ι := ι) hP hN hΔ
  have h2 := bBest_nonneg (N := N) hP hq Δ
  have := div_nonneg h2 h1.le
  unfold deltaErr; linarith

/-- **Theorem 15(b).** Let the prices be `g_l = W λ q_l > 0` with `∑ q_l = 1`, and let `P q_l ≤ 0.08`
for all `l`. For every `Δ > 0` and every number `N ≥ 1` of observations there is a probability
distribution on laws of the error vector (a probability measure `Q` on parameters `t` and a measurable
family `law t`) such that
* `law t` belongs to `𝓕` for almost all `t`,
* `KL(q ‖ π)` has mean at most `Δ`,
* every method that meets the target on `𝓕` and respects the floor `τ - 1/(2λP)` has mean loss at
  least `(1 - δ) W Δ Δ_m / (Δ + Δ_m)`, with `δ ≤ 1` given by `eq:delta`.

A method is a measurable function of the `N` observations and of an independent random element with
any law `κ` on any space `U` (the paper has a random number). Mean losses may be `+∞`. The numbers
`λ`, `τ`, `P`, `q`, `g` are fixed before the method, so the method may use them. The distribution
depends on `N`, `P`, `q`, `Δ`, `λ`, `τ` only. -/
theorem thm_data_b.{u} [Nonempty ι] {P W lam τ Δ : ℝ} {q g : ι → ℝ} {N : ℕ} (hN : 0 < N)
    (hP : 0 < P) (hW : 0 < W) (hl : 0 < lam) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
    (hg : ∀ l, g l = W * lam * q l) (hsmall : ∀ l, P * q l ≤ 0.08) (hΔ : 0 < Δ) :
    ∃ (Q : Measure (ι → ℝ)) (law : (ι → ℝ) → Measure (ι → ℝ)),
      IsProbabilityMeasure Q ∧ Measurable law ∧ (∀ᵐ t ∂Q, ClassF P q lam τ (law t)) ∧
      Integrable (fun t => klShare q τ (law t)) Q ∧ ∫ t, klShare q τ (law t) ∂Q ≤ Δ ∧
      ∀ (U : Type u) [MeasurableSpace U] (κ : Measure U) [IsProbabilityMeasure κ]
        (sh : (Fin N → ι → ℝ) × U → ι → ℝ), Measurable sh →
        MeetsTarget P q lam τ N κ sh → (∀ z l, τ - 1 / (2 * lam * P) ≤ sh z l) →
        (((1 - deltaErr P q N Δ) * W * rate ι P N Δ : ℝ) : EReal)
          ≤ emean Q (fun t => meanLoss g P q lam τ N κ sh (law t)) := by
  have hle : ∀ l, q l ≤ 1 := fun l => by
    rw [← hq1]; exact Finset.single_le_sum (fun k _ => (hq k).le) (Finset.mem_univ l)
  have hval : (1 - deltaErr P q N Δ) * W * rate ι P N Δ = W * bBest P q N Δ := by
    rw [← eq_delta (ι := ι) hP hN hΔ]; ring
  rw [hval]
  rcases (bBest_nonneg (N := N) hP hq Δ).eq_or_lt with h0 | hpos
  · -- the case `δ = 1`: a single hard law with `π = q`
    have hok : ∀ l, Ok 3 (P * q l) := fun l => ok_three (mul_pos hP (hq l)) (hsmall l)
    set t0 : ι → ℝ := fun l => 3 * (P * q l) with ht0
    have ht : t0 ∈ Box 3 P q := fun l => ⟨(hok l).tm_lt.le, (hok l).lt_tp.le⟩
    have hkl : klShare q τ (hardVec τ lam 3 P q t0) = 0 := by
      unfold klShare share
      refine Finset.sum_eq_zero fun l _ => ?_
      simp_rw [hardVec_tail hok hl ht, hardTail_tau]
      have e1 : ∑ k, t0 k = 3 * P := by
        simp only [ht0]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hq1, mul_one]
      have e2 : q l / (t0 l / ∑ k, t0 k) = 1 := by
        rw [e1]; simp only [ht0]
        have := hq l; field_simp
      rw [e2, Real.log_one, mul_zero]
    refine ⟨Measure.dirac t0, hardVec τ lam 3 P q, inferInstance, measurable_hardVec hok hl, ?_, ?_,
      ?_, ?_⟩
    · rw [ae_dirac_eq]; exact hardVec_classF hok hl ht
    · exact integrable_dirac (by simp)
    · rw [integral_dirac, hkl]; exact hΔ.le
    · intro U _ κ _ sh hsm htarget hfloor
      rw [← h0, mul_zero]
      have h1 := (EReal.coe_ennreal_nonneg _).trans
        (steinloss (τ := τ) (γ := 3) (N := N) (κ := κ) hP hW hl hq hq1 hg hok hsm htarget hfloor ht)
      unfold emean
      rw [lintegral_dirac, lintegral_dirac, EReal.toENNReal_of_nonpos (x := -_) (by
        rw [EReal.neg_le, neg_zero]; exact h1), EReal.coe_ennreal_zero, sub_zero]
      exact EReal.coe_ennreal_nonneg _
  · -- the prior `Π'` at the maximum
    obtain ⟨⟨ν, γ⟩, ⟨ha, he, hk⟩, hb⟩ := bBest_attained (N := N) hP hq hle hpos
    simp only at ha he hk hb
    obtain ⟨hi, hm⟩ := mean_kl_le (τ := τ) ha hP hl hq hq1 he
    refine ⟨priorVec P q ν γ, hardVec τ lam γ P q, priorVec_prob ha hP hq,
      measurable_hardVec (ha.ok hP hq) hl,
      (priorVec_box ha hP hq).mono fun t ht => hardVec_classF (ha.ok hP hq) hl ht, hi, hm.trans hk,
      ?_⟩
    intro U _ κ _ sh hsm htarget hfloor
    rw [← hb]
    exact mean_loss_ge N κ ha hP hW hl hq hq1 hg hsm htarget hfloor

/-- The hypotheses on a method can be met: a constant protection vector meets the target on `𝓕` and
respects the floor. So `thm_data_b` is not about an empty set of methods. -/
theorem constant_method {P lam τ : ℝ} {q : ι → ℝ} (N : ℕ) (hP : 0 < P) (hl : 0 < lam)
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) (hle : ∀ l, P * q l ≤ 1) {U : Type*} [MeasurableSpace U]
    (κ : Measure U) [IsProbabilityMeasure κ] :
    MeetsTarget P q lam τ N κ (fun _ l => τ + Real.log (1 / (P * q l)) / lam) ∧
      ∀ l, τ - 1 / (2 * lam * P) ≤ τ + Real.log (1 / (P * q l)) / lam := by
  have hlog : ∀ l, 0 ≤ Real.log (1 / (P * q l)) / lam := fun l =>
    div_nonneg (Real.log_nonneg ((one_le_div (mul_pos hP (hq l))).2 (hle l))) hl.le
  refine ⟨fun η hη => ?_, fun l => ?_⟩
  · have := hη.prob
    have : IsProbabilityMeasure (dataLaw η N) := by unfold dataLaw; infer_instance
    rw [integral_const, probReal_univ, one_smul]
    unfold totalRisk
    have h1 : ∀ l, tail η l (τ + Real.log (1 / (P * q l)) / lam) ≤ P * q l := by
      intro l
      have hpq := mul_pos hP (hq l)
      rw [hη.exponential l _ (by linarith [hlog l])]
      have e : -lam * (τ + Real.log (1 / (P * q l)) / lam - τ) = Real.log (P * q l) := by
        rw [one_div, Real.log_inv]; field_simp; ring
      rw [e, Real.exp_log hpq]
      exact mul_le_of_le_one_left hpq.le measureReal_le_one
    calc _ ≤ ∑ l, P * q l := Finset.sum_le_sum fun l _ => h1 l
      _ = P := by rw [← Finset.mul_sum, hq1, mul_one]
  · have : 0 < 1 / (2 * lam * P) := by positivity
    linarith [hlog l]

end

end SL.DL

#print axioms SL.DL.thm_data_b
#print axioms SL.DL.constant_method
