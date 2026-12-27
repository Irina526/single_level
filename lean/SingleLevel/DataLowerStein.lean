import SingleLevel.DataLowerLaw
import SingleLevel.BetaFacts

/-! Theorem 15(b), Step 2: from a method to an estimate (`eq:steinloss`). -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SL.DL

/-! ### Means with values in `(-∞, ∞]` -/

section emean
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of an extended real function: integral of the positive part minus integral of the
negative part. For an integrable real function it is the usual integral (`emean_coe`). It is `⊤` if
the positive part has an infinite integral and the negative part a finite one. -/
noncomputable def emean (μ : Measure Ω) (f : Ω → EReal) : EReal :=
  ((∫⁻ ω, (f ω).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ ω, (-f ω).toENNReal ∂μ : ℝ≥0∞) : EReal)

lemma emean_coe {μ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f μ) :
    emean μ (fun ω => (f ω : EReal)) = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  unfold emean
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have h1 : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≠ ∞ := hf.lintegral_lt_top.ne
  have h2 : (∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ) ≠ ∞ := hf.neg.lintegral_lt_top.ne
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal h1, EReal.coe_ennreal_toReal h2]

/-- A mean is at least the mean of a nonnegative function that lies below it up to a term with mean
at most zero. Infinite means are allowed. -/
lemma le_emean {μ : Measure Ω} {f Y Z : Ω → ℝ} (hf : Measurable f) (hZm : Measurable Z)
    (hZ : Integrable Z μ) (hY0 : ∀ ω, 0 ≤ Y ω) (hle : ∀ ω, Y ω ≤ f ω + Z ω)
    (hZ0 : ∫ ω, Z ω ∂μ ≤ 0) :
    ((∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ : ℝ≥0∞) : EReal) ≤ emean μ (fun ω => (f ω : EReal)) := by
  unfold emean
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]
  set a := ∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ
  set b := ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
  set c := ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ with hc
  set d := ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ with hd
  set e := ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ with he
  have hdf : d ≠ ∞ := hZ.lintegral_lt_top.ne
  have hef : e ≠ ∞ := hZ.neg.lintegral_lt_top.ne
  have hcf : c ≠ ∞ := by
    refine (lt_of_le_of_lt (lintegral_mono fun ω => ?_) hZ.lintegral_lt_top).ne
    exact ENNReal.ofReal_le_ofReal (by linarith [hY0 ω, hle ω])
  have hde : d ≤ e := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hZ] at hZ0
    exact (ENNReal.toReal_le_toReal hdf hef).1 (by linarith)
  have h1 : a + (c + e) ≤ b + d := by
    have hm1 : Measurable fun ω => ENNReal.ofReal (-f ω) := hf.neg.ennreal_ofReal
    have hm2 : Measurable fun ω => ENNReal.ofReal (-Z ω) := hZm.neg.ennreal_ofReal
    have e1 : a + (c + e) = ∫⁻ ω, (ENNReal.ofReal (Y ω)
        + (ENNReal.ofReal (-f ω) + ENNReal.ofReal (-Z ω))) ∂μ := by
      have hm3 : Measurable fun ω => ENNReal.ofReal (-f ω) + ENNReal.ofReal (-Z ω) := hm1.add hm2
      rw [lintegral_add_right _ hm3, lintegral_add_left hm1]
    have e2 : b + d = ∫⁻ ω, (ENNReal.ofReal (f ω) + ENNReal.ofReal (Z ω)) ∂μ := by
      rw [lintegral_add_left hf.ennreal_ofReal]
    rw [e1, e2]
    refine lintegral_mono fun ω => ?_
    have k : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    have h1 := hle ω
    have h2 := hY0 ω
    simp only
    rw [k (-f ω), k (-Z ω), k (f ω), k (Z ω), ← ENNReal.ofReal_add (le_max_right _ _)
      (le_max_right _ _), ← ENNReal.ofReal_add h2 (add_nonneg (le_max_right _ _)
      (le_max_right _ _)), ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total (f ω) 0 with hf' | hf' <;> rcases le_total (Z ω) 0 with hz' | hz' <;>
      simp only [max_eq_left, max_eq_right, hf', hz', neg_nonneg, neg_nonpos] <;> linarith
  have h2 : a + c ≤ b := by
    have h3 : (a + c) + e ≤ b + e := by
      rw [add_assoc]; exact h1.trans (add_le_add_right hde b)
    exact (ENNReal.add_le_add_iff_right hef).1 h3
  rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ennreal_ne_bot _))
    (Or.inl (by rwa [Ne, EReal.coe_ennreal_eq_top_iff])), ← EReal.coe_ennreal_add]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h2

end emean

/-! ### The estimate that belongs to a protection -/

/-- `t̂_l = P q_l e^{λ (max(ŝ_l, τ) - τ)}`. -/
noncomputable def est (τ lam p s : ℝ) : ℝ := p * Real.exp (lam * (max s τ - τ))

lemma est_pos {τ lam p s : ℝ} (hp : 0 < p) : 0 < est τ lam p s := by unfold est; positivity

/-- The pointwise inequality behind `eq:steinloss`, for one constraint. `p = P q`. -/
theorem stein_pointwise {τ lam γ P q t s : ℝ} (hP : 0 < P) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : Ok γ (P * q)) (hl : 0 < lam) (ht : t ∈ Icc (tm γ (P * q)) (tp γ (P * q)))
    (hs : τ - 1 / (2 * lam * P) ≤ s) :
    q * phiFn (t / est τ lam (P * q) s)
      ≤ q * (lam * (s - (τ + Real.log (t / (P * q)) / lam)))
        + (hardTail τ lam γ (P * q) t s / P - q) := by
  have ht0 : 0 < t := h.tm_pos.trans_le ht.1
  have hp := h.hp
  -- the case `s ≥ τ`
  have main : ∀ s, τ ≤ s → q * phiFn (t / est τ lam (P * q) s)
      = q * (lam * (s - (τ + Real.log (t / (P * q)) / lam)))
        + (hardTail τ lam γ (P * q) t s / P - q) := by
    intro s hs
    rw [hardTail_of_ge hs]
    unfold phiFn est
    rw [max_eq_left hs]
    have e1 : t / (P * q * Real.exp (lam * (s - τ)))
        = t / (P * q) * Real.exp (-lam * (s - τ)) := by
      rw [neg_mul, Real.exp_neg]; field_simp
    rw [e1, Real.log_mul (div_pos ht0 hp).ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp
    ring
  rcases le_total τ s with hs2 | hs2
  · exact (main s hs2).le
  · have h1 := main τ le_rfl
    have h2 : est τ lam (P * q) s = est τ lam (P * q) τ := by
      unfold est; rw [max_eq_right hs2, max_self]
    rw [h2, h1]
    have h3 := below (τ := τ) (t := t) h hl hP hq1 rfl ht hs hs2
    have h4 : q * lam * (τ - s) ≤ (hardTail τ lam γ (P * q) t s - hardTail τ lam γ (P * q) t τ) / P := by
      rw [le_div_iff₀ hP]; linarith
    rw [sub_div] at h4
    linarith

/-! ### Methods -/

section method
variable {ι : Type*} [Fintype ι] {U : Type*} [MeasurableSpace U]

/-- The law of `N` independent copies of the error vector. -/
noncomputable def dataLaw (η : Measure (ι → ℝ)) (N : ℕ) : Measure (Fin N → ι → ℝ) :=
  Measure.pi fun _ => η

/-- The total risk `R(s) = ∑ T_l(s_l)`. -/
noncomputable def totalRisk (η : Measure (ι → ℝ)) (s : ι → ℝ) : ℝ := ∑ l, tail η l (s l)

/-- A method maps the data and an independent random element with law `κ` to a protection vector. It
meets the target on `𝓕` if `E[R(ŝ)] ≤ P` under every law in `𝓕`. -/
def MeetsTarget (P : ℝ) (q : ι → ℝ) (lam τ : ℝ) (N : ℕ) (κ : Measure U)
    (sh : (Fin N → ι → ℝ) × U → ι → ℝ) : Prop :=
  ∀ η, ClassF P q lam τ η → ∫ z, totalRisk η (sh z) ∂((dataLaw η N).prod κ) ≤ P

/-- The loss of a method, `E[gᵀ(ŝ - s*)]`, with values in `(-∞, ∞]`. -/
noncomputable def meanLoss (g : ι → ℝ) (P : ℝ) (q : ι → ℝ) (lam τ : ℝ) (N : ℕ) (κ : Measure U)
    (sh : (Fin N → ι → ℝ) × U → ι → ℝ) (η : Measure (ι → ℝ)) : EReal :=
  emean ((dataLaw η N).prod κ)
    (fun z => ((∑ l, g l * (sh z l - sStar P q lam τ η l) : ℝ) : EReal))

lemma measurable_totalRisk (η : Measure (ι → ℝ)) [IsFiniteMeasure η] : Measurable (totalRisk η) := by
  unfold totalRisk
  exact Finset.measurable_sum _ fun l _ => (tail_antitone η l).measurable.comp (measurable_pi_apply l)

lemma totalRisk_nonneg (η : Measure (ι → ℝ)) (s : ι → ℝ) : 0 ≤ totalRisk η s :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

lemma totalRisk_le (η : Measure (ι → ℝ)) [IsProbabilityMeasure η] (s : ι → ℝ) :
    totalRisk η s ≤ Fintype.card ι := by
  unfold totalRisk
  refine (Finset.sum_le_card_nsmul _ _ 1 fun l _ => measureReal_le_one).trans (by simp)

/-- **Step 2, `eq:steinloss`.** A method that meets the target on `𝓕` and respects the floor
`τ - 1/(2λP)` loses at least `W E ∑ q_l φ(t_l / t̂_l)` under the hard law `t`, where
`t̂ = est (ŝ)` is a function of the data and of the random number.
The loss may be infinite, the inequality then holds with the value `⊤`. -/
theorem steinloss {P W lam τ γ : ℝ} {q g : ι → ℝ} {N : ℕ} {κ : Measure U} [IsProbabilityMeasure κ]
    (hP : 0 < P) (hW : 0 < W) (hl : 0 < lam) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1)
    (hg : ∀ l, g l = W * lam * q l) (hok : ∀ l, Ok γ (P * q l))
    {sh : (Fin N → ι → ℝ) × U → ι → ℝ} (hsm : Measurable sh)
    (htarget : MeetsTarget P q lam τ N κ sh) (hfloor : ∀ z l, τ - 1 / (2 * lam * P) ≤ sh z l)
    {t : ι → ℝ} (ht : t ∈ Box γ P q) :
    ((∫⁻ z, ENNReal.ofReal (W * ∑ l, q l * phiFn (t l / est τ lam (P * q l) (sh z l)))
        ∂((dataLaw (hardVec τ lam γ P q t) N).prod κ) : ℝ≥0∞) : EReal)
      ≤ meanLoss g P q lam τ N κ sh (hardVec τ lam γ P q t) := by
  have hF := hardVec_classF (τ := τ) hok hl ht
  set η := hardVec τ lam γ P q t with hη
  have := hF.prob
  have : IsProbabilityMeasure (dataLaw η N) := by unfold dataLaw; infer_instance
  have hle1 : ∀ l, q l ≤ 1 := fun l => by
    rw [← hq1]; exact Finset.single_le_sum (fun k _ => (hq k).le) (Finset.mem_univ l)
  have hRm : Measurable fun z => totalRisk η (sh z) := (measurable_totalRisk η).comp hsm
  have hRi : Integrable (fun z => totalRisk η (sh z)) ((dataLaw η N).prod κ) :=
    Integrable.of_bound hRm.aestronglyMeasurable (Fintype.card ι : ℝ)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (totalRisk_nonneg _ _)]; exact totalRisk_le _ _)
  refine le_emean (Z := fun z => W * (totalRisk η (sh z) / P - 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Finset.measurable_sum _ fun l _ =>
      (((measurable_pi_apply l).comp hsm).sub_const _).const_mul _
  · exact ((hRm.div_const P).sub_const 1).const_mul W
  · exact ((hRi.div_const P).sub (integrable_const 1)).const_mul W
  · intro z
    refine mul_nonneg hW.le (Finset.sum_nonneg fun l _ => mul_nonneg (hq l).le (phiFn_nonneg ?_))
    exact div_pos (Box.mem01 hok ht l).1 (est_pos (hok l).hp)
  · intro z
    have h1 : ∑ l, q l * phiFn (t l / est τ lam (P * q l) (sh z l))
        ≤ ∑ l, (q l * (lam * (sh z l - sStar P q lam τ η l))
          + (tail η l (sh z l) / P - q l)) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have := stein_pointwise (τ := τ) hP (hq l) (hle1 l) (hok l) hl (ht l) (hfloor z l)
      unfold sStar
      rwa [hη, hardVec_tail hok hl ht, hardVec_tail hok hl ht, hardTail_tau]
    have h2 : ∑ l, (q l * (lam * (sh z l - sStar P q lam τ η l)) + (tail η l (sh z l) / P - q l))
        = ∑ l, q l * (lam * (sh z l - sStar P q lam τ η l)) + (totalRisk η (sh z) / P - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, ← Finset.sum_div]; rfl
    rw [h2] at h1
    have h3 : ∑ l, g l * (sh z l - sStar P q lam τ η l)
        = W * ∑ l, q l * (lam * (sh z l - sStar P q lam τ η l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hg]; ring
    rw [h3, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 hW.le
  · rw [integral_const_mul, integral_sub (hRi.div_const P) (integrable_const 1), integral_div]
    have h1 := htarget η hF
    have h2 : (∫ z, totalRisk η (sh z) ∂((dataLaw η N).prod κ)) / P ≤ 1 := by
      rw [div_le_one hP]; exact h1
    have h3 : ∫ _z, (1 : ℝ) ∂((dataLaw η N).prod κ) = 1 := by simp
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos hW.le (by linarith)

end method

end SL.DL

#print axioms SL.DL.steinloss
