import SingleLevel.DataUpperBeta

/-! Theorem `thm:data`(a): the expected total risk of the learned split is exactly the target, and its
loss is at most `W ((d+1)/(2m) + (1/(12 m²)) ∑ 1/q_l)`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

set_option linter.unusedSectionVars false

variable {L : Type*} [Fintype L] {N : ℕ}

/-- `T_l(s) = P(ξ_l > s)`, the tail of error `l`. -/
noncomputable def errTail (μ : Measure (L → ℝ)) (l : L) (s : ℝ) : ℝ := μ.real {ξ | s < ξ l}

/-- The law of the data: `N` independent copies of the error vector. -/
noncomputable abbrev dataLaw (μ : Measure (L → ℝ)) (N : ℕ) : Measure (Fin N → L → ℝ) :=
  Measure.pi fun _ => μ

/-- The learned split: `ŝ_l` is the `k_l`-th largest of the errors `ξ¹_l, ..., ξᴺ_l`. -/
noncomputable def learnedSplit (k : L → ℕ) (D : Fin N → L → ℝ) (l : L) : ℝ :=
  kthLargest (k l) fun i => D i l

/-- The total risk `R(s) = ∑ T_l(s_l)`. -/
noncomputable def totRisk (μ : Measure (L → ℝ)) (s : L → ℝ) : ℝ := ∑ l, errTail μ l (s l)

section coord
variable {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {k : L → ℕ}

theorem measurable_learnedSplit (l : L) :
    Measurable fun D : Fin N → L → ℝ => learnedSplit k D l :=
  measurable_kthLargest.comp
    (measurable_pi_iff.2 fun i => (measurable_pi_apply l).comp (measurable_pi_apply i))

theorem errTail_nonneg (l : L) (s : ℝ) : 0 ≤ errTail μ l s := measureReal_nonneg
theorem errTail_le_one (l : L) (s : ℝ) : errTail μ l s ≤ 1 := measureReal_le_one
theorem errTail_antitone (l : L) : Antitone (errTail μ l) := tail_antitone fun _ => rfl

/-- `U_l = T_l(ŝ_l)` has the beta law with parameters `k_l` and `N + 1 - k_l`. -/
theorem map_errTail_learned (l : L) (hc : Continuous (errTail μ l)) (h1 : 1 ≤ k l) (hN : k l ≤ N) :
    Measure.map (fun D => errTail μ l (learnedSplit k D l)) (dataLaw μ N)
      = betaMeasure (k l : ℝ) (N + 1 - k l) :=
  map_tail_kthLargest (μ := μ) (X := fun ξ : L → ℝ => ξ l) (measurable_pi_apply l) (fun _ => rfl)
    hc h1 hN

theorem measurable_errTail_learned (l : L) (hc : Continuous (errTail μ l)) :
    Measurable fun D : Fin N → L → ℝ => errTail μ l (learnedSplit k D l) :=
  hc.measurable.comp (measurable_learnedSplit l)

theorem natParam {a : ℕ} (h1 : 1 ≤ a) (hN : a ≤ N) : (0 : ℝ) < a ∧ (0 : ℝ) < N + 1 - a := by
  have h2 : (a : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by exact_mod_cast h1, by linarith⟩

theorem integrable_errTail_learned (l : L) (hc : Continuous (errTail μ l)) :
    Integrable (fun D => errTail μ l (learnedSplit k D l)) (dataLaw μ N) :=
  Integrable.of_bound (measurable_errTail_learned l hc).aestronglyMeasurable 1
    (ae_of_all _ fun D => by
      rw [Real.norm_eq_abs, abs_of_nonneg (errTail_nonneg l _)]; exact errTail_le_one l _)

/-- The mean risk of constraint `l` is `k_l / (N + 1)`. -/
theorem mean_errTail_learned (l : L) (hc : Continuous (errTail μ l)) (h1 : 1 ≤ k l)
    (hN : k l ≤ N) :
    ∫ D, errTail μ l (learnedSplit k D l) ∂dataLaw μ N = k l / (N + 1) := by
  obtain ⟨ha, hb⟩ := natParam h1 hN
  have h := integral_map (μ := dataLaw μ N) (f := fun x : ℝ => x)
    (measurable_errTail_learned (k := k) l hc).aemeasurable (by fun_prop)
  rw [← h, map_errTail_learned l hc h1 hN, beta_mean ha hb]
  congr 1; ring

theorem errTail_learned_pos (l : L) (hc : Continuous (errTail μ l)) (h1 : 1 ≤ k l)
    (hN : k l ≤ N) : ∀ᵐ D ∂dataLaw μ N, 0 < errTail μ l (learnedSplit k D l) := by
  have h := beta_ae_mem (α := (k l : ℝ)) (β := N + 1 - k l)
  rw [← map_errTail_learned l hc h1 hN] at h
  filter_upwards [ae_of_ae_map (measurable_errTail_learned l hc).aemeasurable h] with D hD
  exact hD.1

theorem integrable_log_learned (l : L) (hc : Continuous (errTail μ l)) (h1 : 1 ≤ k l)
    (hN : k l ≤ N) :
    Integrable (fun D => Real.log (errTail μ l (learnedSplit k D l))) (dataLaw μ N) := by
  obtain ⟨ha, hb⟩ := natParam h1 hN
  have h := beta_integrable_log ha hb
  rw [← map_errTail_learned l hc h1 hN] at h
  exact h.comp_measurable (measurable_errTail_learned l hc)

/-- `log (k_l/(N+1)) - E[log U_l] = ω(k_l) - ω(N+1)`. -/
theorem mean_log_learned (l : L) (hc : Continuous (errTail μ l)) (h1 : 1 ≤ k l) (hN : k l ≤ N) :
    ∫ D, Real.log (errTail μ l (learnedSplit k D l)) ∂dataLaw μ N
      = Real.log (k l / (N + 1)) - (omegaFn (k l) - omegaFn (N + 1)) := by
  obtain ⟨ha, hb⟩ := natParam h1 hN
  have h := integral_map (μ := dataLaw μ N) (f := Real.log)
    (measurable_errTail_learned (k := k) l hc).aemeasurable
    Real.measurable_log.aestronglyMeasurable
  have h2 := beta_log_gap ha hb
  rw [beta_mean ha hb, show (k l : ℝ) + (N + 1 - k l) = N + 1 by ring] at h2
  rw [← h, map_errTail_learned l hc h1 hN]
  linarith
end coord

/-- `k = (N+1) P q_l` and `P < 1` give `k ≤ N`. -/
theorem le_of_share {P : ℝ} (hP : 0 < P) (hP1 : P < 1) {q : L → ℝ} (hq : ∀ l, 0 < q l)
    (hq1 : ∑ l, q l = 1) {a : ℕ} {l : L} (ha : (a : ℝ) = (N + 1) * P * q l) : a ≤ N := by
  have h1 : q l ≤ 1 := hq1 ▸ Finset.single_le_sum (fun i _ => (hq i).le) (Finset.mem_univ l)
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (a : ℝ) < N + 1 := by
    rw [ha, mul_assoc]
    have : P * q l < 1 := by nlinarith [hq l]
    nlinarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)

/-- **Theorem `thm:data`(a), first sentence.** For every law `μ` of the error vector with continuous
tails, with independent or dependent errors, the learned split with `k_l = (N+1) P q_l` has expected
total risk exactly `P`. The paper does not say that `k_l ≤ N`, and this need not be assumed: it
follows from `P < 1`. -/
theorem learned_risk {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ]
    (hc : ∀ l, Continuous (errTail μ l)) {P : ℝ} (hP : 0 < P) (hP1 : P < 1) {q : L → ℝ}
    (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) {k : L → ℕ} (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    Integrable (fun D => totRisk μ (learnedSplit k D)) (dataLaw μ N) ∧
      ∫ D, totRisk μ (learnedSplit k D) ∂dataLaw μ N = P := by
  have hN : ∀ l, k l ≤ N := fun l => le_of_share hP hP1 hq hq1 (hk l)
  have hint : ∀ l ∈ Finset.univ, Integrable (fun D => errTail μ l (learnedSplit k D l))
      (dataLaw μ N) := fun l _ => integrable_errTail_learned l (hc l)
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  unfold totRisk
  rw [integral_finsetSum _ hint]
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc _ = ∑ l, P * q l := Finset.sum_congr rfl fun l _ => by
        rw [mean_errTail_learned l (hc l) (h1 l) (hN l), hk l]; field_simp
    _ = P := by rw [← Finset.mul_sum, hq1, mul_one]

/-- What part (a) assumes for the loss. `T_l(s⋆_l) = P q_l`, the price shares `q` and the scale `W`
are computed with the hazards `lam` at `s⋆`, and every `log T_l` is concave where the tail is positive
(this is concavity as a function with values in `[-∞, 0]`). The paper asks for a derivative `-λ_l` of
`log T_l` at `s⋆_l`. A derivative from the right is enough. This matters for the class `𝓕`: if
`T_l(τ) = P q_l`, then `s⋆_l = τ`, where `log T_l` can have a kink. `pricedSplit_exists` in
`DataUpperExample.lean` shows that the assumptions can be met. -/
structure PricedSplit (μ : Measure (L → ℝ)) (P : ℝ) (g lam sstar q : L → ℝ) (W : ℝ) : Prop where
  P_pos : 0 < P
  P_lt : P < 1
  cont : ∀ l, Continuous (errTail μ l)
  g_pos : ∀ l, 0 < g l
  lam_pos : ∀ l, 0 < lam l
  W_eq : W = ∑ l, g l / lam l
  q_eq : ∀ l, q l = g l / lam l / W
  risk_star : ∀ l, errTail μ l (sstar l) = P * q l
  logConcave : ∀ l, ConcaveOn ℝ {s | 0 < errTail μ l s} fun s => Real.log (errTail μ l s)
  rderiv : ∀ l, HasDerivWithinAt (fun s => Real.log (errTail μ l s)) (-lam l) (Ioi (sstar l)) (sstar l)

namespace PricedSplit
variable {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {P W : ℝ} {g lam sstar q : L → ℝ}
  [Nonempty L] (h : PricedSplit μ P g lam sstar q W)
include h

theorem W_pos : 0 < W := by
  rw [h.W_eq]
  exact Finset.sum_pos (fun l _ => div_pos (h.g_pos l) (h.lam_pos l)) Finset.univ_nonempty

theorem q_pos (l : L) : 0 < q l := by
  rw [h.q_eq]; exact div_pos (div_pos (h.g_pos l) (h.lam_pos l)) h.W_pos

theorem q_sum : ∑ l, q l = 1 := by
  simp only [h.q_eq]
  rw [← Finset.sum_div, ← h.W_eq, div_self h.W_pos.ne']

theorem g_eq (l : L) : g l = W * (q l * lam l) := by
  rw [h.q_eq]
  have := h.W_pos.ne'
  have := (h.lam_pos l).ne'
  field_simp

/-- A log-concave tail lies below the exponential tail that touches it at `s⋆`. -/
theorem tangent (l : L) {s : ℝ} (hs : 0 < errTail μ l s) :
    lam l * (s - sstar l) ≤ Real.log (P * q l) - Real.log (errTail μ l s) := by
  have h0 : 0 < errTail μ l (sstar l) := by
    rw [h.risk_star]; exact mul_pos h.P_pos (h.q_pos l)
  rw [← h.risk_star l]
  rcases lt_trichotomy s (sstar l) with hlt | rfl | hlt
  · have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (h.rderiv l)
    have hnear : ∀ᶠ t in 𝓝[>] sstar l, 0 < errTail μ l t :=
      ((h.cont l).tendsto _ |>.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds h0)
    have : -lam l ≤ slope (fun s => Real.log (errTail μ l s)) s (sstar l) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hnear, eventually_mem_nhdsWithin] with t ht hst
      have := (h.logConcave l).slope_anti_adjacent hs ht hlt hst
      rwa [slope_def_field, slope_def_field]
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := (h.logConcave l).slope_le_of_hasDerivWithinAt_Ioi h0 hs hlt (h.rderiv l)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

end PricedSplit

/-- The variable that bounds the loss: `W ∑ q_l (log (P q_l) - log T_l(ŝ_l))`. -/
noncomputable def lossMajorant (μ : Measure (L → ℝ)) (P W : ℝ) (q : L → ℝ) (s : L → ℝ) : ℝ :=
  W * ∑ l, q l * (Real.log (P * q l) - Real.log (errTail μ l (s l)))

section loss
variable {μ : Measure (L → ℝ)} [IsProbabilityMeasure μ] {P W : ℝ} {g lam sstar q : L → ℝ}
  [Nonempty L] {k : L → ℕ}

theorem PricedSplit.le_N (h : PricedSplit μ P g lam sstar q W)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) (l : L) : k l ≤ N :=
  le_of_share h.P_pos h.P_lt h.q_pos h.q_sum (hk l)

/-- The loss is at most `lossMajorant` for almost every data set, with equality wherever the tails
are exponential at the protections that occur. -/
theorem loss_le_majorant (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    ∀ᵐ D ∂dataLaw μ N, ∑ l, g l * (learnedSplit k D l - sstar l)
      ≤ lossMajorant μ P W q (learnedSplit k D) := by
  have hpos : ∀ᵐ D ∂dataLaw μ N, ∀ l, 0 < errTail μ l (learnedSplit k D l) :=
    ae_all_iff.2 fun l => errTail_learned_pos l (h.cont l) (h1 l) (h.le_N hk l)
  filter_upwards [hpos] with D hD
  unfold lossMajorant
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [h.g_eq l]
  have := mul_le_mul_of_nonneg_left (h.tangent l (hD l)) (mul_pos h.W_pos (h.q_pos l)).le
  linarith

theorem integrable_majorant (hc : ∀ l, Continuous (errTail μ l)) (h1 : ∀ l, 1 ≤ k l)
    (hN : ∀ l, k l ≤ N) :
    Integrable (fun D => lossMajorant μ P W q (learnedSplit k D)) (dataLaw μ N) :=
  (integrable_finsetSum _ fun l _ => ((integrable_const _).sub
    (integrable_log_learned l (hc l) (h1 l) (hN l))).const_mul _).const_mul _

/-- The right side of `eq:learnedloss`. -/
theorem mean_majorant (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    ∫ D, lossMajorant μ P W q (learnedSplit k D) ∂dataLaw μ N
      = W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1)) := by
  have hN := h.le_N hk
  have hi : ∀ l, Integrable (fun D => Real.log (errTail μ l (learnedSplit k D l))) (dataLaw μ N) :=
    fun l => integrable_log_learned l (h.cont l) (h1 l) (hN l)
  have hi2 : ∀ l ∈ Finset.univ, Integrable (fun D => q l * (Real.log (P * q l) -
      Real.log (errTail μ l (learnedSplit k D l)))) (dataLaw μ N) :=
    fun l _ => ((integrable_const _).sub (hi l)).const_mul _
  unfold lossMajorant
  rw [integral_const_mul, integral_finsetSum _ hi2]
  congr 1
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc _ = ∑ l, (q l * omegaFn (k l) - q l * omegaFn (N + 1)) :=
        Finset.sum_congr rfl fun l _ => by
          rw [integral_const_mul, integral_sub (integrable_const _) (hi l), integral_const,
            probReal_univ, one_smul, mean_log_learned l (h.cont l) (h1 l) (hN l), hk l,
            show ((N : ℝ) + 1) * P * q l / (N + 1) = P * q l by field_simp]
          ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.q_sum, one_mul]

/-- The arithmetic at the end of the proof, with `m = N P` and `d + 1 = L`. -/
theorem omega_sum_le (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    ∑ l, q l * omegaFn (k l) - omegaFn (N + 1)
      ≤ (Fintype.card L : ℝ) / (2 * (N * P)) + 1 / (12 * (N * P) ^ 2) * ∑ l, 1 / q l := by
  have hN1 : (0 : ℝ) < N := by
    have l := Classical.arbitrary L
    have := (h1 l).trans (h.le_N hk l)
    exact_mod_cast this
  have hP := h.P_pos
  have hterm : ∀ l, q l * omegaFn (k l) ≤ 1 / (2 * (N * P)) + 1 / (12 * (N * P) ^ 2) * (1 / q l) := by
    intro l
    have hq := h.q_pos l
    have hk0 : (0 : ℝ) < k l := by exact_mod_cast h1 l
    have hkm : N * P * q l ≤ k l := by rw [hk l]; nlinarith [mul_pos hP hq]
    have hm : 0 < N * P * q l := by positivity
    calc q l * omegaFn (k l) ≤ q l * (1 / (2 * (k l : ℝ)) + 1 / (12 * (k l : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (omegaFn_upper hk0).le hq.le
      _ ≤ q l * (1 / (2 * (N * P * q l)) + 1 / (12 * (N * P * q l) ^ 2)) := by gcongr
      _ = _ := by field_simp
  have h2 := omegaFn_pos (show (0 : ℝ) < (N : ℝ) + 1 by positivity)
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ,
    nsmul_eq_mul] at h3
  have e : (Fintype.card L : ℝ) * (1 / (2 * (N * P))) = (Fintype.card L : ℝ) / (2 * (N * P)) := by ring
  linarith

/-- The errors above have means, so the learned split has a mean. -/
theorem integrable_learnedSplit {l : L} (hi : Integrable (fun ξ : L → ℝ => ξ l) μ) (h1 : 1 ≤ k l)
    (hN : k l ≤ N) : Integrable (fun D => learnedSplit k D l) (dataLaw μ N) := by
  have hs : Integrable (fun D : Fin N → L → ℝ => ∑ i, |D i l|) (dataLaw μ N) :=
    integrable_finsetSum _ fun i _ => (integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hi).abs
  refine hs.mono' (measurable_learnedSplit l).aestronglyMeasurable (ae_of_all _ fun D => ?_)
  obtain ⟨i, hi⟩ := kthLargest_mem_range h1 hN fun i => D i l
  rw [Real.norm_eq_abs, learnedSplit, hi]
  exact Finset.single_le_sum (f := fun i => |D i l|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)

/-- **Theorem `thm:data`(a), the loss.** With `m = N P` and `d + 1 = L`, the loss of the learned split
is at most `W ((d+1)/(2m) + (1/(12 m²)) ∑ 1/q_l)`. Its assumption beyond the paper is that every error
has a mean. It cannot be dropped if "the loss" is to be a number: the lower tail of a law with a
log-concave upper tail can be so heavy that the mean of `ŝ_l` is minus infinity. Without it, see
`learned_loss_majorant`. -/
theorem learned_loss (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) (hi : ∀ l, Integrable (fun ξ : L → ℝ => ξ l) μ) :
    Integrable (fun D => ∑ l, g l * (learnedSplit k D l - sstar l)) (dataLaw μ N) ∧
    ∫ D, ∑ l, g l * (learnedSplit k D l - sstar l) ∂dataLaw μ N
      ≤ W * ((Fintype.card L : ℝ) / (2 * (N * P)) + 1 / (12 * (N * P) ^ 2) * ∑ l, 1 / q l) := by
  have hN := h.le_N hk
  have hint : Integrable (fun D => ∑ l, g l * (learnedSplit k D l - sstar l)) (dataLaw μ N) :=
    integrable_finsetSum _ fun l _ =>
      ((integrable_learnedSplit (hi l) (h1 l) (hN l)).sub (integrable_const _)).const_mul _
  refine ⟨hint, (integral_mono_ae hint (integrable_majorant h.cont h1 hN)
    (loss_le_majorant h h1 hk)).trans ?_⟩
  rw [mean_majorant h h1 hk]
  exact mul_le_mul_of_nonneg_left (omega_sum_le h h1 hk) h.W_pos.le

/-- **Theorem `thm:data`(a), the loss, without any assumption on means.** The loss is almost surely at
most a variable with a finite mean, and that mean obeys the bound. So the loss has a mean in `[-∞, ∞)`
and this mean obeys the bound. -/
theorem learned_loss_majorant (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l) :
    ∃ Y : (Fin N → L → ℝ) → ℝ, Integrable Y (dataLaw μ N) ∧
      (∀ᵐ D ∂dataLaw μ N, ∑ l, g l * (learnedSplit k D l - sstar l) ≤ Y D) ∧
      ∫ D, Y D ∂dataLaw μ N
        ≤ W * ((Fintype.card L : ℝ) / (2 * (N * P)) + 1 / (12 * (N * P) ^ 2) * ∑ l, 1 / q l) := by
  refine ⟨_, integrable_majorant h.cont h1 (h.le_N hk), loss_le_majorant h h1 hk, ?_⟩
  rw [mean_majorant h h1 hk]
  exact mul_le_mul_of_nonneg_left (omega_sum_le h h1 hk) h.W_pos.le

/-- **After `eq:learnedloss`.** If the tails are exponential at all protections that occur, the loss is
exactly `W (∑ q_l ω(k_l) - ω(N+1))`, and it exists. -/
theorem learned_loss_exponential (h : PricedSplit μ P g lam sstar q W) (h1 : ∀ l, 1 ≤ k l)
    (hk : ∀ l, (k l : ℝ) = (N + 1) * P * q l)
    (hexp : ∀ᵐ D ∂dataLaw μ N, ∀ l, errTail μ l (learnedSplit k D l)
      = P * q l * Real.exp (-lam l * (learnedSplit k D l - sstar l))) :
    Integrable (fun D => ∑ l, g l * (learnedSplit k D l - sstar l)) (dataLaw μ N) ∧
    ∫ D, ∑ l, g l * (learnedSplit k D l - sstar l) ∂dataLaw μ N
      = W * (∑ l, q l * omegaFn (k l) - omegaFn (N + 1)) := by
  have he : (fun D => lossMajorant μ P W q (learnedSplit k D)) =ᵐ[dataLaw μ N]
      fun D => ∑ l, g l * (learnedSplit k D l - sstar l) := by
    filter_upwards [hexp] with D hD
    unfold lossMajorant
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hD l, Real.log_mul (mul_pos h.P_pos (h.q_pos l)).ne' (Real.exp_pos _).ne', Real.log_exp,
      h.g_eq l]
    ring
  exact ⟨(integrable_majorant h.cont h1 (h.le_N hk)).congr he,
    (integral_congr_ae he).symm.trans (mean_majorant h h1 hk)⟩
end loss

end SL

#print axioms SL.learned_risk
#print axioms SL.learned_loss
#print axioms SL.learned_loss_majorant
#print axioms SL.learned_loss_exponential
