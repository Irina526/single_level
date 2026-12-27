import Mathlib

/-! The exact (non-asymptotic) parts of the upper bound in research_group/step4_contexts/theorem.md:
identities (4.3), (4.4), and the exact risk of the unsplit rule (Theorem 2b(i)). -/

open MeasureTheory Finset

namespace SL

section identities
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- **(4.3).** `Q` weighs (context, limit) pairs by price. The best rule `s` has risk density `q`
in units of the target. A rule with `S - s = log ghat + V + t` (`V` the error of the shape, `ghat`
the estimated level) has total risk `exp (-t) / (1 + ξ)` in units of the target, with
`1 + ξ = ghat / g`, `g = E_Q exp(-V)`. -/
theorem risk_identity {S s V : Ω → ℝ} {ghat t : ℝ} (hg : 0 < ghat)
    (hS : ∀ ω, S ω - s ω = Real.log ghat + V ω + t) :
    ∫ ω, Real.exp (s ω - S ω) ∂Q = Real.exp (-t) / (ghat / ∫ ω, Real.exp (-V ω) ∂Q) := by
  have h : ∀ ω, Real.exp (s ω - S ω) = Real.exp (-t) / ghat * Real.exp (-V ω) := fun ω => by
    have h1 : s ω - S ω = -t - Real.log ghat + -V ω := by linarith [hS ω]
    rw [h1, Real.exp_add, Real.exp_sub, Real.exp_log hg]
  simp only [h]
  rw [integral_const_mul, div_div_eq_mul_div, div_mul_eq_mul_div]

/-- **(4.4).** The same rule costs `log (1 + ξ) + log g + t` more than the best rule, in units of `W`,
if the shape error has mean zero under `Q`. -/
theorem cost_identity {S s V : Ω → ℝ} {ghat t : ℝ} (hg : 0 < ghat) (hV : Integrable V Q)
    (hV0 : ∫ ω, V ω ∂Q = 0) (hexp : Integrable (fun ω => Real.exp (-V ω)) Q)
    (hS : ∀ ω, S ω - s ω = Real.log ghat + V ω + t) :
    ∫ ω, (S ω - s ω) ∂Q = Real.log (ghat / ∫ ω, Real.exp (-V ω) ∂Q) +
      Real.log (∫ ω, Real.exp (-V ω) ∂Q) + t := by
  have hgpos : 0 < ∫ ω, Real.exp (-V ω) ∂Q := integral_exp_pos hexp
  simp only [hS]
  have e : (fun ω => Real.log ghat + V ω + t) = fun ω => (Real.log ghat + t) + V ω := by
    funext ω; ring
  rw [e, integral_add (integrable_const _) hV, hV0, integral_const, probReal_univ, one_smul,
    Real.log_div hg.ne' hgpos.ne']
  ring

/-- The part of the cost that comes from a wrong shape is never negative. -/
theorem shape_loss_nonneg {V : Ω → ℝ} (hV : Integrable V Q) (hV0 : ∫ ω, V ω ∂Q = 0)
    (hexp : Integrable (fun ω => Real.exp (-V ω)) Q) :
    0 ≤ Real.log (∫ ω, Real.exp (-V ω) ∂Q) := by
  refine Real.log_nonneg ?_
  have h : ∫ ω, (1 - V ω) ∂Q ≤ ∫ ω, Real.exp (-V ω) ∂Q :=
    integral_mono ((integrable_const 1).sub hV) hexp fun ω => by
      have := Real.add_one_le_exp (-V ω)
      simp only; linarith
  rwa [integral_sub (integrable_const _) hV, hV0, integral_const, probReal_univ, one_smul,
    sub_zero] at h
end identities

section exact
variable {Row : Type*} [MeasurableSpace Row] {N : ℕ}

/-- Permutation of the rows of a data set. -/
def permute (σ : Equiv.Perm (Fin N)) (D : Fin N → Row) : Fin N → Row := fun i => D (σ i)

/-- **Theorem 2b(i), exchangeability step.** The law of the `N = n + 1` rows does not change when rows
are exchanged (for example independent copies). `a` are dual variables that treat all rows alike
and whose sum is `ε N` (first component of the dual constraint). Then every row, also the new one,
has mean dual variable exactly `ε`. Nothing is assumed about tails or features. -/
theorem mean_dual_eq {μ : Measure (Fin N → Row)} [IsProbabilityMeasure μ]
    (hμ : ∀ σ, MeasurePreserving (permute σ) μ μ) {a : (Fin N → Row) → Fin N → ℝ}
    (ha : ∀ i, Measurable fun D => a D i) (hab : ∀ D i, a D i ∈ Set.Icc (0 : ℝ) 1)
    (hsym : ∀ σ, ∀ᵐ D ∂μ, ∀ i, a (permute σ D) i = a D (σ i)) {ε : ℝ}
    (hsum : ∀ᵐ D ∂μ, ∑ i, a D i = ε * N) (j : Fin N) : ∫ D, a D j ∂μ = ε := by
  have hint : ∀ i, Integrable (fun D => a D i) μ := fun i =>
    Integrable.of_bound (ha i).aestronglyMeasurable 1
      (ae_of_all _ fun D => by rw [Real.norm_eq_abs, abs_of_nonneg (hab D i).1]; exact (hab D i).2)
  have heq : ∀ i, ∫ D, a D i ∂μ = ∫ D, a D j ∂μ := fun i => by
    have hmap := (hμ (Equiv.swap i j)).map_eq
    have h1 : ∫ D, a D j ∂μ = ∫ D, a (permute (Equiv.swap i j) D) j ∂μ := by
      conv_lhs => rw [← hmap]
      exact integral_map (hμ _).measurable.aemeasurable (ha j).aestronglyMeasurable
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hsym (Equiv.swap i j)] with D hD
    rw [hD j, Equiv.swap_apply_right]
  have h2 : ∑ i, ∫ D, a D i ∂μ = ε * N := by
    rw [← integral_finsetSum _ fun i _ => hint i, integral_congr_ae hsum, integral_const,
      probReal_univ, one_smul]
  simp only [heq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hN : (N : ℝ) ≠ 0 := by
    have := j.pos; positivity
  field_simp at h2
  linarith

/-- **Theorem 2b(i), randomization step.** With a uniform cutoff independent of the data, the
probability that the dual variable of the new row exceeds the cutoff is its mean. -/
theorem uniform_cutoff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → ℝ} (ha : Measurable a) (hab : ∀ ω, a ω ∈ Set.Icc (0 : ℝ) 1) :
    (μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) {p | p.2 < a p.1} =
      ENNReal.ofReal (∫ ω, a ω ∂μ) := by
  have hm : MeasurableSet {p : Ω × ℝ | p.2 < a p.1} :=
    measurableSet_lt measurable_snd (ha.comp measurable_fst)
  rw [Measure.prod_apply hm, ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr fun ω => ?_
    have : Prod.mk ω ⁻¹' {p : Ω × ℝ | p.2 < a p.1} = Set.Iio (a ω) := rfl
    rw [this, Measure.restrict_apply measurableSet_Iio]
    have h2 : Set.Iio (a ω) ∩ Set.Icc 0 1 = Set.Ico 0 (a ω) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans (hab ω).2⟩
    rw [h2, Real.volume_Ico, sub_zero]
  · exact Integrable.of_bound ha.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hab ω).1]; exact (hab ω).2)
  · exact ae_of_all _ fun ω => (hab ω).1
end exact

end SL

#print axioms SL.risk_identity
#print axioms SL.cost_identity
#print axioms SL.mean_dual_eq
#print axioms SL.uniform_cutoff
