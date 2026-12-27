import SingleLevel.TargetsPrice

/-! Appendix `app:targets`, Section `app:price`. Step 3 (interchange) of the proof of
Theorem `thm:price`. Step 4 and the theorem are in `TargetsPriceThm.lean`. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace SL.Targets
namespace Ctx

section pointwise
variable {Ω E : Type*} {P : Ctx Ω E}

lemma m_le {κ : ℝ} {x : Ω} {z : E} (hz : z ∈ P.Zb x) : P.m κ x ≤ P.lag κ x z := iInf₂_le z hz

/-- The gap is at least the improvement that any decision in `Z̄(x)` brings. -/
lemma le_gap {z₀ : Ω → E} {κ : ℝ} {x : Ω} {z : E} (hz : z ∈ P.Zb x) :
    ENNReal.ofReal (P.lag κ x (z₀ x) - P.lag κ x z) ≤ P.gap z₀ κ x := by
  rw [← EReal.real_coe_toENNReal, EReal.coe_sub]
  exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (m_le hz))

/-- The gap is zero exactly if `z₀(x)` minimizes `h_x + κ V_x` over `Z̄(x)`. -/
lemma gap_eq_zero_iff {z₀ : Ω → E} {κ : ℝ} {x : Ω} :
    P.gap z₀ κ x = 0 ↔ ∀ z ∈ P.Zb x, P.lag κ x (z₀ x) ≤ P.lag κ x z := by
  constructor
  · intro h z hz
    have := le_gap (z₀ := z₀) (κ := κ) hz
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  · intro h
    rw [gap, EReal.toENNReal_eq_zero_iff]
    have h1 : (P.lag κ x (z₀ x) : EReal) ≤ P.m κ x :=
      le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 (h z hz)
    exact EReal.sub_nonpos.2 h1

/-- Decisions that come close to the infimum, or below any level if the infimum is `-∞`. -/
lemma exists_near {z₀ : Ω → E} {κ : ℝ} {x : Ω} (h₀ : z₀ x ∈ P.Zb x) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ P.Zb x, P.lag κ x z ≤ P.lag κ x (z₀ x) - (min (P.gap z₀ κ x) N).toReal + δ := by
  by_contra hcon
  push Not at hcon
  set c : ℝ := (min (P.gap z₀ κ x) N).toReal with hc
  have h1 : ((P.lag κ x (z₀ x) - c + δ : ℝ) : EReal) ≤ P.m κ x :=
    le_iInf₂ fun z hz => EReal.coe_le_coe_iff.2 (hcon z hz).le
  have h2 : P.gap z₀ κ x ≤ ENNReal.ofReal (c - δ) := by
    rw [← EReal.real_coe_toENNReal]
    refine EReal.toENNReal_le_toENNReal ((EReal.sub_le_sub le_rfl h1).trans ?_)
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have h3 : ENNReal.ofReal c = min (P.gap z₀ κ x) N :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
  rcases (show 0 ≤ c from ENNReal.toReal_nonneg).eq_or_lt with h4 | h4
  · have := hcon _ h₀
    linarith
  · have h5 : ENNReal.ofReal (c - δ) < ENNReal.ofReal c :=
      (ENNReal.ofReal_lt_ofReal_iff h4).2 (by linarith)
    rw [h3] at h5
    exact absurd (h2.trans_lt h5) (not_lt.2 (min_le_left _ _))

end pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Ctx Ω (EuclideanSpace ℝ (Fin n))}
  {μ : Measure Ω}

/-- Sublevel sets of lower semicontinuous functions on a closed set are closed. -/
lemma isClosed_sublevel {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsClosed S) {f : E → ℝ}
    (hf : LowerSemicontinuousOn f S) (c : ℝ) : IsClosed {z | z ∈ S ∧ f z ≤ c} := by
  obtain ⟨v, hv, h⟩ := lowerSemicontinuousOn_iff_preimage_Iic.1 hf c
  have h1 : {z | z ∈ S ∧ f z ≤ c} = S ∩ f ⁻¹' Iic c := rfl
  rw [h1, h]; exact hS.inter hv

section
variable {z₀ : Ω → EuclideanSpace ℝ (Fin n)} (R : P.Regular μ z₀)
include R

lemma Regular.lag_meas (κ : ℝ) :
    Measurable fun p : Ω × EuclideanSpace ℝ (Fin n) => P.lag κ p.1 p.2 :=
  R.h_meas.add (R.V_meas.const_mul κ)

lemma Regular.graphb : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin n) | p.2 ∈ P.Zb p.1} :=
  R.graph.inter (measurableSet_le R.V_meas measurable_const)

/-- `m_κ` is measurable. This is the measurable projection theorem. -/
theorem Regular.m_meas [IsFiniteMeasure μ] (κ : ℝ) : Measurable (P.m κ) := by
  have := R.complete
  refine measurable_of_Iio fun c => ?_
  have h1 : P.m κ ⁻¹' Iio c = {x | ∃ z, (x, z) ∈ {p : Ω × EuclideanSpace ℝ (Fin n) |
      p.2 ∈ P.Zb p.1} ∩ {p | (P.lag κ p.1 p.2 : EReal) < c}} := by
    ext x
    simp only [mem_preimage, mem_Iio, m, iInf_lt_iff, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [h1]
  exact measurableSet_proj μ (R.graphb.inter
    (measurableSet_lt (measurable_coe_real_ereal.comp (R.lag_meas κ)) measurable_const))

lemma Regular.gap_meas [IsFiniteMeasure μ] (κ : ℝ) : Measurable (P.gap z₀ κ) := by
  have h1 : Measurable fun x => P.lag κ x (z₀ x) :=
    (R.lag_meas κ).comp (measurable_id.prodMk R.base.meas)
  exact ((measurable_coe_real_ereal.comp h1).sub (R.m_meas κ)).ereal_toENNReal

/-- **Step 3, the measurable choice** `z_δ` with `(h + κ V)(z_δ) ≤ c_δ`. -/
lemma Regular.exists_choice [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : Ω → EuclideanSpace ℝ (Fin n), Measurable z ∧ ∀ x, z x ∈ P.Zb x ∧
      P.lag κ x (z x) ≤ P.lag κ x (z₀ x) - (min (P.gap z₀ κ x) N).toReal + δ := by
  have := R.complete
  set c : Ω → ℝ := fun x => P.lag κ x (z₀ x) - (min (P.gap z₀ κ x) N).toReal + δ with hc
  have hcm : Measurable c := (((R.lag_meas κ).comp (measurable_id.prodMk R.base.meas)).sub
    (((R.gap_meas κ).min measurable_const).ennreal_toReal)).add measurable_const
  have hcl : ∀ x, IsClosed {z | (x, z) ∈ {p : Ω × EuclideanSpace ℝ (Fin n) | p.2 ∈ P.Zb p.1} ∩
      {p | P.lag κ p.1 p.2 ≤ c p.1}} := fun x => by
    have h1 := isClosed_sublevel (R.closed x) (R.V_lsc x) P.vbar
    have h2 : LowerSemicontinuousOn (P.lag κ x) (P.Z x) := by
      refine (R.h_lsc x).add ?_
      exact (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn (R.V_lsc x)
        fun a b hab => mul_le_mul_of_nonneg_left hab hκ
    have h3 := h1.inter (isClosed_sublevel (R.closed x) h2 (c x))
    convert h3 using 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, Zb]
    exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  obtain ⟨z, hz, h⟩ := exists_measurable_selection μ
    (R.graphb.inter (measurableSet_le (R.lag_meas κ) (hcm.comp measurable_fst))) hcl fun x => by
      obtain ⟨z, hz, h⟩ := exists_near (κ := κ) (R.base.mem x) N hδ
      exact ⟨z, hz, h⟩
  exact ⟨z, hz, fun x => h x⟩

/-- **Step 3, interchange, the hard direction.** If `a` is a lower bound for `E[h + κ V]` over the
finite policies, then `E gap(κ) ≤ E[h(z₀) + κ V(z₀)] - a`. -/
theorem Regular.lintegral_gap_le [IsProbabilityMeasure μ] {κ : ℝ} (hκ : 0 ≤ κ) {a : ℝ}
    (ha : ∀ z, P.FinPol μ z → a ≤ ∫ x, P.lag κ x (z x) ∂μ) :
    ∫⁻ x, P.gap z₀ κ x ∂μ ≤ ENNReal.ofReal (∫ x, P.lag κ x (z₀ x) ∂μ - a) := by
  classical
  set B : ℝ := ∫ x, P.lag κ x (z₀ x) ∂μ - a with hB
  have h1 : ∀ (N : ℕ) (δ : ℝ), 0 < δ →
      ∫⁻ x, min (P.gap z₀ κ x) N ∂μ ≤ ENNReal.ofReal (B + δ) := by
    intro N δ hδ
    obtain ⟨z, hz, h⟩ := R.exists_choice hκ N hδ
    set g : Ω → ℝ := fun x => (min (P.gap z₀ κ x) N).toReal with hg
    have hgm : Measurable g := ((R.gap_meas κ).min measurable_const).ennreal_toReal
    have hg0 : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
    have hgN : ∀ x, g x ≤ N := fun x => by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) (min_le_right (P.gap z₀ κ x) N)
      simpa using this
    have hgi : Integrable g μ := Integrable.of_bound hgm.aestronglyMeasurable N
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgN x)
    -- the truncation sets `A_M`
    let A : ℕ → Set Ω := fun M => {x | |P.h x (z x)| ≤ M ∧ |P.V x (z x)| ≤ M}
    have hhm : Measurable fun x => P.h x (z x) := R.h_meas.comp (measurable_id.prodMk hz)
    have hVm : Measurable fun x => P.V x (z x) := R.V_meas.comp (measurable_id.prodMk hz)
    have hA : ∀ M, MeasurableSet (A M) := fun M =>
      (measurableSet_le hhm.abs measurable_const).inter (measurableSet_le hVm.abs measurable_const)
    have hAm : Monotone A := fun M M' hM x hx =>
      ⟨hx.1.trans (by exact_mod_cast hM), hx.2.trans (by exact_mod_cast hM)⟩
    have hAu : ⋃ M, A M = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨M, hM⟩ := exists_nat_ge (max |P.h x (z x)| |P.V x (z x)|)
      exact ⟨M, (le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩
    have h2 : ∀ M, ∫ x in A M, g x ∂μ ≤ B + δ := by
      intro M
      have hpol : P.FinPol μ ((A M).piecewise z z₀) := by
        have key : ∀ F : Ω → EuclideanSpace ℝ (Fin n) → ℝ, Measurable (fun x => F x (z x)) →
            Integrable (fun x => F x (z₀ x)) μ → (∀ x ∈ A M, |F x (z x)| ≤ M) →
            Integrable (fun x => F x ((A M).piecewise z z₀ x)) μ := by
          intro F hF h₀ hb
          have h3 : (fun x => F x ((A M).piecewise z z₀ x)) = fun x =>
              (A M).indicator (fun x => F x (z x)) x + (A M)ᶜ.indicator (fun x => F x (z₀ x)) x := by
            ext x
            by_cases hx : x ∈ A M <;> simp [hx]
          rw [h3]
          refine Integrable.add ?_ (h₀.indicator (hA M).compl)
          have hb' : ∀ x, ‖(A M).indicator (fun x => F x (z x)) x‖ ≤ M := fun x => by
            by_cases hx : x ∈ A M
            · rw [indicator_of_mem hx]; exact hb x hx
            · rw [indicator_of_notMem hx]; simp
          exact Integrable.of_bound (hF.indicator (hA M)).aestronglyMeasurable M
            (Eventually.of_forall hb')
        refine ⟨hz.piecewise (hA M) R.base.meas, fun x => ?_,
          key P.h hhm R.base.int_h fun x hx => hx.1, key P.V hVm R.base.int_V fun x hx => hx.2⟩
        by_cases hx : x ∈ A M
        · simpa [hx] using (h x).1
        · simpa [hx] using R.base.mem x
      have h3 := ha _ hpol
      have h4 : ∫ x, P.lag κ x ((A M).piecewise z z₀ x) ∂μ ≤
          ∫ x, (P.lag κ x (z₀ x) - (A M).indicator g x + δ) ∂μ := by
        refine integral_mono (hpol.int_lag κ)
          (((R.base.int_lag κ).sub (hgi.indicator (hA M))).add (integrable_const δ)) fun x => ?_
        by_cases hx : x ∈ A M
        · simp only [piecewise_eq_of_mem _ _ _ hx, indicator_of_mem hx]; exact (h x).2
        · simp only [piecewise_eq_of_notMem _ _ _ hx, indicator_of_notMem hx]; linarith
      have i1 : Integrable (fun x => P.lag κ x (z₀ x) - (A M).indicator g x) μ :=
        (R.base.int_lag κ).sub (hgi.indicator (hA M))
      rw [integral_add i1 (integrable_const δ),
        integral_sub (R.base.int_lag κ) (hgi.indicator (hA M)), integral_indicator (hA M)] at h4
      simp only [integral_const, probReal_univ, one_smul] at h4
      linarith
    have h5 : Tendsto (fun M => ∫ x in A M, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
      have := tendsto_setIntegral_of_monotone hA hAm (by rw [hAu]; exact hgi.integrableOn)
      rwa [hAu, setIntegral_univ] at this
    have h6 : ∫ x, g x ∂μ ≤ B + δ := le_of_tendsto' h5 h2
    calc ∫⁻ x, min (P.gap z₀ κ x) N ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
          refine lintegral_congr fun x => (ENNReal.ofReal_toReal ?_).symm
          exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _)
      _ = ENNReal.ofReal (∫ x, g x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h6
  have h2 : ∀ N : ℕ, ∫⁻ x, min (P.gap z₀ κ x) N ∂μ ≤ ENNReal.ofReal B := by
    intro N
    have h3 : Tendsto (fun k : ℕ => ENNReal.ofReal (B + 1 / ((k : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (B + 0))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [add_zero] at h3
    exact ge_of_tendsto' h3 fun k => h1 N _ (by positivity)
  have h3 : ∀ x, P.gap z₀ κ x = ⨆ N : ℕ, min (P.gap z₀ κ x) N := by
    intro x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [lintegral_congr h3, lintegral_iSup (fun N => (R.gap_meas κ).min measurable_const)
    fun N N' h x => min_le_min_left _ (by exact_mod_cast h)]
  exact iSup_le h2

end

end Ctx
end SL.Targets
