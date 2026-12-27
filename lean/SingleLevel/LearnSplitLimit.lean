import SingleLevel.LearnSplitRate
import SingleLevel.LearnSplitClt

/-! The limit law of the loss of the price split, part (a) of
`research_group/learnmult_theorem/theorem.tex`, for every choice of price splits in one neighborhood. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Random vectors that are only almost everywhere measurable can be replaced by measurable ones. -/
lemma IsSample.exists_measurable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure (V m)}
    {v : ℕ → Ω → V m} {Pr : Measure Ω} (hv : IsSample μ v Pr) :
    ∃ v' : ℕ → Ω → V m, Sample Pr μ v' ∧ ∀ᵐ ω ∂Pr, (fun i => v i ω) = fun i => v' i ω := by
  let v' : ℕ → Ω → V m := fun i => (hv.law i).aemeasurable.mk (v i)
  have h1 : ∀ i, v i =ᵐ[Pr] v' i := fun i => (hv.law i).aemeasurable.ae_eq_mk
  refine ⟨v', ⟨fun i => (hv.law i).aemeasurable.measurable_mk, fun i => ?_, hv.indep.congr h1⟩, ?_⟩
  · rw [← Measure.map_congr (h1 i)]; exact (hv.law i).map_eq
  · filter_upwards [ae_all_iff.2 h1] with ω hω
    exact funext hω

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `y ↦ 𝒜_B⁻¹ Bᵀ y` as a linear map. -/
noncomputable def leadL (S : Setup n m J L d) : (L → ℝ) →ₗ[ℝ] V d where
  toFun := S.lead
  map_add' a b := by rw [lead, Matrix.mulVec_add, Matrix.mulVec_add]; rfl
  map_smul' c a := by rw [lead, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

lemma leadL_apply (y : L → ℝ) : S.leadL y = S.lead y := rfl

lemma Assumption1.lead_g (h : S.Assumption1) : S.lead S.g = 0 := by
  rw [lead, h.Bg, Matrix.mulVec_zero]; rfl

omit [Fintype L] [DecidableEq L] in
lemma ind_eq (l : L) (x : V m) :
    S.ind l x = (S.failSet l S.s₀).indicator (1 : (V m) → ℝ) x := by
  classical
  rw [Set.indicator_apply]; rfl

omit [Fintype L] in
lemma measurable_psi (l : L) : Measurable fun x => S.psi x l := by
  simp only [psi, ind_eq]
  exact (measurable_ind (measurableSet_failSet l _)).const_mul _

omit [Fintype L] in
lemma memLp_psi [IsFiniteMeasure S.μ] (l : L) : MemLp (fun x => S.psi x l) 2 S.μ := by
  simp only [psi, ind_eq]
  exact (memLp_ind (measurableSet_failSet l _)).const_mul _

/-- `E ψ = g`. -/
lemma Law.mean_psi (hS : S.Law) (h : S.Assumption1) (l : L) : ∫ x, S.psi x l ∂S.μ = S.g l := by
  have := hS.prob
  have h1 := (hS.p_pos h l).ne'
  simp only [psi, ind_eq]
  rw [integral_const_mul, integral_indicator_one (measurableSet_failSet l _),
    hS.real_failSet (h.spread₀ l)]
  change S.g l / S.p l * S.p l = _
  field_simp

/-- The leading term of equation (6) is a normalized sum. -/
lemma Assumption1.xlin_E (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) (x : ℕ → V m) (N : ℕ) :
    WithLp.toLp 2 (S.xlin (√(N : ℝ) • S.E x N S.s₀)) =
      (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psi (x i)) := by
  have h1 : (fun l => S.g l / S.p l * (√(N : ℝ) • S.E x N S.s₀) l) =
      (√(N : ℝ))⁻¹ • (∑ i ∈ Finset.range N, S.psi (x i)) - √(N : ℝ) • S.g := by
    funext l
    have h2 := (hp l).ne'
    have h3 : S.T (S.s₀ l) = S.p l := rfl
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, E, empTail_eq, h3, psi,
      ind_eq, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp [h0]
    · have h4 : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 h0)
      have h5 : (N : ℝ) = √(N : ℝ) * √(N : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      set q := √(N : ℝ)
      rw [h5]
      field_simp
  have h2 : WithLp.toLp 2 (S.xlin (√(N : ℝ) • S.E x N S.s₀)) =
      S.lead (fun l => S.g l / S.p l * (√(N : ℝ) • S.E x N S.s₀) l) := rfl
  rw [h2, h1, ← leadL_apply, map_sub, map_smul, map_smul, map_sum, leadL_apply, h.lead_g, smul_zero,
    sub_zero]
  rfl

lemma Q_eq_half (e : L → ℝ) : S.Q e = S.half (WithLp.toLp 2 (S.xlin e)) := rfl

lemma continuous_half : Continuous S.half := by
  have : S.half = fun x : V d => 1 / 2 * ∑ i, x i * ∑ j, S.restr S.H i j * x j := rfl
  rw [this]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- `IsPriceSplit` does not see changes of the data on null sets. -/
lemma IsPriceSplit.congr {w : L → ℝ} {ρ : ℕ → ℝ} {𝒩 : Set (L → ℝ)} {ŝ : ℕ → Ω → L → ℝ}
    {v' : ℕ → Ω → V m} (hvv : ∀ᵐ ω ∂Pr, (fun i => v i ω) = fun i => v' i ω)
    (h : S.IsPriceSplit w ρ 𝒩 v Pr ŝ) : S.IsPriceSplit w ρ 𝒩 v' Pr ŝ := by
  refine Tendsto.congr (fun N => measure_congr ?_) h
  filter_upwards [hvv] with ω hω
  rw [hω]

lemma IsPriceSplit.mono {w : L → ℝ} {ρ : ℕ → ℝ} {𝒩 𝒩' : Set (L → ℝ)} {ŝ : ℕ → Ω → L → ℝ}
    (h𝒩 : 𝒩 ⊆ 𝒩') (h : S.IsPriceSplit w ρ 𝒩 v Pr ŝ) : S.IsPriceSplit w ρ 𝒩' v Pr ŝ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun _ =>
    measure_mono fun _ hω hc => hω ⟨h𝒩 hc.mem, hc.size, hc.eq⟩

/-- **Expansion of the loss for every choice of price splits, in probability.** The loss times `N` differs
from `½ x̂ᵀ ℋ_B x̂`, where `x̂ = N^{-1/2} ∑_i 𝒜_B⁻¹ Bᵀ ψ(u^i)`, by a term that tends to zero in
probability, and `√N (ŝ - s⋆) - B x̂` tends to zero in probability, which is equation (6). The price splits
need not be measurable. -/
theorem Assumption1.price_split_expansion [Nonempty L] (h : S.Assumption1) (hS : S.Law)
    (hv : IsSample S.μ v Pr) :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
      S.IsPriceSplit S.haz ρ 𝒰 v Pr ŝ →
      TendstoInMeasure Pr (fun (N : ℕ) ω => N * (S.cost (ŝ N ω) - S.cost S.s₀) -
        S.half ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psi (v i ω)))) atTop (fun _ => 0) ∧
      TendstoInMeasure Pr (fun (N : ℕ) ω => √(N : ℝ) • (ŝ N ω - S.s₀) - S.B *ᵥ
        ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psi (v i ω))).ofLp) atTop (fun _ => 0) := by
  have := hS.prob
  have : IsProbabilityMeasure Pr := (hv.law 0).isProbabilityMeasure
  have hp := hS.p_pos h
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨𝒰, h𝒰, hcore⟩ := h.split_core hS hv'
  refine ⟨𝒰, h𝒰, fun ρ hρ ŝ hŝ => ?_⟩
  have hc := hcore ρ hρ ŝ (hŝ.congr hvv)
  constructor <;> rw [tendstoInMeasure_iff_norm] <;> intro ε hε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc (ε / 2) (half_pos hε))
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine measure_mono_ae ?_
    filter_upwards [hvv] with ω hω hbig hno
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := hno.1
    have h2 : S.half ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psi (v i ω))) =
        N * S.Q (S.E (fun i => v' i ω) N S.s₀) := by
      rw [← h.xlin_E hp (fun i => v i ω) N, ← Q_eq_half, Q_smul, Real.sq_sqrt hN'.le, hω]
    have hbig : ε ≤ ‖_ - (0 : ℝ)‖ := hbig
    rw [h2, sub_zero, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hN'] at hbig
    have h3 : (N : ℝ) * (ε / 2 * (√(N : ℝ))⁻¹ ^ 2) = ε / 2 := by
      rw [inv_pow, Real.sq_sqrt hN'.le]; field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hN'.le
    linarith
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hc (ε / 2) (half_pos hε))
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine measure_mono_ae ?_
    filter_upwards [hvv] with ω hω hbig hno
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hN'
    have h1 := hno.2
    have h2 : S.B *ᵥ ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psi (v i ω))).ofLp =
        √(N : ℝ) • S.B *ᵥ S.xlin (S.E (fun i => v' i ω) N S.s₀) := by
      rw [← h.xlin_E hp (fun i => v i ω) N, hω, xlin_smul, Matrix.mulVec_smul]
    have hbig : ε ≤ ‖_ - (0 : L → ℝ)‖ := hbig
    rw [h2, sub_zero, ← smul_sub, norm_smul, Real.norm_of_nonneg hq.le] at hbig
    have h3 : √(N : ℝ) * (ε / 2 * (√(N : ℝ))⁻¹) = ε / 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hq.le
    linarith

/-- **Theorem 1(a) of the note, the limit law.** There is a neighborhood `𝒰` of `s⋆` such that for every
sequence `ρ_N → 0` and every choice `ŝ_N` of price splits in `𝒰` with the hazards `ω = λ`,
`N [C(ŝ_N) - C(s⋆)] ⇒ ½ Xᵀ ℋ_B X` with `X ~ N(0, 𝒜_B⁻¹ Γ_B 𝒜_B⁻¹)`. Nothing is assumed beyond Assumption 1,
the elliptical law of the data and at least one constraint. The random variables `C(ŝ_N)` must be
measurable, because convergence in law is defined for random variables. -/
theorem Assumption1.price_split_limit [Nonempty L] (h : S.Assumption1) (hS : S.Law)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
      S.IsPriceSplit S.haz ρ 𝒰 v Pr ŝ → (∀ N, AEMeasurable (fun ω => S.cost (ŝ N ω)) Pr) →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']
        {X : Ω' → V d}, HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr' →
      TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
        (fun ω => S.half (X ω)) (fun _ => Pr) Pr' := by
  have := hS.prob
  obtain ⟨𝒰, h𝒰, hexp⟩ := h.price_split_expansion hS hv
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  refine ⟨𝒰, h𝒰, fun ρ hρ ŝ hŝ hmeas Ω' _ Pr' _ X hX => ?_⟩
  have h1 := h.clt hv' (φ := S.psi) (measurable_psi (S := S)) (memLp_psi (S := S)) (hS.mean_psi h) hX
  have h2 := h1.continuous_comp (continuous_half (S := S))
  have h3 : TendstoInDistribution (fun (N : ℕ) ω => S.half ((√(N : ℝ))⁻¹ •
      ∑ i ∈ Finset.range N, S.lead (S.psi (v i ω)))) atTop (fun ω => S.half (X ω))
      (fun _ => Pr) Pr' := by
    refine h2.congr (fun N => ?_) (ae_eq_refl _)
    filter_upwards [hvv] with ω hω
    have : ∀ i, v i ω = v' i ω := fun i => congrFun hω i
    simp only [Function.comp, this]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h3 (hexp ρ hρ ŝ hŝ).1 fun N => ?_
  exact ((hmeas N).sub_const _).const_mul _

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.price_split_expansion
#print axioms SL.Learn.Setup.Assumption1.price_split_limit
