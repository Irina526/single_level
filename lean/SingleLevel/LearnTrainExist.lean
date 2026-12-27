import SingleLevel.LearnTrainMain
import SingleLevel.LearnTrainSel
import SingleLevel.LearnSplitExist

/-! Theorem 1(b) of the note, the limit law for every choice of trained sets, and existence. -/

section

/-! The limit law of trained sets, part (b) of Theorem 1 of
`research_group/learnmult_theorem/theorem.tex`, for every choice of trained sets in a small ball. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

lemma IsTrained.congr {w : L → ℝ} {ρ : ℕ → ℝ} {𝒩 : Set (L → ℝ)} {ŝ : ℕ → Ω → L → ℝ}
    {v' : ℕ → Ω → V m} (hvv : ∀ᵐ ω ∂Pr, (fun i => v i ω) = fun i => v' i ω)
    (h : S.IsTrained w ρ 𝒩 v Pr ŝ) : S.IsTrained w ρ 𝒩 v' Pr ŝ := by
  refine Tendsto.congr (fun N => measure_congr ?_) h
  filter_upwards [hvv] with ω hω
  rw [hω]

/-- `√N` times the leading term is the normalized sum of `𝒜_B⁻¹ Bᵀ ψ^tr`. -/
lemma lead_sv (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (v : ℕ → Ω → V m) {N : ℕ}
    (hN : 0 < N) (ω : Ω) :
    (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psiTr (v i ω)) = √(N : ℝ) • S.lead (S.sv v N ω) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have h1 : S.sv v N ω = (N : ℝ)⁻¹ • (∑ i ∈ Finset.range N, S.psiTr (v i ω)) - S.g := by
    funext l
    simp only [sv, cen, emp, mean_psiTr h hS hM l, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [h1, ← leadL_apply, map_sub, map_smul, map_sum, leadL_apply S.g, h.lead_g, sub_zero, smul_smul]
  congr 1
  field_simp
  rw [Real.sq_sqrt hN'.le]

lemma half_smul (c : ℝ) (x : V d) : S.half (c • x) = c ^ 2 * S.half x := by
  simp only [half, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- **Expansion of the loss of trained sets, in probability.** There is `r₀ > 0` such that for every
closed ball `𝒩` around `s⋆` of radius at most `r₀`, every sequence `ρ_N → 0` and every choice `ŝ_N` of
trained sets in `𝒩` with the hazards as weights, `N [C(ŝ) - C(s⋆)] - ½ x̂ᵀ ℋ_B x̂ → 0` and
`√N (ŝ - s⋆) - B x̂ → 0` in probability, where `x̂ = N^{-1/2} ∑_i 𝒜_B⁻¹ Bᵀ ψ^tr(u^i)`. The trained sets need
not be measurable. -/
theorem Assumption1.trained_expansion [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ → ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
      S.IsTrained S.haz ρ (Metric.closedBall S.s₀ r) v Pr ŝ →
      TendstoInMeasure Pr (fun (N : ℕ) ω => N * (S.cost (ŝ N ω) - S.cost S.s₀) -
        S.half ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psiTr (v i ω)))) atTop (fun _ => 0) ∧
      TendstoInMeasure Pr (fun (N : ℕ) ω => √(N : ℝ) • (ŝ N ω - S.s₀) - S.B *ᵥ
        ((√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psiTr (v i ω))).ofLp) atTop (fun _ => 0) := by
  have := hS.prob
  have : IsProbabilityMeasure Pr := (hv.law 0).isProbabilityMeasure
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨r₀, hr₀, hcore⟩ := trained_core h hS hM hv'
  refine ⟨r₀, hr₀, fun r hr hrr ρ hρ ŝ hŝ => ?_⟩
  have hE : ∀ θ > 0, ∀ p > 0, Ev Pr p fun N ω =>
      ‖(ŝ N ω - S.s₀) - S.bb v' N ω‖ ≤ θ / √N ∧
        |S.cost (ŝ N ω) - S.cost S.s₀ - S.half (S.lead (S.sv v' N ω))| ≤ θ / N := fun θ hθ p hp => by
    have h1 := ev_of_tendsto (tendsto_iff_real.1 (hŝ.congr hvv)) (half_pos hp)
    have h2 := hcore r hr hrr ρ hρ θ hθ (p / 2) (half_pos hp)
    exact (h1.and h2).mono (by linarith) (Eventually.of_forall fun N ω hω => hω.2 _ hω.1)
  have hsum : ∀ (N : ℕ) ω, (fun i => v i ω) = (fun i => v' i ω) → 0 < N →
      (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, S.lead (S.psiTr (v i ω)) =
        √(N : ℝ) • S.lead (S.sv v' N ω) := fun N ω hω hN => by
    rw [← lead_sv h hS hM v' hN ω]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [congrFun hω i]
  constructor
  · refine tendstoInMeasure_congr_ae hvv (f' := fun (N : ℕ) ω => N * (S.cost (ŝ N ω) - S.cost S.s₀ -
      S.half (S.lead (S.sv v' N ω)))) (fun N ω hω hN => ?_) (tendstoInMeasure_of_ev fun ε hε p hp => ?_)
    · rw [hsum N ω hω hN, half_smul, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    · refine (hE (ε / 2) (half_pos hε) p hp).mono le_rfl ?_
      filter_upwards [eventually_gt_atTop 0] with N hN ω hω
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hN']
      have h1 := mul_le_mul_of_nonneg_left hω.2 hN'.le
      have h2 : (N : ℝ) * (ε / 2 / N) = ε / 2 := by field_simp
      linarith
  · refine tendstoInMeasure_congr_ae hvv (f' := fun (N : ℕ) ω => √(N : ℝ) • ((ŝ N ω - S.s₀) - S.bb v' N ω))
      (fun N ω hω hN => ?_) (tendstoInMeasure_of_ev fun ε hε p hp => ?_)
    · rw [hsum N ω hω hN, smul_sub _ _ (S.bb v' N ω), bb, WithLp.ofLp_smul, Matrix.mulVec_smul]
    · refine (hE (ε / 2) (half_pos hε) p hp).mono le_rfl ?_
      filter_upwards [eventually_gt_atTop 0] with N hN ω hω
      have hq : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
      rw [norm_smul, Real.norm_of_nonneg hq.le]
      have h1 := mul_le_mul_of_nonneg_left hω.1 hq.le
      have h2 : √(N : ℝ) * (ε / 2 / √N) = ε / 2 := by field_simp
      linarith

/-- **Theorem 1(b) of the note, the limit law.** There is `r₀ > 0` such that for every closed ball `𝒩`
around `s⋆` of radius at most `r₀`, every sequence `ρ_N → 0` and every choice `ŝ_N` of trained sets in `𝒩`
with the hazards as weights, `N [C(ŝ_N) - C(s⋆)] ⇒ ½ Xᵀ ℋ_B X` with `X ~ N(0, 𝒜_B⁻¹ Γ^tr_B 𝒜_B⁻¹)`.
Assumed are Assumption 1, the elliptical law of the data with second moments, and at least one
constraint. The bounds in (D) are proved, not assumed. The random variables `C(ŝ_N)` must be measurable,
because convergence in law is defined for random variables. -/
theorem Assumption1.trained_limit [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ → ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
      S.IsTrained S.haz ρ (Metric.closedBall S.s₀ r) v Pr ŝ →
      (∀ N, AEMeasurable (fun ω => S.cost (ŝ N ω)) Pr) →
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']
        {X : Ω' → V d}, HasLaw X (multivariateGaussian 0 (S.covX S.GamTr)) Pr' →
      TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
        (fun ω => S.half (X ω)) (fun _ => Pr) Pr' := by
  have := hS.prob
  obtain ⟨r₀, hr₀, hexp⟩ := h.trained_expansion hS hM hv
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  refine ⟨r₀, hr₀, fun r hr hrr ρ hρ ŝ hŝ hmeas Ω' _ Pr' _ X hX => ?_⟩
  have h1 := h.clt hv' (φ := S.psiTr) (measurable_psiTr h) (memLp_psiTr h hS hM)
    (mean_psiTr h hS hM) hX
  have h2 := h1.continuous_comp (continuous_half (S := S))
  have h3 : TendstoInDistribution (fun (N : ℕ) ω => S.half ((√(N : ℝ))⁻¹ •
      ∑ i ∈ Finset.range N, S.lead (S.psiTr (v i ω)))) atTop (fun ω => S.half (X ω))
      (fun _ => Pr) Pr' := by
    refine h2.congr (fun N => ?_) (ae_eq_refl _)
    filter_upwards [hvv] with ω hω
    have : ∀ i, v i ω = v' i ω := fun i => congrFun hω i
    simp only [Function.comp, this]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h3 (hexp r hr hrr ρ hρ ŝ hŝ).1 fun N => ?_
  exact ((hmeas N).sub_const _).const_mul _

end Setup
end Learn
end SL

end

section

/-! Existence of trained sets, part (b) of Theorem 1 of `research_group/learnmult_theorem/theorem.tex`. The
trained set is the cheapest vector in the ball with `Ĥ(s) ≤ c_N`, with the budget `c_N` of the note. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- `c_N - Ĥ(s⋆)` for the budget `c_N` of the note. -/
noncomputable def lvl [Nonempty L] (h : S.Assumption1) (v : ℕ → Ω → V m) (N : ℕ) (ω : Ω) : ℝ :=
  ((cfg h).Phi (S.zet v N ω) (S.bb v N ω) - S.half (S.lead (S.sv v N ω))) / S.κ

lemma measurable_sv (h : S.Assumption1) (hv : ∀ i, Measurable (v i)) (N : ℕ) : Measurable (S.sv v N) :=
  measurable_pi_iff.2 fun l => ((Finset.measurable_sum _ fun i _ =>
    (measurable_psiTr h l).comp (hv i)).div_const _).sub_const _

lemma measurable_lvl [Nonempty L] (h : S.Assumption1) (hv : ∀ i, Measurable (v i)) (N : ℕ) :
    Measurable (lvl h v N) := by
  let Λ : (L → ℝ) →L[ℝ] (L → ℝ) := LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin S.B) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ S.leadL)
  have h0 : Continuous S.leadL := S.leadL.continuous_of_finiteDimensional
  have h1 : Continuous fun y : L → ℝ => (1 / 2 * S.AL (Λ y) (Λ y) +
      S.κ * (-S.κ⁻¹ * (Λ y ⬝ᵥ y)) - S.half (S.leadL y)) / S.κ := by
    have h2 := (continuous_half (S := S)).comp h0
    have h3 : Continuous fun y : L → ℝ => S.AL (Λ y) (Λ y) := by fun_prop
    have h4 : Continuous fun y : L → ℝ => Λ y ⬝ᵥ y := by
      simp only [dotProduct]; fun_prop
    exact (((continuous_const.mul h3).add (continuous_const.mul (continuous_const.mul h4))).sub
      h2).div_const _
  have h2 : lvl h v N = (fun y : L → ℝ => (1 / 2 * S.AL (Λ y) (Λ y) +
      S.κ * (-S.κ⁻¹ * (Λ y ⬝ᵥ y)) - S.half (S.leadL y)) / S.κ) ∘ S.sv v N := by
    funext ω
    simp only [lvl, Cfg.Phi, zet_apply, Function.comp]
    rfl
  rw [h2]
  exact h1.measurable.comp (measurable_sv h hv N)

lemma lvl_le [Nonempty L] (h : S.Assumption1) {Q : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ}
    (hQ : ∀ x, x ⬝ᵥ S.H *ᵥ x = Q x x) {N : ℕ} {ω : Ω} {r₀ : ℝ} (h1 : ‖S.zet v N ω‖ ≤ r₀)
    (h2 : ‖S.bb v N ω‖ ≤ r₀) : |lvl h v N ω| ≤ (‖S.AL‖ + S.κ + ‖Q‖) / S.κ * r₀ ^ 2 := by
  have hκ := h.κ_pos
  have hr : 0 ≤ r₀ := (norm_nonneg _).trans h1
  have h3 : |S.AL (S.bb v N ω) (S.bb v N ω)| ≤ ‖S.AL‖ * r₀ * r₀ :=
    ((cfg h).A_le _ _).trans (by change ‖S.AL‖ * _ * _ ≤ _; gcongr)
  have h4 : |Q (S.bb v N ω) (S.bb v N ω)| ≤ ‖Q‖ * r₀ * r₀ := by
    have : |Q (S.bb v N ω) (S.bb v N ω)| ≤ ‖Q‖ * ‖S.bb v N ω‖ * ‖S.bb v N ω‖ := by
      simpa [Real.norm_eq_abs] using Q.le_opNorm₂ (S.bb v N ω) (S.bb v N ω)
    exact this.trans (by gcongr)
  have h5 : |S.zet v N ω (S.bb v N ω)| ≤ r₀ * r₀ :=
    ((S.zet v N ω).le_opNorm _).trans (by gcongr)
  have e : (cfg h).Phi (S.zet v N ω) (S.bb v N ω) - S.half (S.lead (S.sv v N ω)) =
      1 / 2 * S.AL (S.bb v N ω) (S.bb v N ω) + S.κ * S.zet v N ω (S.bb v N ω) -
        1 / 2 * Q (S.bb v N ω) (S.bb v N ω) := by
    rw [← quad_bb, hQ]; rfl
  rw [lvl, e, abs_div, abs_of_pos hκ, show (‖S.AL‖ + S.κ + ‖Q‖) / S.κ * r₀ ^ 2 =
    (‖S.AL‖ + S.κ + ‖Q‖) * r₀ ^ 2 / S.κ by ring]
  refine div_le_div_of_nonneg_right ?_ hκ.le
  have n1 : 0 ≤ ‖S.AL‖ * r₀ * r₀ := by positivity
  have n2 : 0 ≤ ‖Q‖ * r₀ * r₀ := by positivity
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h5).1 hκ.le
  have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h5).2 hκ.le
  rw [abs_le] at h3 h4 ⊢
  constructor <;> nlinarith

/-- **A vector that is a trained set with high probability**, with a remainder as small as one likes. -/
theorem exists_core [Nonempty L] [IsProbabilityMeasure Pr] (h : S.Assumption1) (hS : S.Law)
    (hM : S.Moments) (hv : Sample Pr S.μ v) :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ → ∃ ŝ : ℕ → Ω → L → ℝ, (∀ N, Measurable (ŝ N)) ∧
      (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧ ∀ θ > 0, ∀ p > 0, Ev Pr p fun N ω =>
        S.IsTrainedAt S.haz (fun _ => θ) (Metric.closedBall S.s₀ r) (fun i => v i ω) N (ŝ N ω) := by
  have hκ := h.κ_pos
  obtain ⟨K, Kb, ρc, hst, hsp⟩ := exists_stoch h hS hM hv
  have hK := hst.K_nn
  obtain ⟨ρ₂, hρ₂, hL⟩ := hst.loc 1 one_pos
  obtain ⟨ρ₁, hρ₁, hC⟩ := cost_taylor h 1 one_pos
  obtain ⟨ρ₄, hρ₄, hz⟩ := exists_ball h
  obtain ⟨ρ₅, hρ₅, hcc⟩ := Metric.eventually_nhds_iff.1
    ((h.smooth_cost.eventually (by norm_num)).mono fun s hs => hs.continuousAt)
  obtain ⟨Q, hQ⟩ := h.exists_quad
  set Q' := fderiv ℝ (fderiv ℝ S.cost) S.s₀ with hQ'
  set Kc := (‖S.AL‖ + S.κ + ‖Q‖) / S.κ with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set K₂ := 1 + ‖Q'‖ with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hKg0 : 0 ≤ S.κ * (K + 2 + Kc) + 2 * K₂ := by positivity
  obtain ⟨ρ₀, hρ₀, hρc, hcore⟩ := hst.core hKg0 hKc0
  refine ⟨min ρ₀ (min (min ρ₁ ρ₂) (min ρ₄ (ρ₅ / 2))), by positivity, fun r hr hrρ => ?_⟩
  have r0 : r ≤ ρ₀ := hrρ.trans (min_le_left _ _)
  have r1 : r ≤ ρ₁ := hrρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have r2 : r ≤ ρ₂ := hrρ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have r4 : r ≤ ρ₄ := hrρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r5 : r ≤ ρ₅ / 2 :=
    hrρ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have rc : r ≤ ρc := r0.trans hρc
  have hball : ∀ s ∈ Metric.closedBall S.s₀ r, ‖s - S.s₀‖ ≤ r := fun s hs => by
    simpa [dist_eq_norm] using hs
  have hadd : ∀ s : L → ℝ, S.s₀ + (s - S.s₀) = s := fun s => by abel
  have hf : ContinuousOn S.cost (Metric.closedBall S.s₀ r) := fun s hs =>
    (hcc (lt_of_le_of_lt (Metric.mem_closedBall.1 hs) (by linarith))).continuousWithinAt
  have hF : ∀ N, ∀ s ∈ Metric.closedBall S.s₀ r,
      Measurable fun ω => S.empHinge S.haz (fun i => v i ω) N s := fun N s _ =>
    (Finset.measurable_sum _ fun i _ => (measurable_hinge S S.haz s).comp (hv.meas i)).div_const _
  have hFc : ∀ N ω, ContinuousOn (fun s => S.empHinge S.haz (fun i => v i ω) N s)
      (Metric.closedBall S.s₀ r) := fun N ω s hs => by
    have h1 := hz (s - S.s₀) ((hball s hs).trans r4)
    rw [hadd] at h1
    exact (continuousAt_empHinge S.haz h1.1 h1.2 _ N).continuousWithinAt
  have hcm : ∀ N, Measurable fun ω => S.empHinge S.haz (fun i => v i ω) N S.s₀ + lvl h v N ω :=
    fun N => (hF N S.s₀ (Metric.mem_closedBall_self hr.le)).add (measurable_lvl h hv.meas N)
  have hsel := fun N => exists_min_select (isCompact_closedBall S.s₀ r)
    ⟨S.s₀, Metric.mem_closedBall_self hr.le⟩ hf (hF N) (hFc N) (hcm N)
  choose ŝ hŝm hŝB hŝc hŝ using hsel
  refine ⟨ŝ, hŝm, hŝc, fun θ hθ p hp => ?_⟩
  obtain ⟨M₀, hM₀, hE⟩ := hcore r hr r0 p hp
  set M := M₀ + 1 with hMdef
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  set θ' := S.κ * θ with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set θ₁ := min (min (θ' / 3) 1) (θ' / (3 * (‖Q‖ + 1) * (2 * M + 1))) with hθ₁
  have hθ₁0 : 0 < θ₁ := by positivity
  have t1 : θ₁ ≤ θ' / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : ‖Q‖ * θ₁ * (2 * M + 1) ≤ θ' / 3 := by
    have h1 : θ₁ ≤ θ' / (3 * (‖Q‖ + 1) * (2 * M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ θ₁ * (2 * M + 1) := by positivity
    nlinarith
  obtain ⟨ρ₃, hρ₃, hq⟩ := q_loc h (θ' / (3 * (M + 1) ^ 2)) (by positivity)
  have ev1 : ∀ᶠ N : ℕ in atTop, (M + 1) / √N ≤ ρ₃ :=
    ((Fam.tendsto_div_sqrt (M + 1)).eventually (gt_mem_nhds hρ₃)).mono fun _ h => h.le
  have ev2 : ∀ᶠ N : ℕ in atTop, M / √N ≤ r :=
    ((Fam.tendsto_div_sqrt M).eventually (gt_mem_nhds hr)).mono fun _ h => h.le
  have ev3 : ∀ᶠ N : ℕ in atTop, S.κ * (K + 2 + Kc) * (M / √N) * ‖(cfg h).u‖ ≤ 1 := by
    have h1 := ((Fam.tendsto_div_sqrt M).const_mul (S.κ * (K + 2 + Kc))).mul_const ‖(cfg h).u‖
    rw [mul_zero, zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  refine (hE M (by linarith) θ₁ hθ₁0).mono le_rfl ?_
  filter_upwards [ev1, ev2, ev3, eventually_gt_atTop 0] with N n1 n2 n3 n4 ω hω
  obtain ⟨w1, w2, w3, w4⟩ := hω
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 n4
  have hr0 : 0 < M / √N := by positivity
  have hLr : ∀ δ : L → ℝ, ‖δ‖ ≤ r → |S.Ht δ + (cfg h).g δ / (cfg h).κ| ≤ K * ‖δ‖ ^ 2 :=
    fun δ hδ => (hL δ (hδ.trans r2)).2
  have hCr : ∀ δ : L → ℝ, ‖δ‖ ≤ r → |S.Ct δ - (cfg h).g δ| ≤ K₂ * ‖δ‖ ^ 2 := fun δ hδ => by
    have h1 := hC δ (hδ.trans r1)
    change |S.Ct δ - S.gL δ| ≤ _
    change |S.Ct δ - S.gL δ - 1 / 2 * Q' δ δ| ≤ _ at h1
    have h2 : |Q' δ δ| ≤ ‖Q'‖ * ‖δ‖ * ‖δ‖ := by simpa [Real.norm_eq_abs] using Q'.le_opNorm₂ δ δ
    have h3 : 0 ≤ ‖Q'‖ * ‖δ‖ * ‖δ‖ := by positivity
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  have hcc' := lvl_le h hQ w1 w2
  have hinc : ∀ δ : L → ℝ, ‖δ‖ ≤ r → S.Ht δ + S.Dt v N δ ω =
      S.empHinge S.haz (fun i => v i ω) N (S.s₀ + δ) - S.empHinge S.haz (fun i => v i ω) N S.s₀ :=
    fun δ hδ => emp_inc h hS hM hsp N ω (hδ.trans rc)
  obtain ⟨δ₁, d1, -, d3⟩ := Cfg.exists_le_level (G := cfg h) hK hKc0 hr0 n3
    (fun δ hδ => hLr δ (hδ.trans n2)) (fun δ hδ => w3 δ (hδ.trans n2)) hcc'
  obtain ⟨m1, m2⟩ := hŝ N ω ⟨S.s₀ + δ₁, by simpa [dist_eq_norm] using d1.trans n2, by
    rw [hinc δ₁ (d1.trans n2)] at d3; linarith⟩
  set δ := ŝ N ω - S.s₀ with hδ
  have hsδ : S.s₀ + δ = ŝ N ω := hadd _
  have hδr : ‖δ‖ ≤ r := hball _ (hŝB N ω)
  have hcand := Cfg.cand_of_min (G := cfg h) (Ct := S.Ct) hK hKc0 hK₂0 hr0 n2 n3 hLr w3 hCr hcc' hδr
    (by rw [hinc δ hδr, hsδ]; linarith) (fun δ' hδ' he => by
      rw [hinc δ' hδ'] at he
      have h1 := m2 (S.s₀ + δ') (by simpa [dist_eq_norm] using hδ') (by linarith)
      rw [Ct, Ct, hsδ]; linarith)
  obtain ⟨z1, z2⟩ := w4 _ _ hcand
  have z3 : (cfg h).Phi (S.zet v N ω) (S.bb v N ω) - (cfg h).κ * lvl h v N ω =
      1 / 2 * (S.bb v N ω ⬝ᵥ S.H *ᵥ S.bb v N ω) := by
    change _ - S.κ * lvl h v N ω = _
    rw [quad_bb, lvl]; field_simp; ring
  rw [z3] at z2
  have z4 := q_step hQ n4 hθ'0 hM1 hθ₁0 t2 t3 z1 w2 fun e1 => hq _ (e1.trans n1)
  refine ⟨hŝB N ω, ?_, fun s' hs' he => m2 s' hs' (he.trans m1)⟩
  have z5 : θ₁ / (N : ℝ) ≤ θ' / 3 / N := by gcongr
  have z6 : |S.κ * S.Rt δ| ≤ θ' / N := by
    have e : θ' / (N : ℝ) = θ' / 3 / N + θ' / 3 / N + θ' / 3 / N := by ring
    rw [e]
    rw [abs_le] at z2 z4 ⊢
    constructor <;> linarith [z2.1, z2.2, z4.1, z4.2]
  rw [abs_mul, abs_of_pos hκ, hθ', mul_div_assoc] at z6
  have z7 := le_of_mul_le_mul_left z6 hκ
  rwa [Rt, hsδ] at z7

/-- **Theorem 1(b) of the note, existence.** For every closed ball `𝒩` around `s⋆` of small radius there are
measurable `ŝ_N` and numbers `ρ₀_N → 0` such that, for every sequence `ρ_N ≥ ρ₀_N`, `ŝ_N` is a trained set
in `𝒩` with probability tending to one. -/
theorem Assumption1.trained_exists [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) : ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ →
    ∃ ρ₀ : ℕ → ℝ, (∀ N, 0 < ρ₀ N) ∧ Tendsto ρ₀ atTop (𝓝 0) ∧ ∃ ŝ : ℕ → Ω → L → ℝ,
      (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
      ∀ ρ : ℕ → ℝ, (∀ᶠ N in atTop, ρ₀ N ≤ ρ N) →
        S.IsTrained S.haz ρ (Metric.closedBall S.s₀ r) v Pr ŝ := by
  have := hS.prob
  have : IsProbabilityMeasure Pr := (hv.law 0).isProbabilityMeasure
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨r₀, hr₀, hcore⟩ := exists_core h hS hM hv'
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  obtain ⟨ŝ, h1, h2, h3⟩ := hcore r hr hrr
  obtain ⟨ρ₀, g1, g2, g3⟩ := exists_slow (A := fun N θ => Pr {ω | ¬ S.IsTrainedAt S.haz (fun _ => θ)
    (Metric.closedBall S.s₀ r) (fun i => v' i ω) N (ŝ N ω)})
    fun θ hθ => tendsto_iff_real.2 (tendsto_of_ev (h3 θ hθ))
  refine ⟨ρ₀, g1, g2, ŝ, h1, h2, fun ρ hρ => ?_⟩
  refine IsTrained.congr (v := v') (hvv.mono fun ω hω => hω.symm) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hρ] with N hN
  refine measure_mono fun ω hω hc => hω ⟨hc.mem, hc.size.trans ?_, hc.min⟩
  gcongr

/-- **Theorem 1(b) of the note.** There is `r₀ > 0` such that for every closed ball `𝒩` around `s⋆` of
radius at most `r₀`, (existence) if `ρ_N` goes to zero slowly enough, there is a measurable choice that is a
trained set in `𝒩` with probability tending to one, and (limit) for every `ρ_N → 0` and every choice of
trained sets in `𝒩` with measurable cost, `N [C(ŝ_N) - C(s⋆)] ⇒ ½ Xᵀ ℋ_B X` with
`X ~ N(0, 𝒜_B⁻¹ Γ^tr_B 𝒜_B⁻¹)`. Compared with the note, the neighborhoods are balls in the maximum norm. -/
theorem Assumption1.theorem1b [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] {Ω' : Type*} [MeasurableSpace Ω']
    {Pr' : Measure Ω'} [IsProbabilityMeasure Pr'] {X : Ω' → V d}
    (hX : HasLaw X (multivariateGaussian 0 (S.covX S.GamTr)) Pr') :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ →
      (∃ ρ₀ : ℕ → ℝ, (∀ N, 0 < ρ₀ N) ∧ Tendsto ρ₀ atTop (𝓝 0) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ N in atTop, ρ₀ N ≤ ρ N) → ∃ ŝ : ℕ → Ω → L → ℝ,
          (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
            S.IsTrained S.haz ρ (Metric.closedBall S.s₀ r) v Pr ŝ) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
        S.IsTrained S.haz ρ (Metric.closedBall S.s₀ r) v Pr ŝ →
        (∀ N, AEMeasurable (fun ω => S.cost (ŝ N ω)) Pr) →
        TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
          (fun ω => S.half (X ω)) (fun _ => Pr) Pr' := by
  obtain ⟨r₁, hr₁, h1⟩ := h.trained_exists hS hM hv
  obtain ⟨r₂, hr₂, h2⟩ := h.trained_limit hS hM hv
  refine ⟨min r₁ r₂, by positivity, fun r hr hrr => ⟨?_, fun ρ hρ ŝ hŝ hm =>
    h2 r hr (hrr.trans (min_le_right _ _)) ρ hρ ŝ hŝ hm hX⟩⟩
  obtain ⟨ρ₀, g1, g2, ŝ, g3, g4, g5⟩ := h1 r hr (hrr.trans (min_le_left _ _))
  exact ⟨ρ₀, g1, g2, fun ρ hρ => ⟨ŝ, g3, g4, g5 ρ hρ⟩⟩

end Setup
end Learn
end SL

end

#print axioms SL.Learn.Setup.Assumption1.trained_expansion
#print axioms SL.Learn.Setup.Assumption1.trained_limit
#print axioms SL.Learn.Setup.Assumption1.trained_exists
#print axioms SL.Learn.Setup.Assumption1.theorem1b
