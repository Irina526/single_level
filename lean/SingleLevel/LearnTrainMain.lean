import SingleLevel.LearnTrainPsi

/-! The data of the note satisfy the random comparison of `LearnTrainCore.lean`, and what follows for trained sets. -/

section

/-! The random functions of the note satisfy `Stoch`, see `LearnTrainCore`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {v : ℕ → Ω → V m}

/-- The increment of the cost. -/
noncomputable def Ct (S : Setup n m J L d) (δ : L → ℝ) : ℝ := S.cost (S.s₀ + δ) - S.cost S.s₀

/-- The increment of `H`. -/
noncomputable def Ht (S : Setup n m J L d) (δ : L → ℝ) : ℝ :=
  S.Hm S.haz (S.s₀ + δ) - S.Hm S.haz S.s₀

/-- The increment of `Ĥ - H`. -/
noncomputable def Dt (S : Setup n m J L d) (v : ℕ → Ω → V m) (N : ℕ) (δ : L → ℝ) (ω : Ω) : ℝ :=
  (S.fam S.haz).Dd S.μ v N δ ω

/-- The mean of `ψ^tr - E ψ^tr` in the data. -/
noncomputable def sv (S : Setup n m J L d) (v : ℕ → Ω → V m) (N : ℕ) (ω : Ω) : L → ℝ :=
  fun l => cen S.μ v N (fun x => S.psiTr x l) ω

/-- `ζ_N`, the mean of the centered derivative of the hinge function. -/
noncomputable def zet (S : Setup n m J L d) (v : ℕ → Ω → V m) (N : ℕ) (ω : Ω) : (L → ℝ) →L[ℝ] ℝ :=
  -S.κ⁻¹ • ∑ l, S.sv v N ω l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l

/-- The leading term `B x̂_N`, with `x̂_N = 𝒜_B⁻¹ Bᵀ` times the mean of `ψ^tr - E ψ^tr`. -/
noncomputable def bb (S : Setup n m J L d) (v : ℕ → Ω → V m) (N : ℕ) (ω : Ω) : L → ℝ :=
  S.B *ᵥ (S.lead (S.sv v N ω)).ofLp

lemma zet_apply (N : ℕ) (ω : Ω) (δ : L → ℝ) :
    S.zet v N ω δ = -S.κ⁻¹ * (δ ⬝ᵥ S.sv v N ω) := by
  simp only [zet, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma Sc_zet (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (N : ℕ) (δ : L → ℝ) (ω : Ω) :
    (S.fam S.haz).Sc S.μ v N δ ω = S.zet v N ω δ := by
  have := hS.prob
  have hp := hS.p_pos h
  have e : (S.fam S.haz).sc δ = fun x => -S.κ⁻¹ * ∑ j, δ j * S.psiTr x j :=
    funext fun x => sc_eq h hp δ x
  have hI : ∀ j, Integrable (fun x => S.psiTr x j) S.μ := fun j =>
    (memLp_psiTr h hS hM j).integrable (by norm_num)
  rw [Fam.Sc, e, cen_const_mul, Fam.cen_wsum N hI, zet_apply]
  rfl

lemma isMin_bb [Nonempty L] (h : S.Assumption1) (N : ℕ) (ω : Ω) :
    (cfg h).IsMin (S.zet v N ω) (S.bb v N ω) := by
  refine ⟨?_, fun w hw => ?_⟩
  · change S.gL _ = 0
    rw [gL_apply]
    exact (h.span _).2 ⟨_, rfl⟩
  · change S.gL w = 0 at hw
    change S.AL _ w + S.κ * S.zet v N ω w = 0
    rw [gL_apply] at hw
    obtain ⟨y, rfl⟩ := (h.span w).1 hw
    rw [AL_symm h, AL_eq, zet_apply, bb, lead]
    have h1 : (S.B *ᵥ y) ⬝ᵥ S.A *ᵥ (S.B *ᵥ ((S.restr S.A)⁻¹ *ᵥ (S.Bᵀ *ᵥ S.sv v N ω))) =
        (S.B *ᵥ y) ⬝ᵥ S.sv v N ω := by
      have h2 : ∀ x : Fin d → ℝ, (S.B *ᵥ y) ⬝ᵥ S.A *ᵥ (S.B *ᵥ x) = y ⬝ᵥ S.restr S.A *ᵥ x := fun x => by
        rw [restr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y,
          Matrix.vecMul_transpose]
      rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit_A, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec y, Matrix.vecMul_transpose]
    change (S.B *ᵥ y) ⬝ᵥ S.A *ᵥ (S.B *ᵥ ((S.restr S.A)⁻¹ *ᵥ (S.Bᵀ *ᵥ S.sv v N ω))) + _ = 0
    rw [h1]
    have := h.κ_pos.ne'
    field_simp
    ring

/-- The leading term is linear in the score. -/
lemma exists_bb_le (S : Setup n m J L d) (hκ : 0 < S.κ) : ∃ Kb, 0 ≤ Kb ∧
    ∀ (v : ℕ → Ω → V m) (N : ℕ) (ω : Ω), ‖S.bb v N ω‖ ≤ Kb * ‖S.zet v N ω‖ := by
  let Λ : (L → ℝ) →L[ℝ] (L → ℝ) := LinearMap.toContinuousLinearMap
    ((Matrix.mulVecLin S.B) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ S.leadL)
  refine ⟨‖Λ‖ * S.κ, by positivity, fun v N ω => ?_⟩
  have h1 : S.bb v N ω = Λ (S.sv v N ω) := rfl
  rw [h1, mul_assoc]
  refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have h2 : S.sv v N ω l = -(S.κ * S.zet v N ω (Pi.single l 1)) := by
    rw [zet_apply, single_one_dotProduct]; field_simp
  rw [h2, norm_neg, norm_mul, Real.norm_of_nonneg hκ.le]
  have h3 := (S.zet v N ω).le_opNorm (Pi.single l 1)
  rw [Pi.norm_single, norm_one, mul_one] at h3
  gcongr

/-- **The data of the note satisfy the conditions of the random comparison.** -/
theorem exists_stoch [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : Sample Pr S.μ v) : ∃ K Kb ρc, Stoch Pr (cfg h) S.Ct S.Ht (S.Dt v) (S.zet v) (S.bb v)
      K Kb ρc ∧ ∀ δ : L → ℝ, ‖δ‖ ≤ ρc → ∀ l, 0 < S.P.spread l (S.z (S.s₀ + δ)) := by
  have hκ := h.κ_pos
  have hp := hS.p_pos h
  obtain ⟨Kb, hKb, hbb⟩ := exists_bb_le (Ω := Ω) S hκ
  obtain ⟨ρc, hρc, hball⟩ := exists_ball h
  have hok := h.fam_ok hS hM S.haz
  have hgh : 0 ≤ ∑ l, S.g l * S.haz l :=
    Finset.sum_nonneg fun l _ => mul_nonneg (h.price_pos l).le (h.haz_pos hp l).le
  refine ⟨(1 + 1 / 2 * ∑ l, S.g l * S.haz l) / S.κ, Kb, ρc,
    ⟨by positivity, hKb, hρc, fun ω hω => ?_, fun η hη => ?_, fun η hη M hM' p hp' => ?_,
      fun p hp' => ?_, fun N ω => isMin_bb h N ω, fun N ω => hbb v N ω, fun N ω => ?_⟩,
      fun δ hδ => (hball δ hδ).2⟩
  · obtain ⟨ρ₁, hρ₁, h1⟩ := cost_taylor h (ω / 2) (by positivity)
    obtain ⟨ρ₂, hρ₂, h2⟩ := Hm_taylor h hS hM (min (ω / 2) 1) (by positivity)
    refine ⟨min ρ₁ ρ₂, by positivity, fun δ hδ => ?_⟩
    have h3 := h1 δ (hδ.trans (min_le_left _ _))
    have h4 := h2 δ (hδ.trans (min_le_right _ _))
    have h5 : min (ω / 2) 1 * ‖δ‖ ^ 2 ≤ ω / 2 * ‖δ‖ ^ 2 := by gcongr; exact min_le_left _ _
    have h6 : min (ω / 2) 1 * ‖δ‖ ^ 2 ≤ 1 * ‖δ‖ ^ 2 := by gcongr; exact min_le_right _ _
    constructor
    · change |S.Ct δ + S.κ * S.Ht δ - 1 / 2 * S.AL δ δ| ≤ _
      have e : S.Ct δ + S.κ * S.Ht δ - 1 / 2 * S.AL δ δ =
          (S.cost (S.s₀ + δ) - S.cost S.s₀ - S.gL δ -
            1 / 2 * fderiv ℝ (fderiv ℝ S.cost) S.s₀ δ δ) +
          (S.κ * (S.Hm S.haz (S.s₀ + δ) - S.Hm S.haz S.s₀) + S.gL δ -
            1 / 2 * ∑ l, S.g l * S.haz l * δ l * δ l) := by
        rw [AL_apply, Ct, Ht]; ring
      rw [e]
      exact (abs_add_le _ _).trans (by linarith)
    · change |S.Ht δ + S.gL δ / S.κ| ≤ _
      have h7 : |∑ l, S.g l * S.haz l * δ l * δ l| ≤ (∑ l, S.g l * S.haz l) * ‖δ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        have h8 : 0 ≤ S.g l * S.haz l := mul_nonneg (h.price_pos l).le (h.haz_pos hp l).le
        have h9 : |δ l| ≤ ‖δ‖ := norm_le_pi_norm δ l
        rw [mul_assoc, abs_mul, abs_of_nonneg h8, abs_mul, sq]
        gcongr
      have e : S.Ht δ + S.gL δ / S.κ = (S.κ * S.Ht δ + S.gL δ) / S.κ := by field_simp
      rw [e, abs_div, abs_of_pos hκ, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hκ.le
      have h10 := h4.trans h6
      change |S.κ * S.Ht δ + S.gL δ - _| ≤ _ at h10
      rw [abs_le] at h10 h7 ⊢
      constructor <;> linarith
  · obtain ⟨ρ, hρ, h1⟩ := hok.exp_out hv hη
    refine ⟨ρ, hρ, fun p hp' => ?_⟩
    obtain ⟨M₀, hM₀, h2⟩ := h1 p hp'
    refine ⟨M₀, hM₀, fun M hMM => (h2 M hMM).mono le_rfl (Eventually.of_forall fun N ω hω δ hδ => ?_)⟩
    rw [← Sc_zet h hS hM]; exact hω δ hδ
  · refine (hok.exp_in hv hη hM' hp').mono le_rfl (Eventually.of_forall fun N ω hω δ hδ => ?_)
    rw [← Sc_zet h hS hM]; exact hω δ hδ
  · obtain ⟨M₀, hM₀, h2⟩ := hok.ev_Sc hv hp'
    refine ⟨M₀, hM₀, fun M hMM => (h2 M hMM).mono le_rfl (Eventually.of_forall fun N ω hω => ?_)⟩
    have : 0 < M := hM₀.trans_le hMM
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
    rw [Real.norm_eq_abs, ← Sc_zet h hS hM]; exact hω δ
  · have h1 : ∀ δ ∈ Metric.closedBall (0 : L → ℝ) ρc, S.Ht δ + S.Dt v N δ ω =
        S.empHinge S.haz (fun i => v i ω) N (S.s₀ + δ) - S.empHinge S.haz (fun i => v i ω) N S.s₀ :=
      fun δ hδ => by
        rw [empHinge_sub h hS hM S.haz v N (hball δ (by simpa using hδ)).2]; rfl
    refine ContinuousOn.congr (fun δ hδ => ContinuousAt.continuousWithinAt ?_) h1
    obtain ⟨g1, g2⟩ := hball δ (by simpa using hδ)
    have h2 := continuousAt_empHinge S.haz g1 g2 (fun i => v i ω) N
    have h3 : ContinuousAt (fun δ : L → ℝ => S.s₀ + δ) δ := by fun_prop
    exact (ContinuousAt.comp (f := fun δ : L → ℝ => S.s₀ + δ) h2 h3).sub_const _

end Setup
end Learn
end SL

end

section

/-! Trained sets with the hazards as weights, in the form of events of high probability. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr] {v : ℕ → Ω → V m}

/-- The increment of the total risk. -/
noncomputable def Rt (S : Setup n m J L d) (δ : L → ℝ) : ℝ := S.R (S.s₀ + δ) - S.R S.s₀

/-- Expansion of `C + κ R` near `s⋆`. -/
lemma q_loc (h : S.Assumption1) : ∀ ω > 0, ∃ ρ > 0, ∀ δ : L → ℝ, ‖δ‖ ≤ ρ →
    |S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ)| ≤ ω * ‖δ‖ ^ 2 := by
  intro ω hω
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (h.loss_taylor.def hω)
  refine ⟨ρ / 2, by positivity, fun δ hδ => ?_⟩
  have h1 := hb (y := S.s₀ + δ) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
  rwa [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, norm_norm] at h1

/-- The total risk determines `gᵀ δ` up to second order. -/
lemma R_loc (h : S.Assumption1) : ∃ K ≥ 0, ∃ ρ > 0, ∀ δ : L → ℝ, ‖δ‖ ≤ ρ →
    |S.gL δ| ≤ S.κ * |S.Rt δ| + K * ‖δ‖ ^ 2 := by
  obtain ⟨Q, hQ⟩ := h.exists_quad
  obtain ⟨ρ₁, hρ₁, h1⟩ := q_loc h 1 one_pos
  obtain ⟨ρ₂, hρ₂, h2⟩ := cost_taylor h 1 one_pos
  set Q' := fderiv ℝ (fderiv ℝ S.cost) S.s₀
  refine ⟨2 + ‖Q‖ + ‖Q'‖, by positivity, min ρ₁ ρ₂, by positivity, fun δ hδ => ?_⟩
  have h3 := h1 δ (hδ.trans (min_le_left _ _))
  have h4 := h2 δ (hδ.trans (min_le_right _ _))
  rw [hQ] at h3
  change |S.Ct δ - S.gL δ - 1 / 2 * Q' δ δ| ≤ _ at h4
  have h5 : |Q δ δ| ≤ ‖Q‖ * ‖δ‖ * ‖δ‖ := by simpa [Real.norm_eq_abs] using Q.le_opNorm₂ δ δ
  have h6 : |Q' δ δ| ≤ ‖Q'‖ * ‖δ‖ * ‖δ‖ := by simpa [Real.norm_eq_abs] using Q'.le_opNorm₂ δ δ
  have h7 : |S.κ * S.Rt δ| = S.κ * |S.Rt δ| := by rw [abs_mul, abs_of_pos h.κ_pos]
  have n1 := norm_nonneg Q
  have n2 := norm_nonneg Q'
  have n3 : 0 ≤ ‖Q‖ * ‖δ‖ * ‖δ‖ := by positivity
  have n4 : 0 ≤ ‖Q'‖ * ‖δ‖ * ‖δ‖ := by positivity
  rw [← h7]
  have h8 := le_abs_self (S.κ * S.Rt δ)
  have h9 := neg_abs_le (S.κ * S.Rt δ)
  rw [abs_le] at h3 h4 h5 h6 ⊢
  constructor <;> nlinarith

/-- The increment of `Ĥ` near `s⋆`. -/
lemma emp_inc (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) {ρc : ℝ}
    (hb : ∀ δ : L → ℝ, ‖δ‖ ≤ ρc → ∀ l, 0 < S.P.spread l (S.z (S.s₀ + δ))) (N : ℕ) (ω : Ω)
    {δ : L → ℝ} (hδ : ‖δ‖ ≤ ρc) :
    S.Ht δ + S.Dt v N δ ω = S.empHinge S.haz (fun i => v i ω) N (S.s₀ + δ) -
      S.empHinge S.haz (fun i => v i ω) N S.s₀ := by
  rw [empHinge_sub h hS hM S.haz v N (hb δ hδ)]; rfl

lemma quad_bb (N : ℕ) (ω : Ω) : 1 / 2 * (S.bb v N ω ⬝ᵥ S.H *ᵥ S.bb v N ω) =
    S.half (S.lead (S.sv v N ω)) := by
  rw [bb, quad_restr]; rfl

/-- From the expansion of the vector to the expansion of `C + κ R`. -/
lemma q_step {Q : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ}
    (hQ : ∀ x, x ⬝ᵥ S.H *ᵥ x = Q x x) {θ θ₁ M : ℝ} {N : ℕ} (n3 : 0 < N) (hθ : 0 < θ) (hM : 1 ≤ M)
    (hθ₁ : 0 < θ₁) (t2 : θ₁ ≤ 1) (t3 : ‖Q‖ * θ₁ * (2 * M + 1) ≤ θ / 3) {δ b : L → ℝ}
    (z1 : ‖δ - b‖ ≤ θ₁ / √N) (w2 : ‖b‖ ≤ M / √N)
    (e2 : ‖δ‖ ≤ (M + 1) / √N → |S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ)| ≤
      θ / (3 * (M + 1) ^ 2) * ‖δ‖ ^ 2) :
    |S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)| ≤ θ / 3 / N + θ / 3 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 n3
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have e1 : ‖δ‖ ≤ (M + 1) / √N := by
    calc ‖δ‖ ≤ ‖δ - b‖ + ‖b‖ := by simpa using norm_add_le (δ - b) b
      _ ≤ θ₁ / √N + M / √N := add_le_add z1 w2
      _ ≤ 1 / √N + M / √N := by gcongr
      _ = _ := by ring
  have e2 := e2 e1
  have e3 : θ / (3 * (M + 1) ^ 2) * ‖δ‖ ^ 2 ≤ θ / 3 / N := by
    calc _ ≤ θ / (3 * (M + 1) ^ 2) * ((M + 1) / √N) ^ 2 := by gcongr
      _ = _ := by rw [div_pow, Real.sq_sqrt hN'.le]; field_simp
  have e5 : |1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ) - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)| ≤ θ / 3 / N := by
    rw [hQ, hQ, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := quad_diff Q δ b
    calc _ ≤ 1 / 2 * (‖Q‖ * ‖δ - b‖ * (‖δ‖ + ‖b‖)) := by gcongr
      _ ≤ 1 * (‖Q‖ * (θ₁ / √N) * ((M + 1) / √N + M / √N)) := by
          gcongr
          norm_num
      _ = ‖Q‖ * θ₁ * (2 * M + 1) / √N ^ 2 := by field_simp; ring
      _ ≤ θ / 3 / N := by rw [Real.sq_sqrt hN'.le]; gcongr
  have e6 : S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b) =
      (S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ)) +
        (1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ) - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)) := by ring
  rw [e6]
  exact (abs_add_le _ _).trans (add_le_add (e2.trans e3) e5)

/-- From the expansion of the vector to the expansion of the cost. -/
lemma loss_step (h : S.Assumption1) {Q : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ}
    (hQ : ∀ x, x ⬝ᵥ S.H *ᵥ x = Q x x) {θ θ₁ M e : ℝ} {N : ℕ} (n3 : 0 < N) (hθ : 0 < θ) (hM : 1 ≤ M)
    (hθ₁ : 0 < θ₁) (t2 : θ₁ ≤ 1) (t3 : ‖Q‖ * θ₁ * (2 * M + 1) ≤ θ / 3) {δ b : L → ℝ}
    (z1 : ‖δ - b‖ ≤ θ₁ / √N) (w2 : ‖b‖ ≤ M / √N)
    (e2 : ‖δ‖ ≤ (M + 1) / √N → |S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (δ ⬝ᵥ S.H *ᵥ δ)| ≤
      θ / (3 * (M + 1) ^ 2) * ‖δ‖ ^ 2)
    (hRt : |S.Rt δ| ≤ e / N) (he : e ≤ θ / (3 * S.κ)) :
    |S.Ct δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)| ≤ θ / N := by
  have hκ := h.κ_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 n3
  have e3 := q_step hQ n3 hθ hM hθ₁ t2 t3 z1 w2 e2
  have e4 : |S.κ * S.Rt δ| ≤ θ / 3 / N := by
    rw [abs_mul, abs_of_pos hκ]
    calc S.κ * |S.Rt δ| ≤ S.κ * (θ / (3 * S.κ) / N) := by
          gcongr; exact hRt.trans (by gcongr)
      _ = _ := by field_simp
  have e6 : S.Ct δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b) =
      (S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)) - S.κ * S.Rt δ := by ring
  rw [e6]
  calc _ ≤ |S.Ct δ + S.κ * S.Rt δ - 1 / 2 * (b ⬝ᵥ S.H *ᵥ b)| + |S.κ * S.Rt δ| := abs_sub _ _
    _ ≤ (θ / 3 / N + θ / 3 / N) + θ / 3 / N := add_le_add e3 e4
    _ = θ / N := by ring

/-- Trained sets are candidates of the deterministic comparison. -/
lemma cand_of_trained [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hMo : S.Moments) {ρc : ℝ}
    (hsp : ∀ δ : L → ℝ, ‖δ‖ ≤ ρc → ∀ l, 0 < S.P.spread l (S.z (S.s₀ + δ)))
    {r M K KR : ℝ} {ρ : ℕ → ℝ} {N : ℕ} {ω : Ω} (hrc : r ≤ ρc) (n3 : 0 < N) (hM : 1 ≤ M)
    (hK : 0 ≤ K) (hKR : 0 ≤ KR) {s : L → ℝ}
    (hs : S.IsTrainedAt S.haz ρ (Metric.closedBall S.s₀ r) (fun i => v i ω) N s) (n2 : ρ N ≤ 1)
    (hR : |S.gL (s - S.s₀)| ≤ S.κ * |S.Rt (s - S.s₀)| + KR * ‖s - S.s₀‖ ^ 2)
    (hL : |S.Ht (s - S.s₀) + S.gL (s - S.s₀) / S.κ| ≤ K * ‖s - S.s₀‖ ^ 2)
    (hD : |S.Dt v N (s - S.s₀) ω| ≤ 2 * max ‖s - S.s₀‖ (M / √N) ^ 2) :
    Cand (cfg h) S.Ct (fun x => S.Ht x + S.Dt v N x ω) (S.κ + KR) ((S.κ + KR) / S.κ + K + 2) r
      (M / √N) (s - S.s₀) (S.Ht (s - S.s₀) + S.Dt v N (s - S.s₀) ω) := by
  have hκ := h.κ_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 n3
  set δ := s - S.s₀ with hδdef
  have hsδ : S.s₀ + δ = s := by rw [hδdef]; abel
  have hδr : ‖δ‖ ≤ r := by simpa [dist_eq_norm] using hs.mem
  have hRt : |S.Rt δ| ≤ ρ N / N := by rw [Rt, hsδ]; exact hs.size
  set q := max ‖δ‖ (M / √N) with hqdef
  have q1 : ‖δ‖ ≤ q := le_max_left _ _
  have q0 : 0 ≤ q := (norm_nonneg _).trans q1
  have q2 : 1 / (N : ℝ) ≤ q ^ 2 := by
    have h1 : M / √N ≤ q := le_max_right _ _
    calc 1 / (N : ℝ) ≤ M ^ 2 / N := by gcongr; nlinarith
      _ = (M / √N) ^ 2 := by rw [div_pow, Real.sq_sqrt hN'.le]
      _ ≤ q ^ 2 := by gcongr
  have hRt1 : |S.Rt δ| ≤ 1 / N := hRt.trans (by gcongr)
  have g1 : |S.gL δ| ≤ (S.κ + KR) * q ^ 2 := by
    calc |S.gL δ| ≤ S.κ * |S.Rt δ| + KR * ‖δ‖ ^ 2 := hR
      _ ≤ S.κ * q ^ 2 + KR * q ^ 2 := by gcongr; exact hRt1.trans q2
      _ = _ := by ring
  have c1 : |S.Ht δ + S.Dt v N δ ω| ≤ ((S.κ + KR) / S.κ + K + 2) * q ^ 2 := by
    have h2 : |S.gL δ / S.κ| ≤ (S.κ + KR) / S.κ * q ^ 2 := by
      rw [abs_div, abs_of_pos hκ, div_mul_eq_mul_div]; gcongr
    have h4 : K * ‖δ‖ ^ 2 ≤ K * q ^ 2 := by gcongr
    have h5 : S.Ht δ + S.Dt v N δ ω = (S.Ht δ + S.gL δ / S.κ) - S.gL δ / S.κ + S.Dt v N δ ω := by ring
    rw [h5]
    calc _ ≤ |S.Ht δ + S.gL δ / S.κ| + |S.gL δ / S.κ| + |S.Dt v N δ ω| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ K * q ^ 2 + (S.κ + KR) / S.κ * q ^ 2 + 2 * q ^ 2 :=
          add_le_add (add_le_add (hL.trans h4) h2) hD
      _ = _ := by ring
  refine ⟨hδr, g1, c1, le_rfl, fun δ' hδ' he => ?_⟩
  rw [emp_inc h hS hMo hsp N ω (hδ'.trans hrc),
    emp_inc h hS hMo hsp N ω (hδr.trans hrc), hsδ] at he
  have h1 := hs.min (S.s₀ + δ') (by simpa [dist_eq_norm] using hδ') (by linarith)
  rw [Ct, Ct, hsδ]; linarith

/-- **The rate and the expansion of trained sets**, uniformly over all trained sets of one data set. For
every closed ball `𝒩` of small radius, with probability at least `1 - p` for large `N`, every trained set
`s` in `𝒩` satisfies `|s - s⋆ - B x̂_N| ≤ θ N^{-1/2}` and `|C(s) - C(s⋆) - ½ x̂_Nᵀ ℋ_B x̂_N| ≤ θ / N`. -/
theorem trained_core [Nonempty L] (h : S.Assumption1) (hS : S.Law) (hM : S.Moments)
    (hv : Sample Pr S.μ v) : ∃ ρ₀ > 0, ∀ r > 0, r ≤ ρ₀ → ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) →
      ∀ θ > 0, ∀ p > 0, Ev Pr p fun N ω => ∀ s,
        S.IsTrainedAt S.haz ρ (Metric.closedBall S.s₀ r) (fun i => v i ω) N s →
          ‖(s - S.s₀) - S.bb v N ω‖ ≤ θ / √N ∧
            |S.cost s - S.cost S.s₀ - S.half (S.lead (S.sv v N ω))| ≤ θ / N := by
  have hκ := h.κ_pos
  obtain ⟨K, Kb, ρc, hst, hsp⟩ := exists_stoch h hS hM hv
  have hK := hst.K_nn
  obtain ⟨KR, hKR, ρ₁, hρ₁, hR⟩ := R_loc h
  obtain ⟨ρ₂, hρ₂, hL⟩ := hst.loc 1 one_pos
  have hKg0 : 0 ≤ S.κ + KR := by positivity
  have hKc0 : 0 ≤ (S.κ + KR) / S.κ + K + 2 := by positivity
  obtain ⟨ρ₀, hρ₀, hρc, hcore⟩ := hst.core hKg0 hKc0
  refine ⟨min ρ₀ (min ρ₁ ρ₂), by positivity, fun r hr hrρ ρ hρ θ hθ p hp => ?_⟩
  have r0 : r ≤ ρ₀ := hrρ.trans (min_le_left _ _)
  have r1 : r ≤ ρ₁ := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r2 : r ≤ ρ₂ := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M₀, hM₀, hE⟩ := hcore r hr r0 p hp
  set M := M₀ + 1 with hMdef
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨Q, hQ⟩ := h.exists_quad
  -- the accuracies
  set θ₁ := min (min θ 1) (θ / (3 * (‖Q‖ + 1) * (2 * M + 1))) with hθ₁
  have hθ₁0 : 0 < θ₁ := by positivity
  have t1 : θ₁ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have t2 : θ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have t3 : ‖Q‖ * θ₁ * (2 * M + 1) ≤ θ / 3 := by
    have h1 : θ₁ ≤ θ / (3 * (‖Q‖ + 1) * (2 * M + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ θ₁ * (2 * M + 1) := by positivity
    nlinarith
  obtain ⟨ρ₃, hρ₃, hq⟩ := q_loc h (θ / (3 * (M + 1) ^ 2)) (by positivity)
  have hlim : ∀ᶠ N : ℕ in atTop, (M + 1) / √N ≤ ρ₃ :=
    ((Fam.tendsto_div_sqrt (M + 1)).eventually (gt_mem_nhds hρ₃)).mono fun _ h => h.le
  have hρ' : ∀ᶠ N in atTop, ρ N ≤ min 1 (θ / (3 * S.κ)) :=
    (hρ.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  refine (hE M (by linarith) θ₁ hθ₁0).mono le_rfl ?_
  filter_upwards [hlim, hρ', eventually_gt_atTop 0] with N n1 n2 n3 ω hω s hs
  obtain ⟨-, w2, w3, w4⟩ := hω
  have hδr : ‖s - S.s₀‖ ≤ r := by simpa [dist_eq_norm] using hs.mem
  have hsδ : S.s₀ + (s - S.s₀) = s := by abel
  have hc := cand_of_trained h hS hM hsp (r0.trans hρc) n3 hM1 hK hKR hs (n2.trans (min_le_left _ _))
    (hR _ (hδr.trans r1)) (hL _ (hδr.trans r2)).2 (w3 _ hδr)
  obtain ⟨z1, -⟩ := w4 _ _ hc
  refine ⟨z1.trans (by gcongr), ?_⟩
  have hfin := loss_step h hQ n3 hθ hM1 hθ₁0 t2 t3 z1 w2 (fun e1 => hq _ (e1.trans n1))
    (by rw [Rt, hsδ]; exact hs.size) (n2.trans (min_le_right _ _))
  rwa [quad_bb, Ct, hsδ] at hfin

end Setup
end Learn
end SL

end
