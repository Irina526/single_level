import SingleLevel.LearnTrainModel
import SingleLevel.LearnSplitLimit
import SingleLevel.LearnTrainCore

/-! The mean of the hinge function, the score `ψ^tr`, and the expansions at `s⋆` that part (b) of the note needs. -/

section

/-! The mean of the hinge function, its second-order expansion at `s⋆`, and the linear part of the
empirical expansion in terms of `ψ^tr`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

set_option linter.unusedSectionVars false

namespace SL

namespace Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Second-order expansion of the mean excess, `M(t) = M(t₀) - T(t₀)(t-t₀) - ½ T'(t₀)(t-t₀)² + o`. -/
lemma mexc_taylor {m : ℕ} {μ : Measure (V m)} [IsProbabilityMeasure μ] (h : Mult.Spherical μ)
    (h2 : MemLp id 2 μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T) {e : V m} (he : ‖e‖ = 1) {t₀ : ℝ}
    (hs : ContDiffAt ℝ 2 T t₀) :
    (fun t => mexc μ t - mexc μ t₀ + T t₀ * (t - t₀) + 1 / 2 * deriv T t₀ * (t - t₀) ^ 2)
      =o[𝓝 t₀] fun t => ‖t - t₀‖ ^ 2 := by
  let f' : ℝ → ℝ →L[ℝ] ℝ := fun t => -(T t • ContinuousLinearMap.id ℝ ℝ)
  have h1 : ∀ᶠ t in 𝓝 t₀, HasFDerivAt (mexc μ) (f' t) t := by
    filter_upwards [hs.eventually (by norm_num)] with t ht
    have := (mexc_hasDeriv h h2 hT he ht.continuousAt).hasFDerivAt
    refine this.congr_fderiv ?_
    ext; simp [f']
  have h3 : ContDiffAt ℝ 1 f' t₀ :=
    ((hs.of_le (by norm_num)).smul contDiffAt_const).neg
  have h4 : ContDiffAt ℝ 2 (mexc μ) t₀ := by
    have := (contDiffAt_succ_iff_hasFDerivAt (n := 1) (f := mexc μ) (x := t₀) (𝕜 := ℝ)).2
      ⟨f', eventually_iff_exists_mem.1 h1, h3⟩
    rw [← one_add_one_eq_two]
    simpa using this
  have h5 : fderiv ℝ (mexc μ) =ᶠ[𝓝 t₀] f' := h1.mono fun t ht => ht.fderiv
  have h6 : HasFDerivAt f' (-(((deriv T t₀) • ContinuousLinearMap.id ℝ ℝ).smulRight
      (ContinuousLinearMap.id ℝ ℝ))) t₀ := by
    have h7 : HasFDerivAt T ((deriv T t₀) • ContinuousLinearMap.id ℝ ℝ) t₀ := by
      refine (hs.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.congr_fderiv ?_
      ext; simp
    exact (h7.smul_const (ContinuousLinearMap.id ℝ ℝ)).neg
  refine (Learn.taylor_two h4).congr_left fun t => ?_
  rw [h5.fderiv_eq, h6.fderiv, h1.self_of_nhds.fderiv]
  simp [f']
  ring

end Train

namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L]

/-- `H(s) = E Ĥ(s) = ∑ ω_l M(s_l)`. -/
noncomputable def Hm (S : Setup n m J L d) (w s : L → ℝ) : ℝ := ∑ l, w l * mexc S.μ (s l)

lemma measurable_hinge (S : Setup n m J L d) (w s : L → ℝ) : Measurable (S.hinge w s) := by
  unfold hinge
  refine Finset.measurable_sum _ fun l _ => ?_
  simp only [err_eq]
  fun_prop

lemma integral_hinge_eq (hS : S.Law) (hM : S.Moments) (w : L → ℝ) {s : L → ℝ}
    (hs : ∀ l, 0 < S.P.spread l (S.z s)) : ∫ v, S.hinge w s v ∂S.μ = S.Hm w s := by
  have := hS.prob
  unfold hinge Hm
  have hI : ∀ l, Integrable (fun v => w l * max 0 (S.err l (S.z s) v - s l)) S.μ := fun l => by
    simp only [err_eq]
    exact (integrable_exc hM.memLp _ _).const_mul _
  rw [integral_finsetSum _ fun l _ => hI l]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]
  simp only [err_eq]
  rw [mexc_eq hS.spherical (S.norm_dirz (hs l))]

variable {Ω : Type*}

lemma empHinge_eq (w : L → ℝ) (v : ℕ → Ω → V m) (N : ℕ) (s : L → ℝ) (ω : Ω) :
    S.empHinge w (fun i => v i ω) N s = emp v N (S.hinge w s) ω := rfl

variable [DecidableEq L]

/-- The increment of `Ĥ` is the increment of `H` plus the centered part. -/
lemma empHinge_sub (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (w : L → ℝ)
    (v : ℕ → Ω → V m) (N : ℕ) {δ : L → ℝ} (hδ : ∀ l, 0 < S.P.spread l (S.z (S.s₀ + δ))) (ω : Ω) :
    S.empHinge w (fun i => v i ω) N (S.s₀ + δ) - S.empHinge w (fun i => v i ω) N S.s₀ =
      (S.Hm w (S.s₀ + δ) - S.Hm w S.s₀) + (S.fam w).Dd S.μ v N δ ω := by
  have e1 : (S.fam w).hh δ = S.hinge w (S.s₀ + δ) := funext fun x => S.hh_eq w δ x
  have e2 : (S.fam w).hh 0 = S.hinge w S.s₀ := funext fun x => by
    rw [S.hh_eq w 0 x, add_zero]
  rw [Fam.Dd, e1, e2, cen, cen, integral_hinge_eq hS hM w hδ, integral_hinge_eq hS hM w h.pos₀,
    empHinge_eq, empHinge_eq]
  ring

/-- `∑_j δ_j ψ^tr_j`, written with the derivative of the unit vectors. -/
lemma sum_psiTr (h : S.Assumption1) (v : V m) (δ : L → ℝ) :
    ∑ j, δ j * S.psiTr v j = ∑ k, S.psi v k * (δ k - ⟪v, S.dd k (S.Y δ)⟫_ℝ) := by
  have e1 : ∀ k, ⟪v, S.dd k (S.Y δ)⟫_ℝ = ∑ j, δ j * ⟪v, S.dd k (S.Y (Pi.single j 1))⟫_ℝ := by
    intro k
    have h1 : δ = ∑ j, δ j • (Pi.single j 1 : L → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single δ]
      exact Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [h1]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  simp only [psiTr, fun k => S.fderiv_err (h.pos₀ k) v, mul_sub, Finset.sum_sub_distrib, e1,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Display (6) of the note.** With the hazards as weights, the derivative of the hinge function is
`-ψ^tr / κ`. -/
lemma sc_eq (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) (δ : L → ℝ) (v : V m) :
    (S.fam S.haz).sc δ v = -S.κ⁻¹ * ∑ j, δ j * S.psiTr v j := by
  rw [sum_psiTr h, Finset.mul_sum]
  unfold Fam.sc
  refine Finset.sum_congr rfl fun k _ => ?_
  change S.haz k * indF feat (S.thr k S.s₀) (S.Dthr k δ) v = _
  rw [indF, inner_thr, inner_Dthr, psi, ind, h.g_eq hp k]
  have h1 := h.κ_pos.ne'
  have h2 := (hp k).ne'
  by_cases h3 : S.s₀ k < S.err k (S.z S.s₀) v
  · rw [ite_eq_left (sub_pos.2 h3), ite_eq_left h3]; field_simp; ring
  · rw [ite_eq_right (by linarith), ite_eq_right h3]; ring

end Setup
end Learn
end SL

end

section

/-! Measurability, second moments and the mean of `ψ^tr`, and the fixed quantities of the comparison. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]

lemma psiTr_eq (h : S.Assumption1) (v : V m) (l : L) : S.psiTr v l =
    S.psi v l - ∑ k, S.psi v k * ⟪v, S.dd k (S.Y (Pi.single l 1))⟫_ℝ := by
  simp only [psiTr, fun k => S.fderiv_err (h.pos₀ k) v]

omit [Fintype L] in
lemma psi_bdd (S : Setup n m J L d) (v : V m) (k : L) : |S.psi v k| ≤ |S.g k / S.p k| := by
  rw [psi, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  unfold ind
  split_ifs <;> simp

lemma memLp_psi_mul (hS : S.Law) (hM : S.Moments) (k : L) (x : V m) :
    MemLp (fun v => S.psi v k * ⟪v, x⟫_ℝ) 2 S.μ := by
  have := hS.prob
  have h1 : Measurable fun v => S.psi v k * ⟪v, x⟫_ℝ := (measurable_psi k).mul (by fun_prop)
  have h2 : Integrable (fun v : V m => (S.g k / S.p k) ^ 2 * ⟪v, x⟫_ℝ ^ 2) S.μ :=
    (memLp_inner hM.memLp x).integrable_sq.const_mul _
  refine memLp_of_sq_le h1 h2 fun v => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact sq_le_sq.2 (S.psi_bdd v k)

lemma measurable_psiTr (h : S.Assumption1) (l : L) : Measurable fun v => S.psiTr v l := by
  simp only [psiTr_eq h]
  exact (measurable_psi l).sub (Finset.measurable_sum _ fun k _ =>
    (measurable_psi k).mul (by fun_prop))

lemma memLp_psiTr (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (l : L) :
    MemLp (fun v => S.psiTr v l) 2 S.μ := by
  have := hS.prob
  simp only [psiTr_eq h]
  exact (memLp_psi l).sub (memLp_finsetSum _ fun k _ => memLp_psi_mul hS hM k _)

/-- **The indicator times the derivative of the error has mean zero**, for spherical data. -/
lemma mean_psi_mul (h : S.Assumption1) (hS : S.Law) (k : L) (x : V n) :
    ∫ v, S.psi v k * ⟪v, S.dd k x⟫_ℝ ∂S.μ = 0 := by
  classical
  have h1 := integral_orth hS.spherical (S.inner_dd (h.pos₀ k) x)
    fun t => S.g k / S.p k * if S.s₀ k < t then 1 else 0
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun v => ?_)) h1
  simp only [psi, ind, err_eq]

/-- `E ψ^tr = g`. -/
lemma mean_psiTr (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) (l : L) :
    ∫ v, S.psiTr v l ∂S.μ = S.g l := by
  have := hS.prob
  simp only [psiTr_eq h]
  have hI : ∀ k, Integrable (fun v => S.psi v k * ⟪v, S.dd k (S.Y (Pi.single l 1))⟫_ℝ) S.μ :=
    fun k => (memLp_psi_mul hS hM k _).integrable (by norm_num)
  rw [integral_sub ((memLp_psi l).integrable (by norm_num)) (integrable_finsetSum _ fun k _ => hI k),
    integral_finsetSum _ fun k _ => hI k, hS.mean_psi h l]
  simp only [mean_psi_mul h hS, Finset.sum_const_zero, sub_zero]

/-! ### The fixed quantities -/

/-- `δ ↦ gᵀ δ`. -/
noncomputable def gL (S : Setup n m J L d) : (L → ℝ) →L[ℝ] ℝ :=
  ∑ l, S.g l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l

lemma gL_apply (δ : L → ℝ) : S.gL δ = S.g ⬝ᵥ δ := by
  simp [gL, _root_.sum_apply, dotProduct]

/-- `(x, y) ↦ xᵀ 𝒜 y`. -/
noncomputable def AL (S : Setup n m J L d) : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ S.cost) S.s₀ + ∑ l, (S.g l * S.haz l) •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l)

lemma AL_apply (x y : L → ℝ) : S.AL x y =
    fderiv ℝ (fderiv ℝ S.cost) S.s₀ x y + ∑ l, S.g l * S.haz l * x l * y l := by
  simp only [AL, _root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

lemma AL_eq (x y : L → ℝ) : S.AL x y = x ⬝ᵥ S.A *ᵥ y := by
  have h1 : fderiv ℝ (fderiv ℝ S.cost) S.s₀ x y = ∑ l, x l *
      fderiv ℝ (fderiv ℝ S.cost) S.s₀ (Pi.single l 1) y := by
    have h1 : x = ∑ k, x k • (Pi.single k 1 : L → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      exact Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => rw [h1, map_sum]
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [AL_apply, A, Matrix.add_mulVec, dotProduct_add, h1]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by rw [hess_mulVec]
  · exact Finset.sum_congr rfl fun l _ => by rw [Matrix.mulVec_diagonal]; ring

lemma AL_symm (h : S.Assumption1) (x y : L → ℝ) : S.AL x y = S.AL y x := by
  rw [AL_apply, AL_apply, h.smooth_cost.isSymmSndFDerivAt (by simp) x y]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- `𝒜` is bounded below on the kernel of `g`. -/
lemma exists_coercive (h : S.Assumption1) :
    ∃ c > 0, ∀ w : L → ℝ, S.gL w = 0 → c * ‖w‖ ^ 2 ≤ S.AL w w := by
  have hpos : ∀ w : L → ℝ, S.gL w = 0 → w ≠ 0 → 0 < S.AL w w := by
    intro w hw hw0
    rw [gL_apply] at hw
    obtain ⟨y, rfl⟩ := (h.span w).1 hw
    rw [AL_eq, quad_restr]
    have hy : y ≠ 0 := fun hy => hw0 (by rw [hy, Matrix.mulVec_zero])
    simpa using h.posDef_A.dotProduct_mulVec_pos hy
  have hK : IsCompact (Metric.sphere (0 : L → ℝ) 1 ∩ {w | S.gL w = 0}) :=
    (isCompact_sphere _ _).inter_right (isClosed_eq S.gL.continuous continuous_const)
  have hc : Continuous fun w : L → ℝ => S.AL w w := by fun_prop
  have scale : ∀ c, 0 < c → (∀ w ∈ Metric.sphere (0 : L → ℝ) 1 ∩ {w | S.gL w = 0}, c ≤ S.AL w w) →
      ∀ w : L → ℝ, S.gL w = 0 → c * ‖w‖ ^ 2 ≤ S.AL w w := by
    intro c _ hcK w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h1 := hcK (‖w‖⁻¹ • w) ⟨by simp [norm_smul, hn.ne'], by
      change S.gL _ = 0; rw [map_smul, hw, smul_zero]⟩
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h1
    linarith
  rcases (Metric.sphere (0 : L → ℝ) 1 ∩ {w | S.gL w = 0}).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, scale 1 one_pos fun w hw => by rw [he] at hw; exact hw.elim⟩
  · obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    have hw1 : w₀ ≠ 0 := fun h0 => by have := hw₀.1; simp [h0] at this
    exact ⟨S.AL w₀ w₀, hpos w₀ hw₀.2 hw1, scale _ (hpos w₀ hw₀.2 hw1) fun w hw => hmin hw⟩

/-- The fixed quantities of the comparison for trained sets. -/
noncomputable def cfg [Nonempty L] (h : S.Assumption1) : Cfg (L → ℝ) where
  g := S.gL
  u := (∑ l, S.g l)⁻¹ • 1
  κ := S.κ
  A := S.AL
  c := (exists_coercive h).choose
  gu := by
    have h1 : 0 < ∑ l, S.g l := Finset.sum_pos (fun l _ => h.price_pos l) Finset.univ_nonempty
    rw [map_smul, gL_apply, dotProduct_one, smul_eq_mul, inv_mul_cancel₀ h1.ne']
  κ_pos := h.κ_pos
  symm := AL_symm h
  c_pos := (exists_coercive h).choose_spec.1
  pos := (exists_coercive h).choose_spec.2

end Setup
end Learn
end SL

end

section

/-! The random functions of the note satisfy `Stoch`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

set_option linter.unusedSectionVars false

namespace SL
namespace Learn
namespace Setup

open SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {n m d : ℕ} {J L : Type*} {S : Setup n m J L d} [Fintype L] [DecidableEq L]

/-- Everything that holds in a ball around `s⋆`. -/
lemma exists_ball (h : S.Assumption1) : ∃ ρ > 0, ∀ δ : L → ℝ, ‖δ‖ ≤ ρ →
    ContinuousAt S.z (S.s₀ + δ) ∧ ∀ l, 0 < S.P.spread l (S.z (S.s₀ + δ)) := by
  have h1 : ∀ᶠ s in 𝓝 S.s₀, ContinuousAt S.z s :=
    (h.smooth_z.eventually (by norm_num)).mono fun s hs => hs.continuousAt
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and h.spread_pos)
  refine ⟨ρ / 2, by positivity, fun δ hδ => hb ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left]; linarith

lemma continuousAt_hinge (w : L → ℝ) {s : L → ℝ} (hz : ContinuousAt S.z s)
    (hs : ∀ l, 0 < S.P.spread l (S.z s)) (v : V m) : ContinuousAt (fun s => S.hinge w s v) s := by
  unfold hinge
  refine tendsto_finsetSum _ fun l _ => ?_
  simp only [err_eq]
  have h1 : ContinuousAt (fun s => S.dirz l (S.z s)) s :=
    ContinuousAt.comp (f := S.z) (g := S.dirz l) (S.contDiffAt_dirz (hs l)).continuousAt hz
  have h2 : ContinuousAt (fun s => ⟪v, S.dirz l (S.z s)⟫_ℝ - s l) s :=
    (continuousAt_const.inner h1).sub (continuous_apply l).continuousAt
  have h3 : ContinuousAt (fun s => max 0 (⟪v, S.dirz l (S.z s)⟫_ℝ - s l)) s :=
    Tendsto.max (tendsto_const_nhds (x := (0 : ℝ))) h2
  exact h3.const_mul (w l)

lemma continuousAt_empHinge (w : L → ℝ) {s : L → ℝ} (hz : ContinuousAt S.z s)
    (hs : ∀ l, 0 < S.P.spread l (S.z s)) (x : ℕ → V m) (N : ℕ) :
    ContinuousAt (fun s => S.empHinge w x N s) s := by
  unfold empHinge
  exact ContinuousAt.div_const (tendsto_finsetSum _ fun i _ => continuousAt_hinge w hz hs (x i)) _

/-- Second-order expansion of the cost. -/
lemma cost_taylor (h : S.Assumption1) : ∀ ω > 0, ∃ ρ > 0, ∀ δ : L → ℝ, ‖δ‖ ≤ ρ →
    |S.cost (S.s₀ + δ) - S.cost S.s₀ - S.gL δ -
      1 / 2 * fderiv ℝ (fderiv ℝ S.cost) S.s₀ δ δ| ≤ ω * ‖δ‖ ^ 2 := by
  intro ω hω
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 ((taylor_two h.smooth_cost).def hω)
  refine ⟨ρ / 2, by positivity, fun δ hδ => ?_⟩
  have h1 := hb (y := S.s₀ + δ) (by rw [dist_eq_norm, add_sub_cancel_left]; linarith)
  rw [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, norm_norm] at h1
  have h2 : fderiv ℝ S.cost S.s₀ δ = S.gL δ := by
    rw [gL_apply]
    conv_lhs => rw [← Finset.univ_sum_single δ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Pi.single k (δ k) = δ k • (Pi.single k 1 : L → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
  rwa [h2] at h1

/-- Second-order expansion of `H` with the hazards as weights,
`κ (H(s⋆ + δ) - H(s⋆)) = -gᵀδ + ½ ∑ g_l λ_l δ_l² + o(|δ|²)`. -/
lemma Hm_taylor (h : S.Assumption1) (hS : S.Law) (hM : S.Moments) : ∀ ω > 0, ∃ ρ > 0,
    ∀ δ : L → ℝ, ‖δ‖ ≤ ρ → |S.κ * (S.Hm S.haz (S.s₀ + δ) - S.Hm S.haz S.s₀) + S.gL δ -
      1 / 2 * ∑ l, S.g l * S.haz l * δ l * δ l| ≤ ω * ‖δ‖ ^ 2 := by
  have := hS.prob
  have hp := hS.p_pos h
  intro ω hω
  set c := ω / (S.κ * (∑ l, S.haz l + 1)) with hc
  have hs : 0 ≤ ∑ l, S.haz l := Finset.sum_nonneg fun l _ => (h.haz_pos hp l).le
  have hκ := h.κ_pos
  have hc0 : 0 < c := by positivity
  have h1 : ∀ᶠ δ in 𝓝 (0 : L → ℝ), ∀ l, |mexc S.μ (S.s₀ l + δ l) - mexc S.μ (S.s₀ l) +
      S.T (S.s₀ l) * δ l + 1 / 2 * deriv S.T (S.s₀ l) * δ l ^ 2| ≤ c * |δ l| ^ 2 := by
    refine eventually_all.2 fun l => ?_
    have h2 := (mexc_taylor hS.spherical hM.memLp hS.tail (S.norm_dirz (h.pos₀ l))
      (h.smooth_tail l)).def hc0
    have h3 : Tendsto (fun δ : L → ℝ => S.s₀ l + δ l) (𝓝 0) (𝓝 (S.s₀ l)) := by
      have : Continuous fun δ : L → ℝ => S.s₀ l + δ l := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h3.eventually h2] with δ hδ
    rwa [add_sub_cancel_left, Real.norm_eq_abs, norm_pow, norm_norm, Real.norm_eq_abs] at hδ
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ρ / 2, by positivity, fun δ hδ => ?_⟩
  have h2 := hb (y := δ) (by rw [dist_zero_right]; linarith)
  have e : S.κ * (S.Hm S.haz (S.s₀ + δ) - S.Hm S.haz S.s₀) + S.gL δ -
      1 / 2 * ∑ l, S.g l * S.haz l * δ l * δ l = ∑ l, S.κ * S.haz l *
        (mexc S.μ (S.s₀ l + δ l) - mexc S.μ (S.s₀ l) + S.T (S.s₀ l) * δ l +
          1 / 2 * deriv S.T (S.s₀ l) * δ l ^ 2) := by
    rw [gL_apply, dotProduct, Hm, Hm, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e1 : S.g l = S.κ * S.haz l * S.T (S.s₀ l) := h.g_eq hp l
    have e2 : S.κ * deriv S.T (S.s₀ l) = -S.g l := by rw [h.crit l]; ring
    rw [Pi.add_apply]
    linear_combination δ l * e1 - 1 / 2 * S.haz l * δ l ^ 2 * e2
  rw [e]
  have hn : ∀ l, |δ l| ≤ ‖δ‖ := fun l => norm_le_pi_norm δ l
  calc _ ≤ ∑ l, S.κ * S.haz l * (c * ‖δ‖ ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        have h3 := h.haz_pos hp l
        rw [abs_mul, abs_of_pos (by positivity : 0 < S.κ * S.haz l)]
        have := hn l
        exact mul_le_mul_of_nonneg_left ((h2 l).trans (by gcongr)) (by positivity)
    _ = S.κ * (∑ l, S.haz l) * c * ‖δ‖ ^ 2 := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ ω * ‖δ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_pos hω hκ]

end Setup
end Learn
end SL

end
