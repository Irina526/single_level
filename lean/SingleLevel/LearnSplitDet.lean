import SingleLevel.LearnSplitCalc

/-! The deterministic part of part (a) of the theorem of `research_group/learnmult_theorem/theorem.tex`:
from an error vector to the loss. If `θ ∂_l C(s) / λ_l = T(s_l) + e_l` for all `l` and `R(s) = R(s⋆)`, then
`s - s⋆ = O(|e|)` and `C(s) - C(s⋆) = ½ x̂ᵀ ℋ_B x̂ + o(|e|²)` with `x̂ = 𝒜_B⁻¹ Bᵀ ((g_l / p_l) e_l)_l`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

namespace SL
namespace Learn
namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

lemma Assumption1.contDiff_R (h : S.Assumption1) : ContDiffAt ℝ 2 S.R S.s₀ :=
  ContDiffAt.sum fun l _ => (h.smooth_tail l).comp S.s₀ (contDiffAt_apply ℝ (fun _ => ℝ) l S.s₀)

/-- The second derivative of `R` at `s⋆` is `diag(T''(s⋆_l))`. -/
lemma Assumption1.hess_R (h : S.Assumption1) (δ : L → ℝ) :
    fderiv ℝ (fderiv ℝ S.R) S.s₀ δ δ = ∑ l, deriv (deriv S.T) (S.s₀ l) * δ l ^ 2 := by
  let pr : L → ((L → ℝ) →L[ℝ] ℝ) := fun l => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l
  have h1 : fderiv ℝ S.R =ᶠ[𝓝 S.s₀] fun s => ∑ l, deriv S.T (s l) • pr l := by
    have : ∀ᶠ s in 𝓝 S.s₀, ∀ l, DifferentiableAt ℝ S.T (s l) := eventually_all.2 fun l =>
      ((continuous_apply l).tendsto S.s₀).eventually
        (((h.smooth_tail l).eventually (by norm_num)).mono fun x hx =>
          hx.differentiableAt (by norm_num))
    filter_upwards [this] with s hs
    exact (HasFDerivAt.fun_sum fun l _ =>
      (hs l).hasDerivAt.comp_hasFDerivAt s (pr l).hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun s : L → ℝ => ∑ l, deriv S.T (s l) • pr l)
      (∑ l, (deriv (deriv S.T) (S.s₀ l) • pr l).smulRight (pr l)) S.s₀ := by
    refine HasFDerivAt.fun_sum fun l _ => ?_
    have h3 : HasDerivAt (deriv S.T) (deriv (deriv S.T) (S.s₀ l)) (S.s₀ l) :=
      (((h.smooth_tail l).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt
    exact (h3.comp_hasFDerivAt S.s₀ (pr l).hasFDerivAt).smul_const (pr l)
  rw [h1.fderiv_eq, h2.fderiv, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [pr]; ring

/-- `δᵀ ℋ δ` is the second derivative of `q = C + κ R` at `s⋆`. -/
lemma Assumption1.quad_H (h : S.Assumption1) (δ : L → ℝ) :
    δ ⬝ᵥ S.H *ᵥ δ = fderiv ℝ (fderiv ℝ S.cost) S.s₀ δ δ +
      S.κ * fderiv ℝ (fderiv ℝ S.R) S.s₀ δ δ := by
  rw [H, Matrix.add_mulVec, dotProduct_add, hess_quad, h.hess_R, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_diagonal]; ring

/-- Equation (2) of the note for every `s` near `s⋆`, also with `R(s) ≠ P`. -/
lemma Assumption1.loss_taylor (h : S.Assumption1) :
    (fun s => S.cost s - S.cost S.s₀ + S.κ * (S.R s - S.R S.s₀) -
      1 / 2 * ((s - S.s₀) ⬝ᵥ S.H *ᵥ (s - S.s₀))) =o[𝓝 S.s₀] fun s => ‖s - S.s₀‖ ^ 2 := by
  refine ((taylor_two h.smooth_cost).add ((taylor_two h.contDiff_R).const_mul_left S.κ)).congr_left
    fun s => ?_
  have h1 : fderiv ℝ S.cost S.s₀ (s - S.s₀) = S.g ⬝ᵥ (s - S.s₀) := by
    conv_lhs => rw [← Finset.univ_sum_single (s - S.s₀), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Pi.single k ((s - S.s₀) k) = (s - S.s₀) k • (Pi.single k 1 : L → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
  have h2 : S.κ * fderiv ℝ S.R S.s₀ (s - S.s₀) = -(S.g ⬝ᵥ (s - S.s₀)) := by
    have := h.κ_pos.ne'
    rw [h.strict_R.hasFDerivAt.fderiv, _root_.sum_apply, Finset.mul_sum, dotProduct,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; field_simp
  rw [h.quad_H, h1]
  linear_combination -h2

/-- The equation of a price split with the error `e`, that is `θ ∂_l C(s) / λ_l = T(s_l) + e_l`, together
with `R(s) = P`. -/
def Sol (S : Setup n m J L d) (e s : L → ℝ) (θ : ℝ) : Prop :=
  (∀ l, θ * S.w s l = S.T (s l) + e l) ∧ S.R s = S.R S.s₀

lemma Sol.F_eq {e s : L → ℝ} {θ : ℝ} (h : S.Sol e s θ) : S.F (s, θ) = (e, S.R S.s₀) :=
  Prod.ext (funext fun l => by simp [F, h.1 l]) h.2

/-- `F(s⋆, 1/κ) = 0`. -/
lemma Assumption1.sol₀ (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) : S.Sol 0 S.s₀ S.κ⁻¹ := by
  refine ⟨fun l => ?_, rfl⟩
  have h1 := h.κ_pos.ne'
  have h2 := (h.haz_pos hp l).ne'
  have h3 : S.w S.s₀ l = S.g l / S.haz l := rfl
  rw [h3, h.g_eq hp l, Pi.zero_apply, add_zero]
  field_simp
  rfl

/-- **Rate, deterministic part.** A solution near `s⋆` with a small error `e` is within `K |e|` of
`(s⋆, 1/κ)`. Nothing is assumed on `θ`. -/
theorem Assumption1.rate [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∃ K > 0, ∃ ρ > 0, ∀ s ∈ 𝒰, ∀ θ e, S.Sol e s θ → ‖e‖ ≤ ρ →
      ‖s - S.s₀‖ ≤ K * ‖e‖ ∧ |θ - S.κ⁻¹| ≤ K * ‖e‖ := by
  -- the bound for `(s, θ)` near `(s⋆, 1/κ)`
  have hF := (h.strict_F hp).hasFDerivAt
  rw [← h.eF_coe hp] at hF
  obtain ⟨K, hK, hKb⟩ := (hF.isTheta_sub (h.eF hp).toHomeomorph.isInducing).2.exists_pos
  -- `θ` is close to `1/κ` if `s` is close to `s⋆` and `e` is small
  obtain ⟨l⟩ := ‹Nonempty L›
  have hw : S.w S.s₀ l ≠ 0 := (div_pos (h.price_pos l) (h.haz_pos hp l)).ne'
  have hcont : ContinuousAt (fun q : (L → ℝ) × (L → ℝ) =>
      ((q.1, (S.T (q.1 l) + q.2 l) / S.w q.1 l) : (L → ℝ) × ℝ)) (S.s₀, 0) := by
    have h1 : ContinuousAt (fun q : (L → ℝ) × (L → ℝ) => S.w q.1 l) (S.s₀, 0) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun s => S.w s l)
        (((h.strict_dcost l).continuousAt).div_const _) continuousAt_fst
    have h2 : ContinuousAt (fun q : (L → ℝ) × (L → ℝ) => S.T (q.1 l)) (S.s₀, 0) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun s : L → ℝ => S.T (s l))
        (h.strict_tail_comp l).continuousAt continuousAt_fst
    exact continuousAt_fst.prodMk ((h2.add (by fun_prop)).div h1 hw)
  have hval : (S.T (S.s₀ l) + (0 : L → ℝ) l) / S.w S.s₀ l = S.κ⁻¹ := by
    rw [div_eq_iff hw]; exact ((h.sol₀ hp).1 l).symm
  have h3 := hcont.eventually (p := fun x => ‖x - (S.s₀, S.κ⁻¹)‖ ≤ K * ‖S.F x - S.F (S.s₀, S.κ⁻¹)‖)
    (by simp only [hval]; exact hKb.bound)
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := h3
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  have hwne : ∀ᶠ s in 𝓝 S.s₀, S.w s l ≠ 0 :=
    (((h.strict_dcost l).continuousAt).div_const (S.haz l)).eventually_ne hw
  refine ⟨_, hpa.and hwne, K, hK, ρ / 2, half_pos hρ, fun s hs θ e hsol he => ?_⟩
  have h4 := hab hs.1 (hball e (by rw [mem_ball_zero_iff]; linarith))
  have h5 : (S.T (s l) + e l) / S.w s l = θ := by
    rw [div_eq_iff hs.2]; exact (hsol.1 l).symm
  have h6 : S.F (s, θ) - S.F (S.s₀, S.κ⁻¹) = (e, 0) := by
    rw [hsol.F_eq, (h.sol₀ hp).F_eq]; simp
  simp only [h5, h6] at h4
  have h7 : ‖((e, 0) : (L → ℝ) × ℝ)‖ = ‖e‖ := by simp [Prod.norm_def]
  rw [h7] at h4
  exact ⟨(norm_fst_le _).trans h4, (norm_snd_le _).trans h4⟩

lemma Assumption1.norm_Bx [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    ∃ M > 0, ∀ (v : (L → ℝ) × ℝ) (e : L → ℝ), ‖v.1 - S.B *ᵥ S.xlin e‖ ≤ M * ‖S.F' v - (e, 0)‖ := by
  let G : ((L → ℝ) × ℝ) →L[ℝ] ((L → ℝ) × ℝ) := (h.eF hp).symm
  refine ⟨‖G‖ + 1, by positivity, fun v e => ?_⟩
  have h1 : S.F' ((h.eF hp).symm (e, 0)) = (e, 0) := (h.eF hp).apply_symm_apply _
  have h2 := h.solve hp h1
  have h3 : v - (h.eF hp).symm (e, 0) = (h.eF hp).symm (S.F' v - (e, 0)) := by
    rw [map_sub]; congr 1; exact ((h.eF hp).symm_apply_apply v).symm
  have h4 := congrArg Prod.fst h3
  rw [Prod.fst_sub, h2] at h4
  rw [h4]
  refine (norm_fst_le _).trans ?_
  refine (G.le_opNorm (S.F' v - (e, 0))).trans ?_
  gcongr
  linarith

omit [DecidableEq L] in
lemma quad_restr (S : Setup n m J L d) (M : Matrix L L ℝ) (x : Fin d → ℝ) :
    (S.B *ᵥ x) ⬝ᵥ M *ᵥ (S.B *ᵥ x) = x ⬝ᵥ S.restr M *ᵥ x := by
  rw [restr, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x,
    Matrix.vecMul_transpose]

/-- The quadratic form `δ ↦ δᵀ ℋ δ` as a continuous bilinear map. -/
lemma Assumption1.exists_quad (h : S.Assumption1) :
    ∃ Q : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ, ∀ δ, δ ⬝ᵥ S.H *ᵥ δ = Q δ δ :=
  ⟨fderiv ℝ (fderiv ℝ S.cost) S.s₀ + S.κ • fderiv ℝ (fderiv ℝ S.R) S.s₀, fun δ => by
    rw [h.quad_H]; rfl⟩

/-- **From an error vector to the loss.** For every `K` and every `η > 0` there is a `ρ > 0` such that
every solution with `|s - s⋆| ≤ K |e|`, `|θ - 1/κ| ≤ K |e|` and `|e| ≤ ρ` has
`|s - s⋆ - B x̂(e)| ≤ η |e|` and `|C(s) - C(s⋆) - ½ x̂(e)ᵀ ℋ_B x̂(e)| ≤ η |e|²`. -/
theorem Assumption1.expansion [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) {K : ℝ}
    (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ s θ e, S.Sol e s θ → ‖s - S.s₀‖ ≤ K * ‖e‖ → |θ - S.κ⁻¹| ≤ K * ‖e‖ → ‖e‖ ≤ ρ →
      ‖(s - S.s₀) - S.B *ᵥ S.xlin e‖ ≤ η * ‖e‖ ∧ |S.cost s - S.cost S.s₀ - 1 / 2 * (S.xlin e ⬝ᵥ S.restr S.H *ᵥ S.xlin e)| ≤ η * ‖e‖ ^ 2 := by
  obtain ⟨M, hM, hMb⟩ := h.norm_Bx hp
  obtain ⟨Q, hQ⟩ := h.exists_quad
  -- constants: `c₁` for the linearization of `F`, `c₂` for the second order expansion of the loss
  have hc₂ : 0 < η / (2 * K ^ 2) := by positivity
  set N := ‖Q‖ * M * (K + (K + M)) + M + 1 with hN
  have hNpos : 0 < N := by positivity
  have hc₁ : 0 < min 1 (η / N) / K := by positivity
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.strict_F hp).hasFDerivAt.isLittleO.def hc₁)
  obtain ⟨ρ₂, hρ₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h.loss_taylor.def hc₂)
  refine ⟨min ρ₁ ρ₂ / (2 * K), by positivity, fun s θ e hsol hs hθ he => ?_⟩
  have he0 : 0 ≤ ‖e‖ := norm_nonneg e
  have hKe : K * ‖e‖ < min ρ₁ ρ₂ := by
    rw [le_div_iff₀ (by positivity)] at he
    have : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
    nlinarith
  have hx : ‖(s, θ) - (S.s₀, S.κ⁻¹)‖ ≤ K * ‖e‖ := by
    rw [Prod.norm_def]; exact max_le hs hθ
  have h3 := h1 (s, θ) (by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hx.trans_lt hKe).trans_le (min_le_left _ _))
  have h4 := h2 s (by
    rw [Metric.mem_ball, dist_eq_norm]; exact (hs.trans_lt hKe).trans_le (min_le_right _ _))
  have h6 : S.F (s, θ) - S.F (S.s₀, S.κ⁻¹) = (e, 0) := by
    rw [hsol.F_eq, (h.sol₀ hp).F_eq]; simp
  rw [h6, norm_sub_rev] at h3
  -- the distance of `s - s⋆` from `B x̂`
  have h5 : ‖(s - S.s₀) - S.B *ᵥ S.xlin e‖ ≤ M * (min 1 (η / N) * ‖e‖) := by
    refine (hMb ((s, θ) - (S.s₀, S.κ⁻¹)) e).trans ?_
    gcongr
    refine h3.trans ?_
    calc min 1 (η / N) / K * ‖(s, θ) - (S.s₀, S.κ⁻¹)‖ ≤ min 1 (η / N) / K * (K * ‖e‖) := by gcongr
      _ = min 1 (η / N) * ‖e‖ := by field_simp
  have h7 : ‖S.B *ᵥ S.xlin e‖ ≤ (K + M) * ‖e‖ := by
    have h8 : ‖S.B *ᵥ S.xlin e‖ ≤ ‖s - S.s₀‖ + ‖(s - S.s₀) - S.B *ᵥ S.xlin e‖ := by
      rw [norm_sub_rev (s - S.s₀)]
      simpa using norm_add_le (s - S.s₀) (S.B *ᵥ S.xlin e - (s - S.s₀))
    have h9 : M * (min 1 (η / N) * ‖e‖) ≤ M * (1 * ‖e‖) := by
      gcongr; exact min_le_left _ _
    linarith
  have h8 := quad_diff Q (s - S.s₀) (S.B *ᵥ S.xlin e)
  have h9 : ‖Q‖ * ‖(s - S.s₀) - S.B *ᵥ S.xlin e‖ * (‖s - S.s₀‖ + ‖S.B *ᵥ S.xlin e‖) ≤ η * ‖e‖ ^ 2 := by
    calc _ ≤ ‖Q‖ * (M * (η / N * ‖e‖)) * (K * ‖e‖ + (K + M) * ‖e‖) := by
          gcongr
          refine h5.trans ?_
          gcongr
          exact min_le_right _ _
      _ = (N - M - 1) / N * (η * ‖e‖ ^ 2) := by rw [hN]; field_simp; ring
      _ ≤ 1 * (η * ‖e‖ ^ 2) := by
          gcongr
          rw [div_le_one hNpos]; linarith
      _ = _ := one_mul _
  refine ⟨?_, ?_⟩
  · calc _ ≤ M * (η / N * ‖e‖) := h5.trans (by gcongr; exact min_le_right _ _)
      _ = M / N * (η * ‖e‖) := by ring
      _ ≤ 1 * (η * ‖e‖) := by
          gcongr
          rw [div_le_one hNpos, hN]
          have : 0 ≤ ‖Q‖ * M * (K + (K + M)) := by positivity
          linarith
      _ = _ := one_mul _
  rw [← quad_restr, hQ]
  rw [hsol.2, sub_self, mul_zero, add_zero, hQ, Real.norm_eq_abs, norm_pow, norm_norm] at h4
  have h10 : η / (2 * K ^ 2) * ‖s - S.s₀‖ ^ 2 ≤ η / 2 * ‖e‖ ^ 2 := by
    calc _ ≤ η / (2 * K ^ 2) * (K * ‖e‖) ^ 2 := by gcongr
      _ = _ := by field_simp
  have h11 := h8.trans h9
  rw [abs_le] at h4 h11 ⊢
  constructor <;> linarith [h4.1, h4.2, h11.1, h11.2]

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.rate
#print axioms SL.Learn.Setup.Assumption1.expansion
