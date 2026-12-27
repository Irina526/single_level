import SingleLevel.LearnDefs

/-! Calculus for part (a) of the theorem of `research_group/learnmult_theorem/theorem.tex`. The second
order expansion of a function with two continuous derivatives, and the derivatives of cost, risk and
prices at `s⋆`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics

namespace SL
namespace Learn

/-- Second order expansion with a remainder `o(|x - x₀|²)`. -/
lemma taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hf : ContDiffAt ℝ 2 f x₀) :
    (fun x => f x - f x₀ - fderiv ℝ f x₀ (x - x₀) -
      1 / 2 * fderiv ℝ (fderiv ℝ f) x₀ (x - x₀) (x - x₀)) =o[𝓝 x₀] fun x => ‖x - x₀‖ ^ 2 := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x₀) x₀ :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ f) x₀ v w = fderiv ℝ (fderiv ℝ f) x₀ w v :=
    fun v w => hf.isSymmSndFDerivAt (by simp) v w
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by norm_num)).mono fun x hx => hx.differentiableAt (by norm_num)
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hdiff.and (hD.isLittleO.def hε))
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  set D := fderiv ℝ f
  set Q := fderiv ℝ D x₀
  have hsub : Metric.closedBall x₀ ‖x - x₀‖ ⊆ Metric.ball x₀ r := fun y hy => by
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at hx ⊢
    rw [dist_eq_norm] at hx
    exact hy.trans_lt hx
  let G : E → ℝ := fun y => f y - D x₀ (y - x₀) - 1 / 2 * Q (y - x₀) (y - x₀)
  have hG : ∀ y ∈ Metric.closedBall x₀ ‖x - x₀‖,
      HasFDerivWithinAt G (D y - D x₀ - Q (y - x₀)) (Metric.closedBall x₀ ‖x - x₀‖) y := by
    intro y hy
    have h1 : HasFDerivAt f (D y) y := (hball y (hsub hy)).1.hasFDerivAt
    have h0 : HasFDerivAt (fun y => y - x₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x₀
    have h2 : HasFDerivAt (fun y => D x₀ (y - x₀)) ((D x₀).comp (ContinuousLinearMap.id ℝ E)) y :=
      (D x₀).hasFDerivAt.comp y h0
    have h3 : HasFDerivAt (fun y => Q (y - x₀)) (Q.comp (ContinuousLinearMap.id ℝ E)) y :=
      Q.hasFDerivAt.comp y h0
    have h4 := (h1.sub h2).sub ((h3.clm_apply h0).const_mul (1 / 2 : ℝ))
    refine HasFDerivAt.hasFDerivWithinAt (h4.congr_fderiv ?_)
    ext w
    simp [hsymm w y, hsymm w x₀]
    ring
  have key := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hG
    (C := ε * ‖x - x₀‖) (fun y hy => by
      refine ((hball y (hsub hy)).2).trans ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      gcongr) (Metric.mem_closedBall_self (norm_nonneg _))
      (show x ∈ _ by rw [Metric.mem_closedBall, dist_eq_norm])
  have hGG : G x - G x₀ = f x - f x₀ - D x₀ (x - x₀) - 1 / 2 * Q (x - x₀) (x - x₀) := by
    simp only [G, sub_self, map_zero]; simp; ring
  rw [← hGG, norm_pow, norm_norm, sq, ← mul_assoc]
  exact key

/-- A quadratic form changes by at most `|a - b| (|a| + |b|)`. -/
lemma quad_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) : |Q a a - Q b b| ≤ ‖Q‖ * ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h : Q a a - Q b b = Q (a - b) a + Q b (a - b) := by simp
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h1 := Q.le_opNorm₂ (a - b) a
  have h2 := Q.le_opNorm₂ b (a - b)
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith

/-- Second derivatives as a matrix. -/
lemma hess_mulVec {L : Type*} [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ) (s δ : L → ℝ) (l : L) :
    (hess f s *ᵥ δ) l = fderiv ℝ (fderiv ℝ f) s (Pi.single l 1) δ := by
  conv_rhs => rw [← Finset.univ_sum_single δ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Pi.single k (δ k) = δ k • (Pi.single k 1 : L → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]
  rfl

lemma hess_quad {L : Type*} [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ) (s δ : L → ℝ) :
    δ ⬝ᵥ hess f s *ᵥ δ = fderiv ℝ (fderiv ℝ f) s δ δ := by
  have h : fderiv ℝ (fderiv ℝ f) s δ δ = ∑ l, δ l * fderiv ℝ (fderiv ℝ f) s (Pi.single l 1) δ := by
    have h1 : δ = ∑ k, δ k • (Pi.single k 1 : L → ℝ) := by
      conv_lhs => rw [← Finset.univ_sum_single δ]
      exact Finset.sum_congr rfl fun k _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    conv_lhs => enter [1]; rw [h1, map_sum]
    rw [_root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [h]
  exact Finset.sum_congr rfl fun l _ => by rw [hess_mulVec]


namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] (S : Setup n m J L d)

/-- `w_l(s) = ∂_l C(s) / λ_l`. -/
noncomputable def w (s : L → ℝ) (l : L) : ℝ := S.dcost s l / S.haz l

/-- The map `F` of the proof of part (a), with the opposite sign in the first `L` entries and without
the constant `P` in the last one. -/
noncomputable def F (x : (L → ℝ) × ℝ) : (L → ℝ) × ℝ :=
  (fun l => x.2 * S.w x.1 l - S.T (x.1 l), S.R x.1)

/-- The derivative (3) of `F` at `(s⋆, 1/κ)`. -/
noncomputable def F' : ((L → ℝ) × ℝ) →L[ℝ] ((L → ℝ) × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (fun l => (S.κ * S.haz l)⁻¹ * ((S.A *ᵥ x.1) l + S.κ * x.2 * S.g l),
        -S.κ⁻¹ * (S.g ⬝ᵥ x.1))
      map_add' := fun x y => by
        refine Prod.ext (funext fun l => ?_) ?_
        · simp [Matrix.mulVec_add]; ring
        · simp [dotProduct_add]; ring
      map_smul' := fun a x => by
        refine Prod.ext (funext fun l => ?_) ?_
        · simp [Matrix.mulVec_smul]; ring
        · simp [dotProduct_smul]; ring }

lemma F'_apply (x : (L → ℝ) × ℝ) :
    S.F' x = (fun l => (S.κ * S.haz l)⁻¹ * ((S.A *ᵥ x.1) l + S.κ * x.2 * S.g l),
        -S.κ⁻¹ * (S.g ⬝ᵥ x.1)) := rfl

variable {S}

/-- `p_l > 0` follows from `T ≥ 0` and `T'(s⋆_l) < 0`. -/
lemma Law.p_pos (hS : S.Law) (h : S.Assumption1) (l : L) : 0 < S.p l := by
  have := hS.prob
  have h0 : ∀ x, 0 ≤ S.T x := fun x => by
    obtain ⟨s, hs⟩ := h.spread_pos.exists
    have hne : S.P.B l (S.z s) ≠ 0 := norm_pos_iff.1 (hs l)
    rw [hS.tail ((‖S.P.B l (S.z s)‖)⁻¹ • S.P.B l (S.z s)) (by
      rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)) x]
    exact measureReal_nonneg
  refine (h0 _).lt_of_ne fun h1 => (h.deriv_tail l).ne ?_
  have : IsLocalMin S.T (S.s₀ l) := Filter.Eventually.of_forall fun x => by
    rw [← h1]; exact h0 x
  exact this.deriv_eq_zero

lemma Assumption1.haz_pos (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) (l : L) : 0 < S.haz l :=
  div_pos (neg_pos.2 (h.deriv_tail l)) (hp l)

/-- `g_l = κ λ_l p_l`. -/
lemma Assumption1.g_eq (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) (l : L) :
    S.g l = S.κ * S.haz l * S.p l := by
  rw [h.crit l, haz]; field_simp [(hp l).ne']

lemma Assumption1.deriv_eq (h : S.Assumption1) (l : L) : deriv S.T (S.s₀ l) = -S.κ⁻¹ * S.g l := by
  rw [h.crit l]; field_simp [h.κ_pos.ne']

lemma Assumption1.strict_tail (h : S.Assumption1) (l : L) :
    HasStrictDerivAt S.T (-S.κ⁻¹ * S.g l) (S.s₀ l) := by
  rw [← h.deriv_eq l]; exact (h.smooth_tail l).hasStrictDerivAt_deriv (by norm_num)

lemma Assumption1.strict_tail_comp (h : S.Assumption1) (l : L) :
    HasStrictFDerivAt (fun s : L → ℝ => S.T (s l))
      ((-S.κ⁻¹ * S.g l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l) S.s₀ :=
  (h.strict_tail l).comp_hasStrictFDerivAt S.s₀
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l).hasStrictFDerivAt

/-- `∇R(s⋆) = -g / κ`. -/
lemma Assumption1.strict_R (h : S.Assumption1) :
    HasStrictFDerivAt S.R
      (∑ l, (-S.κ⁻¹ * S.g l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) l) S.s₀ :=
  HasStrictFDerivAt.fun_sum fun l _ => h.strict_tail_comp l

lemma Assumption1.strict_dcost (h : S.Assumption1) (l : L) :
    HasStrictFDerivAt (fun s => S.dcost s l)
      ((fderiv ℝ (fderiv ℝ S.cost) S.s₀).flip (Pi.single l 1)) S.s₀ := by
  have h1 : HasStrictFDerivAt (fderiv ℝ S.cost) (fderiv ℝ (fderiv ℝ S.cost) S.s₀) S.s₀ :=
    (h.smooth_cost.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt_fderiv (by norm_num)
  refine (h1.clm_apply (hasStrictFDerivAt_const (Pi.single l (1 : ℝ)) S.s₀)).congr_fderiv ?_
  ext v; simp

/-- The derivative of `F` at `(s⋆, 1/κ)` is (3) of the note, up to the sign of the first `L` entries. -/
lemma Assumption1.strict_F (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    HasStrictFDerivAt S.F S.F' (S.s₀, S.κ⁻¹) := by
  have hfst := hasStrictFDerivAt_fst (𝕜 := ℝ) (E := L → ℝ) (F := ℝ) (p := (S.s₀, S.κ⁻¹))
  have hR := HasStrictFDerivAt.comp (S.s₀, S.κ⁻¹) (g := S.R) h.strict_R hfst
  have hl : ∀ l, HasStrictFDerivAt (fun x : (L → ℝ) × ℝ => x.2 * S.w x.1 l - S.T (x.1 l)) _
      (S.s₀, S.κ⁻¹) := fun l => by
    have h1 := HasStrictFDerivAt.comp (S.s₀, S.κ⁻¹) (h.strict_dcost l) hfst
    have h2 := HasStrictFDerivAt.comp (S.s₀, S.κ⁻¹) (h.strict_tail_comp l) hfst
    have hsnd := hasStrictFDerivAt_snd (𝕜 := ℝ) (E := L → ℝ) (F := ℝ) (p := (S.s₀, S.κ⁻¹))
    exact (hsnd.mul (h1.mul_const (S.haz l)⁻¹)).sub h2
  refine ((hasStrictFDerivAt_pi.2 hl).prodMk hR).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  rw [F'_apply]
  refine Prod.ext (funext fun l => ?_) ?_
  · have hs : fderiv ℝ (fderiv ℝ S.cost) S.s₀ x.1 (Pi.single l 1) =
        (hess S.cost S.s₀ *ᵥ x.1) l := by
      rw [hess_mulVec]; exact h.smooth_cost.isSymmSndFDerivAt (by simp) _ _
    have h1 : (S.A *ᵥ x.1) l = (hess S.cost S.s₀ *ᵥ x.1) l + S.g l * S.haz l * x.1 l := by
      rw [A, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    have h2 := (h.haz_pos hp l).ne'
    have h3 := h.κ_pos.ne'
    have h4 : S.dcost S.s₀ l = S.g l := rfl
    simp [h1, hs, h4]
    field_simp
    ring
  · simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- The linear map from an error vector `e` to the coordinates `x̂ = 𝒜_B⁻¹ Bᵀ ((g_l / p_l) e_l)_l`. -/
noncomputable def xlin (e : L → ℝ) : Fin d → ℝ :=
  (S.restr S.A)⁻¹ *ᵥ (S.Bᵀ *ᵥ fun l => S.g l / S.p l * e l)

/-- Bᵀ g = 0. -/
lemma Assumption1.Bg (h : S.Assumption1) : S.Bᵀ *ᵥ S.g = 0 := by
  funext j
  have h1 := (h.span (S.B *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩
  rw [Matrix.mulVec_transpose]
  rwa [Matrix.dotProduct_mulVec, dotProduct_single_one] at h1

lemma Assumption1.isUnit_A (h : S.Assumption1) : IsUnit (S.restr S.A).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 h.posDef_A.isUnit

/-- If the derivative (3) has the value `(e, 0)` at `(δ, ϑ)`, then `δ = B x̂(e)`. -/
lemma Assumption1.solve (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) {x : (L → ℝ) × ℝ} {e : L → ℝ}
    (hx : S.F' x = (e, 0)) : x.1 = S.B *ᵥ S.xlin e := by
  rw [F'_apply, Prod.mk.injEq] at hx
  obtain ⟨h1, h2⟩ := hx
  have hk := h.κ_pos.ne'
  have h3 : S.g ⬝ᵥ x.1 = 0 := by simpa [hk] using h2
  obtain ⟨y, hy⟩ := (h.span _).1 h3
  have h4 : S.A *ᵥ x.1 + (S.κ * x.2) • S.g = fun l => S.g l / S.p l * e l := by
    funext l
    have h5 := congrFun h1 l
    have h6 := (h.haz_pos hp l).ne'
    have h7 := (hp l).ne'
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h5, h.g_eq hp l]
    field_simp
  have h8 : S.restr S.A *ᵥ y = S.Bᵀ *ᵥ fun l => S.g l / S.p l * e l := by
    rw [← h4, Matrix.mulVec_add, Matrix.mulVec_smul, h.Bg, smul_zero, add_zero, hy, restr,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h9 : y = S.xlin e := by
    rw [xlin, ← h8, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h.isUnit_A, Matrix.one_mulVec]
  rw [hy, h9]

/-- The derivative (3) is injective, hence invertible. -/
lemma Assumption1.inj_F' [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    Function.Injective S.F' := by
  refine (injective_iff_map_eq_zero S.F').2 fun x hx => ?_
  have h1 : x.1 = 0 := by
    have := h.solve hp (e := 0) hx
    simpa [xlin, ← Pi.zero_def] using this
  rw [F'_apply, h1] at hx
  obtain ⟨l⟩ := ‹Nonempty L›
  have h2 := congrFun (congrArg Prod.fst hx) l
  have := h.κ_pos.ne'
  have := (h.haz_pos hp l).ne'
  have := (h.price_pos l).ne'
  refine Prod.ext h1 ?_
  simpa [*] using h2

/-- The derivative (3) as an invertible linear map. -/
noncomputable def Assumption1.eF [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    ((L → ℝ) × ℝ) ≃L[ℝ] ((L → ℝ) × ℝ) :=
  (LinearEquiv.ofInjectiveEndo (S.F' : ((L → ℝ) × ℝ) →ₗ[ℝ] ((L → ℝ) × ℝ))
    (h.inj_F' hp)).toContinuousLinearEquiv

lemma Assumption1.eF_coe [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    (h.eF hp : ((L → ℝ) × ℝ) →L[ℝ] ((L → ℝ) × ℝ)) = S.F' := by
  exact ContinuousLinearMap.ext fun x => rfl

end Setup
end Learn
end SL
