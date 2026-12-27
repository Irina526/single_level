import SingleLevel.GradientsArea

/-! Step 1 of the proof of `lem:gradNL`, charts. Near a point `u₀` of the boundary the boundary is the graph
of a continuously differentiable function `h` over the hyperplane that is orthogonal to `∇_u ψ(z₀, u₀)`.
The paper uses the coordinates `(u_{-i}, ψ(z₀, u))` instead. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The box `{w + t n | w ∈ U, t ∈ I}`. -/
def box (n : E) (U : Set (ℝ ∙ n)ᗮ) (I : Set ℝ) : Set E :=
  {u | ∃ w ∈ U, ∃ t ∈ I, u = (w : E) + t • n}

/-- The derivative of `ψ` in both arguments. -/
noncomputable def dpsi (ψ : Z → E → ℝ) (z₀ : Z) (u : E) : Z × E →L[ℝ] ℝ :=
  fderiv ℝ (fun p : Z × E => ψ p.1 p.2) (z₀, u)

/-- What a chart provides. -/
structure IsChart (ψ : Z → E → ℝ) (z₀ : Z) (n : E) (U : Set (ℝ ∙ n)ᗮ) (I : Set ℝ) (h : (ℝ ∙ n)ᗮ → ℝ)
    (h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ) (c K : ℝ) : Prop where
  unit : ‖n‖ = 1
  openU : IsOpen U
  openI : IsOpen I
  vol : volume U < ⊤
  meas : Measurable h
  mem : ∀ w ∈ U, h w ∈ I
  zero : ∀ w ∈ U, ψ z₀ (gph n h w) = 0
  cpos : 0 < c
  Kpos : 0 ≤ K
  lower : ∀ w ∈ U, ∀ t ∈ I, c * |t - h w| ≤ |ψ z₀ ((w : E) + t • n)|
  upper : ∀ᶠ z in 𝓝 z₀, ∀ w ∈ U, ∀ t ∈ I,
    |ψ z ((w : E) + t • n) - ψ z₀ ((w : E) + t • n)| ≤ K * ‖z - z₀‖
  diff : ∀ w ∈ U, HasFDerivAt (fun p : Z × E => ψ p.1 p.2) (dpsi ψ z₀ (gph n h w)) (z₀, gph n h w)
  pos : ∀ w ∈ U, 0 < dpsi ψ z₀ (gph n h w) (0, n)
  strict : ∀ w ∈ U, HasStrictFDerivAt h (h' w) w
  cont : ∀ w ∈ U, ContinuousAt (fun w => ‖h' w‖) w
  jac_eq : ∀ w ∈ U, jac (h' w) * dpsi ψ z₀ (gph n h w) (0, n) = ‖gradient (ψ z₀) (gph n h w)‖

lemma dpsi_right {ψ : Z → E → ℝ} {z₀ : Z} {u : E}
    (h : DifferentiableAt ℝ (fun p : Z × E => ψ p.1 p.2) (z₀, u)) (x : E) :
    dpsi ψ z₀ u (0, x) = ⟪gradient (ψ z₀) u, x⟫_ℝ := by
  have h1 := HasFDerivAt.comp u (g := fun p : Z × E => ψ p.1 p.2) h.hasFDerivAt
    (hasFDerivAt_prodMk_right z₀ u)
  have h2 : fderiv ℝ (ψ z₀) u = _ := h1.fderiv
  rw [gradient, InnerProductSpace.toDual_symm_apply, h2]; simp [dpsi]

lemma dpsi_left {ψ : Z → E → ℝ} {z₀ : Z} {u : E}
    (h : DifferentiableAt ℝ (fun p : Z × E => ψ p.1 p.2) (z₀, u)) (x : Z) :
    dpsi ψ z₀ u (x, 0) = ⟪gradient (fun z => ψ z u) z₀, x⟫_ℝ := by
  have h1 := HasFDerivAt.comp z₀ (g := fun p : Z × E => ψ p.1 p.2) h.hasFDerivAt
    (hasFDerivAt_prodMk_left z₀ u)
  have h2 : fderiv ℝ (fun z => ψ z u) z₀ = _ := h1.fderiv
  rw [gradient, InnerProductSpace.toDual_symm_apply, h2]; simp [dpsi]

/-- `√(1 + ‖h'‖²) = ‖∇_u ψ‖ / ∂_n ψ` if the tangent vectors `w + h'(w) n` are orthogonal to `∇_u ψ`. -/
lemma jac_of_tangent {n g : E} (hn : ‖n‖ = 1) {v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ} (hq : 0 < ⟪g, n⟫_ℝ)
    (h : ∀ x : (ℝ ∙ n)ᗮ, ⟪g, (x : E) + v x • n⟫_ℝ = 0) : jac v * ⟪g, n⟫_ℝ = ‖g‖ := by
  set q := ⟪g, n⟫_ℝ with hqd
  -- the part of `g` in the hyperplane
  have hP : g - q • n ∈ (ℝ ∙ n)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, real_inner_comm, ← hqd]; ring
  let P : (ℝ ∙ n)ᗮ := ⟨g - q • n, hP⟩
  have hg : g = (P : E) + q • n := by simp [P]
  have hv : v = InnerProductSpace.toDual ℝ (ℝ ∙ n)ᗮ (-(q⁻¹ • P)) := by
    ext x
    have h1 := h x
    rw [inner_add_right, inner_smul_right, ← hqd] at h1
    have h2 : ⟪g, (x : E)⟫_ℝ = ⟪P, x⟫_ℝ := by
      conv_lhs => rw [hg, inner_add_left, inner_smul_left, inner_perp, mul_zero, add_zero]
      rfl
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_smul_left, ← h2]
    simp only [RCLike.conj_to_real]
    field_simp; linarith
  have hnv : ‖v‖ = q⁻¹ * ‖P‖ := by
    rw [hv, LinearIsometryEquiv.norm_map, norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg hq.le]
  have hng : ‖g‖ ^ 2 = ‖P‖ ^ 2 + q ^ 2 := by
    conv_lhs => rw [hg]
    exact norm_add_smul_sq hn P q
  have h3 : (jac v * q) ^ 2 = ‖g‖ ^ 2 := by
    rw [mul_pow, jac, Real.sq_sqrt (by positivity), hnv, hng]; field_simp; ring
  exact (sq_eq_sq₀ (mul_nonneg (zero_le_one.trans (one_le_jac v)) hq.le) (norm_nonneg _)).1 h3

lemma proj_split {n : E} (w : (ℝ ∙ n)ᗮ) (t : ℝ) :
    (ℝ ∙ n)ᗮ.orthogonalProjectionOnto ((w : E) + t • n) = w := by
  have h1 : (ℝ ∙ n)ᗮ.orthogonalProjectionOnto n = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero n
  rw [map_add, map_smul, h1, smul_zero, add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

lemma isOpen_box {n : E} (hn : ‖n‖ = 1) {U : Set (ℝ ∙ n)ᗮ} {I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) :
    IsOpen (box n U I) := by
  have h1 : box n U I = (fun u : E => ((ℝ ∙ n)ᗮ.orthogonalProjectionOnto u, ⟪n, u⟫_ℝ)) ⁻¹' (U ×ˢ I) := by
    ext u
    constructor
    · rintro ⟨w, hw, t, ht, rfl⟩
      have h2 := proj_split w t
      have h3 : ⟪n, (w : E) + t • n⟫_ℝ = t := by
        rw [inner_add_right, inner_perp, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
      refine mem_preimage.2 (mem_prod.2 ⟨?_, ?_⟩)
      · simp only [h2]; exact hw
      · simp only [h3]; exact ht
    · rintro ⟨hw, ht⟩
      refine ⟨_, hw, _, ht, ?_⟩
      have h4 : u - ⟪n, u⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hn]; ring
      have h5 : (ℝ ∙ n)ᗮ.orthogonalProjectionOnto u = ⟨u - ⟪n, u⟫_ℝ • n, h4⟩ := by
        conv_lhs => rw [show u = (⟨u - ⟪n, u⟫_ℝ • n, h4⟩ : (ℝ ∙ n)ᗮ) + ⟪n, u⟫_ℝ • n by simp]
        exact proj_split _ _
      simp only [h5]; simp
  rw [h1]
  exact (hU.prod hI).preimage (by fun_prop)

lemma split_unique {n : E} (hn : ‖n‖ = 1) {w w' : (ℝ ∙ n)ᗮ} {t t' : ℝ}
    (h : (w : E) + t • n = (w' : E) + t' • n) : w = w' ∧ t = t' := by
  have h1 : ∀ (w : (ℝ ∙ n)ᗮ) (t : ℝ), ⟪n, (w : E) + t • n⟫_ℝ = t := fun w t => by
    rw [inner_add_right, inner_perp, inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
  have h2 : t = t' := by rw [← h1 w t, h, h1]
  subst h2
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- The boundary inside the box is the graph. -/
lemma IsChart.graph {ψ : Z → E → ℝ} {z₀ : Z} {n : E} {U : Set (ℝ ∙ n)ᗮ} {I : Set ℝ} {h : (ℝ ∙ n)ᗮ → ℝ}
    {h' : (ℝ ∙ n)ᗮ → (ℝ ∙ n)ᗮ →L[ℝ] ℝ} {c K : ℝ} (H : IsChart ψ z₀ n U I h h' c K) :
    gph n h '' U = {u | ψ z₀ u = 0} ∩ box n U I := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨H.zero w hw, w, hw, h w, H.mem w hw, rfl⟩
  · rintro ⟨h0, w, hw, t, ht, rfl⟩
    have h1 := H.lower w hw t ht
    have h2 : ψ z₀ ((w : E) + t • n) = 0 := h0
    rw [h2, abs_zero] at h1
    have h3 : |t - h w| ≤ 0 := by
      by_contra hcon; exact absurd h1 (not_le.2 (mul_pos H.cpos (not_le.1 hcon)))
    have h4 : t = h w := by have := abs_nonpos_iff.1 h3; linarith
    exact ⟨w, hw, by rw [h4]; rfl⟩

end SL.Grad
