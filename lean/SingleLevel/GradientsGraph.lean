import SingleLevel.GradientsLinear

/-! Surface measure on the graph of a continuously differentiable function over a hyperplane. For
`Γ(w) = w + h(w) n` with `w ∈ nᗮ` the measure `μHE[d - 1]` of `Γ(A)` is `∫_A √(1 + ‖h'(w)‖²) dw`. This is
the formula `dS = ‖∇_u ψ‖ dw / |∂_n ψ|` of the proof of `lem:gradNL`, which the paper uses as known. Mathlib
has it for linear maps only, so it is proved here. -/

open scoped InnerProductSpace NNReal ENNReal
open Filter Topology MeasureTheory Set Module

set_option linter.unusedSectionVars false

namespace SL.Grad

/-- Two maps of the same set with comparable distances have images of comparable Hausdorff measure. -/
lemma hausdorff_comp {X E F : Type*} [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [EMetricSpace F] [MeasurableSpace F] [BorelSpace F] {A : Set X} {f : X → E} {g : X → F} {K : ℝ≥0}
    (h : ∀ x ∈ A, ∀ y ∈ A, edist (f x) (f y) ≤ K * edist (g x) (g y)) (k : ℕ) :
    (μHE[k] : Measure E) (f '' A) ≤ (K : ℝ≥0∞) ^ k * (μHE[k] : Measure F) (g '' A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have : Nonempty X := ⟨a⟩
  let F' : F → E := f ∘ Function.invFunOn g A
  have h1 : ∀ x ∈ A, F' (g x) = f x := by
    intro x hx
    have h2 : g (Function.invFunOn g A (g x)) = g x := Function.invFunOn_eq ⟨x, hx, rfl⟩
    have h3 : Function.invFunOn g A (g x) ∈ A := Function.invFunOn_mem ⟨x, hx, rfl⟩
    have h4 := h _ h3 x hx
    rw [h2, edist_self, mul_zero, nonpos_iff_eq_zero, edist_eq_zero] at h4
    exact h4
  have h2 : f '' A = F' '' (g '' A) := by
    rw [image_image]; exact image_congr fun x hx => (h1 x hx).symm
  have h3 : LipschitzOnWith K F' (g '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [h1 x hx, h1 y hy]; exact h x hx y hy
  have h4 := h3.hausdorffMeasure_image_le (d := k) (by positivity)
  rw [ENNReal.rpow_natCast] at h4
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply]
  rw [h2, mul_smul_comm]
  gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The factor `√(1 + ‖v‖²)`. -/
noncomputable def jac {n : E} (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) : ℝ := √(1 + ‖v‖ ^ 2)

lemma one_le_jac {n : E} (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) : 1 ≤ jac v := by
  rw [jac, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖v‖]

/-- The linear map `w ↦ w + v(w) n`. -/
noncomputable def lift (n : E) (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) : (ℝ ∙ n)ᗮ →ₗ[ℝ] E :=
  (ℝ ∙ n)ᗮ.subtype + v.toLinearMap.smulRight n

lemma lift_apply (n : E) (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) (w : (ℝ ∙ n)ᗮ) : lift n v w = (w : E) + v w • n := rfl

lemma normDet_lift {n : E} (hn : ‖n‖ = 1) (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) : (lift n v).normDet = jac v := by
  let b := stdOrthonormalBasis ℝ (ℝ ∙ n)ᗮ
  have h1 := (lift n v).normDet_sq_eq_det_gram b
  have h2 : Matrix.gram ℝ (fun i => lift n v (b i))
      = 1 + Matrix.replicateCol Unit (fun i => v (b i)) * Matrix.replicateRow Unit (fun i => v (b i)) := by
    ext i j
    have a1 : ∀ w : (ℝ ∙ n)ᗮ, ⟪(w : E), n⟫_ℝ = 0 := fun w => by rw [real_inner_comm, inner_perp]
    have a2 : ⟪lift n v (b i), lift n v (b j)⟫_ℝ = ⟪b i, b j⟫_ℝ + v (b i) * v (b j) := by
      rw [lift_apply, lift_apply, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, inner_perp,
        a1, real_inner_self_eq_norm_sq, hn, Submodule.coe_inner]
      simp only [RCLike.conj_to_real]; ring
    rw [Matrix.gram_apply, a2, orthonormal_iff_ite.1 b.orthonormal]
    simp [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply]
  have h3 : ∑ i, v (b i) * v (b i) = ‖v‖ ^ 2 := by
    let x := (InnerProductSpace.toDual ℝ (ℝ ∙ n)ᗮ).symm v
    have h4 : ∀ w, v w = ⟪x, w⟫_ℝ := fun w => (InnerProductSpace.toDual_symm_apply).symm
    have h5 : ‖x‖ = ‖v‖ := (InnerProductSpace.toDual ℝ (ℝ ∙ n)ᗮ).symm.norm_map v
    rw [← h5, ← b.sum_sq_norm_inner_left x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4, Real.norm_eq_abs, sq_abs, sq]
  rw [h2, Matrix.det_one_add_replicateCol_mul_replicateRow] at h1
  have h6 : (lift n v).normDet ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [← h3]; simpa [dotProduct] using h1
  rw [jac, ← h6, Real.sqrt_sq (LinearMap.normDet_nonneg _)]

lemma surf_lift {n : E} (hn : ‖n‖ = 1) (v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ) (A : Set (ℝ ∙ n)ᗮ) :
    (μHE[finrank ℝ E - 1] : Measure E) (lift n v '' A) = ENNReal.ofReal (jac v) * volume A := by
  rw [← finrank_perp hn, LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume,
    normDet_lift hn]

/-- The graph map. -/
noncomputable def gph (n : E) (h : (ℝ ∙ n)ᗮ → ℝ) (w : (ℝ ∙ n)ᗮ) : E := (w : E) + h w • n

lemma gph_injective (n : E) (h : (ℝ ∙ n)ᗮ → ℝ) : Function.Injective (gph n h) := by
  intro w w' hw
  have h1 : (w : E) - w' = (h w' - h w) • n := by
    simp only [gph] at hw
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, hw, add_comm]
  have h2 : ∀ x : E, x = (h w' - h w) • n → ⟪x, ((w - w' : (ℝ ∙ n)ᗮ) : E)⟫_ℝ = 0 := by
    rintro x rfl; rw [inner_smul_left, inner_perp, mul_zero]
  have h3 := inner_self_eq_zero.1 (h2 _ (by rw [Submodule.coe_sub]; exact h1))
  exact sub_eq_zero.1 (Subtype.ext h3)

lemma norm_add_smul_sq {n : E} (hn : ‖n‖ = 1) (w : (ℝ ∙ n)ᗮ) (t : ℝ) :
    ‖(w : E) + t • n‖ ^ 2 = ‖w‖ ^ 2 + t ^ 2 := by
  have h : ⟪(w : E), t • n⟫_ℝ = 0 := by rw [inner_smul_right, real_inner_comm, inner_perp]; simp
  rw [norm_add_sq_real, h, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]; simp

/-- Near a point the graph and its tangent plane have comparable distances. -/
lemma graph_local {n : E} (hn : ‖n‖ = 1) {h : (ℝ ∙ n)ᗮ → ℝ} {v : (ℝ ∙ n)ᗮ →L[ℝ] ℝ} {A : Set (ℝ ∙ n)ᗮ} {c : ℝ≥0}
    (hA : ApproximatesLinearOn h v A c) :
    (∀ x ∈ A, ∀ y ∈ A, edist (gph n h x) (gph n h y) ≤ (1 + c : ℝ≥0) * edist (lift n v x) (lift n v y)) ∧
    ∀ x ∈ A, ∀ y ∈ A, edist (lift n v x) (lift n v y) ≤ (1 + c : ℝ≥0) * edist (gph n h x) (gph n h y) := by
  have e1 : ∀ x y, gph n h x - gph n h y = ((x - y : (ℝ ∙ n)ᗮ) : E) + (h x - h y) • n := by
    intro x y; simp only [gph, Submodule.coe_sub]; module
  have e2 : ∀ x y, lift n v x - lift n v y = ((x - y : (ℝ ∙ n)ᗮ) : E) + v (x - y) • n := by
    intro x y; rw [← map_sub, lift_apply]
  have key : ∀ x ∈ A, ∀ y ∈ A, ‖(gph n h x - gph n h y) - (lift n v x - lift n v y)‖ ≤ c * ‖x - y‖ := by
    intro x hx y hy
    have : (gph n h x - gph n h y) - (lift n v x - lift n v y) = (h x - h y - v (x - y)) • n := by
      rw [e1, e2]; module
    rw [this, norm_smul, hn, mul_one]; exact hA x hx y hy
  have k1 : ∀ x y, ‖x - y‖ ≤ ‖gph n h x - gph n h y‖ := fun x y => by
    rw [e1]; exact norm_le_of_perp (x - y) _
  have k2 : ∀ x y, ‖x - y‖ ≤ ‖lift n v x - lift n v y‖ := fun x y => by
    rw [e2]; exact norm_le_of_perp (x - y) _
  have conv : ∀ a b a' b' : E, ‖a - b‖ ≤ (1 + c) * ‖a' - b'‖ →
      edist a b ≤ (1 + c : ℝ≥0) * edist a' b' := by
    intro a b a' b' hab
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact hab)
  constructor
  · intro x hx y hy
    refine conv _ _ _ _ ?_
    have h1 := key x hx y hy
    have h2 := norm_le_norm_add_norm_sub' (gph n h x - gph n h y) (lift n v x - lift n v y)
    have h3 := mul_le_mul_of_nonneg_left (k2 x y) c.coe_nonneg
    linarith
  · intro x hx y hy
    refine conv _ _ _ _ ?_
    have h1 := key x hx y hy
    have h2 := norm_le_norm_add_norm_sub (gph n h x - gph n h y) (lift n v x - lift n v y)
    have h3 := mul_le_mul_of_nonneg_left (k1 x y) c.coe_nonneg
    linarith

end SL.Grad
