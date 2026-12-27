import Mathlib

/-! Ordered eigenvalues are monotone in the matrix (Weyl), and the law of a quadratic form in a normal
vector is stochastically ordered by the covariance. Used for the comparison in part (d) of the note
(part (c) of version 1). -/

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

namespace SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

/-- A quadratic form in the coordinates of an eigenvector basis. -/
lemma quad_eig {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (x : V d) :
    x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ∑ i, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  have h1 : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ⟪x, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [h1, ← hM.eigenvectorBasis.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ⟪hM.eigenvectorBasis i, WithLp.toLp 2 (M *ᵥ x.ofLp)⟫_ℝ =
      hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct_comm]
    change (hM.eigenvectorBasis i).ofLp ⬝ᵥ M *ᵥ x.ofLp = _
    have h3 : Mᵀ = M := by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM
    rw [dotProduct_mulVec, ← mulVec_transpose, h3, hM.mulVec_eigenvectorBasis, smul_dotProduct,
      smul_eq_mul, dotProduct_comm]
  rw [h2, real_inner_comm]; ring

/-- **Weyl's monotonicity.** The ordered eigenvalues increase with the matrix. -/
theorem eigenvalues_mono {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hM' : M'.IsHermitian) (h : (M' - M).PosSemidef) (i : Fin d) :
    hM.eigenvalues i ≤ hM'.eigenvalues i := by
  classical
  let r : Fin d ≃ Fin (Fintype.card (Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have e1 : ∀ k, hM.eigenvalues k = hM.eigenvalues₀ (r k) := fun k => rfl
  have e2 : ∀ k, hM'.eigenvalues k = hM'.eigenvalues₀ (r k) := fun k => rfl
  -- a vector orthogonal to the later eigenvectors of `M` and to the earlier ones of `M'`
  let S₁ := {k : Fin d // r i < r k}
  let S₂ := {k : Fin d // r k < r i}
  let f : (V d) →ₗ[ℝ] (S₁ ⊕ S₂ → ℝ) := LinearMap.pi fun s => Sum.elim
    (fun k : S₁ => (innerₛₗ ℝ (hM.eigenvectorBasis k.1) : (V d) →ₗ[ℝ] ℝ))
    (fun k : S₂ => (innerₛₗ ℝ (hM'.eigenvectorBasis k.1) : (V d) →ₗ[ℝ] ℝ)) s
  have hcard : Fintype.card S₁ + Fintype.card S₂ < d := by
    have h1 : Fintype.card S₁ + Fintype.card S₂ =
        (Finset.univ.filter fun k => r i < r k).card + (Finset.univ.filter fun k => r k < r i).card := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
    rw [h1, ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun k hk hk' =>
      lt_asymm (Finset.mem_filter.1 hk).2 (Finset.mem_filter.1 hk').2)]
    refine (Finset.card_lt_card (t := Finset.univ) ?_).trans_eq (by simp)
    rw [Finset.ssubset_univ_iff]
    intro hcon
    have := Finset.mem_univ i
    rw [← hcon] at this
    simp at this
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, finrank_euclideanSpace]
    exact hcard.trans_eq (Fintype.card_fin d).symm)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hfx : ∀ s, f x s = 0 := fun s => by rw [LinearMap.mem_ker.1 hx]; rfl
  have h1 : ∀ k, r i < r k → ⟪hM.eigenvectorBasis k, x⟫_ℝ = 0 := fun k hk => hfx (Sum.inl ⟨k, hk⟩)
  have h2 : ∀ k, r k < r i → ⟪hM'.eigenvectorBasis k, x⟫_ℝ = 0 := fun k hk => hfx (Sum.inr ⟨k, hk⟩)
  have hn : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  have h3 : hM.eigenvalues i * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
    rw [quad_eig hM, ← hM.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases lt_or_ge (r i) (r k) with hk | hk
    · rw [h1 k hk]; simp
    · rw [e1, e1]; exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hk) (sq_nonneg _)
  have h4 : x.ofLp ⬝ᵥ M' *ᵥ x.ofLp ≤ hM'.eigenvalues i * ‖x‖ ^ 2 := by
    rw [quad_eig hM', ← hM'.eigenvectorBasis.sum_sq_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases lt_or_ge (r k) (r i) with hk | hk
    · rw [h2 k hk]; simp
    · rw [e2, e2]; exact mul_le_mul_of_nonneg_right (hM'.eigenvalues₀_antitone hk) (sq_nonneg _)
  have h5 : x.ofLp ⬝ᵥ M *ᵥ x.ofLp ≤ x.ofLp ⬝ᵥ M' *ᵥ x.ofLp := by
    have := h.dotProduct_mulVec_nonneg x.ofLp
    rw [star_trivial, sub_mulVec, dotProduct_sub] at this
    linarith
  exact le_of_mul_le_mul_right (h3.trans (h5.trans h4)) hn

/-- The quadratic form `x ↦ xᵀ M x`. -/
noncomputable def qf (M : Matrix (Fin d) (Fin d) ℝ) (x : V d) : ℝ := x.ofLp ⬝ᵥ M *ᵥ x.ofLp

lemma measurable_qf (M : Matrix (Fin d) (Fin d) ℝ) : Measurable (qf M) := by
  unfold qf dotProduct mulVec dotProduct
  fun_prop

/-- The quadratic form of a standard normal vector has the law of `∑ α_i Z_i²`. -/
lemma std_quad {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (t : ℝ) :
    (stdGaussian (V d)).real {x | qf M x ≤ t} =
      (stdGaussian (V d)).real {z | ∑ i, hM.eigenvalues i * z i ^ 2 ≤ t} := by
  have h1 := stdGaussian_map hM.eigenvectorBasis.repr
  have hms : MeasurableSet {z : V d | ∑ i, hM.eigenvalues i * z i ^ 2 ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  conv_rhs => rw [← h1, map_measureReal_apply (by fun_prop) hms]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, qf]
  rw [quad_eig hM]
  simp only [OrthonormalBasis.repr_apply_apply]

/-- The quadratic form of a normal vector with covariance `S`, as one of a standard normal vector. -/
lemma mvn_quad (S H : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    (multivariateGaussian 0 S).real {x | qf H x ≤ t} =
      (stdGaussian (V d)).real {x | qf (CFC.sqrt S * H * CFC.sqrt S) x ≤ t} := by
  have hs : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg S).posSemidef.isHermitian
  rw [multivariateGaussian, map_measureReal_apply (by fun_prop)
    (measurableSet_le (measurable_qf H) measurable_const)]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, zero_add, qf]
  have : (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x).ofLp = CFC.sqrt S *ᵥ x.ofLp := by simp
  rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x.ofLp, ← mulVec_transpose, hs]

/-- **Stochastic order.** If `S ≤ S'`, the form `xᵀ H x` of a normal vector with covariance `S'` is
stochastically at least as large as that for `S`. -/
theorem quad_order {S S' H : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hH : H.PosSemidef)
    (h : (S' - S).PosSemidef) (t : ℝ) :
    (multivariateGaussian 0 S').real {x | qf H x ≤ t} ≤
      (multivariateGaussian 0 S).real {x | qf H x ≤ t} := by
  have hS' : S'.PosSemidef := by simpa using h.add hS
  have hR := (CFC.sqrt_nonneg H).posSemidef
  -- the matrix `√H T √H` has the eigenvalues of `√T H √T`
  have key : ∀ T : Matrix (Fin d) (Fin d) ℝ, T.PosSemidef →
      ∃ (h1 : (CFC.sqrt T * H * CFC.sqrt T).IsHermitian)
        (h2 : (CFC.sqrt H * T * CFC.sqrt H).IsHermitian), h1.eigenvalues = h2.eigenvalues := by
    intro T hT
    have hRT := (CFC.sqrt_nonneg T).posSemidef
    have h1 : (CFC.sqrt T * H * CFC.sqrt T).IsHermitian := by
      have := (hH.mul_mul_conjTranspose_same (CFC.sqrt T)).isHermitian
      rwa [hRT.isHermitian.eq] at this
    have h2 : (CFC.sqrt H * T * CFC.sqrt H).IsHermitian := by
      have := (hT.mul_mul_conjTranspose_same (CFC.sqrt H)).isHermitian
      rwa [hR.isHermitian.eq] at this
    refine ⟨h1, h2, (h1.eigenvalues_eq_eigenvalues_iff h2).2 ?_⟩
    have e1 : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT.nonneg
    have e2 : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
    rw [charpoly_mul_comm, ← mul_assoc, e1, charpoly_mul_comm (CFC.sqrt H * T), ← mul_assoc, e2,
      charpoly_mul_comm]
  obtain ⟨h1, h2, e⟩ := key S hS
  obtain ⟨h1', h2', e'⟩ := key S' hS'
  have hmono : ∀ i, h1.eigenvalues i ≤ h1'.eigenvalues i := fun i => by
    rw [e, e']
    refine eigenvalues_mono h2 h2' ?_ i
    have := h.mul_mul_conjTranspose_same (CFC.sqrt H)
    rwa [hR.isHermitian.eq, mul_sub, sub_mul] at this
  rw [mvn_quad, mvn_quad, std_quad h1, std_quad h1']
  refine measureReal_mono fun z hz => ?_
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmono i) (sq_nonneg _)).trans hz

end SL.Train
