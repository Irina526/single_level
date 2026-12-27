import SingleLevel.LearnTrainWeyl

/-! The mean of a quadratic form of a normal vector, and the comparison of two such laws whose
covariances differ by `𝒜⁻¹ G' 𝒜⁻¹` with `G' ⪰ 0`. -/

open scoped InnerProductSpace Matrix MatrixOrder ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

namespace SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

lemma memLp_coord (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    MemLp (fun x : V d => x i) 2 (multivariateGaussian 0 S) :=
  (IsGaussian.memLp_id (multivariateGaussian (0 : V d) S) 2 (by norm_num)).eval_piLp i

lemma integral_coord_mul {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (i j : Fin d) :
    ∫ x : V d, x i * x j ∂(multivariateGaussian 0 S) = S i j := by
  have h1 := covariance_eval_multivariateGaussian (μ := (0 : V d)) hS i j
  have h0 : ∀ i, ∫ x : V d, x i ∂(multivariateGaussian 0 S) = 0 := fun i => by
    have := MeasureTheory.eval_integral_piLp (μ := multivariateGaussian (0 : V d) S)
      (f := fun x : V d => x) (fun i => (memLp_coord S i).integrable (by norm_num)) i
    rw [← this, integral_id_multivariateGaussian]; rfl
  rw [covariance_eq_sub (memLp_coord S i) (memLp_coord S j), h0, h0] at h1
  simpa using h1

lemma qf_eq (H : Matrix (Fin d) (Fin d) ℝ) (x : V d) :
    qf H x = ∑ i, ∑ j, H i j * (x i * x j) := by
  unfold qf dotProduct mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma integrable_qf (S H : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (qf H) (multivariateGaussian 0 S) := by
  have : qf H = fun x => ∑ i, ∑ j, H i j * (x i * x j) := funext (qf_eq H)
  rw [this]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((memLp_coord S i).integrable_mul (memLp_coord S j)).const_mul _

/-- **The mean of the quadratic form** is `tr(S H)`. -/
theorem integral_qf {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (H : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, qf H x ∂(multivariateGaussian 0 S) = (S * H).trace := by
  have hI : ∀ i j, Integrable (fun x : V d => H i j * (x i * x j)) (multivariateGaussian 0 S) :=
    fun i j => ((memLp_coord S i).integrable_mul (memLp_coord S j)).const_mul _
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    have := hS.isHermitian.apply j i
    simpa using this
  simp only [qf_eq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  rw [trace]
  rw [Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hI i j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_coord_mul hS, hsym i j, mul_comm]

/-- `tr(G H) ≥ 0`, with equality only for `G = 0`, if `G ⪰ 0` and `H ≻ 0`. -/
lemma trace_mul_pos {G H : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) (hH : H.PosDef) :
    0 ≤ (G * H).trace ∧ ((G * H).trace = 0 ↔ G = 0) := by
  have hR := (CFC.sqrt_nonneg G).posSemidef
  have e1 : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hK : (CFC.sqrt G * H * CFC.sqrt G).PosSemidef := by
    have := hH.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt G)
    rwa [hR.isHermitian.eq] at this
  have e2 : (G * H).trace = (CFC.sqrt G * H * CFC.sqrt G).trace := by
    rw [trace_mul_comm (CFC.sqrt G * H), ← mul_assoc, e1]
  rw [e2]
  refine ⟨hK.trace_nonneg, fun h => ?_, fun h => ?_⟩
  · have h1 := (hK.trace_eq_zero_iff).1 h
    have hs : (CFC.sqrt G)ᵀ = CFC.sqrt G := by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
    have h2 : ∀ x : Fin d → ℝ, CFC.sqrt G *ᵥ x = 0 := fun x => by
      by_contra hne
      have h3 := hH.dotProduct_mulVec_pos hne
      have h4 : star (CFC.sqrt G *ᵥ x) ⬝ᵥ H *ᵥ (CFC.sqrt G *ᵥ x) =
          x ⬝ᵥ (CFC.sqrt G * H * CFC.sqrt G) *ᵥ x := by
        rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, ← mulVec_transpose,
          hs]
      rw [h4, h1, zero_mulVec, dotProduct_zero] at h3
      exact lt_irrefl _ h3
    have h5 : CFC.sqrt G = 0 := by
      ext i j
      have := congrFun (h2 (Pi.single j 1)) i
      simpa using this
    rw [← e1, h5, mul_zero]
  · rw [← e2, h]; simp

/-- **Comparison of the two limit laws.** Let `X ~ N(0, 𝒜⁻¹ G 𝒜⁻¹)` and
`X' ~ N(0, 𝒜⁻¹ (G + G') 𝒜⁻¹)` with `G, G' ⪰ 0`. Then `½ X'ᵀ H X'` is stochastically at least as large
as `½ Xᵀ H X`, the means differ by `½ tr(𝒜⁻¹ G' 𝒜⁻¹ H) ≥ 0`, and the difference is zero only for
`G' = 0`. -/
theorem compare_laws {A H G G' : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hH : H.PosDef)
    (hG : G.PosSemidef) (hG' : G'.PosSemidef) :
    (∀ t, (multivariateGaussian (0 : V d) (A⁻¹ * (G + G') * A⁻¹)).real {x | 1 / 2 * qf H x ≤ t} ≤
      (multivariateGaussian (0 : V d) (A⁻¹ * G * A⁻¹)).real {x | 1 / 2 * qf H x ≤ t}) ∧
    ∫ x, 1 / 2 * qf H x ∂(multivariateGaussian (0 : V d) (A⁻¹ * (G + G') * A⁻¹)) =
      ∫ x, 1 / 2 * qf H x ∂(multivariateGaussian (0 : V d) (A⁻¹ * G * A⁻¹)) +
        1 / 2 * (A⁻¹ * G' * A⁻¹ * H).trace ∧
    0 ≤ (A⁻¹ * G' * A⁻¹ * H).trace ∧ ((A⁻¹ * G' * A⁻¹ * H).trace = 0 ↔ G' = 0) := by
  have hAi : (A⁻¹)ᴴ = A⁻¹ := hA.isHermitian.inv.eq
  have conj : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.PosSemidef → (A⁻¹ * M * A⁻¹).PosSemidef :=
    fun M hM => by
      have := hM.mul_mul_conjTranspose_same A⁻¹
      rwa [hAi] at this
  have e : A⁻¹ * (G + G') * A⁻¹ = A⁻¹ * G * A⁻¹ + A⁻¹ * G' * A⁻¹ := by rw [mul_add, add_mul]
  have hs : ∀ (μ : Measure (V d)) (t : ℝ), μ.real {x | 1 / 2 * qf H x ≤ t} =
      μ.real {x | qf H x ≤ 2 * t} := fun μ t => by
    congr 1; ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  refine ⟨fun t => ?_, ?_, ?_⟩
  · rw [hs, hs]
    refine quad_order (conj G hG) hH.posSemidef ?_ _
    rw [e, add_sub_cancel_left]; exact conj G' hG'
  · rw [integral_const_mul, integral_const_mul, integral_qf (conj _ (hG.add hG')),
      integral_qf (conj _ hG), e, add_mul, trace_add]; ring
  · obtain ⟨h1, h2⟩ := trace_mul_pos (conj G' hG') hH
    refine ⟨h1, h2.trans ⟨fun h => ?_, fun h => by rw [h]; simp⟩⟩
    have hdet : IsUnit A.det := hA.isUnit.map detMonoidHom
    calc G' = A * (A⁻¹ * G' * A⁻¹) * A := by
          rw [mul_assoc A⁻¹, ← mul_assoc A, mul_nonsing_inv A hdet, one_mul, mul_assoc,
            nonsing_inv_mul A hdet, mul_one]
      _ = 0 := by rw [h]; simp

end SL.Train
