import SingleLevel.LearnSplitLimit
import SingleLevel.LearnTrainMean

/-! Corollary 2 of `research_group/learnmult_theorem/theorem.tex`. If the tail is exponential near all
`s⋆_l`, the mean of the limit law of the price split divided by `N` lies between `1 - ε` and `1 + ε` times
`(W / 2m) ∑_j 1 / χ_j`, with `m = N P` and `W = ∑_l g_l / λ`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-! Eigenvalues of one matrix relative to another one. -/

section
variable {d : ℕ}

/-- `χ_1, …, χ_d` are the eigenvalues of `A` relative to `D`: there is a basis, the columns of `U`, with
`A u_j = χ_j D u_j`. -/
def IsRelEig (A D : Matrix (Fin d) (Fin d) ℝ) (χ : Fin d → ℝ) : Prop :=
  ∃ U : Matrix (Fin d) (Fin d) ℝ, IsUnit U.det ∧ A * U = D * U * Matrix.diagonal χ

open scoped MatrixOrder ComplexOrder in
/-- Relative eigenvalues exist for `A` symmetric and `D` positive definite. -/
theorem exists_isRelEig {A D : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (hD : D.PosDef) :
    ∃ χ, IsRelEig A D χ := by
  set R := CFC.sqrt D with hR
  have e1 : R * R = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hRh : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg D)).isHermitian
  have hRu : IsUnit R.det := by
    have h1 : IsUnit D.det := hD.isUnit.map Matrix.detMonoidHom
    rw [← e1, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  have hM : (R⁻¹ * A * R⁻¹).IsHermitian := by
    have h1 := Matrix.isHermitian_mul_mul_conjTranspose R⁻¹ hA
    rwa [hRh.inv.eq] at h1
  let Q : Matrix (Fin d) (Fin d) ℝ := hM.eigenvectorUnitary
  have hQ : IsUnit Q.det := by
    have h1 : Q * star Q = 1 := Unitary.mul_star_self_of_mem hM.eigenvectorUnitary.2
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  have hs : (R⁻¹ * A * R⁻¹) * Q = Q * Matrix.diagonal hM.eigenvalues := by
    ext i j
    have h1 := congrFun (hM.mulVec_eigenvectorBasis j) i
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, mul_comm] using h1
  refine ⟨hM.eigenvalues, R⁻¹ * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det R hRu).mul hQ
  · calc A * (R⁻¹ * Q) = R * ((R⁻¹ * A * R⁻¹) * Q) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc R R⁻¹, Matrix.mul_nonsing_inv R hRu, Matrix.one_mul]
      _ = D * (R⁻¹ * Q) * Matrix.diagonal hM.eigenvalues := by
          rw [hs, ← e1]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc R R⁻¹, Matrix.mul_nonsing_inv R hRu, Matrix.one_mul]

/-- `tr(D A⁻¹) = ∑_j 1 / χ_j`. -/
theorem IsRelEig.trace_eq {A D : Matrix (Fin d) (Fin d) ℝ} {χ : Fin d → ℝ} (h : IsRelEig A D χ)
    (hA : IsUnit A.det) : (D * A⁻¹).trace = ∑ j, 1 / χ j := by
  obtain ⟨U, hU, hAU⟩ := h
  have h1 : IsUnit (Matrix.diagonal χ).det := by
    have h2 := congrArg Matrix.det hAU
    have h3 : IsUnit (A * U).det := by rw [Matrix.det_mul]; exact hA.mul hU
    rw [h2, Matrix.det_mul] at h3
    exact isUnit_of_mul_isUnit_right h3
  have hχ : ∀ j, χ j ≠ 0 := fun j => by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h1
    exact h1 j (Finset.mem_univ j)
  have h4 : D * U = A * U * Matrix.diagonal fun j => 1 / χ j := by
    rw [hAU, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have : (fun j => χ j * (1 / χ j)) = fun _ => 1 := by
      funext j; exact mul_one_div_cancel (hχ j)
    rw [this, Matrix.diagonal_one, Matrix.mul_one]
  have h5 : D * A⁻¹ = A * U * (Matrix.diagonal (fun j => 1 / χ j) * U⁻¹ * A⁻¹) := by
    simp only [← Matrix.mul_assoc]
    rw [← h4, Matrix.mul_assoc D, Matrix.mul_nonsing_inv U hU, Matrix.mul_one]
  rw [h5, Matrix.trace_mul_comm]
  have h6 : Matrix.diagonal (fun j => 1 / χ j) * U⁻¹ * A⁻¹ * (A * U) =
      Matrix.diagonal fun j => 1 / χ j := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hA, Matrix.one_mul,
      Matrix.nonsing_inv_mul U hU, Matrix.mul_one]
  rw [h6, Matrix.trace_diagonal]

open scoped Matrix.Norms.L2Operator in
/-- `|yᵀ E y| ≤ ‖E‖ |y|²` for the spectral norm. -/
lemma abs_quad_le {L : Type*} [Fintype L] [DecidableEq L] (E : Matrix L L ℝ) (y : L → ℝ) :
    |y ⬝ᵥ E *ᵥ y| ≤ ‖E‖ * (y ⬝ᵥ y) := by
  have h1 := E.l2_opNorm_mulVec (WithLp.toLp 2 y)
  have h2 := abs_real_inner_le_norm (WithLp.toLp 2 (E *ᵥ y)) (WithLp.toLp 2 y)
  have h3 : ⟪WithLp.toLp 2 (E *ᵥ y), WithLp.toLp 2 y⟫_ℝ = y ⬝ᵥ E *ᵥ y := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  have h4 : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [← h3, ← h4]
  refine h2.trans ?_
  have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (WithLp.toLp 2 y))
  calc _ ≤ _ := this
    _ = _ := by ring

end

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- The matrix with the entries `P(1_l = 1_k = 1) / √(p_l p_k)` for `l ≠ k` and zeros on the diagonal.
-/
noncomputable def olap (S : Setup n m J L d) : Matrix L L ℝ :=
  Matrix.of fun l k => if l = k then 0 else
    S.μ.real (S.failSet l S.s₀ ∩ S.failSet k S.s₀) / √(S.p l * S.p k)

open scoped Matrix.Norms.L2Operator in
/-- The number `ε` of the corollary, the spectral norm of `olap`. -/
noncomputable def eps (S : Setup n m J L d) : ℝ := ‖S.olap‖

/-- `xᵀ Γ x = yᵀ (I + E) y` with `y_l = g_l x_l / √p_l`. -/
lemma Assumption1.quad_Gam (h : S.Assumption1) (hS : S.Law) (x : L → ℝ) :
    x ⬝ᵥ S.Gam *ᵥ x = (fun l => S.g l / √(S.p l) * x l) ⬝ᵥ (fun l => S.g l / √(S.p l) * x l) +
      (fun l => S.g l / √(S.p l) * x l) ⬝ᵥ S.olap *ᵥ (fun l => S.g l / √(S.p l) * x l) := by
  have := hS.prob
  have hp := hS.p_pos h
  have h1 : ∀ l k, S.Gam l k = S.g l / √(S.p l) * ((1 : Matrix L L ℝ) l k + S.olap l k) *
      (S.g k / √(S.p k)) := fun l k => by
    have e1 : S.Gam l k = S.g l / S.p l * (S.g k / S.p k) *
        S.μ.real (S.failSet l S.s₀ ∩ S.failSet k S.s₀) := by
      rw [← integral_indicator_one ((measurableSet_failSet l _).inter (measurableSet_failSet k _)),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      by_cases h1 : v ∈ S.failSet l S.s₀ <;> by_cases h2 : v ∈ S.failSet k S.s₀ <;>
        simp [psi, ind_eq, h1, h2]
    have h2 : ∀ l, 0 < √(S.p l) := fun l => Real.sqrt_pos.2 (hp l)
    have h3 : ∀ l, S.p l = √(S.p l) * √(S.p l) := fun l => (Real.mul_self_sqrt (hp l).le).symm
    rw [e1]
    by_cases hlk : l = k
    · subst hlk
      rw [Set.inter_self, hS.real_failSet (h.spread₀ l)]
      change _ * S.p l = _
      simp only [Matrix.one_apply_eq, olap, Matrix.of_apply, ite_true, add_zero, mul_one]
      have := (h2 l).ne'
      have h4 := (hp l).ne'
      have h5 := h3 l
      set q := √(S.p l)
      rw [h5]; field_simp
    · simp only [Matrix.one_apply_ne hlk, olap, Matrix.of_apply, ite_eq_right hlk, zero_add]
      rw [Real.sqrt_mul (hp l).le]
      have h4 := h3 l
      have h5 := h3 k
      have h6 := (h2 l).ne'
      have h7 := (h2 k).ne'
      set q := √(S.p l)
      set r := √(S.p k)
      rw [h4, h5]; field_simp
  simp only [dotProduct, Matrix.mulVec, h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h2 : ∑ k, S.g l / √(S.p l) * ((1 : Matrix L L ℝ) l k + S.olap l k) * (S.g k / √(S.p k)) * x k =
      S.g l / √(S.p l) * (S.g l / √(S.p l) * x l) +
        S.g l / √(S.p l) * ∑ k, S.olap l k * (S.g k / √(S.p k) * x k) := by
    have h3 : S.g l / √(S.p l) * x l = ∑ k, (1 : Matrix L L ℝ) l k * (S.g k / √(S.p k) * x k) := by
      simp [Matrix.one_apply]
    rw [h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2]; ring

omit [Fintype L] in
lemma isHermitian_Gam (S : Setup n m J L d) : S.Gam.IsHermitian := by
  ext l k
  simp only [Matrix.conjTranspose_apply, star_trivial, Gam, Matrix.of_apply, mul_comm]

omit [DecidableEq L] in
/-- `Bᵀ M B ⪰ 0` if `M ⪰ 0`. -/
lemma restr_posSemidef {M : Matrix L L ℝ} (hM : M.PosSemidef) : (S.restr M).PosSemidef := by
  have := hM.conjTranspose_mul_mul_same S.B
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- **The hypothesis of Corollary 2**: near every `s⋆_l` the tail is `c e^{-λ x}` for some `c`. -/
def ExpTail (S : Setup n m J L d) (lam : ℝ) : Prop :=
  ∀ l, ∃ c, S.T =ᶠ[𝓝 (S.s₀ l)] fun x => c * Real.exp (-lam * x)

omit [Fintype L] [DecidableEq L] in
lemma ExpTail.derivs {lam : ℝ} (hT : S.ExpTail lam) (l : L) :
    deriv S.T (S.s₀ l) = -lam * S.p l ∧ deriv (deriv S.T) (S.s₀ l) = lam ^ 2 * S.p l := by
  obtain ⟨c, hc⟩ := hT l
  have h1 : ∀ c x, HasDerivAt (fun x => c * Real.exp (-lam * x)) (-lam * c * Real.exp (-lam * x)) x :=
    fun c x => by
      have h2 : HasDerivAt (fun x : ℝ => -lam * x) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      exact (h2.exp.const_mul c).congr_deriv (by ring)
  have h2 : deriv S.T =ᶠ[𝓝 (S.s₀ l)] fun x => -lam * c * Real.exp (-lam * x) := by
    filter_upwards [hc.eventuallyEq_nhds] with x hx
    rw [hx.deriv_eq, (h1 c x).deriv]
  have h3 : S.p l = c * Real.exp (-lam * S.s₀ l) := hc.self_of_nhds
  refine ⟨?_, ?_⟩
  · rw [h2.self_of_nhds, h3]; ring
  · rw [h2.deriv_eq, (h1 _ _).deriv, h3]; ring

/-- Here `λ_l = λ` and `ℋ = 𝒜`. -/
lemma Assumption1.exp_facts (h : S.Assumption1) (hS : S.Law) {lam : ℝ} (hT : S.ExpTail lam) :
    (∀ l, S.haz l = lam) ∧ (∀ l, S.g l = S.κ * lam * S.p l) ∧ S.H = S.A := by
  have hp := hS.p_pos h
  have h1 : ∀ l, S.haz l = lam := fun l => by
    rw [haz, (hT.derivs l).1]; field_simp [(hp l).ne']
  have h2 : ∀ l, S.g l = S.κ * lam * S.p l := fun l => by rw [h.g_eq hp l, h1]
  refine ⟨h1, h2, ?_⟩
  rw [H, A, ← Matrix.diagonal_smul]
  congr 2
  funext l
  rw [Pi.smul_apply, smul_eq_mul, (hT.derivs l).2, h1, h2]; ring

/-- `Γ` lies between `(1 - ε) κ diag(g_l λ)` and `(1 + ε) κ diag(g_l λ)`. -/
lemma Assumption1.Gam_bounds (h : S.Assumption1) (hS : S.Law) {lam : ℝ} (hT : S.ExpTail lam) :
    (S.Gam - ((1 - S.eps) * S.κ) • Matrix.diagonal fun l => S.g l * lam).PosSemidef ∧
      (((1 + S.eps) * S.κ) • (Matrix.diagonal fun l => S.g l * lam) - S.Gam).PosSemidef := by
  have hp := hS.p_pos h
  have hg := (h.exp_facts hS hT).2.1
  have hD : ∀ c : ℝ, (c • Matrix.diagonal fun l => S.g l * lam).IsHermitian := fun c => by
    rw [← Matrix.diagonal_smul]; exact Matrix.isHermitian_diagonal _
  have h1 : ∀ x : L → ℝ, ∀ c : ℝ, x ⬝ᵥ ((c * S.κ) • Matrix.diagonal fun l => S.g l * lam) *ᵥ x =
      c * ((fun l => S.g l / √(S.p l) * x l) ⬝ᵥ (fun l => S.g l / √(S.p l) * x l)) := fun x c => by
    simp only [dotProduct, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : S.p l = √(S.p l) * √(S.p l) := (Real.mul_self_sqrt (hp l).le).symm
    have h4 : √(S.p l) ≠ 0 := (Real.sqrt_pos.2 (hp l)).ne'
    have h5 : S.g l / √(S.p l) * x l * (S.g l / √(S.p l) * x l) = S.g l * (S.κ * lam) * (x l * x l) := by
      have h6 := hg l
      set q := √(S.p l)
      field_simp
      rw [h6, h3]; ring
    rw [h5]; ring
  have h2 : ∀ x : L → ℝ, |(fun l => S.g l / √(S.p l) * x l) ⬝ᵥ S.olap *ᵥ
      (fun l => S.g l / √(S.p l) * x l)| ≤ S.eps *
        ((fun l => S.g l / √(S.p l) * x l) ⬝ᵥ (fun l => S.g l / √(S.p l) * x l)) := fun x =>
    abs_quad_le S.olap _
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (S.isHermitian_Gam.sub (hD _)) fun x => ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hD _).sub S.isHermitian_Gam) fun x => ?_⟩
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h1, h.quad_Gam hS]
    linarith [(abs_le.1 (h2 x)).1]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h1, h.quad_Gam hS]
    linarith [(abs_le.1 (h2 x)).2]

/-- The relative eigenvalues of the corollary exist. -/
theorem Assumption1.exists_chi (h : S.Assumption1) (hS : S.Law) {lam : ℝ} (hT : S.ExpTail lam) :
    ∃ χ, IsRelEig (S.restr S.A) (S.restr (Matrix.diagonal fun l => S.g l * lam)) χ := by
  have hp := hS.p_pos h
  have h1 : (Matrix.diagonal fun l => S.g l * lam).PosDef := Matrix.PosDef.diagonal fun l => by
    rw [← (h.exp_facts hS hT).1 l]; exact mul_pos (h.price_pos l) (h.haz_pos hp l)
  have h2 : (S.restr (Matrix.diagonal fun l => S.g l * lam)).PosDef := by
    have := h1.conjTranspose_mul_mul_same h.inj
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact exists_isRelEig h.posDef_A.isHermitian h2

/-- **Corollary 2.** Let the tail be exponential with hazard `λ` near all `s⋆_l`, let `W = ∑_l g_l / λ`,
`P = R(s⋆)`, let `χ` be the eigenvalues of `𝒜_B` relative to `diag(g_l λ)_B`, and `ε` the spectral norm of
`olap`. The mean of the limit `½ Xᵀ ℋ_B X`, divided by `N`, is between `1 - ε` and `1 + ε` times
`W / (2 N P) ∑_j 1 / χ_j`. -/
theorem Assumption1.corollary2 (h : S.Assumption1) (hS : S.Law) {lam : ℝ} (hT : S.ExpTail lam)
    {χ : Fin d → ℝ} (hχ : IsRelEig (S.restr S.A) (S.restr (Matrix.diagonal fun l => S.g l * lam)) χ)
    {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} {X : Ω' → V d}
    (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr') [Nonempty L] {N : ℕ} (hN : 0 < N) :
    (1 - S.eps) * ((∑ l, S.g l / lam) / (2 * (N * S.R S.s₀)) * ∑ j, 1 / χ j) ≤
        (∫ ω, S.half (X ω) ∂Pr') / N ∧
      (∫ ω, S.half (X ω) ∂Pr') / N ≤
        (1 + S.eps) * ((∑ l, S.g l / lam) / (2 * (N * S.R S.s₀)) * ∑ j, 1 / χ j) := by
  have hp := hS.p_pos h
  obtain ⟨hh, hg, hHA⟩ := h.exp_facts hS hT
  have hlam : lam ≠ 0 := by
    obtain ⟨l⟩ := ‹Nonempty L›
    rw [← hh l]; exact (h.haz_pos hp l).ne'
  have hR : 0 < S.R S.s₀ := Finset.sum_pos (fun l _ => hp l) Finset.univ_nonempty
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hW : ∑ l, S.g l / lam = S.κ * S.R S.s₀ := by
    rw [R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hg]; change _ = S.κ * S.p l; field_simp
  have hGp : S.Gam.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg S.isHermitian_Gam fun x => ?_
    have := hS.prob
    have e1 : star x ⬝ᵥ S.Gam *ᵥ x = ∫ v, (∑ l, x l * S.psi v l) ^ 2 ∂S.μ := by
      have i1 : ∀ l k, Integrable (fun v => x l * S.psi v l * (x k * S.psi v k)) S.μ := fun l k =>
        ((S.memLp_psi l).const_mul (x l)).integrable_mul ((S.memLp_psi k).const_mul (x k))
      simp only [sq, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => i1 l k]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ fun k _ => i1 l k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Gam, Matrix.of_apply, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      ring
    rw [e1]
    exact integral_nonneg fun v => sq_nonneg _
  set D := S.restr (Matrix.diagonal fun l => S.g l * lam) with hD
  -- the mean of the limit
  have hmean : ∫ ω, S.half (X ω) ∂Pr' = 1 / 2 * (S.restr S.Gam * (S.restr S.A)⁻¹).trace := by
    have h1 : (S.covX S.Gam).PosSemidef := by
      have h2 := (restr_posSemidef (S := S) hGp).mul_mul_conjTranspose_same (S.restr S.A)⁻¹
      rwa [h.posDef_A.isHermitian.inv.eq] at h2
    have h3 := hX.integral_comp (f := S.half) S.continuous_half.aestronglyMeasurable
    change ∫ ω, S.half (X ω) ∂Pr' = _ at h3
    rw [h3]
    change ∫ x, 1 / 2 * qf (S.restr S.H) x ∂_ = _
    rw [integral_const_mul, integral_qf h1, hHA, covX, Matrix.mul_assoc _ _ (S.restr S.A),
      Matrix.nonsing_inv_mul _ h.isUnit_A, Matrix.mul_one, Matrix.trace_mul_comm]
  have hsum : (D * (S.restr S.A)⁻¹).trace = ∑ j, 1 / χ j := hχ.trace_eq h.isUnit_A
  have hr : ∀ (M M' : Matrix L L ℝ), S.restr (M - M') = S.restr M - S.restr M' := fun M M' => by
    simp only [restr, Matrix.mul_sub, Matrix.sub_mul]
  have hrs : ∀ (c : ℝ) (M : Matrix L L ℝ), S.restr (c • M) = c • S.restr M := fun c M => by
    simp only [restr, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨b1, b2⟩ := h.Gam_bounds hS hT
  have c1 := (trace_mul_pos (restr_posSemidef (S := S) b1) h.posDef_A.inv).1
  have c2 := (trace_mul_pos (restr_posSemidef (S := S) b2) h.posDef_A.inv).1
  rw [hr, hrs, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, ← hD, hsum,
    smul_eq_mul] at c1 c2
  have hc : (∑ l, S.g l / lam) / (2 * (N * S.R S.s₀)) * ∑ j, 1 / χ j =
      S.κ * (∑ j, 1 / χ j) / 2 / N := by
    rw [hW]; field_simp
  have hm : ∀ c : ℝ, c * (S.κ * (∑ j, 1 / χ j) / 2 / N) = c * (S.κ * (∑ j, 1 / χ j) / 2) / N :=
    fun c => (mul_div_assoc _ _ _).symm
  rw [hc, hmean, hm, hm]
  exact ⟨div_le_div_of_nonneg_right (by linarith) hN'.le,
    div_le_div_of_nonneg_right (by linarith) hN'.le⟩

end Setup
end Learn
end SL

