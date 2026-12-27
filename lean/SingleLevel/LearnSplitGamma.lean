import SingleLevel.LearnTrainModel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The matrix `Γ^tr` of part (d) of `research_group/learnmult_theorem/theorem.tex` (version 2). If
`A_l Σ A_kᵀ = 0` for `k ≠ l`, then `Γ^tr = Γ + Γ'` with `Γ' = ∑_l (g_l² / p_l) τ_l Yᵀ Ψ_l Y ⪰ 0`, for every
spherical law with a second moment. For normal data `τ_l = 1`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-! Reflections. -/

section
variable {m : ℕ} {μ : Measure (V m)}

lemma refl_orth {e f : V m} (hef : ⟪f, e⟫_ℝ = 0) (v : V m) :
    ⟪(ℝ ∙ f)ᗮ.reflection v, e⟫_ℝ = ⟪v, e⟫_ℝ := by
  have hRe : (ℝ ∙ f)ᗮ.reflection e = e := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hef)
  conv_lhs => rw [← hRe, LinearIsometryEquiv.inner_map_map]

lemma refl_self (f v : V m) : ⟪(ℝ ∙ f)ᗮ.reflection v, f⟫_ℝ = -⟪v, f⟫_ℝ := by
  have hRf : (ℝ ∙ f)ᗮ.reflection f = -f :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg f
  have : ⟪(ℝ ∙ f)ᗮ.reflection v, (ℝ ∙ f)ᗮ.reflection (-f)⟫_ℝ = ⟪v, -f⟫_ℝ :=
    LinearIsometryEquiv.inner_map_map _ _ _
  rwa [map_neg, hRf, neg_neg, inner_neg_right] at this

/-- A function that changes its sign under the reflection that reverses `f` has mean zero. -/
lemma integral_flip (h : Mult.Spherical μ) (f : V m) {G : (V m) → ℝ}
    (hG : ∀ v, G ((ℝ ∙ f)ᗮ.reflection v) = -G v) : ∫ v, G v ∂μ = 0 := by
  have h1 := integral_rot h (ℝ ∙ f)ᗮ.reflection G
  simp only [hG, integral_neg] at h1
  linarith

open Classical in
/-- `E[1{⟪v, e⟫ > s} ⟪v, f⟫²]` is the same for all orthonormal pairs `(e, f)`. -/
lemma integral_pair (h : Mult.Spherical μ) {e f e₁ e₂ : V m} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪f, e⟫_ℝ = 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₂, e₁⟫_ℝ = 0) (s : ℝ) :
    ∫ v, (if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, f⟫_ℝ ^ 2 ∂μ =
      ∫ v, (if s < ⟪v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪v, e₂⟫_ℝ ^ 2 ∂μ := by
  let R := (ℝ ∙ (e - e₁))ᗮ.reflection
  have hR : R e = e₁ := Submodule.reflection_sub (he.trans he₁.symm)
  let f' := R f
  have hf' : ‖f'‖ = ‖e₂‖ := by rw [LinearIsometryEquiv.norm_map, hf, he₂]
  let R' := (ℝ ∙ (f' - e₂))ᗮ.reflection
  have hR' : R' f' = e₂ := Submodule.reflection_sub hf'
  have hf'e : ⟪f', e₁⟫_ℝ = 0 := by rw [← hR, LinearIsometryEquiv.inner_map_map, hef]
  have hR'e : R' e₁ = e₁ := Submodule.reflection_mem_subspace_eq_self
    ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 (by
      rw [inner_sub_left, hf'e, h12, sub_zero]))
  rw [← integral_rot h R' fun v => (if s < ⟪v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪v, e₂⟫_ℝ ^ 2,
    ← integral_rot h R fun v => (if s < ⟪R' v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪R' v, e₂⟫_ℝ ^ 2]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  have h1 : ⟪R' (R v), e₁⟫_ℝ = ⟪v, e⟫_ℝ := by
    conv_lhs => rw [← hR'e, R'.inner_map_map, ← hR, R.inner_map_map]
  have h2 : ⟪R' (R v), e₂⟫_ℝ = ⟪v, f⟫_ℝ := by
    conv_lhs => rw [← hR', R'.inner_map_map, R.inner_map_map]
  simp only [h1, h2]

open Classical in
/-- `E[1{⟪v, e⟫ > s} ⟪v, f⟫ ⟪v, f'⟫] = c ⟪f, f'⟫` for `f, f'` orthogonal to `e`, where `c` is the value for an
orthonormal pair. -/
lemma integral_bilin [IsProbabilityMeasure μ] (h : Mult.Spherical μ) (h2 : MemLp id 2 μ)
    {e f f' e₁ e₂ : V m} (he : ‖e‖ = 1) (hef : ⟪f, e⟫_ℝ = 0) (hef' : ⟪f', e⟫_ℝ = 0) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h12 : ⟪e₂, e₁⟫_ℝ = 0) (s : ℝ) :
    ∫ v, (if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * (⟪v, f⟫_ℝ * ⟪v, f'⟫_ℝ) ∂μ =
      (∫ v, (if s < ⟪v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪v, e₂⟫_ℝ ^ 2 ∂μ) * ⟪f, f'⟫_ℝ := by
  set c := ∫ v, (if s < ⟪v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪v, e₂⟫_ℝ ^ 2 ∂μ with hc
  -- the quadratic form
  have hq : ∀ x : V m, ⟪x, e⟫_ℝ = 0 →
      ∫ v, (if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, x⟫_ℝ ^ 2 ∂μ = c * ‖x‖ ^ 2 := by
    intro x hx
    rcases eq_or_ne x 0 with h0 | h0
    · simp [h0]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have h3 := integral_pair h (f := ‖x‖⁻¹ • x) he
        (by rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn)
        (by rw [inner_smul_left, hx, mul_zero]) he₁ he₂ h12 s
      rw [hc, ← h3, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [inner_smul_right]
      field_simp
  have hint : ∀ x : V m, Integrable
      (fun v => (if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, x⟫_ℝ ^ 2) μ := fun x => by
    have h3 := integrable_ind_mul (μ := μ) e s ((memLp_inner h2 x).integrable_sq)
    refine h3.congr (ae_of_all _ fun v => ?_)
    by_cases h4 : s < ⟪v, e⟫_ℝ <;> simp [h4]
  have h4 : ∀ v : V m, (if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * (⟪v, f⟫_ℝ * ⟪v, f'⟫_ℝ) =
      1 / 4 * ((if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, f + f'⟫_ℝ ^ 2) -
        1 / 4 * ((if s < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, f - f'⟫_ℝ ^ 2) := fun v => by
    rw [inner_add_right, inner_sub_right]; ring
  simp only [h4]
  rw [integral_sub ((hint _).const_mul _) ((hint _).const_mul _), integral_const_mul,
    integral_const_mul, hq _ (by rw [inner_add_left, hef, hef', add_zero]),
    hq _ (by rw [inner_sub_left, hef, hef', sub_zero]), norm_add_sq_real, norm_sub_sq_real]
  ring

lemma integral_four {a b c e : (V m) → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (he : Integrable e μ) :
    ∫ v, a v - b v - c v + e v ∂μ = ∫ v, a v ∂μ - ∫ v, b v ∂μ - ∫ v, c v ∂μ + ∫ v, e v ∂μ := by
  have h1 : Integrable (fun v => a v - b v) μ := ha.sub hb
  have h2 : Integrable (fun v => a v - b v - c v) μ := h1.sub hc
  rw [integral_add h2 he, integral_sub h1 hc, integral_sub ha hb]

end

namespace Setup
variable {n m d : ℕ} {J L : Type*} (S : Setup n m J L d)

/-- The derivative of the unit vector `B_l z / σ_l(z)` at `z⋆`, written out. -/
lemma dd_eq {l : L} (h : 0 < S.P.spread l (S.z S.s₀)) (x : V n) :
    S.dd l x = (S.P.spread l (S.z S.s₀))⁻¹ • S.P.B l x -
      ((S.P.spread l (S.z S.s₀) ^ 2)⁻¹ * ⟪gradient (S.P.spread l) (S.z S.s₀), x⟫_ℝ) •
        S.P.B l (S.z S.s₀) := by
  have h1 := Mult.hasGradientAt_spread S.P h
  have h2 := h1.gradient
  rw [← h2] at h1
  generalize gradient (S.P.spread l) (S.z S.s₀) = G at h1 ⊢
  rw [hasGradientAt_iff_hasFDerivAt] at h1
  have h3 : HasFDerivAt (fun y => (S.P.spread l y)⁻¹)
      ((-(S.P.spread l (S.z S.s₀) ^ 2)⁻¹) • (InnerProductSpace.toDual ℝ (V n)) G) (S.z S.s₀) :=
    (hasDerivAt_inv h.ne').comp_hasFDerivAt _ h1
  have h4 : HasFDerivAt (S.dirz l) _ (S.z S.s₀) := h3.fun_smul (S.P.B l).hasFDerivAt
  rw [dd, h4.fderiv]
  simp [sub_eq_add_neg]

/-- `∇ξ_l(z⋆)ᵀ x` has the variance `xᵀ Ψ_l x`. -/
lemma inner_dd_dd {l : L} (h : 0 < S.P.spread l (S.z S.s₀)) (x y : V n) :
    ⟪S.dd l x, S.dd l y⟫_ℝ = (S.P.spread l (S.z S.s₀) ^ 2)⁻¹ *
      (⟪S.P.B l x, S.P.B l y⟫_ℝ - ⟪gradient (S.P.spread l) (S.z S.s₀), x⟫_ℝ *
        ⟪gradient (S.P.spread l) (S.z S.s₀), y⟫_ℝ) := by
  have h1 := fun x => Mult.inner_gradient_spread S.P h x
  have h2 : ⟪S.P.B l (S.z S.s₀), S.P.B l (S.z S.s₀)⟫_ℝ = S.P.spread l (S.z S.s₀) ^ 2 :=
    real_inner_self_eq_norm_sq _
  have h3 : ⟪S.P.B l x, S.P.B l (S.z S.s₀)⟫_ℝ = ⟪S.P.B l (S.z S.s₀), S.P.B l x⟫_ℝ :=
    real_inner_comm _ _
  rw [S.dd_eq h, S.dd_eq h]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h2, h3,
    h1]
  have := h.ne'
  field_simp
  ring

/-- `A_l Σ A_kᵀ = 0` for `l ≠ k`, that is `B_lᵀ B_k = 0`. For normal data this says that the vectors
`A_1 u, …, A_L u` are independent. -/
def Uncorr : Prop := ∀ l k, l ≠ k → ∀ x y, ⟪S.P.B l x, S.P.B k y⟫_ℝ = 0

variable {S}

lemma Uncorr.dd_dirz (hU : S.Uncorr) {l k : L} (hlk : l ≠ k) (h : 0 < S.P.spread l (S.z S.s₀))
    (x : V n) : ⟪S.dd l x, S.dirz k (S.z S.s₀)⟫_ℝ = 0 := by
  rw [S.dd_eq h, dirz]
  simp [inner_sub_left, real_inner_smul_left, real_inner_smul_right, hU l k hlk]

lemma Uncorr.dd_dd (hU : S.Uncorr) {l k : L} (hlk : l ≠ k) (h : 0 < S.P.spread l (S.z S.s₀))
    (h' : 0 < S.P.spread k (S.z S.s₀)) (x y : V n) : ⟪S.dd l x, S.dd k y⟫_ℝ = 0 := by
  rw [S.dd_eq h, S.dd_eq h']
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hU l k hlk]

/-- `τ_l = E[⟪v, e₂⟫² | ⟪v, e₁⟫ > s⋆_l]` for an orthonormal pair `(e₁, e₂)`. By `integral_pair` it does not
depend on the pair. -/
noncomputable def tau (S : Setup n m J L d) (e₁ e₂ : V m) (l : L) : ℝ :=
  (∫ v in {v | S.s₀ l < ⟪v, e₁⟫_ℝ}, ⟪v, e₂⟫_ℝ ^ 2 ∂S.μ) / S.p l

variable [Fintype L] [DecidableEq L]

/-- **Part (d) of the theorem, the matrix.** If `A_l Σ A_kᵀ = 0` for `l ≠ k`, then `Γ^tr = Γ + Γ'`, for
every spherical law with a second moment. `(e₁, e₂)` is any orthonormal pair, which exists for `m ≥ 2`.
(For `m = 1` all `∇ξ_l(z⋆)` vanish, and `Γ^tr = Γ`.) -/
theorem Assumption1.gamTr_eq (h : S.Assumption1) (hS : S.Law) (h2 : MemLp id 2 S.μ) (hU : S.Uncorr)
    {e₁ e₂ : V m} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₂, e₁⟫_ℝ = 0) :
    S.GamTr = S.Gam + S.GamExtra (S.tau e₁ e₂) := by
  classical
  have := hS.prob
  have hpos : ∀ l, 0 < S.P.spread l (S.z S.s₀) := fun l => h.spread_pos.self_of_nhds l
  have hp := hS.p_pos h
  let f : L → L → V m := fun k j => S.dd k (S.Y (Pi.single j 1))
  let I : L → (V m) → ℝ := fun k v => if S.s₀ k < ⟪v, S.dirz k (S.z S.s₀)⟫_ℝ then 1 else 0
  have hpsi : ∀ v k, S.psi v k = S.g k / S.p k * I k v := fun v k => by
    simp only [psi, ind, I, S.err_eq]
  have htr : ∀ v j, S.psiTr v j = S.psi v j - ∑ k, S.psi v k * ⟪v, f k j⟫_ℝ := fun v j => by
    simp only [psiTr, S.fderiv_err (hpos _), f]
  have hf : ∀ k j l, ⟪f k j, S.dirz l (S.z S.s₀)⟫_ℝ = 0 := fun k j l => by
    by_cases hkl : k = l
    · subst hkl; exact S.inner_dd (hpos k) _
    · exact hU.dd_dirz hkl (hpos k) _
  have hff : ∀ k l i j, k ≠ l → ⟪f k i, f l j⟫_ℝ = 0 := fun k l i j hkl =>
    hU.dd_dd hkl (hpos k) (hpos l) _ _
  -- the indicators and the errors do not change under the reflections
  have hrefl : ∀ k j l v, S.psi ((ℝ ∙ f k j)ᗮ.reflection v) l = S.psi v l := fun k j l v => by
    rw [hpsi, hpsi]; simp only [I, refl_orth (hf k j l)]
  -- integrability
  have hψL : ∀ l, MemLp (fun v => S.psi v l) 2 S.μ := fun l => by
    have h3 : (fun v => S.psi v l) = {v : V m | S.s₀ l < ⟪v, S.dirz l (S.z S.s₀)⟫_ℝ}.indicator
        fun _ => S.g l / S.p l := by
      funext v; rw [hpsi, Set.indicator_apply]; simp only [I, Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [h3]
    exact (memLp_const _).indicator
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
  have hψf : ∀ l x, MemLp (fun v => S.psi v l * ⟪v, x⟫_ℝ) 2 S.μ := fun l x => by
    have h3 : (fun v => S.psi v l * ⟪v, x⟫_ℝ) =
        {v : V m | S.s₀ l < ⟪v, S.dirz l (S.z S.s₀)⟫_ℝ}.indicator
          fun v => S.g l / S.p l * ⟪v, x⟫_ℝ := by
      funext v; rw [hpsi, Set.indicator_apply]; simp only [I, Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [h3]
    exact ((memLp_inner h2 x).const_mul _).indicator
      (measurableSet_lt measurable_const (by fun_prop)).nullMeasurableSet
  -- the cross terms vanish
  have hcross : ∀ i k j, ∫ v, S.psi v i * (S.psi v k * ⟪v, f k j⟫_ℝ) ∂S.μ = 0 := fun i k j => by
    refine integral_flip hS.spherical (f k j) fun v => ?_
    rw [hrefl, hrefl, refl_self]; ring
  have hoff : ∀ k l i j, k ≠ l →
      ∫ v, (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v l * ⟪v, f l j⟫_ℝ) ∂S.μ = 0 := fun k l i j hkl => by
    refine integral_flip hS.spherical (f k i) fun v => ?_
    rw [hrefl, hrefl, refl_self, refl_orth (hff k l i j hkl)]; ring
  -- the diagonal terms
  have hdiag : ∀ k i j, ∫ v, (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v k * ⟪v, f k j⟫_ℝ) ∂S.μ =
      S.g k ^ 2 / S.p k * S.tau e₁ e₂ k * ⟪f k i, f k j⟫_ℝ := fun k i j => by
    have h3 : ∀ v, (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v k * ⟪v, f k j⟫_ℝ) =
        (S.g k / S.p k) ^ 2 * (I k v * (⟪v, f k i⟫_ℝ * ⟪v, f k j⟫_ℝ)) := fun v => by
      rw [hpsi]
      have : I k v * I k v = I k v := by simp only [I]; split_ifs <;> simp
      linear_combination (S.g k / S.p k) ^ 2 * (⟪v, f k i⟫_ℝ * ⟪v, f k j⟫_ℝ) * this
    simp only [h3]
    rw [integral_const_mul, integral_bilin hS.spherical h2 (S.norm_dirz (hpos k)) (hf k i k)
      (hf k j k) he₁ he₂ h12, tau]
    have h4 : ∫ v, (if S.s₀ k < ⟪v, e₁⟫_ℝ then (1 : ℝ) else 0) * ⟪v, e₂⟫_ℝ ^ 2 ∂S.μ =
        ∫ v in {v | S.s₀ k < ⟪v, e₁⟫_ℝ}, ⟪v, e₂⟫_ℝ ^ 2 ∂S.μ := by
      rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [h4]
    have := (hp k).ne'
    field_simp
  ext i j
  have e1 : ∀ v, S.psiTr v i * S.psiTr v j = S.psi v i * S.psi v j -
      ∑ k, S.psi v i * (S.psi v k * ⟪v, f k j⟫_ℝ) - ∑ k, S.psi v j * (S.psi v k * ⟪v, f k i⟫_ℝ) +
        ∑ k, ∑ l, (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v l * ⟪v, f l j⟫_ℝ) := fun v => by
    rw [htr, htr, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul_sum]; ring
  have i1 : Integrable (fun v => S.psi v i * S.psi v j) S.μ := (hψL i).integrable_mul (hψL j)
  have i2 : ∀ i j k, Integrable (fun v => S.psi v i * (S.psi v k * ⟪v, f k j⟫_ℝ)) S.μ :=
    fun i j k => (hψL i).integrable_mul (hψf k _)
  have i3 : ∀ k l, Integrable
      (fun v => (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v l * ⟪v, f l j⟫_ℝ)) S.μ :=
    fun k l => (hψf k _).integrable_mul (hψf l _)
  have j2 := fun i j => integrable_finsetSum Finset.univ fun k _ => i2 i j k
  have j3 := integrable_finsetSum Finset.univ fun k _ =>
    integrable_finsetSum Finset.univ fun l _ => i3 k l
  change ∫ v, S.psiTr v i * S.psiTr v j ∂S.μ = _
  simp only [e1]
  rw [integral_four i1 (j2 i j) (j2 j i) j3, integral_finsetSum _ fun k _ => i2 i j k,
    integral_finsetSum _ fun k _ => i2 j i k,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i3 k l]
  simp only [hcross, Finset.sum_const_zero, sub_zero]
  have e2 : ∀ k, ∫ v, ∑ l, (S.psi v k * ⟪v, f k i⟫_ℝ) * (S.psi v l * ⟪v, f l j⟫_ℝ) ∂S.μ =
      S.g k ^ 2 / S.p k * S.tau e₁ e₂ k * ⟪f k i, f k j⟫_ℝ := fun k => by
    rw [integral_finsetSum _ fun l _ => i3 k l, Finset.sum_eq_single k
      (fun l _ hl => hoff k l i j hl.symm) (fun hk => absurd (Finset.mem_univ k) hk), hdiag]
  simp only [e2, Matrix.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S.inner_dd_dd (hpos k)]

/-- `Γ' ⪰ 0` if all `τ_l ≥ 0`. -/
theorem Assumption1.gamExtra_posSemidef (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) {τ : L → ℝ}
    (hτ : ∀ l, 0 ≤ τ l) : (S.GamExtra τ).PosSemidef := by
  have hpos : ∀ l, 0 < S.P.spread l (S.z S.s₀) := fun l => h.spread_pos.self_of_nhds l
  let f : L → L → V m := fun k j => S.dd k (S.Y (Pi.single j 1))
  have h1 : ∀ i j, S.GamExtra τ i j = ∑ k, S.g k ^ 2 / S.p k * τ k * ⟪f k i, f k j⟫_ℝ := fun i j =>
    Finset.sum_congr rfl fun k _ => by rw [S.inner_dd_dd (hpos k)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, h1]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  · have h3 : ∀ k, S.g k ^ 2 / S.p k * τ k * ‖∑ i, x i • f k i‖ ^ 2 =
        ∑ i, ∑ j, x i * (S.g k ^ 2 / S.p k * τ k * ⟪f k i, f k j⟫_ℝ * x j) := fun k => by
      rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    have h2 : star x ⬝ᵥ S.GamExtra τ *ᵥ x =
        ∑ k, S.g k ^ 2 / S.p k * τ k * ‖∑ i, x i • f k i‖ ^ 2 := by
      simp only [h3]
      rw [Finset.sum_comm]
      simp only [star_trivial, dotProduct, Matrix.mulVec, h1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [h2]
    exact Finset.sum_nonneg fun k _ => by
      have := (hp k).le
      have := hτ k
      positivity

omit [Fintype L] [DecidableEq L] in
/-- `τ_l ≥ 0`. -/
lemma tau_nonneg (hp : ∀ l, 0 < S.p l) (e₁ e₂ : V m) (l : L) : 0 ≤ S.tau e₁ e₂ l :=
  div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hp l).le

omit [Fintype L] [DecidableEq L] in
/-- For normal data `τ_l = 1`. -/
theorem tau_normal (hμ : S.μ = stdGaussian (V m)) (hS : S.Law) (hp : ∀ l, 0 < S.p l) {e₁ e₂ : V m}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₂, e₁⟫_ℝ = 0) (l : L) : S.tau e₁ e₂ l = 1 := by
  have hG : IsGaussian S.μ := by rw [hμ]; infer_instance
  have h2 : MemLp id 2 S.μ := IsGaussian.memLp_two_id
  have hcov : ∀ x y : V m, cov[fun v => ⟪x, v⟫_ℝ, fun v => ⟪y, v⟫_ℝ; S.μ] = ⟪x, y⟫_ℝ := fun x y => by
    rw [← covarianceBilin_apply_eq_cov h2, hμ, covarianceBilin_stdGaussian]; rfl
  have hmean : ∀ x : V m, ∫ v, ⟪x, v⟫_ℝ ∂S.μ = 0 := fun x => by
    have h3 := (innerSL ℝ x).integral_comp_comm (h2.integrable (by norm_num))
    simp only [id, innerSL_apply_apply] at h3
    rw [h3, hμ, integral_id_stdGaussian, inner_zero_right]
  have h3 : HasGaussianLaw (fun v : V m => (⟪e₁, v⟫_ℝ, ⟪e₂, v⟫_ℝ)) S.μ :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ e₁).prod (innerSL ℝ e₂))
  have h4 : IndepFun (fun v : V m => ⟪e₁, v⟫_ℝ) (fun v => ⟪e₂, v⟫_ℝ) S.μ :=
    h3.indepFun_of_covariance_eq_zero (by rw [hcov, real_inner_comm, h12])
  have h5 := h4.integral_fun_comp_mul_comp (f := fun t => if S.s₀ l < t then (1 : ℝ) else 0)
    (g := fun t => t ^ 2) (by fun_prop) (by fun_prop)
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable
    (by fun_prop)
  have h6 : ∫ v, ⟪e₂, v⟫_ℝ ^ 2 ∂S.μ = 1 := by
    have h7 := hcov e₂ e₂
    have h0 : MemLp (fun v : V m => ⟪e₂, v⟫_ℝ) 2 S.μ := h2.const_inner e₂
    rw [covariance_eq_sub h0 h0, hmean, real_inner_self_eq_norm_sq,
      he₂] at h7
    simp only [Pi.mul_apply, mul_zero, sub_zero, one_pow] at h7
    simpa only [sq] using h7
  have h8 : ∫ v, (if S.s₀ l < ⟪e₁, v⟫_ℝ then (1 : ℝ) else 0) ∂S.μ = S.p l := by
    rw [p, hS.tail e₁ he₁, ← integral_indicator_one (measurableSet_lt measurable_const (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, real_inner_comm, Pi.one_apply]
  have h9 : ∫ v in {v | S.s₀ l < ⟪v, e₁⟫_ℝ}, ⟪v, e₂⟫_ℝ ^ 2 ∂S.μ = S.p l := by
    rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
    rw [h6, h8, mul_one] at h5
    rw [← h5]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, real_inner_comm]
    split_ifs <;> simp
  rw [tau, h9, div_self (hp l).ne']

/-- For normal data and at least two uncorrelated constraints, `Γ^tr = Γ + Γ'` with `τ_l = 1`. An
orthonormal pair is given by the directions of two constraints. -/
theorem Assumption1.gamTr_eq_normal [Nontrivial L] (h : S.Assumption1) (hS : S.Law)
    (hμ : S.μ = stdGaussian (V m)) (hU : S.Uncorr) : S.GamTr = S.Gam + S.GamExtra fun _ => 1 := by
  obtain ⟨l, k, hlk⟩ := exists_pair_ne L
  have hn := fun l => S.norm_dirz (h.spread_pos.self_of_nhds l)
  have h12 : ⟪S.dirz k (S.z S.s₀), S.dirz l (S.z S.s₀)⟫_ℝ = 0 := by
    simp only [dirz, real_inner_smul_left, real_inner_smul_right, hU k l hlk.symm, mul_zero]
  have h2 : MemLp id 2 S.μ := by rw [hμ]; exact IsGaussian.memLp_two_id
  rw [h.gamTr_eq hS h2 hU (hn l) (hn k) h12]
  congr 2
  funext j
  exact tau_normal hμ hS (hS.p_pos h) (hn l) (hn k) h12 j

end Setup
end Learn
end SL

