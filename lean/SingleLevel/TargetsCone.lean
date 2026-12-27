import Mathlib

/-! Tools for Theorem `thm:test` of Appendix `app:targets`. The regular normal cone, the first-order
condition for a local minimizer, the theorem of the alternative of Motzkin, and the curve from the
implicit function theorem. -/

open Set Filter Topology
open scoped InnerProductSpace

namespace SL.Targets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regular normal cone of `Z` at `z₀` (Rockafellar and Wets, Definition 6.3),
`⟪v, z - z₀⟫ ≤ o(‖z - z₀‖)` for `z ∈ Z`. -/
def RegNormal (Z : Set E) (z₀ : E) : Set E :=
  {v | ∀ c : ℝ, 0 < c → ∀ᶠ z in 𝓝[Z] z₀, ⟪v, z - z₀⟫_ℝ ≤ c * ‖z - z₀‖}

lemma mem_regNormal {Z : Set E} {z₀ v : E} : v ∈ RegNormal Z z₀ ↔
    ∀ c : ℝ, 0 < c → ∀ᶠ z in 𝓝[Z] z₀, ⟪v, z - z₀⟫_ℝ ≤ c * ‖z - z₀‖ := Iff.rfl

lemma RegNormal.zero (Z : Set E) (z₀ : E) : (0 : E) ∈ RegNormal Z z₀ := fun c hc =>
  Eventually.of_forall fun z => by rw [inner_zero_left]; positivity

lemma RegNormal.add {Z : Set E} {z₀ v w : E} (hv : v ∈ RegNormal Z z₀) (hw : w ∈ RegNormal Z z₀) :
    v + w ∈ RegNormal Z z₀ := fun c hc => by
  filter_upwards [hv (c / 2) (half_pos hc), hw (c / 2) (half_pos hc)] with z h1 h2
  rw [inner_add_left]; linarith

lemma RegNormal.smul {Z : Set E} {z₀ v : E} (hv : v ∈ RegNormal Z z₀) {t : ℝ} (ht : 0 ≤ t) :
    t • v ∈ RegNormal Z z₀ := fun c hc => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul]; exact RegNormal.zero Z z₀ c hc
  filter_upwards [hv (c / t) (div_pos hc ht)] with z h1
  rw [real_inner_smul_left]
  calc t * ⟪v, z - z₀⟫_ℝ ≤ t * (c / t * ‖z - z₀‖) := by gcongr
    _ = c * ‖z - z₀‖ := by field_simp

lemma RegNormal.sum {Z : Set E} {z₀ : E} {ι : Type*} (s : Finset ι) {v : ι → E}
    (hv : ∀ i ∈ s, v i ∈ RegNormal Z z₀) : ∑ i ∈ s, v i ∈ RegNormal Z z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact RegNormal.zero Z z₀
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact RegNormal.add (hv i (Finset.mem_insert_self i s))
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

lemma RegNormal.anti {Z Z' : Set E} (h : Z' ⊆ Z) (z₀ : E) : RegNormal Z z₀ ⊆ RegNormal Z' z₀ :=
  fun _ hv c hc => (hv c hc).filter_mono (nhdsWithin_mono _ h)

section
variable [CompleteSpace E]

lemma eventually_taylor {f : E → ℝ} {z₀ : E} (hf : DifferentiableAt ℝ f z₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 z₀, |f z - f z₀ - ⟪gradient f z₀, z - z₀⟫_ℝ| ≤ c * ‖z - z₀‖ := by
  have h1 := (hasGradientAt_iff_isLittleO.1 hf.hasGradientAt).def hc
  simpa using h1

/-- `-∇f(z₀)` is a regular normal if and only if `f ≥ f(z₀) - o(‖z - z₀‖)` on `Z`. -/
lemma neg_gradient_mem_iff {Z : Set E} {f : E → ℝ} {z₀ : E} (hf : DifferentiableAt ℝ f z₀) :
    -gradient f z₀ ∈ RegNormal Z z₀ ↔
      ∀ c : ℝ, 0 < c → ∀ᶠ z in 𝓝[Z] z₀, f z₀ - c * ‖z - z₀‖ ≤ f z := by
  constructor
  · intro h c hc
    filter_upwards [h (c / 2) (half_pos hc),
      (eventually_taylor hf (half_pos hc)).filter_mono nhdsWithin_le_nhds] with z h1 h2
    rw [inner_neg_left] at h1
    have h3 := abs_le.1 h2
    linarith [h3.1]
  · intro h c hc
    filter_upwards [h (c / 2) (half_pos hc),
      (eventually_taylor hf (half_pos hc)).filter_mono nhdsWithin_le_nhds] with z h1 h2
    rw [inner_neg_left]
    have h3 := abs_le.1 h2
    linarith [h3.2]

/-- **First-order condition for a local minimizer** over any set (Rockafellar and Wets,
Theorem 6.12). -/
lemma neg_gradient_mem_of_isLocalMinOn {Z : Set E} {f : E → ℝ} {z₀ : E}
    (hf : DifferentiableAt ℝ f z₀) (h : IsLocalMinOn f Z z₀) :
    -gradient f z₀ ∈ RegNormal Z z₀ := by
  refine (neg_gradient_mem_iff hf).2 fun c hc => ?_
  filter_upwards [h] with z hz
  have : 0 ≤ c * ‖z - z₀‖ := by positivity
  linarith

/-- The gradient of a function that is at most `f(z₀)` on `Z` is a regular normal. -/
lemma gradient_mem_of_le {Z : Set E} {f : E → ℝ} {z₀ : E} (hf : DifferentiableAt ℝ f z₀)
    (h : ∀ᶠ z in 𝓝[Z] z₀, f z ≤ f z₀) : gradient f z₀ ∈ RegNormal Z z₀ := fun c hc => by
  filter_upwards [h, (eventually_taylor hf hc).filter_mono nhdsWithin_le_nhds] with z h1 h2
  have h3 := abs_le.1 h2
  linarith [h3.1]

/-- **The first-order condition is sufficient for a convex function on a convex set.** -/
lemma isMinOn_of_neg_gradient_mem {S : Set E} {f : E → ℝ} {z₀ : E} (hz₀ : z₀ ∈ S)
    (hconv : ConvexOn ℝ S f) (hf : DifferentiableAt ℝ f z₀)
    (h : -gradient f z₀ ∈ RegNormal S z₀) : ∀ z ∈ S, f z₀ ≤ f z := by
  intro z hz
  refine le_of_forall_pos_le_add fun e he => ?_
  set c : ℝ := e / (‖z - z₀‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcz : c * ‖z - z₀‖ ≤ e := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (z - z₀)]
  have h1 := (neg_gradient_mem_iff hf).1 h c hc0
  -- a small step from `z₀` toward `z`
  have h2 : Tendsto (fun t : ℝ => z₀ + t • (z - z₀)) (𝓝[>] 0) (𝓝[S] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => z₀ + t • (z - z₀) := by fun_prop
      have h3 := this.tendsto 0
      rw [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact hconv.1.add_smul_sub_mem hz₀ hz ⟨ht.1.le, ht.2.le⟩
  obtain ⟨t, ht1, ht⟩ := ((h2.eventually h1).and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have h4 : z₀ + t • (z - z₀) = (1 - t) • z₀ + t • z := by module
  have h5 := hconv.2 hz₀ hz (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
  rw [← h4, smul_eq_mul, smul_eq_mul] at h5
  have h6 : ‖z₀ + t • (z - z₀) - z₀‖ = t * ‖z - z₀‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
  rw [h6] at ht1
  have h7 : t * f z₀ ≤ t * (f z + e) := by nlinarith [mul_le_mul_of_nonneg_left hcz ht.1.le]
  exact le_of_mul_le_mul_left h7 ht.1

end

set_option linter.deprecated false in
/-- **The theorem of the alternative of Motzkin.** -/
theorem motzkin [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] (a : ι → E) (c : κ → E)
    (h : ¬ ∃ w, (∀ i, ⟪a i, w⟫_ℝ < 0) ∧ ∀ k, ⟪c k, w⟫_ℝ = 0) :
    ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧
      ∑ i, μ i • a i ∈ Submodule.span ℝ (range c) := by
  classical
  by_contra hcon
  push Not at hcon
  let L : (ι → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (a i)
  have hL : ∀ m, L m = ∑ i, m i • a i := fun m => by simp [L]
  have hdisj : Disjoint (L '' stdSimplex ℝ ι) (Submodule.span ℝ (range c) : Set E) := by
    rw [disjoint_left]
    rintro _ ⟨m, hm, rfl⟩ h1
    rw [hL] at h1
    exact hcon m hm.1 hm.2 h1
  obtain ⟨f, u, v, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ ι).linear_image L)
    ((isCompact_stdSimplex ℝ ι).image L.continuous_of_finiteDimensional)
    (Submodule.span ℝ (range c)).convex (Submodule.isClosed_of_finiteDimensional _) hdisj
  have hv : v < 0 := by simpa using h3 0 (Submodule.zero_mem _)
  have h4 : ∀ x ∈ Submodule.span ℝ (range c), f x = 0 := by
    intro x hx
    by_contra hne
    have h5 := h3 ((v / f x) • x) (Submodule.smul_mem _ _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h5
    exact lt_irrefl _ h5
  refine h ⟨(InnerProductSpace.toDual ℝ E).symm f, fun i => ?_, fun k => ?_⟩
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have h5 := h1 _ ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, rfl⟩
    rw [hL, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h5
    simp only [Pi.single_eq_same, one_smul] at h5
    linarith
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact h4 _ (Submodule.subset_span (mem_range_self k))

/-- **The curve from the implicit function theorem.** If the gradients of the equations are linearly
independent at `z₀` and `d` keeps them to first order, there is a curve `z₀ + τ d + o(τ)` on which the
equations hold. -/
theorem exists_curve [FiniteDimensional ℝ E] {κ : Type*} [Finite κ] {χ : κ → E → ℝ} {z₀ d : E}
    (hχ : ∀ k, HasStrictFDerivAt (χ k) (fderiv ℝ (χ k) z₀) z₀) (h0 : ∀ k, χ k z₀ = 0)
    (hli : LinearIndependent ℝ fun k => gradient (χ k) z₀)
    (hd : ∀ k, ⟪gradient (χ k) z₀, d⟫_ℝ = 0) :
    ∃ ψ : ℝ → E, ψ 0 = z₀ ∧ HasDerivAt ψ d 0 ∧ ∀ᶠ τ in 𝓝 0, ∀ k, χ k (ψ τ) = 0 := by
  classical
  have := Fintype.ofFinite κ
  have hgr : ∀ k v, fderiv ℝ (χ k) z₀ v = ⟪gradient (χ k) z₀, v⟫_ℝ := fun k v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  let X : E → κ → ℝ := fun z k => χ k z
  let X' : E →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k => fderiv ℝ (χ k) z₀
  have hX : HasStrictFDerivAt X X' z₀ := hasStrictFDerivAt_pi.2 hχ
  have hsurj : X'.range = ⊤ := by
    by_contra hne
    obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hg ?_
    have h1 : ∑ k, g (Pi.single k 1) • gradient (χ k) z₀ = 0 := by
      refine ext_inner_right ℝ fun v => ?_
      have h2 : g (X' v) = 0 := hle (LinearMap.mem_range_self _ v)
      rw [LinearMap.pi_apply_eq_sum_univ g (X' v)] at h2
      rw [inner_zero_left, sum_inner, ← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left, ← hgr, smul_eq_mul, mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have h3 := Fintype.linearIndependent_iff.1 hli _ h1
    refine LinearMap.pi_ext' fun k => ?_
    ext
    simpa using h3 k
  have hdk : X' d = 0 := by
    ext k
    change fderiv ℝ (χ k) z₀ d = 0
    rw [hgr, hd]
  let e : X'.ker := ⟨d, hdk⟩
  have h1 := hX.to_implicitFunction hsurj
  have h2 := hX.map_implicitFunction_eq hsurj
  have hX0 : X z₀ = 0 := funext h0
  refine ⟨fun τ => hX.implicitFunction X X' hsurj (X z₀) (τ • e), ?_, ?_, ?_⟩
  · simp
  · have h3 : HasDerivAt (fun τ : ℝ => τ • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
    have h4 : HasFDerivAt (hX.implicitFunction X X' hsurj (X z₀)) X'.ker.subtypeL ((0 : ℝ) • e) := by
      rw [zero_smul]; exact h1.hasFDerivAt
    exact h4.comp_hasDerivAt 0 h3
  · have h3 : Tendsto (fun τ : ℝ => (X z₀, τ • e)) (𝓝 0) (𝓝 (X z₀, 0)) := by
      have : Continuous fun τ : ℝ => (X z₀, τ • e) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [h3.eventually h2] with τ hτ k
    rw [hX0] at hτ ⊢
    exact congrFun hτ k

end SL.Targets

#print axioms SL.Targets.motzkin
#print axioms SL.Targets.exists_curve
#print axioms SL.Targets.isMinOn_of_neg_gradient_mem
