import SingleLevel.Ell
import SingleLevel.Theorem2Rhs

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- **The counting step of Theorem 19.** `S` is a null set of slack vectors. The pairs `(b, c)` that a
differentiable formula produces from `s ∈ S`, a decision `z` of the affine space `z₁ + Eᗮ` and a
normal vector in `E` form a null set. No submanifolds are needed, because the domain can be written
with as many coordinates as the target. -/
lemma null_core {L : Type*} [Fintype L] {n : ℕ} (E : Submodule ℝ (V n)) (z₁ : V n)
    {S : Set (L → ℝ)} (hS : volume S = 0) (G : Set (V n))
    (β : (L → ℝ) × (V n) → (L → ℝ)) (γ : (L → ℝ) × (V n) → V n)
    (hβ : ∀ s ∈ S, ∀ z ∈ G, DifferentiableAt ℝ β (s, z))
    (hγ : ∀ s ∈ S, ∀ z ∈ G, DifferentiableAt ℝ γ (s, z)) :
    volume {p : (L → ℝ) × (V n) | ∃ s ∈ S, ∃ z ∈ G, z - z₁ ∈ Eᗮ ∧ p.1 = β (s, z) ∧
      p.2 - γ (s, z) ∈ E} = 0 := by
  let Θ : (L → ℝ) × (V n) → (L → ℝ) × (V n) := fun q => (q.1, z₁ + Eᗮ.starProjection q.2)
  let Φ : (L → ℝ) × (V n) → (L → ℝ) × (V n) := fun q => (β (Θ q), γ (Θ q) + E.starProjection q.2)
  let D : Set ((L → ℝ) × (V n)) := {q | q.1 ∈ S ∧ (Θ q).2 ∈ G}
  have hD : volume D = 0 := by
    refine measure_mono_null (t := S ×ˢ Set.univ) (fun q hq => ⟨hq.1, trivial⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hS, zero_mul]
  have hΘ : Differentiable ℝ Θ := by fun_prop
  have hΦ : DifferentiableOn ℝ Φ D := by
    intro q hq
    have h1 : DifferentiableAt ℝ (fun q => β (Θ q)) q := (hβ _ hq.1 _ hq.2).comp q (hΘ q)
    have h2 : DifferentiableAt ℝ (fun q => γ (Θ q)) q := (hγ _ hq.1 _ hq.2).comp q (hΘ q)
    have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => E.starProjection q.2) q := by fun_prop
    exact (h1.prodMk (h2.add h3)).differentiableWithinAt
  have : (volume : Measure ((L → ℝ) × (V n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΦ hD)
  rintro ⟨b, c⟩ ⟨s, hs, z, hz, hzE, hb, hc⟩
  have hν := hc
  set ν := c - γ (s, z) with hνdef
  have hp1 : Eᗮ.starProjection (z - z₁ + ν) = z - z₁ := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hzE,
      Submodule.starProjection_orthogonal_apply_eq_zero hν, add_zero]
  have hp2 : E.starProjection (z - z₁ + ν) = ν := by
    rw [map_add, Submodule.starProjection_eq_self_iff.2 hν,
      E.starProjection_apply_eq_zero_iff.2 hzE, zero_add]
  have hΘq : Θ (s, z - z₁ + ν) = (s, z) := by
    simp only [Θ, hp1]; congr 1; abel
  refine ⟨(s, z - z₁ + ν), ⟨hs, by rw [hΘq]; exact hz⟩, ?_⟩
  simp only [Φ, hΘq, hp2]
  refine Prod.ext hb.symm ?_
  simp [hνdef]

/-- A vector that is orthogonal to `Eᗮ` lies in `E`. -/
lemma mem_of_orth {n : ℕ} {E : Submodule ℝ (V n)} {v : V n}
    (h : ∀ w, (∀ k ∈ E, ⟪k, w⟫_ℝ = 0) → ⟪v, w⟫_ℝ = 0) : v ∈ E := by
  by_contra hv
  obtain ⟨w, hw, hlt⟩ := exists_descent E hv
  exact hlt.ne (h w hw)

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The gradient of the spread, `∇σ_l(z) = B_lᵀ B_l z / σ_l(z)`. -/
noncomputable def gspread (l : L) (z : V n) : V n :=
  (P.spread l z)⁻¹ • ContinuousLinearMap.adjoint (P.B l) (P.B l z)

lemma spread_nonneg (l : L) (z : V n) : 0 ≤ P.spread l z := norm_nonneg _

lemma continuous_spread (l : L) : Continuous (P.spread l) := (P.B l).continuous.norm

lemma hasFDerivAt_spread {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasFDerivAt (P.spread l) (innerSL ℝ (P.gspread l z)) z := by
  have h1 : HasFDerivAt (fun z => ‖P.B l z‖ ^ 2) (2 • (innerSL ℝ (P.B l z)).comp (P.B l)) z :=
    (P.B l).hasFDerivAt.norm_sq
  have hne : ‖P.B l z‖ ^ 2 ≠ 0 := by have : 0 < ‖P.B l z‖ := h; positivity
  have h2 := h1.sqrt hne
  have h3 : (fun z => √(‖P.B l z‖ ^ 2)) = P.spread l := by
    funext z; exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  convert h2 using 1
  ext w
  have : 0 < ‖P.B l z‖ := h
  simp [gspread, spread, ContinuousLinearMap.adjoint_inner_left,
    Real.sqrt_sq (norm_nonneg (P.B l z))]
  ring

lemma differentiableAt_gspread {l : L} {z : V n} (h : 0 < P.spread l z) :
    DifferentiableAt ℝ (P.gspread l) z := by
  have h1 := (P.hasFDerivAt_spread h).differentiableAt
  unfold gspread
  exact (h1.fun_inv h.ne').fun_smul (by fun_prop)

/-- The gradient of `z ↦ T (s_l(z))` at a decision with slack `r`. -/
noncomputable def rowGrad (T : ℝ → ℝ) (r : ℝ) (l : L) (z : V n) : V n :=
  (-(deriv T r / P.spread l z)) • (P.a l + r • P.gspread l z)

lemma hasFDerivAt_slack {b : L → ℝ} {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasFDerivAt (P.slack b l)
      (innerSL ℝ ((-(P.spread l z)⁻¹) • (P.a l + P.slack b l z • P.gspread l z))) z := by
  have h1 : HasFDerivAt (fun z => b l - ⟪P.a l, z⟫_ℝ) (-(innerSL ℝ (P.a l))) z := by
    have := (innerSL ℝ (P.a l)).hasFDerivAt (x := z)
    exact this.const_sub (b l)
  have h2 := h1.mul ((hasDerivAt_inv h.ne').comp_hasFDerivAt z (P.hasFDerivAt_spread h))
  have h3 : (fun z => b l - ⟪P.a l, z⟫_ℝ) * ((fun x : ℝ => x⁻¹) ∘ P.spread l) = P.slack b l := by
    funext z; simp [slack, div_eq_mul_inv]
  rw [h3] at h2
  refine h2.congr_fderiv ?_
  ext w
  have := h.ne'
  simp [slack]
  field_simp
  ring

lemma hasFDerivAt_row {T : ℝ → ℝ} (hT : Differentiable ℝ T) {b : L → ℝ} {l : L} {z : V n}
    (h : 0 < P.spread l z) :
    HasFDerivAt (fun z => T (P.slack b l z)) (innerSL ℝ (P.rowGrad T (P.slack b l z) l z)) z := by
  have h1 := (hT (P.slack b l z)).hasDerivAt.comp_hasFDerivAt z (P.hasFDerivAt_slack (b := b) h)
  refine h1.congr_fderiv ?_
  ext w
  simp [rowGrad]
  ring

/-- The risk of the constraints in `A`, with the smooth formula `T (s_l(z))` for each of them. -/
noncomputable def partRisk (A : Finset L) (T : ℝ → ℝ) (b : L → ℝ) (z : V n) : ℝ :=
  ∑ l ∈ A, T (P.slack b l z)

/-- The gradient of `partRisk` at a decision whose slacks are `r`. -/
noncomputable def partGrad (A : Finset L) (T : ℝ → ℝ) (r : L → ℝ) (z : V n) : V n :=
  ∑ l ∈ A, P.rowGrad T (r l) l z

lemma hasFDerivAt_partRisk {T : ℝ → ℝ} (hT : Differentiable ℝ T) {b : L → ℝ} {A : Finset L}
    {z : V n} (h : ∀ l ∈ A, 0 < P.spread l z) :
    HasFDerivAt (P.partRisk A T b) (innerSL ℝ (P.partGrad A T (fun l => P.slack b l z) z)) z := by
  unfold partRisk partGrad
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun l hl => P.hasFDerivAt_row hT (h l hl)

lemma eventually_spread {l : L} {z : V n} (h : 0 < P.spread l z) :
    ∀ᶠ y in 𝓝 z, 0 < P.spread l y :=
  (P.continuous_spread l).continuousAt.eventually (lt_mem_nhds h)

lemma rowRisk_of_pos {T : ℝ → ℝ} {b : L → ℝ} {l : L} {z : V n} (h : 0 < P.spread l z) :
    P.rowRisk T b l z = T (P.slack b l z) := by
  rw [rowRisk, if_neg h.ne']

/-- With positive spreads the total risk has the expected gradient. -/
lemma gradient_risk [Fintype L] {T : ℝ → ℝ} (hT : Differentiable ℝ T) {b : L → ℝ} {z : V n}
    (h : ∀ l, 0 < P.spread l z) :
    gradient (P.risk T b) z = P.partGrad Finset.univ T (fun l => P.slack b l z) z := by
  have h1 : P.risk T b =ᶠ[𝓝 z] P.partRisk Finset.univ T b := by
    have : ∀ᶠ y in 𝓝 z, ∀ l, 0 < P.spread l y := eventually_all.2 fun l => P.eventually_spread (h l)
    filter_upwards [this] with y hy
    exact Finset.sum_congr rfl fun l _ => P.rowRisk_of_pos (hy l)
  rw [h1.gradient_eq]
  exact (hasGradientAt_iff_hasFDerivAt.2 (P.hasFDerivAt_partRisk hT fun l _ => h l)).gradient

/-- A vector of the normal cone is nonpositive on every feasible direction. -/
lemma normalCone_le [Finite J] {z v : V n} (hz : z ∈ P.Z) (hv : v ∈ P.normalCone z) {w : V n}
    (hw : ∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, w⟫_ℝ ≤ 0) : ⟪v, w⟫_ℝ ≤ 0 := by
  obtain ⟨t, hf, ht⟩ := ((eventually_feas hz hw).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  have := hv _ hf
  rw [add_sub_cancel_left, inner_smul_right] at this
  exact nonpos_of_mul_nonpos_right this ht

/-- The normal cone lies in the span of the normals of the tight certain constraints. -/
lemma normalCone_subset [Finite J] {z v : V n} (hz : z ∈ P.Z) (hv : v ∈ P.normalCone z) :
    v ∈ Submodule.span ℝ (P.d '' tightSet P.d P.δ z) := by
  refine mem_of_orth fun w hw => ?_
  have h0 : ∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, w⟫_ℝ = 0 := fun j hj =>
    hw _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have h1 := P.normalCone_le hz hv fun j hj => (h0 j hj).le
  have h2 := P.normalCone_le (w := -w) hz hv fun j hj => by rw [inner_neg_right, h0 j hj, neg_zero]
  rw [inner_neg_right] at h2
  linarith

/-- Decisions at which the same certain constraints are tight differ by a vector orthogonal to their
normals. -/
lemma sub_mem_orth {S : Set J} {z z' : V n} (hz : ∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j)
    (hz' : ∀ j ∈ S, ⟪P.d j, z'⟫_ℝ = P.δ j) : z - z' ∈ (Submodule.span ℝ (P.d '' S))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; rw [inner_sub_right, hz j hj, hz' j hj, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

end Ell
end SL
