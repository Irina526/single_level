import SingleLevel.GenericA

/-! Theorem 19(c) (`thm:generic`), given right-hand side. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- General position of two vectors relative to a subspace. -/
def GenPos {n : ℕ} (E : Submodule ℝ (V n)) (h₁ h₂ : V n) : Prop :=
  ∀ α β : ℝ, α • h₁ + β • h₂ ∈ E → α = 0 ∧ β = 0

/-- Coordinates in which the set `H₁ = const, H₂ = const` of an affine space `p + Eᗮ` is flat. -/
lemma straighten {n : ℕ} {E : Submodule ℝ (V n)} {h₁ h₂ p : V n} (hgp : GenPos E h₁ h₂)
    {H₁ H₂ : (V n) → ℝ} (c₁ : ContDiffAt ℝ 1 H₁ p) (c₂ : ContDiffAt ℝ 1 H₂ p)
    (d₁ : HasFDerivAt H₁ (innerSL ℝ h₁) p) (d₂ : HasFDerivAt H₂ (innerSL ℝ h₂) p) :
    ∃ ψ Φ : (V n) → V n, ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ ψ (Φ z) ∧ ψ (Φ z) = z ∧
      (H₁ z = H₁ p → H₂ z = H₂ p → z - p ∈ Eᗮ →
        ⟪h₁, Φ z - p⟫_ℝ = 0 ∧ ⟪h₂, Φ z - p⟫_ℝ = 0 ∧ ∀ e ∈ E, ⟪e, Φ z - p⟫_ℝ = 0) := by
  -- dual vectors
  have hdual : ∀ x y : V n, GenPos E x y → ∃ u, (∀ e ∈ E, ⟪e, u⟫_ℝ = 0) ∧ ⟪x, u⟫_ℝ = 1 ∧
      ⟪y, u⟫_ℝ = 0 := by
    intro x y hxy
    have hx : x ∉ E ⊔ Submodule.span ℝ {y} := by
      intro hmem
      obtain ⟨e, he, w, hw, hsum⟩ := Submodule.mem_sup.1 hmem
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hw
      have := (hxy 1 (-β) (by rw [← hsum]; simpa using he)).1
      exact one_ne_zero this
    obtain ⟨u, hu, hneg⟩ := exists_descent _ hx
    refine ⟨(⟪x, u⟫_ℝ)⁻¹ • u, fun e he => ?_, ?_, ?_⟩
    · rw [inner_smul_right, hu e (Submodule.mem_sup_left he), mul_zero]
    · rw [inner_smul_right, inv_mul_cancel₀ hneg.ne]
    · rw [inner_smul_right, hu y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)),
        mul_zero]
  obtain ⟨u₁, e1, h11, h21⟩ := hdual h₁ h₂ hgp
  obtain ⟨u₂, e2, h22, h12⟩ := hdual h₂ h₁ fun α β h => (hgp β α (by rwa [add_comm])).symm
  let Φ : (V n) → V n := fun z => z + (H₁ z - H₁ p - ⟪h₁, z - p⟫_ℝ) • u₁ +
    (H₂ z - H₂ p - ⟪h₂, z - p⟫_ℝ) • u₂
  have hin : ∀ h : V n, ContDiffAt ℝ 1 (fun z : V n => ⟪h, z - p⟫_ℝ) p := fun h =>
    contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
  have hΦc : ContDiffAt ℝ 1 Φ p :=
    (contDiffAt_id.add (((c₁.sub contDiffAt_const).sub (hin h₁)).smul contDiffAt_const)).add
      (((c₂.sub contDiffAt_const).sub (hin h₂)).smul contDiffAt_const)
  have hdin : ∀ h : V n, HasFDerivAt (fun z : V n => ⟪h, z - p⟫_ℝ) (innerSL ℝ h) p := fun h => by
    have h1 : HasFDerivAt (fun z : V n => innerSL ℝ h z - ⟪h, p⟫_ℝ) (innerSL ℝ h) p :=
      ((innerSL ℝ h).hasFDerivAt (x := p)).sub_const _
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [inner_sub_right]
  have hflat : ∀ {H : (V n) → ℝ} {h : V n}, HasFDerivAt H (innerSL ℝ h) p → ∀ u : V n,
      HasFDerivAt (fun z => (H z - H p - ⟪h, z - p⟫_ℝ) • u) (0 : (V n) →L[ℝ] (V n)) p := by
    intro H h hH u
    have h1 : HasFDerivAt (fun z => H z - H p - ⟪h, z - p⟫_ℝ) (0 : (V n) →L[ℝ] ℝ) p := by
      simpa using (hH.sub_const (H p)).fun_sub (hdin h)
    simpa using h1.smul_const u
  have hΦd : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ (V n) : (V n) ≃L[ℝ] (V n)) :
      (V n) →L[ℝ] (V n)) p := by
    have h1 := ((hasFDerivAt_id p).fun_add (hflat d₁ u₁)).fun_add (hflat d₂ u₂)
    refine h1.congr_fderiv ?_
    ext w; simp
  refine ⟨hΦc.localInverse hΦd one_ne_zero, Φ, ?_⟩
  have g1 : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (hΦc.localInverse hΦd one_ne_zero) (Φ z) := by
    refine hΦc.continuousAt.eventually ?_
    have h1 := (hΦc.to_localInverse hΦd one_ne_zero).eventually (by simp)
    exact h1.mono fun y hy => hy.differentiableAt one_ne_zero
  have g2 := (hΦc.hasStrictFDerivAt hΦd one_ne_zero).eventually_left_inverse
  filter_upwards [g1, g2] with z hz1 hz2
  refine ⟨hz1, hz2, fun k1 k2 kE => ?_⟩
  have hΦz : Φ z - p = (z - p) + (-⟪h₁, z - p⟫_ℝ) • u₁ + (-⟪h₂, z - p⟫_ℝ) • u₂ := by
    simp only [Φ, k1, k2, sub_self, zero_sub]; abel
  rw [hΦz]
  simp only [inner_add_right, inner_smul_right]
  refine ⟨by rw [h11, h12]; ring, by rw [h21, h22]; ring, fun e he => ?_⟩
  rw [e1 e he, e2 e he, (Submodule.mem_orthogonal E _).1 kE e he]; ring

/-- Two orthogonal vectors that are orthogonal to `E` and lie in the span of `E` and the two
gradients. -/
lemma two_normals {n : ℕ} {E : Submodule ℝ (V n)} {h₁ h₂ : V n} (hgp : GenPos E h₁ h₂) :
    ∃ q q' : V n, q ≠ 0 ∧ q' ≠ 0 ∧ ⟪q, q'⟫_ℝ = 0 ∧ q ∈ Eᗮ ∧ q' ∈ Eᗮ ∧
      ∀ y : V n, ⟪h₁, y⟫_ℝ = 0 → ⟪h₂, y⟫_ℝ = 0 → (∀ e ∈ E, ⟪e, y⟫_ℝ = 0) →
        ⟪q, y⟫_ℝ = 0 ∧ ⟪q', y⟫_ℝ = 0 := by
  let e₁ := E.starProjection h₁
  let e₂ := E.starProjection h₂
  have m₁ : e₁ ∈ E := Submodule.starProjection_apply_mem E h₁
  have m₂ : e₂ ∈ E := Submodule.starProjection_apply_mem E h₂
  have o₁ : h₁ - e₁ ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal (K := E) h₁
  have o₂ : h₂ - e₂ ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal (K := E) h₂
  have hq : h₁ - e₁ ≠ 0 := fun h => by
    have := (hgp 1 0 (by rw [one_smul, zero_smul, add_zero, sub_eq_zero.1 h]; exact m₁)).1
    exact one_ne_zero this
  set r : ℝ := ⟪h₁ - e₁, h₂ - e₂⟫_ℝ / ⟪h₁ - e₁, h₁ - e₁⟫_ℝ with hr
  refine ⟨h₁ - e₁, (h₂ - e₂) - r • (h₁ - e₁), hq, fun h => ?_, ?_, o₁,
    sub_mem o₂ (Submodule.smul_mem _ _ o₁), fun y y1 y2 yE => ?_⟩
  · have := (hgp (-r) 1 (by
      have : -r • h₁ + (1 : ℝ) • h₂ = e₂ - r • e₁ := by
        rw [← sub_eq_zero, ← h]; module
      rw [this]
      exact sub_mem m₂ (Submodule.smul_mem _ _ m₁))).2
    exact one_ne_zero this
  · have : ⟪h₁ - e₁, h₁ - e₁⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hq
    rw [inner_sub_right, inner_smul_right, hr, div_mul_cancel₀ _ this, sub_self]
  · have k1 : ⟪h₁ - e₁, y⟫_ℝ = 0 := by rw [inner_sub_left, y1, yE _ m₁, sub_self]
    have k2 : ⟪h₂ - e₂, y⟫_ℝ = 0 := by rw [inner_sub_left, y2, yE _ m₂, sub_self]
    exact ⟨k1, by rw [inner_sub_left, k2, real_inner_smul_left, k1]; ring⟩

/-- **The counting step of Theorem 19(c).** Near a decision `p` with two tight constraints in general
position the costs `-κ g(z) - ν` with `ν ∈ E` form a null set. -/
lemma local_null {n : ℕ} {E : Submodule ℝ (V n)} {h₁ h₂ p : V n} (hgp : GenPos E h₁ h₂)
    {H₁ H₂ : (V n) → ℝ} (c₁ : ContDiffAt ℝ 1 H₁ p) (c₂ : ContDiffAt ℝ 1 H₂ p)
    (d₁ : HasFDerivAt H₁ (innerSL ℝ h₁) p) (d₂ : HasFDerivAt H₂ (innerSL ℝ h₂) p)
    (g : (V n) → V n) (O : Set (V n))
    (hg : ∀ ζ : (V n) → V n, ∀ x, DifferentiableAt ℝ ζ x → ζ x ∈ O →
      DifferentiableAt ℝ (fun x => g (ζ x)) x) :
    ∃ U ∈ 𝓝 p, volume {c : V n | ∃ z ∈ U, z ∈ O ∧ H₁ z = H₁ p ∧ H₂ z = H₂ p ∧ z - p ∈ Eᗮ ∧
      ∃ κ : ℝ, c + κ • g z ∈ E} = 0 := by
  obtain ⟨ψ, Φ, hev⟩ := straighten hgp c₁ c₂ d₁ d₂
  obtain ⟨q, q', hq, hq', hqq, hqE, hqE', hqK⟩ := two_normals hgp
  refine ⟨_, hev, ?_⟩
  let F : Submodule ℝ (V n) := E ⊔ Submodule.span ℝ {h₁, h₂}
  let Ψ : (V n) → V n := fun x => (-⟪q, x⟫_ℝ) • g (ψ (p + Fᗮ.starProjection x)) - E.starProjection x
  let X : Set (V n) := {x | ⟪q', x⟫_ℝ = 0 ∧ DifferentiableAt ℝ ψ (p + Fᗮ.starProjection x) ∧
    ψ (p + Fᗮ.starProjection x) ∈ O}
  have hX : volume X = 0 := by
    refine measure_mono_null (t := ((Submodule.span ℝ {q'})ᗮ : Set (V n))) (fun x hx => ?_)
      (Measure.addHaar_submodule _ _ fun htop => hq' ?_)
    · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx.1
    · have : q' ∈ (Submodule.span ℝ {q'})ᗮ := htop ▸ Submodule.mem_top
      exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 this)
  have hΨ : DifferentiableOn ℝ Ψ X := by
    intro x hx
    have k1 : DifferentiableAt ℝ (fun x : V n => p + Fᗮ.starProjection x) x := by fun_prop
    have k2 : DifferentiableAt ℝ (fun x : V n => ψ (p + Fᗮ.starProjection x)) x :=
      hx.2.1.comp x k1
    have k3 := hg _ x k2 hx.2.2
    have k4 : DifferentiableAt ℝ (fun x : V n => -⟪q, x⟫_ℝ) x :=
      ((differentiableAt_const _).inner ℝ differentiableAt_id).fun_neg
    have k5 : DifferentiableAt ℝ (fun x : V n => E.starProjection x) x := by fun_prop
    exact ((k4.fun_smul k3).fun_sub k5).differentiableWithinAt
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΨ hX)
  rintro c ⟨z, ⟨hz1, hz2, hz3⟩, hzO, k1, k2, kE, κ, hκ⟩
  obtain ⟨y1, y2, yE⟩ := hz3 k1 k2 kE
  obtain ⟨yq, yq'⟩ := hqK _ y1 y2 yE
  set y := Φ z - p with hy
  set ν := -(c + κ • g z) with hν
  have hνE : ν ∈ E := neg_mem hκ
  have hqq0 : ⟪q, q⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hq
  have hyF : y ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hw
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, yE e he, y1, y2]
    ring
  have hqF : q ∈ F := by
    rw [← Submodule.orthogonal_orthogonal F, Submodule.mem_orthogonal]
    intro u hu
    have hu' := (Submodule.mem_orthogonal F u).1 hu
    have := (hqK u (hu' h₁ (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
      (hu' h₂ (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
      fun e he => hu' e (Submodule.mem_sup_left he)).1
    rwa [real_inner_comm]
  have hEF : ν ∈ F := Submodule.mem_sup_left hνE
  let t : ℝ := κ / ⟪q, q⟫_ℝ
  have p1 : Fᗮ.starProjection (y + ν + t • q) = y := by
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.2 hyF,
      Submodule.starProjection_orthogonal_apply_eq_zero hEF,
      Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.smul_mem _ _ hqF)]
    simp
  have hyE : y ∈ Eᗮ := (Submodule.mem_orthogonal E y).2 yE
  have p2 : E.starProjection (y + ν + t • q) = ν := by
    rw [map_add, map_add, Submodule.starProjection_eq_self_iff.2 hνE,
      E.starProjection_apply_eq_zero_iff.2 hyE,
      E.starProjection_apply_eq_zero_iff.2 (Submodule.smul_mem _ _ hqE)]
    simp
  have hqν : ⟪q, ν⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal E q).1 hqE ν hνE
  have hqν' : ⟪q', ν⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal E q').1 hqE' ν hνE
  have p3 : ⟪q, y + ν + t • q⟫_ℝ = κ := by
    rw [inner_add_right, inner_add_right, inner_smul_right, yq, hqν]
    simp only [t]; field_simp; ring
  have p4 : ⟪q', y + ν + t • q⟫_ℝ = 0 := by
    rw [inner_add_right, inner_add_right, inner_smul_right, yq', hqν', real_inner_comm, hqq]; ring
  have p5 : p + y = Φ z := by rw [hy]; abel
  refine ⟨y + ν + t • q, ⟨p4, ?_, ?_⟩, ?_⟩
  · rw [p1, p5]; exact hz1
  · rw [p1, p5, hz2]; exact hzO
  · simp only [Ψ]
    rw [p1, p2, p3, p5, hz2, hν]
    module

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

lemma gradient_spread {l : L} {z : V n} (h : 0 < P.spread l z) :
    gradient (P.spread l) z = P.gspread l z :=
  (hasGradientAt_iff_hasFDerivAt.2 (P.hasFDerivAt_spread h)).gradient

/-- The left side of the robust constraint `l` for the size `ρ`. -/
noncomputable def rob (ρ : ℝ) (l : L) (z : V n) : ℝ := ⟪P.a l, z⟫_ℝ + ρ * P.spread l z

lemma contDiffAt_rob {ρ : ℝ} {l : L} {z : V n} (h : 0 < P.spread l z) :
    ContDiffAt ℝ 1 (P.rob ρ l) z := by
  have h0 : P.B l z ≠ 0 := norm_pos_iff.1 h
  have h1 : ContDiffAt ℝ 1 (P.spread l) z := (P.B l).contDiff.contDiffAt.norm ℝ h0
  exact (contDiffAt_const.inner ℝ contDiffAt_id).add (contDiffAt_const.mul h1)

lemma hasFDerivAt_rob {ρ : ℝ} {l : L} {z : V n} (h : 0 < P.spread l z) :
    HasFDerivAt (P.rob ρ l) (innerSL ℝ (P.a l + ρ • P.gspread l z)) z := by
  have h1 : HasFDerivAt (fun z => innerSL ℝ (P.a l) z + ρ * P.spread l z)
      (innerSL ℝ (P.a l) + ρ • innerSL ℝ (P.gspread l z)) z :=
    (innerSL ℝ (P.a l)).hasFDerivAt.fun_add ((P.hasFDerivAt_spread h).const_mul ρ)
  refine h1.congr_fderiv ?_
  ext w; simp

/-- **Theorem 19(c) (`thm:generic`), given right-hand side.** Fix `b` and the size `ρ`. For almost every
cost the test fails at every decision in `Z` with positive spreads at which two uncertain constraints
are tight for the size `ρ` and in general position relative to the span of the normals of the certain
constraints that are tight there. The sign of `ρ` does not matter. -/
theorem generic_given_rhs [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T) (b : L → ℝ)
    (ρ : ℝ) :
    ∀ᵐ c : V n, ∀ z ∈ P.Z, (∀ l, 0 < P.spread l z) →
      (∃ l k, l ≠ k ∧ P.Tight ρ b l z ∧ P.Tight ρ b k z ∧
        GenPos (Submodule.span ℝ (P.d '' tightSet P.d P.δ z))
          (P.a l + ρ • gradient (P.spread l) z) (P.a k + ρ • gradient (P.spread k) z)) →
      ¬ P.Passes T b c z := by
  let g : (V n) → V n := fun z => P.partGrad Finset.univ T (fun l => P.slack b l z) z
  let O : Set (V n) := {z | ∀ l, 0 < P.spread l z}
  have hg : ∀ ζ : (V n) → V n, ∀ x, DifferentiableAt ℝ ζ x → ζ x ∈ O →
      DifferentiableAt ℝ (fun x => g (ζ x)) x := fun ζ x hζ hx =>
    P.differentiableAt_partGrad (r := fun x l => P.slack b l (ζ x)) hT (fun i _ => by
      have h1 : DifferentiableAt ℝ (P.slack b i ∘ ζ) x :=
        (P.hasFDerivAt_slack (hx i)).differentiableAt.comp x hζ
      exact h1) hζ fun i _ => hx i
  have key : ∀ (S : Set J) (l k : L), ∀ᵐ c : V n, ∀ z, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → z ∈ O →
      P.rob ρ l z = b l → P.rob ρ k z = b k → GenPos (Submodule.span ℝ (P.d '' S))
        (P.a l + ρ • P.gspread l z) (P.a k + ρ • P.gspread k z) →
      ∀ κ : ℝ, c + κ • g z ∉ Submodule.span ℝ (P.d '' S) := by
    intro S l k
    set E := Submodule.span ℝ (P.d '' S) with hE
    let D : Set (V n) := {z | (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) ∧ z ∈ O ∧ P.rob ρ l z = b l ∧
      P.rob ρ k z = b k ∧ GenPos E (P.a l + ρ • P.gspread l z) (P.a k + ρ • P.gspread k z)}
    have hloc : ∀ p : V n, ∃ U : Set (V n), p ∈ D → U ∈ 𝓝 p ∧ volume {c : V n | ∃ z ∈ U, z ∈ O ∧
        P.rob ρ l z = P.rob ρ l p ∧ P.rob ρ k z = P.rob ρ k p ∧ z - p ∈ Eᗮ ∧
        ∃ κ : ℝ, c + κ • g z ∈ E} = 0 := by
      intro p
      by_cases hp : p ∈ D
      · obtain ⟨U, hU, h0⟩ := local_null hp.2.2.2.2 (P.contDiffAt_rob (hp.2.1 l))
          (P.contDiffAt_rob (hp.2.1 k)) (P.hasFDerivAt_rob (hp.2.1 l))
          (P.hasFDerivAt_rob (hp.2.1 k)) g O hg
        exact ⟨U, fun _ => ⟨hU, h0⟩⟩
      · exact ⟨∅, fun h => absurd h hp⟩
    choose U hU using hloc
    obtain ⟨t, htD, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U) (s := D)
      fun p hp => mem_nhdsWithin_of_mem_nhds (hU p hp).1
    have h0 : volume (⋃ p ∈ t, {c : V n | ∃ z ∈ U p, z ∈ O ∧
        P.rob ρ l z = P.rob ρ l p ∧ P.rob ρ k z = P.rob ρ k p ∧ z - p ∈ Eᗮ ∧
        ∃ κ : ℝ, c + κ • g z ∈ E}) = 0 :=
      (measure_biUnion_null_iff htc).2 fun p hp => (hU p (htD hp)).2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with c hc z h1 h2 h3 h4 h5 κ h6
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 (hcov (show z ∈ D from ⟨h1, h2, h3, h4, h5⟩))
    have hpD := htD hp
    exact hc (Set.mem_iUnion₂.2 ⟨p, hp, z, hzp, h2, by rw [h3, hpD.2.2.1], by
      rw [h4, hpD.2.2.2.1], P.sub_mem_orth h1 hpD.1, κ, h6⟩)
  filter_upwards [ae_all_iff.2 fun S => ae_all_iff.2 fun l => ae_all_iff.2 fun k => key S l k]
    with c hc z hz hσ ⟨l, k, _, h1, h2, h3⟩ ⟨κ, _, hκ⟩
  rw [P.gradient_spread (hσ l), P.gradient_spread (hσ k)] at h3
  refine hc (tightSet P.d P.δ z) l k z (fun j hj => hj) hσ h1 h2 h3 κ ?_
  have h4 := P.normalCone_subset hz hκ
  rw [P.gradient_risk (hT.differentiable (by norm_num)) hσ] at h4
  have h5 := neg_mem h4
  convert h5 using 1
  simp only [g]
  abel

end Ell
end SL

#print axioms SL.Ell.generic_given_rhs
