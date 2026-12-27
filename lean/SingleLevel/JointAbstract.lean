import SingleLevel.GenericCor

/-! Theorem 19(a) and Corollary 20 for an abstract measure of risk `R (b, z)`. The proofs of
`app:generic` use only the properties collected in `SmoothRisk`. They are checked for the joint
violation of normal data in `JointC.lean`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- What the proofs of Theorem 19(a) and Corollary 20 need from a risk `R (b, z)` on a set `O` of
decisions. `rate` says that relaxing any one uncertain constraint lowers the risk at a positive rate. -/
structure SmoothRisk {n m : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] (P : Ell n m J L)
    (O : Set (V n)) (R : (L → ℝ) × (V n) → ℝ) : Prop where
  isOpen : IsOpen O
  spread : ∀ z ∈ O, ∀ l, 0 < P.spread l z
  smooth : ∀ b, ∀ z ∈ O, ContDiffAt ℝ 2 R (b, z)
  rate : ∀ b, ∀ z ∈ O, ∀ l, fderiv ℝ R (b, z) (Pi.single l 1, 0) < 0

/-- The counting step with a null set of slack vectors that may depend on the decision. -/
lemma null_core' {L : Type*} [Fintype L] {n : ℕ} (E : Submodule ℝ (V n)) (z₁ : V n)
    {D : Set ((L → ℝ) × (V n))} (hDm : MeasurableSet D) (hD : ∀ z, volume {s | (s, z) ∈ D} = 0)
    (β : (L → ℝ) × (V n) → (L → ℝ)) (γ : (L → ℝ) × (V n) → V n)
    (hβ : ∀ q ∈ D, DifferentiableAt ℝ β q) (hγ : ∀ q ∈ D, DifferentiableAt ℝ γ q) :
    volume {p : (L → ℝ) × (V n) | ∃ q ∈ D, q.2 - z₁ ∈ Eᗮ ∧ p.1 = β q ∧ p.2 - γ q ∈ E} = 0 := by
  let Θ : (L → ℝ) × (V n) → (L → ℝ) × (V n) := fun q => (q.1, z₁ + Eᗮ.starProjection q.2)
  let Φ : (L → ℝ) × (V n) → (L → ℝ) × (V n) := fun q => (β (Θ q), γ (Θ q) + E.starProjection q.2)
  have hΘ : Differentiable ℝ Θ := by fun_prop
  have hD' : volume (Θ ⁻¹' D) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hΘ.continuous.measurable hDm)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun z => ?_)
    exact hD (z₁ + Eᗮ.starProjection z)
  have hΦ : DifferentiableOn ℝ Φ (Θ ⁻¹' D) := by
    intro q hq
    have h1 : DifferentiableAt ℝ (fun q => β (Θ q)) q := (hβ _ hq).comp q (hΘ q)
    have h2 : DifferentiableAt ℝ (fun q => γ (Θ q)) q := (hγ _ hq).comp q (hΘ q)
    have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => E.starProjection q.2) q := by fun_prop
    exact (h1.prodMk (h2.add h3)).differentiableWithinAt
  have : (volume : Measure ((L → ℝ) × (V n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hΦ hD')
  rintro ⟨b, c⟩ ⟨⟨s, z⟩, hq, hzE, hb, hc⟩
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
  refine ⟨(s, z - z₁ + ν), by change Θ _ ∈ D; rw [hΘq]; exact hq, ?_⟩
  simp only [Φ, hΘq, hp2]
  refine Prod.ext hb.symm ?_
  simp [hνdef]

/-- A function on the line with negative derivative everywhere is strictly decreasing. -/
lemma strictAnti_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (x v : E)
    (hf : ∀ t : ℝ, DifferentiableAt ℝ f (x + t • v)) (h : ∀ t : ℝ, fderiv ℝ f (x + t • v) v < 0) :
    StrictAnti fun t : ℝ => f (x + t • v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f (x + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add x
    rw [one_smul] at h1
    exact (hf t).hasFDerivAt.comp_hasDerivAt t h1
  exact strictAnti_of_deriv_neg fun t => by rw [(hd t).deriv]; exact h t

section
variable {n m : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {P : Ell n m J L} {O : Set (V n)}
  {R : (L → ℝ) × (V n) → ℝ}

/-- The gradient of the risk in the decision. -/
noncomputable def gradZ (R : (L → ℝ) × (V n) → ℝ) (q : (L → ℝ) × (V n)) : V n :=
  gradient (fun z => R (q.1, z)) q.2

namespace SmoothRisk
variable (h : SmoothRisk P O R)
include h

lemma diffAt {b : L → ℝ} {z : V n} (hz : z ∈ O) : DifferentiableAt ℝ R (b, z) :=
  (h.smooth b z hz).differentiableAt (by norm_num)

lemma continuousAt {b : L → ℝ} {z : V n} (hz : z ∈ O) : ContinuousAt R (b, z) :=
  (h.diffAt hz).continuousAt

/-- In every direction of relaxation the derivative is negative. -/
lemma fderiv_neg {b : L → ℝ} {z : V n} (hz : z ∈ O) {v : L → ℝ} (hv : ∀ l, 0 ≤ v l)
    (hv' : ∃ l, 0 < v l) : fderiv ℝ R (b, z) (v, 0) < 0 := by
  have h1 : ((v, 0) : (L → ℝ) × (V n)) = ∑ l, v l • ((Pi.single l 1, 0) : (L → ℝ) × (V n)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    rw [Prod.fst_sum]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, map_sum]
  simp only [map_smul, smul_eq_mul]
  obtain ⟨l, hl⟩ := hv'
  exact Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hv i) (h.rate b z hz i).le)
    ⟨l, Finset.mem_univ _, mul_neg_of_pos_of_neg hl (h.rate b z hz l)⟩

lemma strictAnti {z : V n} (hz : z ∈ O) (b : L → ℝ) {v : L → ℝ} (hv : ∀ l, 0 ≤ v l)
    (hv' : ∃ l, 0 < v l) : StrictAnti fun t : ℝ => R (b + t • v, z) := by
  have h1 := strictAnti_line (f := R) (b, z) ((v, 0) : (L → ℝ) × (V n))
    (fun t => by simpa using h.diffAt hz) (fun t => by simpa using h.fderiv_neg hz hv hv')
  simpa using h1

lemma hasFDerivAt_z {b : L → ℝ} {z : V n} (hz : z ∈ O) :
    HasFDerivAt (fun z => R (b, z))
      ((fderiv ℝ R (b, z)).comp (ContinuousLinearMap.inr ℝ (L → ℝ) (V n))) z :=
  (h.diffAt hz).hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)

lemma gradZ_eq {q : (L → ℝ) × (V n)} (hq : q.2 ∈ O) : gradZ R q =
    (InnerProductSpace.toDual ℝ (V n)).symm
      ((fderiv ℝ R q).comp (ContinuousLinearMap.inr ℝ (L → ℝ) (V n))) := by
  rw [gradZ, gradient, (h.hasFDerivAt_z (b := q.1) hq).fderiv]

lemma inner_gradZ {b : L → ℝ} {z : V n} (hz : z ∈ O) (p : V n) :
    ⟪gradZ R (b, z), p⟫_ℝ = fderiv ℝ R (b, z) (0, p) := by
  rw [h.gradZ_eq hz, InnerProductSpace.toDual_symm_apply]; simp

lemma differentiableAt_fderiv {q : (L → ℝ) × (V n)} (hq : q.2 ∈ O) :
    DifferentiableAt ℝ (fderiv ℝ R) q :=
  ((h.smooth q.1 q.2 hq).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

lemma differentiableAt_gradZ {q : (L → ℝ) × (V n)} (hq : q.2 ∈ O) :
    DifferentiableAt ℝ (gradZ R) q := by
  have h1 : gradZ R =ᶠ[𝓝 q] fun q => (InnerProductSpace.toDual ℝ (V n)).symm
      ((fderiv ℝ R q).comp (ContinuousLinearMap.inr ℝ (L → ℝ) (V n))) := by
    filter_upwards [(h.isOpen.preimage continuous_snd).mem_nhds hq] with q' hq'
    exact h.gradZ_eq hq'
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
  have h2 : DifferentiableAt ℝ (fun q => (fderiv ℝ R q).comp
      (ContinuousLinearMap.inr ℝ (L → ℝ) (V n))) q :=
    (h.differentiableAt_fderiv hq).clm_comp (differentiableAt_const _)
  exact (InnerProductSpace.toDual ℝ (V n)).symm.toContinuousLinearEquiv.differentiableAt.comp q h2

/-- **The core of Theorem 19(a) for an abstract risk.** -/
lemma core [Finite J] (ε : ℝ) (S : Set J) {l k : L} (hlk : l ≠ k) :
    volume {p : (L → ℝ) × (V n) | ∃ z ∈ O, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
      P.slack p.1 l z = P.slack p.1 k z ∧ R (p.1, z) = ε ∧
      ∃ κ : ℝ, p.2 + κ • gradZ R (p.1, z) ∈ Submodule.span ℝ (P.d '' S)} = 0 := by
  by_cases hne : ∃ z₁ : V n, ∀ j ∈ S, ⟪P.d j, z₁⟫_ℝ = P.δ j
  swap
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro p ⟨z, _, hz, _⟩
    exact hne ⟨z, hz⟩
  obtain ⟨z₁, hz₁⟩ := hne
  -- the slack vector; the place of `k` is free for the multiplier
  let r : (L → ℝ) → L → ℝ := fun s i => if i = k then s l else s i
  let β : (L → ℝ) × (V n) → L → ℝ := fun q i => ⟪P.a i, q.2⟫_ℝ + r q.1 i * P.spread i q.2
  let γ : (L → ℝ) × (V n) → V n := fun q => (-(q.1 k)) • gradZ R (β q, q.2)
  let U : Set ((L → ℝ) × (V n)) := Prod.snd ⁻¹' O
  let F : (L → ℝ) × (V n) → ℝ := fun q => R (β q, q.2)
  have hU : IsOpen U := h.isOpen.preimage continuous_snd
  have hr : ∀ (q : (L → ℝ) × (V n)) i, DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => r q.1 i) q := by
    intro q i
    simp only [r]
    split_ifs <;> fun_prop
  have hβ : ∀ q ∈ U, DifferentiableAt ℝ β q := by
    intro q hq
    refine differentiableAt_pi.2 fun i => ?_
    have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => P.spread i q.2) q :=
      P.differentiableAt_spread_comp differentiableAt_snd (h.spread _ hq i)
    have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => ⟪P.a i, q.2⟫_ℝ) q :=
      (differentiableAt_const _).inner ℝ differentiableAt_snd
    exact h3.fun_add ((hr _ i).fun_mul h2)
  have hβ' : ∀ q ∈ U, DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => (β q, q.2)) q := fun q hq =>
    (hβ q hq).prodMk differentiableAt_snd
  have hF : ContinuousOn F U := fun q hq =>
    ((h.diffAt (b := β q) hq).comp q (hβ' q hq)).continuousAt.continuousWithinAt
  let D : Set ((L → ℝ) × (V n)) := {q | q ∈ U ∧ F q = ε}
  have hDm : MeasurableSet D := by
    have : D = U \ (U ∩ F ⁻¹' {ε}ᶜ) := by ext q; simp [D]
    rw [this]
    exact hU.measurableSet.diff (hF.isOpen_inter_preimage hU isOpen_compl_singleton).measurableSet
  have hD : ∀ z, volume {s | (s, z) ∈ D} = 0 := by
    intro z
    by_cases hz : z ∈ O
    swap
    · have : {s : L → ℝ | (s, z) ∈ D} = ∅ := by
        ext s; simp only [D, U, Set.mem_ofPred_eq, Set.mem_preimage, hz, false_and,
          Set.mem_empty_iff_false]
      rw [this, measure_empty]
    refine null_of_lines (hDm.preimage (by fun_prop : Measurable fun s : L → ℝ => (s, z)))
      (fun _ => 1) fun b u hu u' hu' => ?_
    have hstep : ∀ u : ℝ, β (b + u • (fun _ => 1), z) = β (b, z) + u • fun i => P.spread i z := by
      intro u
      funext i
      simp only [β, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      split_ifs <;> ring
    have hu : R (β (b + u • (fun _ => 1), z), z) = ε := hu.2
    have hu' : R (β (b + u' • (fun _ => 1), z), z) = ε := hu'.2
    rw [hstep] at hu hu'
    exact (h.strictAnti hz (β (b, z)) (fun i => (h.spread z hz i).le)
      ⟨l, h.spread z hz l⟩).injective (hu.trans hu'.symm)
  have hγ : ∀ q ∈ D, DifferentiableAt ℝ γ q := by
    intro q hq
    have h1 : DifferentiableAt ℝ (gradZ R ∘ fun q : (L → ℝ) × (V n) => (β q, q.2)) q :=
      DifferentiableAt.comp (g := gradZ R) q
        (h.differentiableAt_gradZ (q := (β q, q.2)) hq.1) (hβ' q hq.1)
    have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => -(q.1 k)) q := by fun_prop
    exact h2.fun_smul h1
  refine measure_mono_null ?_ (null_core' (Submodule.span ℝ (P.d '' S)) z₁ hDm hD β γ
    (fun q hq => hβ q hq.1) hγ)
  rintro ⟨b, c⟩ ⟨z, hzO, hzS, hsl, hrisk, κ, hκ⟩
  simp only at hsl hrisk hκ
  let s : L → ℝ := fun i => if i = k then κ else P.slack b i z
  have hrs : ∀ i, r s i = P.slack b i z := by
    intro i
    by_cases hik : i = k
    · simp only [r, s, hik, ite_true, ite_eq_right hlk, hsl]
    · simp only [r, s, hik, ite_false]
  have hb : β (s, z) = b := by
    funext i
    have := (h.spread z hzO i).ne'
    simp only [β, hrs i, Ell.slack]
    field_simp; ring
  have hsk : s k = κ := by simp [s]
  refine ⟨(s, z), ⟨hzO, ?_⟩, P.sub_mem_orth hzS hz₁, hb.symm, ?_⟩
  · change R (β (s, z), z) = ε
    rw [hb, hrisk]
  · simp only [γ, hb, hsk, neg_smul, sub_neg_eq_add]
    exact hκ

/-- The core for all sets of tight certain constraints at once. -/
lemma ae_core [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (S : Set J), ∀ z ∈ O, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) →
      (∃ l k, l ≠ k ∧ P.slack p.1 l z = P.slack p.1 k z) → R (p.1, z) = ε → ∀ κ : ℝ,
      p.2 + κ • gradZ R (p.1, z) ∉ Submodule.span ℝ (P.d '' S) := by
  have key : ∀ (S : Set J) (l k : L), ∀ᵐ p : (L → ℝ) × (V n), l ≠ k → ∀ z ∈ O,
      (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → P.slack p.1 l z = P.slack p.1 k z → R (p.1, z) = ε →
      ∀ κ : ℝ, p.2 + κ • gradZ R (p.1, z) ∉ Submodule.span ℝ (P.d '' S) := by
    intro S l k
    by_cases hlk : l ≠ k
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.core ε S hlk)] with p hp _ z h0 h1 h2 h3 κ hκ
      exact hp ⟨z, h0, h1, h2, h3, κ, hκ⟩
    · exact ae_of_all _ fun p h1 => absurd h1 hlk
  filter_upwards [ae_all_iff.2 fun S => ae_all_iff.2 fun l => ae_all_iff.2 fun k => key S l k]
    with p hp S z h0 h1 ⟨l, k, hlk, h2⟩ h3 κ
  exact hp S l k hlk z h0 h1 h2 h3 κ

/-- **Theorem 19(a) for an abstract risk.** The test fails almost surely, even with a multiplier of
any sign. -/
theorem test_fails [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ z ∈ P.Z, z ∈ O → R (p.1, z) = ε →
      (∃ l k, l ≠ k ∧ P.slack p.1 l z = P.slack p.1 k z) →
      ¬ ∃ κ : ℝ, -p.2 - κ • gradient (fun z => R (p.1, z)) z ∈ P.normalCone z := by
  filter_upwards [h.ae_core ε] with p hp z hz hO hr hsl ⟨κ, hκ⟩
  refine hp (tightSet P.d P.δ z) z hO (fun j hj => hj) hsl hr κ ?_
  have h1 := neg_mem (P.normalCone_subset hz hκ)
  rwa [show -(-p.2 - κ • gradient (fun z => R (p.1, z)) z) = p.2 + κ • gradZ R (p.1, z) by
    rw [gradZ]; abel] at h1

end SmoothRisk
end
end SL

#print axioms SL.SmoothRisk.test_fails
