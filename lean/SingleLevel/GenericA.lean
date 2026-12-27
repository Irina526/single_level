import SingleLevel.GenericBasic

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A level set of `∑ T (s_i)` with one more coordinate identified is null. -/
lemma level_null {L : Type*} [Fintype L] [DecidableEq L] {T : ℝ → ℝ} (hTc : Continuous T)
    (hT' : StrictAnti T) (ε : ℝ) {A : Finset L} (hA : A.Nonempty) (l k : L) (T₂ : ℝ → ℝ)
    (h₂c : Continuous T₂) (h₂ : Antitone T₂) :
    volume {s : L → ℝ | T₂ (s k) + ∑ i ∈ A, T (if i = k then s l else s i) = ε} = 0 := by
  refine null_of_lines ?_ (fun _ => 1) fun b u hu u' hu' => ?_
  · refine (isClosed_eq ?_ continuous_const).measurableSet
    refine (h₂c.comp (continuous_apply k)).add (continuous_finsetSum _ fun i _ => hTc.comp ?_)
    split_ifs <;> fun_prop
  · let φ : (L → ℝ) → ℝ := fun s => T₂ (s k) + ∑ i ∈ A, T (if i = k then s l else s i)
    have key : ∀ x y : ℝ, x < y → φ (b + y • (fun _ => 1 : L → ℝ)) < φ (b + x • (fun _ => 1 : L → ℝ)) := by
      intro x y hxy
      refine add_lt_add_of_le_of_lt (h₂ (by simp [hxy.le])) ?_
      refine Finset.sum_lt_sum_of_nonempty hA fun i _ => hT' ?_
      split_ifs <;> simp [hxy]
    have hu : φ (b + u • (fun _ => 1 : L → ℝ)) = ε := hu
    have hu' : φ (b + u' • (fun _ => 1 : L → ℝ)) = ε := hu'
    rcases lt_trichotomy u u' with h | h | h
    · exact absurd (hu'.trans hu.symm) (key _ _ h).ne
    · exact h
    · exact absurd (hu.trans hu'.symm) (key _ _ h).ne

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

lemma differentiableAt_spread_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : F → V n} {q : F} {i : L} (hζ : DifferentiableAt ℝ ζ q) (h : 0 < P.spread i (ζ q)) :
    DifferentiableAt ℝ (fun q => P.spread i (ζ q)) q :=
  (P.hasFDerivAt_spread h).differentiableAt.comp q hζ

lemma differentiableAt_partGrad {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ → ℝ}
    (hT : ContDiff ℝ 2 T) {A : Finset L} {r : F → L → ℝ} {ζ : F → V n} {q : F}
    (hr : ∀ i ∈ A, DifferentiableAt ℝ (fun q => r q i) q) (hζ : DifferentiableAt ℝ ζ q)
    (h : ∀ i ∈ A, 0 < P.spread i (ζ q)) :
    DifferentiableAt ℝ (fun q => P.partGrad A T (r q) (ζ q)) q := by
  unfold partGrad rowGrad
  refine DifferentiableAt.fun_sum fun i hi => ?_
  have h1 : DifferentiableAt ℝ (fun q => deriv T (r q i)) q :=
    (hT.differentiable_deriv_two _).comp q (hr i hi)
  have h2 : DifferentiableAt ℝ (fun q => P.spread i (ζ q)) q :=
    P.differentiableAt_spread_comp hζ (h i hi)
  have h3 : DifferentiableAt ℝ (fun q => P.gspread i (ζ q)) q :=
    (P.differentiableAt_gspread (h i hi)).comp q hζ
  have h4 : DifferentiableAt ℝ (fun q => deriv T (r q i) / P.spread i (ζ q)) q := by
    simp only [div_eq_mul_inv]
    exact h1.fun_mul (h2.fun_inv (h i hi).ne')
  exact h4.fun_neg.fun_smul
    ((differentiableAt_const _).fun_add ((hr i hi).fun_smul h3))

/-- **The core of Theorem 19(a).** Fix the set `S` of the certain constraints that are tight and the
set `A` of the uncertain constraints that count. For almost every `(b, c)` and every real `κ` the
vector `c + κ ∇R` is outside the span of the normals at every decision of the theorem. -/
lemma core_a [Fintype L] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T) (hT' : ∀ x, deriv T x < 0) (ε : ℝ)
    (S : Set J) {A : Finset L} {l k : L} (hl : l ∈ A) (hk : k ∈ A)
    (hlk : l ≠ k) :
    volume {p : (L → ℝ) × (V n) | ∃ z, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
      (∀ i ∈ A, 0 < P.spread i z) ∧ P.slack p.1 l z = P.slack p.1 k z ∧
      P.partRisk A T p.1 z = ε ∧
      ∃ κ : ℝ, p.2 + κ • P.partGrad A T (fun i => P.slack p.1 i z) z ∈
        Submodule.span ℝ (P.d '' S)} = 0 := by
  classical
  by_cases hne : ∃ z₁ : V n, ∀ j ∈ S, ⟪P.d j, z₁⟫_ℝ = P.δ j
  swap
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro p ⟨z, hz, _⟩
    exact hne ⟨z, hz⟩
  obtain ⟨z₁, hz₁⟩ := hne
  let r : (L → ℝ) → L → ℝ := fun s i => if i = k then s l else s i
  let β : (L → ℝ) × (V n) → L → ℝ := fun q i =>
    if i ∈ A then ⟪P.a i, q.2⟫_ℝ + r q.1 i * P.spread i q.2 else q.1 i
  let γ : (L → ℝ) × (V n) → V n := fun q => (-(q.1 k)) • P.partGrad A T (r q.1) q.2
  let G : Set (V n) := {z | ∀ i ∈ A, 0 < P.spread i z}
  have hanti : StrictAnti T := strictAnti_of_deriv_neg hT'
  have hS : volume {s : L → ℝ | (0 : ℝ) + ∑ i ∈ A, T (r s i) = ε} = 0 :=
    level_null hT.continuous hanti ε ⟨l, hl⟩ l k (fun _ => 0) continuous_const antitone_const
  have hr : ∀ (q : (L → ℝ) × (V n)) i, DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => r q.1 i) q := by
    intro q i
    simp only [r]
    split_ifs <;> fun_prop
  have hβ : ∀ s ∈ {s : L → ℝ | (0 : ℝ) + ∑ i ∈ A, T (r s i) = ε}, ∀ z ∈ G,
      DifferentiableAt ℝ β (s, z) := by
    intro s _ z hz
    refine differentiableAt_pi.2 fun i => ?_
    simp only [β]
    by_cases hi : i ∈ A
    · simp only [hi, ite_true]
      have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => P.spread i q.2) (s, z) :=
        P.differentiableAt_spread_comp differentiableAt_snd (hz i hi)
      have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => ⟪P.a i, q.2⟫_ℝ) (s, z) :=
        (differentiableAt_const _).inner ℝ differentiableAt_snd
      exact h3.fun_add ((hr _ i).fun_mul h2)
    · simp only [hi, ite_false]; fun_prop
  have hγ : ∀ s ∈ {s : L → ℝ | (0 : ℝ) + ∑ i ∈ A, T (r s i) = ε}, ∀ z ∈ G,
      DifferentiableAt ℝ γ (s, z) := by
    intro s _ z hz
    have h1 := P.differentiableAt_partGrad (q := (s, z)) hT (fun i _ => hr (s, z) i)
      differentiableAt_snd hz
    have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => -(q.1 k)) (s, z) := by fun_prop
    exact h2.fun_smul h1
  refine measure_mono_null ?_
    (null_core (Submodule.span ℝ (P.d '' S)) z₁ hS G β γ hβ hγ)
  rintro ⟨b, c⟩ ⟨z, hzS, hzA, hsl, hrisk, κ, hκ⟩
  simp only at hsl hrisk hκ
  -- the coordinates: slacks for `i ∈ A`, the multiplier in the place of `k`
  let s : L → ℝ := fun i => if i = k then κ else if i ∈ A then P.slack b i z else b i
  have hrs : ∀ i ∈ A, r s i = P.slack b i z := by
    intro i hi
    by_cases hik : i = k
    · simp only [r, s, hik, ite_true, ite_eq_right hlk, hl, hsl]
    · simp only [r, s, hik, ite_false, hi, ite_true]
  have hgr : P.partGrad A T (r s) z = P.partGrad A T (fun i => P.slack b i z) z :=
    Finset.sum_congr rfl fun i hi => by rw [hrs i hi]
  have hsk : s k = κ := by simp [s]
  refine ⟨s, ?_, z, hzA, P.sub_mem_orth hzS hz₁, ?_, ?_⟩
  · change 0 + ∑ i ∈ A, T (r s i) = ε
    rw [zero_add, ← hrisk]
    exact Finset.sum_congr rfl fun i hi => by rw [hrs i hi]
  · funext i
    by_cases hi : i ∈ A
    · have := (hzA i hi).ne'
      simp only [β, hi, ite_true, hrs i hi, slack]
      field_simp; ring
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      simp [β, s, hi, hik]
  · simp only [γ, hgr, hsk, neg_smul, sub_neg_eq_add]
    exact hκ

/-- **Core of Theorem 19(a), all sets at once.** -/
lemma ae_core_a [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (S : Set J) (A : Finset L) (z : V n),
      (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → (∀ i ∈ A, 0 < P.spread i z) →
      (∃ l ∈ A, ∃ k ∈ A, l ≠ k ∧ P.slack p.1 l z = P.slack p.1 k z) →
      P.partRisk A T p.1 z = ε → ∀ κ : ℝ,
      p.2 + κ • P.partGrad A T (fun i => P.slack p.1 i z) z ∉ Submodule.span ℝ (P.d '' S) := by
  have key : ∀ (S : Set J) (A : Finset L) (l k : L), ∀ᵐ p : (L → ℝ) × (V n),
      l ∈ A → k ∈ A → l ≠ k → ∀ z, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) →
      (∀ i ∈ A, 0 < P.spread i z) → P.slack p.1 l z = P.slack p.1 k z →
      P.partRisk A T p.1 z = ε → ∀ κ : ℝ,
      p.2 + κ • P.partGrad A T (fun i => P.slack p.1 i z) z ∉ Submodule.span ℝ (P.d '' S) := by
    intro S A l k
    by_cases h : l ∈ A ∧ k ∈ A ∧ l ≠ k
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P.core_a hT hT' ε S h.1 h.2.1 h.2.2)]
        with p hp _ _ _ z h1 h2 h3 h4 κ hκ
      exact hp ⟨z, h1, h2, h3, h4, κ, hκ⟩
    · exact ae_of_all _ fun p h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  have := ae_all_iff.2 fun S => ae_all_iff.2 fun A => ae_all_iff.2 fun l => ae_all_iff.2 fun k =>
    key S A l k
  filter_upwards [this] with p hp S A z h1 h2 ⟨l, hl, k, hk, hlk, h3⟩ h4 κ
  exact hp S A l k hl hk hlk z h1 h2 h3 h4 κ

/-- **Theorem 19(a) (`thm:generic`), certain cost.** For almost every `(b, c)` the first-order test
fails at every decision in `Z` that has total risk `ε`, positive spreads and the same slack in two
uncertain constraints. Nothing is assumed about `T` except two continuous derivatives and `T' < 0`. -/
theorem generic_certain [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ z ∈ P.Z, (∀ l, 0 < P.spread l z) → P.risk T p.1 z = ε →
      (∃ l k, l ≠ k ∧ P.slack p.1 l z = P.slack p.1 k z) → ¬ P.Passes T p.1 p.2 z := by
  filter_upwards [P.ae_core_a hT hT' ε] with p hp z hz hσ hr ⟨l, k, hlk, hsl⟩ ⟨κ, _, hκ⟩
  have hr' : P.partRisk Finset.univ T p.1 z = ε := by
    rw [← hr]
    exact Finset.sum_congr rfl fun i _ => (P.rowRisk_of_pos (hσ i)).symm
  refine hp (tightSet P.d P.δ z) Finset.univ z (fun j hj => hj) (fun i _ => hσ i)
    ⟨l, Finset.mem_univ _, k, Finset.mem_univ _, hlk, hsl⟩ hr' κ ?_
  have h1 := P.normalCone_subset hz hκ
  rw [P.gradient_risk (hT.differentiable (by norm_num)) hσ] at h1
  have := neg_mem h1
  rwa [show -(-p.2 - κ • P.partGrad Finset.univ T (fun l => P.slack p.1 l z) z) =
    p.2 + κ • P.partGrad Finset.univ T (fun l => P.slack p.1 l z) z by abel] at this

/-- The "in particular" of Theorem 19(a). The decision of one size `ρ` fails the test if it has total
risk `ε`, positive spreads and two tight uncertain constraints. -/
theorem generic_certain_one_size [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (z : V n), P.RCSol (fun _ => ρ) p.1 p.2 z →
      (∀ l, 0 < P.spread l z) → P.risk T p.1 z = ε →
      (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z ∧ P.Tight ρ p.1 k z) → ¬ P.Passes T p.1 p.2 z := by
  filter_upwards [P.generic_certain hT hT' ε] with p hp ρ z hsol hσ hr ⟨l, k, hlk, h1, h2⟩
  refine hp z hsol.1.1 hσ hr ⟨l, k, hlk, ?_⟩
  have h : ∀ i, P.Tight ρ p.1 i z → P.slack p.1 i z = ρ := fun i hi => by
    have hi : ⟪P.a i, z⟫_ℝ + ρ * P.spread i z = p.1 i := hi
    rw [slack, div_eq_iff (hσ i).ne', ← hi]; ring
  rw [h l h1, h k h2]

end Ell
end SL

#print axioms SL.Ell.generic_certain
#print axioms SL.Ell.generic_certain_one_size
