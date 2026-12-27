import SingleLevel.Polyhedron

/-! Theorem 2(a): with two or more tight uncertain constraints, one calibrated size is suboptimal
for almost every cost. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

/-- Derivative of a differentiable function along a line. -/
lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {z : E}
    (hd : DifferentiableAt ℝ h z) (p : E) :
    HasDerivAt (fun t : ℝ => h (z + t • p)) (fderiv ℝ h z p) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • p) ((1 : ℝ) • p) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add z
  rw [one_smul] at h1
  have h0 : (fun t : ℝ => z + t • p) 0 = z := by simp
  have h2 : HasFDerivAt h (fderiv ℝ h z) ((fun t : ℝ => z + t • p) 0) := by
    rw [h0]; exact hd.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- A differentiable convex function lies above its tangent. -/
lemma convex_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    (hc : ConvexOn ℝ Set.univ h) {z : E} (hd : DifferentiableAt ℝ h z) (y : E) :
    h z + fderiv ℝ h z (y - z) ≤ h y := by
  have hder := hasDerivAt_line hd (y - z)
  have hs := hder.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (h (z + (0 + t) • (y - z)) - h (z + (0 : ℝ) • (y - z))) ≤ h y - h z := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h3 := hc.2 (Set.mem_univ z) (Set.mem_univ y) (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le
      (by ring)
    have h4 : (1 - t) • z + t • y = z + (0 + t) • (y - z) := by
      rw [zero_add, smul_sub, sub_smul, one_smul]; abel
    rw [h4] at h3
    simp only [smul_eq_mul, zero_smul, add_zero] at h3 ⊢
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  have := le_of_tendsto hs hle
  linarith

variable {n : ℕ} {J L : Type*}

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Data of the problem: certain rows `d j, δ j`, uncertain rows `a l, b l` with spreads `σ l`. -/
structure Prob (n : ℕ) (J L : Type*) where
  d : J → V n
  δ : J → ℝ
  a : L → V n
  b : L → ℝ
  σ : L → ℝ
  σ_pos : ∀ l, 0 < σ l

namespace Prob

variable (P : Prob n J L)

/-- All rows together. -/
def row : J ⊕ L → V n := Sum.elim P.d P.a

/-- Right-hand side if limit `l` keeps `s l` standard deviations. -/
def rhs (s : L → ℝ) : J ⊕ L → ℝ := Sum.elim P.δ fun l => P.b l - s l * P.σ l

/-- `z` satisfies the certain constraints. -/
def InZ (z : V n) : Prop := Feas P.d P.δ z

/-- The slack of every limit at `z`, in standard deviations. -/
noncomputable def slack (z : V n) (l : L) : ℝ := (P.b l - ⟪P.a l, z⟫_ℝ) / P.σ l

/-- `z` is a robust decision for the protections `s` and the cost `c`. -/
def Robust (s : L → ℝ) (c z : V n) : Prop := IsSol P.row (P.rhs s) c z

/-- Number of uncertain limits that are tight at `z` for the size `ρ`. -/
def tightLimits (ρ : ℝ) (z : V n) : Set L := {l | ⟪P.a l, z⟫_ℝ = P.b l - ρ * P.σ l}

/-- Certain constraints that are tight at `z`. -/
def tightCertain (z : V n) : Set J := {j | ⟪P.d j, z⟫_ℝ = P.δ j}

/-- `ρ` is the calibrated size for the cost `c` and `z` its decision: the smallest size from `r₀` on
that has a robust decision in the target set `F`. -/
def Calibrated (F : Set (V n)) (r₀ : ℝ) (c : V n) (ρ : ℝ) (z : V n) : Prop :=
  r₀ ≤ ρ ∧ P.Robust (fun _ => ρ) c z ∧ z ∈ F ∧
    ∀ ρ', r₀ ≤ ρ' → (∃ z', P.Robust (fun _ => ρ') c z' ∧ z' ∈ F) → ρ ≤ ρ'

lemma feas_iff {s : L → ℝ} {z : V n} :
    Feas P.row (P.rhs s) z ↔ P.InZ z ∧ ∀ l, s l ≤ P.slack z l := by
  simp only [Feas, InZ, Sum.forall, row, rhs, Sum.elim_inl, Sum.elim_inr, slack]
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  rw [le_div_iff₀ (P.σ_pos l)]
  constructor <;> intro h <;> linarith

/-- Candidate pairs for a set `S` of tight rows. The cost does not appear. -/
def Cand (F : Set (V n)) (r₀ : ℝ) (S : Set (J ⊕ L)) : Set (V n) :=
  {z | ∃ ρ, (r₀ ≤ ρ ∧ Feas P.row (P.rhs fun _ => ρ) z ∧ z ∈ F ∧
      ∀ i ∈ S, ⟪P.row i, z⟫_ℝ = P.rhs (fun _ => ρ) i) ∧
    ∀ ρ' z', r₀ ≤ ρ' → Feas P.row (P.rhs fun _ => ρ') z' → z' ∈ F →
      (∀ i ∈ S, ⟪P.row i, z'⟫_ℝ = P.rhs (fun _ => ρ') i) → ρ ≤ ρ'}

lemma cand_subsingleton {F : Set (V n)} {r₀ : ℝ} {S : Set (J ⊕ L)}
    (hS : Submodule.span ℝ (P.row '' S) = ⊤) : (P.Cand F r₀ S).Subsingleton := by
  rintro z ⟨ρ, ⟨h1, h2, h3, h4⟩, h5⟩ z' ⟨ρ', ⟨g1, g2, g3, g4⟩, g5⟩
  obtain rfl : ρ = ρ' := le_antisymm (h5 _ _ g1 g2 g3 g4) (g5 _ _ h1 h2 h3 h4)
  have key : ∀ x ∈ Submodule.span ℝ (P.row '' S), ⟪x, z - z'⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [inner_sub_right, h4 i hi, g4 i hi, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have := key (z - z') (hS ▸ Submodule.mem_top)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- The subspace a cost must lie in for the candidate `z` to be optimal. -/
noncomputable def coneSpan (h : (V n) → ℝ) (z : V n) : Submodule ℝ (V n) :=
  Submodule.span ℝ (insert (gradient h z) (P.d '' P.tightCertain z))

/-- **Step 2.** If the cost is outside `coneSpan`, a strictly better decision meets the target. -/
lemma exists_better [Finite J] {h : (V n) → ℝ} (hc : ConvexOn ℝ Set.univ h)
    (hd : Differentiable ℝ h) {zS : V n} (hZS : P.InZ zS) (hS : h zS < 0) {c z : V n}
    (hz : P.InZ z) (hhz : h z ≤ 0) (hcz : c ∉ P.coneSpan h z) :
    ∃ z', P.InZ z' ∧ h z' ≤ 0 ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ := by
  obtain ⟨w, hw, hcw⟩ := exists_descent _ hcz
  have hwd : ∀ j ∈ P.tightCertain z, ⟪P.d j, w⟫_ℝ = 0 := fun j hj =>
    hw _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
  have hwv : fderiv ℝ h z w = 0 := by
    have h1 := hw _ (Submodule.subset_span (Set.mem_insert (gradient h z) _))
    rwa [gradient, InnerProductSpace.toDual_symm_apply] at h1
  set u := zS - z with hu
  obtain ⟨θ, hθ, hcp⟩ : ∃ θ : ℝ, 0 < θ ∧ ⟪c, w + θ • u⟫_ℝ < 0 := by
    have hcont : Tendsto (fun θ : ℝ => ⟪c, w + θ • u⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪c, w⟫_ℝ) := by
      have : Continuous (fun θ : ℝ => ⟪c, w + θ • u⟫_ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨θ, h1, h2⟩ :=
      ((hcont.eventually (eventually_lt_nhds hcw)).and self_mem_nhdsWithin).exists
    exact ⟨θ, h2, h1⟩
  set p := w + θ • u with hp
  have hfeas : ∀ᶠ t : ℝ in 𝓝[>] 0, P.InZ (z + t • p) := by
    refine eventually_feas hz fun j hj => ?_
    have h1 : ⟪P.d j, z⟫_ℝ = P.δ j := hj
    rw [hp, inner_add_right, hwd j hj, inner_smul_right, hu, inner_sub_right, h1]
    nlinarith [hZS j]
  have hval : ∀ᶠ t : ℝ in 𝓝[>] 0, h (z + t • p) ≤ 0 := by
    rcases hhz.lt_or_eq with hlt | heq
    · have hcont : Tendsto (fun t : ℝ => h (z + t • p)) (𝓝[>] 0) (𝓝 (h z)) := by
        have : Continuous (fun t : ℝ => h (z + t • p)) := hd.continuous.comp (by fun_prop)
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact (hcont.eventually (eventually_lt_nhds hlt)).mono fun t h => h.le
    · have hneg : fderiv ℝ h z p < 0 := by
        rw [hp, map_add, hwv, map_smul, zero_add, smul_eq_mul]
        have := convex_tangent hc (hd z) zS
        have : fderiv ℝ h z u < 0 := by rw [hu]; linarith
        exact mul_neg_of_pos_of_neg hθ this
      have hder := hasDerivAt_line (hd z) p
      have hs := hder.tendsto_slope_zero_right
      filter_upwards [hs.eventually (eventually_lt_nhds hneg), self_mem_nhdsWithin] with t h1 h2
      have h2 : 0 < t := h2
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, heq, sub_zero] at h1
      by_contra h3
      push Not at h3
      have := mul_pos (inv_pos.2 h2) h3
      linarith
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hfeas.and hval).and self_mem_nhdsWithin).exists
  have h3 : 0 < t := h3
  refine ⟨_, h1, h2, ?_⟩
  rw [inner_add_right, inner_smul_right]
  nlinarith [mul_neg_of_pos_of_neg h3 hcp]

/-- **Step 1 and 2 together.** For almost every cost the calibrated decision is beaten by another
decision that meets the target, as soon as the tight certain constraints have rank at most `n - 2`. -/
theorem ae_exists_better [Finite J] [Finite L] {h : (V n) → ℝ}
    (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h) {zS : V n} (hZS : P.InZ zS)
    (hS : h zS < 0) (r₀ : ℝ) :
    ∀ᵐ c : V n, ∀ ρ z, P.Calibrated {z | h z ≤ 0} r₀ c ρ z →
      Module.finrank ℝ (Submodule.span ℝ (P.d '' P.tightCertain z)) + 2 ≤ n →
      ∃ z', P.InZ z' ∧ h z' ≤ 0 ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ := by
  let F : Set (V n) := {z | h z ≤ 0}
  -- the exceptional costs
  let N₁ : Set (V n) := ⋃ S : Set (J ⊕ L), ⋃ (_ : Submodule.span ℝ (P.row '' S) ≠ ⊤),
    (Submodule.span ℝ (P.row '' S) : Set (V n))
  let N₂ : Set (V n) := ⋃ S : Set (J ⊕ L), ⋃ (_ : Submodule.span ℝ (P.row '' S) = ⊤),
    ⋃ z ∈ P.Cand F r₀ S, ⋃ (_ : P.coneSpan h z ≠ ⊤), (P.coneSpan h z : Set (V n))
  have hN₁ : volume N₁ = 0 := measure_iUnion_null fun S => measure_iUnion_null fun hS =>
    Measure.addHaar_submodule _ _ hS
  have hN₂ : volume N₂ = 0 := measure_iUnion_null fun S => measure_iUnion_null fun hS =>
    (measure_biUnion_null_iff (P.cand_subsingleton hS).countable).2 fun z _ =>
      measure_iUnion_null fun hz => Measure.addHaar_submodule _ _ hz
  have hN : ∀ᵐ c : V n, c ∉ N₁ ∪ N₂ := measure_eq_zero_iff_ae_notMem.1 (measure_union_null hN₁ hN₂)
  filter_upwards [hN] with c hcN ρ z hcal hrank
  obtain ⟨hr, hsol, hzF, hmin⟩ := hcal
  let S : Set (J ⊕ L) := tightSet P.row (P.rhs fun _ => ρ) z
  have hspan : Submodule.span ℝ (P.row '' S) = ⊤ := by
    by_contra hne
    exact hcN (Or.inl (Set.mem_iUnion₂.2 ⟨S, hne, hsol.mem_span⟩))
  have hcand : z ∈ P.Cand F r₀ S := by
    refine ⟨ρ, ⟨hr, hsol.1, hzF, fun i hi => hi⟩, fun ρ' z' h1 h2 h3 h4 => ?_⟩
    exact hmin ρ' h1 ⟨z', hsol.transfer h2 h4, h3⟩
  have hproper : P.coneSpan h z ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (P.coneSpan h z) ≤
        1 + Module.finrank ℝ (Submodule.span ℝ (P.d '' P.tightCertain z)) := by
      rw [coneSpan, Submodule.span_insert]
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      gcongr
      exact (finrank_span_le_card _).trans (by simp)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  have hcz : c ∉ P.coneSpan h z := fun hmem => hcN <| Or.inr <| by
    refine Set.mem_iUnion₂.2 ⟨S, hspan, Set.mem_iUnion₂.2 ⟨z, hcand, ?_⟩⟩
    exact Set.mem_iUnion.2 ⟨hproper, hmem⟩
  exact P.exists_better hc hd hZS hS (P.feas_iff.1 hsol.1).1 hzF hcz

end Prob
end SL
