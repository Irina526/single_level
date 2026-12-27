import SingleLevel.Theorem2

/-! Theorem 2(a) for a probability law of the errors, with the conclusion about sets. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

variable {n : ℕ} {J L : Type*}

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Joint distribution function: probability that every error stays below its protection. -/
noncomputable def jointCdf (μ : Measure (L → ℝ)) (s : L → ℝ) : ℝ := μ.real {ξ | ∀ l, ξ l ≤ s l}

lemma jointCdf_mono (μ : Measure (L → ℝ)) [IsProbabilityMeasure μ] : Monotone (jointCdf μ) :=
  fun _ _ h => measureReal_mono (fun _ hξ l => (hξ l).trans (h l))

/-- What is assumed about the law. For a positive log-concave density all three are known
(Prekopa's theorem for the second), but they are not proved here. -/
structure NiceLaw (μ : Measure (L → ℝ)) [Fintype L] : Prop where
  pos : ∀ s, 0 < jointCdf μ s
  logConcave : ConcaveOn ℝ Set.univ fun s => Real.log (jointCdf μ s)
  diff : Differentiable ℝ (jointCdf μ)

namespace Prob

variable (P : Prob n J L)

/-- Decisions that break some uncertain constraint with probability at most `ε`.
`slack` is the protection that a decision leaves, so this is `P(∀ l, a_l'z + σ_l ξ_l ≤ b_l) ≥ 1 - ε`,
see `mem_target_iff`. -/
def Target (μ : Measure (L → ℝ)) (ε : ℝ) : Set (V n) := {z | 1 - ε ≤ jointCdf μ (P.slack z)}

lemma mem_target_iff (μ : Measure (L → ℝ)) (ε : ℝ) (z : V n) :
    z ∈ P.Target μ ε ↔ 1 - ε ≤ μ.real {ξ | ∀ l, ⟪P.a l, z⟫_ℝ + P.σ l * ξ l ≤ P.b l} := by
  have : {ξ : L → ℝ | ∀ l, ⟪P.a l, z⟫_ℝ + P.σ l * ξ l ≤ P.b l} = {ξ | ∀ l, ξ l ≤ P.slack z l} := by
    ext ξ
    refine forall_congr' fun l => ?_
    rw [slack, le_div_iff₀ (P.σ_pos l)]
    constructor <;> intro h <;> linarith
  rw [this]; rfl

/-- The convex function that describes the target. -/
noncomputable def hfun (μ : Measure (L → ℝ)) (ε : ℝ) (z : V n) : ℝ :=
  Real.log (1 - ε) - Real.log (jointCdf μ (P.slack z))

lemma slack_comb (x y : V n) {p q : ℝ} (hpq : p + q = 1) :
    P.slack (p • x + q • y) = p • P.slack x + q • P.slack y := by
  funext l
  simp only [slack, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right, inner_smul_right]
  have := (P.σ_pos l).ne'
  field_simp
  linear_combination (-(P.b l)) * hpq

variable {μ : Measure (L → ℝ)} {ε : ℝ}

lemma hfun_convex [Fintype L] (hμ : NiceLaw μ) : ConvexOn ℝ Set.univ (P.hfun μ ε) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  have h := hμ.logConcave.2 (Set.mem_univ (P.slack x)) (Set.mem_univ (P.slack y)) hp hq hpq
  simp only [hfun, P.slack_comb x y hpq, smul_eq_mul] at h ⊢
  have : Real.log (1 - ε) = p * Real.log (1 - ε) + q * Real.log (1 - ε) := by
    rw [← add_mul, hpq, one_mul]
  linarith

lemma hfun_diff [Fintype L] (hμ : NiceLaw μ) : Differentiable ℝ (P.hfun μ ε) := by
  have hs : Differentiable ℝ P.slack := by
    rw [differentiable_pi]
    intro l
    have h : Differentiable ℝ fun z : V n => ⟪P.a l, z⟫_ℝ := (innerSL ℝ (P.a l)).differentiable
    have h2 : Differentiable ℝ fun z : V n => (P.b l - ⟪P.a l, z⟫_ℝ) * (P.σ l)⁻¹ :=
      (h.const_sub (P.b l)).mul_const _
    simpa only [slack, div_eq_mul_inv] using h2
  intro z
  refine (differentiableAt_const _).sub (DifferentiableAt.log ?_ (hμ.pos _).ne')
  exact (hμ.diff (P.slack z)).comp z (hs z)

lemma target_eq [Fintype L] (hμ : NiceLaw μ) (hε : ε < 1) :
    P.Target μ ε = {z | P.hfun μ ε z ≤ 0} := by
  ext z
  simp only [Target, hfun, Set.mem_ofPred_eq, sub_nonpos]
  exact (Real.log_le_log_iff (by linarith) (hμ.pos _)).symm

/-- A better set exists: some protections have a robust decision, and *every* robust decision for
them meets the target and is strictly cheaper than `z`. -/
def Beaten (μ : Measure (L → ℝ)) (ε : ℝ) (c z : V n) : Prop :=
  ∃ s : L → ℝ, (∃ z', P.Robust s c z') ∧
    ∀ z', P.Robust s c z' → z' ∈ P.Target μ ε ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ

/-- **Step 3.** A better decision gives a better set. -/
lemma beaten_of_better [Finite J] [Finite L] [IsProbabilityMeasure μ] {c z z' : V n} {s₀ : L → ℝ}
    {z₀ : V n} (hsol : P.Robust s₀ c z₀) (hz' : P.InZ z') (ht : z' ∈ P.Target μ ε)
    (hlt : ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ) : P.Beaten μ ε c z := by
  have hf : Feas P.row (P.rhs (P.slack z')) z' := P.feas_iff.2 ⟨hz', fun _ => le_rfl⟩
  refine ⟨P.slack z', exists_isSol (fun w hw => ?_) hf, fun y hy => ⟨?_, ?_⟩⟩
  · exact IsSol.inner_nonneg hsol fun i _ => hw i
  · exact le_trans ht (jointCdf_mono μ fun l => (P.feas_iff.1 hy.1).2 l)
  · exact (hy.2 _ hf).trans_lt hlt

/-- **Theorem 2(a).** For almost every cost: if the certain constraints that are tight at the
decision of the calibrated size have rank at most `n - 2`, one size is strictly suboptimal. -/
theorem one_size_suboptimal_rank [Finite J] [Fintype L] [IsProbabilityMeasure μ] (hμ : NiceLaw μ)
    (hε : ε < 1) (hS : ∃ zS, P.InZ zS ∧ 1 - ε < jointCdf μ (P.slack zS)) (r₀ : ℝ) :
    ∀ᵐ c : V n, ∀ ρ z, P.Calibrated (P.Target μ ε) r₀ c ρ z →
      Module.finrank ℝ (Submodule.span ℝ (P.d '' P.tightCertain z)) + 2 ≤ n →
      P.Beaten μ ε c z := by
  obtain ⟨zS, hZS, hlt⟩ := hS
  have hSneg : P.hfun μ ε zS < 0 := by
    have := Real.log_lt_log (by linarith) hlt
    simp only [hfun]; linarith
  filter_upwards [P.ae_exists_better (P.hfun_convex hμ) (P.hfun_diff hμ) hZS hSneg r₀]
    with c hc ρ z hcal hrank
  rw [P.target_eq hμ hε] at hcal
  obtain ⟨z', h1, h2, h3⟩ := hc ρ z hcal hrank
  refine P.beaten_of_better hcal.2.1 h1 ?_ h3
  rw [P.target_eq hμ hε]; exact h2

/-- **Theorem 2(a), as stated in the paper.** For almost every cost: if the decision of the
calibrated size is a nondegenerate vertex (`n` tight constraints, uncertain ones counted) and at
least two of the tight constraints are uncertain, one size is strictly suboptimal. -/
theorem one_size_suboptimal [Fintype J] [Fintype L] [IsProbabilityMeasure μ] (hμ : NiceLaw μ)
    (hε : ε < 1) (hS : ∃ zS, P.InZ zS ∧ 1 - ε < jointCdf μ (P.slack zS)) (r₀ : ℝ) :
    ∀ᵐ c : V n, ∀ ρ z, P.Calibrated (P.Target μ ε) r₀ c ρ z →
      (P.tightCertain z).ncard + (P.tightLimits ρ z).ncard = n →
      2 ≤ (P.tightLimits ρ z).ncard → P.Beaten μ ε c z := by
  filter_upwards [P.one_size_suboptimal_rank hμ hε hS r₀] with c hc ρ z hcal hn h2
  refine hc ρ z hcal ?_
  have h1 : Module.finrank ℝ (Submodule.span ℝ (P.d '' P.tightCertain z)) ≤
      (P.tightCertain z).ncard := by
    classical
    have : Fintype (P.d '' P.tightCertain z) := Fintype.ofFinite _
    refine (finrank_span_le_card _).trans ?_
    rw [← Set.ncard_eq_toFinset_card']
    exact Set.ncard_image_le (Set.toFinite _)
  omega

end Prob
end SL

#print axioms SL.Prob.one_size_suboptimal
