import SingleLevel.JointCor
import SingleLevel.JointSlice

/-! Proposition `prop:joint` (c). For normal data the joint violation has all properties of
`SmoothRisk` where the spreads are positive and the correlation matrix is nonsingular, so the proofs of
Theorem 19(a) and Corollary 20 apply to it. Nothing is assumed about the normal law. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace

namespace SL

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

namespace Ell
variable {n m : ℕ} {J : Type*} {L : Type} (P : Ell n m J L)

/-- The joint violation for normal data. The data are `u = Σ^{1/2} v` with a standard normal `v`, and
constraint `l` reads `⟪a l, z⟫ + ⟪B l z, v⟫ ≤ b l`. -/
noncomputable def jointV (b : L → ℝ) (z : Rn n) : ℝ :=
  (stdGaussian (Rn m)).real {v | ∃ l, b l < ⟪P.a l, z⟫_ℝ + ⟪P.B l z, v⟫_ℝ}

/-- The standardized constraints, `(B l z) / σ_l(z)`. -/
noncomputable def dirs (z : Rn n) (l : L) : Rn m := (P.spread l z)⁻¹ • P.B l z

/-- The correlation matrix `K(z)` of the constraints. -/
noncomputable def corr (z : Rn n) : Matrix L L ℝ :=
  Matrix.of fun l k => ⟪P.B l z, P.B k z⟫_ℝ / (P.spread l z * P.spread k z)

lemma corr_eq (z : Rn n) (l k : L) : P.corr z l k = ⟪P.dirs z l, P.dirs z k⟫_ℝ := by
  rw [corr, dirs, dirs, inner_smul_left, inner_smul_right, Matrix.of_apply, div_eq_mul_inv, mul_inv]
  simp only [conj_trivial]
  ring

/-- The decisions with positive spreads and a nonsingular correlation matrix. -/
def regular [Fintype L] [DecidableEq L] : Set (Rn n) :=
  {z | (∀ l, 0 < P.spread l z) ∧ (P.corr z).det ≠ 0}

lemma det_iff [Fintype L] [DecidableEq L] (z : Rn n) :
    (P.corr z).det ≠ 0 ↔ LinearIndependent ℝ (P.dirs z) := by
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)]
  have : P.corr z = Matrix.gram ℝ (P.dirs z) := by
    ext l k; rw [corr_eq, Matrix.gram_apply]
  rw [this]

lemma norm_dirs {z : Rn n} {l : L} (h : 0 < P.spread l z) : ‖P.dirs z l‖ = 1 := by
  rw [dirs, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h]
  exact inv_mul_cancel₀ h.ne'

/-- `V(z) = 1 - Φ_{K(z)}(s(z))`. -/
lemma jointV_eq [Finite L] {z : Rn n} (h : ∀ l, 0 < P.spread l z) (b : L → ℝ) :
    P.jointV b z = 1 - Gauss.cdf (P.dirs z) (fun l => P.slack b l z) := by
  have hm : MeasurableSet {v : Rn m | ∀ l, ⟪P.dirs z l, v⟫_ℝ ≤ P.slack b l z} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => measurableSet_le (by fun_prop) measurable_const
  rw [Gauss.cdf, ← probReal_compl_eq_one_sub hm, jointV]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_le]
  refine exists_congr fun l => ?_
  rw [dirs, inner_smul_left, slack, div_lt_iff₀ (h l)]
  have := (h l).ne'
  simp only [conj_trivial]
  rw [show (P.spread l z)⁻¹ * ⟪P.B l z, v⟫_ℝ * P.spread l z = ⟪P.B l z, v⟫_ℝ by field_simp]
  constructor <;> intro h <;> linarith

lemma contDiffAt_spread {z : Rn n} {l : L} (h : 0 < P.spread l z) (N : ℕ) :
    ContDiffAt ℝ N (P.spread l) z := by
  have hne : P.B l z ≠ 0 := norm_pos_iff.1 h
  exact (contDiffAt_norm ℝ hne).comp z (P.B l).contDiff.contDiffAt

lemma isOpen_regular [Fintype L] [DecidableEq L] : IsOpen P.regular := by
  have hU : IsOpen {z : Rn n | ∀ l, 0 < P.spread l z} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (P.continuous_spread l)
  have hc : ContinuousOn P.dirs {z : Rn n | ∀ l, 0 < P.spread l z} := by
    refine continuousOn_pi.2 fun l z hz => ?_
    exact (((P.continuous_spread l).continuousAt.inv₀ (hz l).ne').smul
      (P.B l).continuous.continuousAt).continuousWithinAt
  have := hc.isOpen_inter_preimage hU (isOpen_setOfPred_linearIndependent (𝕜 := ℝ))
  convert this using 1
  ext z
  simp only [regular, Set.mem_ofPred_eq, det_iff, Set.mem_inter_iff, Set.mem_preimage]

/-- The joint violation is `C^N` in `(b, z)` at regular decisions, for every `N`. -/
theorem contDiffAt_jointV [Fintype L] [DecidableEq L] {z : Rn n} (hz : z ∈ P.regular) (b : L → ℝ)
    (N : ℕ) : ContDiffAt ℝ N (fun q : (L → ℝ) × (Rn n) => P.jointV q.1 q.2) (b, z) := by
  obtain ⟨hσ, hK⟩ := hz
  have hli := (P.det_iff z).1 hK
  have h1 : (fun q : (L → ℝ) × (Rn n) => P.jointV q.1 q.2) =ᶠ[𝓝 (b, z)]
      fun q => 1 - Gauss.cdf (P.dirs q.2) (fun l => P.slack q.1 l q.2) := by
    have : ∀ᶠ y in 𝓝 z, ∀ l, 0 < P.spread l y := eventually_all.2 fun l => P.eventually_spread (hσ l)
    filter_upwards [continuous_snd.continuousAt.eventually this] with q hq
    exact P.jointV_eq hq q.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  have hs : ∀ l, ContDiffAt ℝ N (fun q : (L → ℝ) × (Rn n) => P.spread l q.2) (b, z) := fun l =>
    ContDiffAt.comp (g := P.spread l) (f := Prod.snd) (b, z) (P.contDiffAt_spread (hσ l) N)
      contDiffAt_snd
  have hd : ContDiffAt ℝ N (fun q : (L → ℝ) × (Rn n) => P.dirs q.2) (b, z) := by
    refine contDiffAt_pi.2 fun l => ?_
    have h3 : ContDiffAt ℝ N (fun q : (L → ℝ) × (Rn n) => P.B l q.2) (b, z) :=
      ContDiffAt.comp (g := P.B l) (f := Prod.snd) (b, z) (P.B l).contDiff.contDiffAt contDiffAt_snd
    exact ((hs l).inv (hσ l).ne').smul h3
  have ht : ContDiffAt ℝ N (fun q : (L → ℝ) × (Rn n) => fun l => P.slack q.1 l q.2) (b, z) := by
    refine contDiffAt_pi.2 fun l => ?_
    refine ContDiffAt.div (ContDiffAt.sub ?_ ?_) (hs l) (hσ l).ne'
    · exact ((contDiff_apply ℝ (fun _ : L => ℝ) l).comp contDiff_fst).contDiffAt
    · exact contDiffAt_const.inner ℝ contDiffAt_snd
  have h2 := ContDiffAt.comp (b, z)
    (g := fun p : (L → Rn m) × (L → ℝ) => Gauss.cdf p.1 p.2)
    (f := fun q : (L → ℝ) × (Rn n) => (P.dirs q.2, fun l => P.slack q.1 l q.2))
    (Gauss.contDiffAt_cdf hli (fun l => P.slack b l z) N) (hd.prodMk ht)
  exact contDiffAt_const.sub h2

/-- The probability that all other constraints hold given that constraint `l` is at its limit. The
vector `v - ⟪e, v⟫ e + s_l e` with `e = B_l z / σ_l` is the conditional law of the data. -/
noncomputable def theta (b : L → ℝ) (z : Rn n) (l : L) : ℝ :=
  Gauss.others (P.dirs z) (fun k => P.slack b k z) l (P.slack b l z)

/-- `∂V/∂b_l = -λ_l p_l θ_l / σ_l`, which is negative. For normal data `λ_l p_l` is the density of the
standardized constraint at its limit. -/
theorem hasDerivAt_jointV_b [Fintype L] [DecidableEq L] {z : Rn n} (hz : z ∈ P.regular) (b : L → ℝ)
    (l : L) : HasDerivAt (fun x : ℝ => P.jointV (b + x • Pi.single l 1) z)
      (-(phi (P.slack b l z) * P.theta b z l / P.spread l z)) 0 := by
  obtain ⟨hσ, hK⟩ := hz
  have hli := (P.det_iff z).1 hK
  have h0 := Gauss.hasDerivAt_cdf hli (fun k => P.slack b k z) l
  rw [P.norm_dirs (hσ l), div_one, div_one] at h0
  have h1 : (fun x : ℝ => P.jointV (b + x • Pi.single l 1) z) = fun x => 1 - Gauss.cdf (P.dirs z)
      (Function.update (fun k => P.slack b k z) l (P.slack b l z + x / P.spread l z)) := by
    funext x
    rw [P.jointV_eq hσ]
    congr 2
    funext k
    by_cases hk : k = l
    · subst hk
      simp only [slack, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Function.update_self]
      ring
    · rw [Function.update_of_ne hk]
      simp [slack, Pi.single_eq_of_ne hk]
  rw [h1]
  have h2 : HasDerivAt (fun x : ℝ => P.slack b l z + x / P.spread l z) (1 / P.spread l z) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const _).const_add _
  have h3 := (h0.comp_of_eq (0 : ℝ) h2 (by simp)).const_sub 1
  rw [mul_one_div] at h3
  exact h3

lemma theta_pos [Fintype L] [DecidableEq L] {z : Rn n} (hz : z ∈ P.regular) (b : L → ℝ) (l : L) :
    0 < P.theta b z l := Gauss.others_pos ((P.det_iff z).1 hz.2) _ l _

/-- **The joint violation has every property that the proofs of `app:generic` use.** -/
theorem smoothRisk_jointV [Fintype L] [DecidableEq L] :
    SmoothRisk P P.regular fun q => P.jointV q.1 q.2 where
  isOpen := P.isOpen_regular
  spread _ hz := hz.1
  smooth b _ hz := P.contDiffAt_jointV hz b 2
  rate b z hz l := by
    have h1 := ((P.contDiffAt_jointV hz b 2).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => ((b + x • Pi.single l 1, z) : (L → ℝ) × (Rn n)))
        (Pi.single l 1, 0) 0 := by
      have h3 : HasDerivAt (fun x : ℝ => b + x • (Pi.single l 1 : L → ℝ)) (Pi.single l 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single l 1 : L → ℝ)).const_add b
      exact h3.prodMk (hasDerivAt_const _ _)
    have h4 := (h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)).unique (P.hasDerivAt_jointV_b hz b l)
    rw [h4]
    have := P.theta_pos hz b l
    have := phi_pos (P.slack b l z)
    have := hz.1 l
    exact neg_neg_of_pos (by positivity)

/-- **Proposition `prop:joint` (c), first claim.** Stronger than printed, no multiplier of any sign
satisfies the condition, and `ε` is any real number. -/
theorem joint_test_fails [Fintype L] [DecidableEq L] [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (Rn n), ∀ z ∈ P.Z, P.jointV p.1 z = ε → (∀ l, 0 < P.spread l z) →
      (P.corr z).det ≠ 0 → (∃ l k, l ≠ k ∧ P.slack p.1 l z = P.slack p.1 k z) →
      ¬ ∃ κ : ℝ, -p.2 - κ • gradient (P.jointV p.1) z ∈ P.normalCone z := by
  filter_upwards [P.smoothRisk_jointV.test_fails ε] with p hp z hz hV hσ hK hsl
  exact hp z hz ⟨hσ, hK⟩ hV hsl

/-- **Proposition `prop:joint` (c), second claim.** Stronger than printed, the joint violation of the
better decision is below `ε`, and it is again regular. -/
theorem joint_better [Fintype L] [DecidableEq L] [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (Rn n), ∀ (ρ : ℝ) (z₀ : Rn n), P.RCSol (fun _ => ρ) p.1 p.2 z₀ →
      P.jointV p.1 z₀ ≤ ε → (∀ l, 0 < P.spread l z₀) → (P.corr z₀).det ≠ 0 →
      (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z₀ ∧ P.Tight ρ p.1 k z₀) →
      ∃ z' ∈ P.Z ∩ P.regular, ⟪p.2, z'⟫_ℝ < ⟪p.2, z₀⟫_ℝ ∧ P.jointV p.1 z' < ε := by
  filter_upwards [P.smoothRisk_jointV.ae_exists_better ε] with p hp ρ z₀ hsol hV hσ hK htwo
  obtain ⟨z', h1, h2, h3⟩ := hp ρ z₀ hsol.1.1 ⟨hσ, hK⟩ hV htwo
  exact ⟨z', h1, h3, h2⟩

end Ell
end SL

#print axioms SL.Ell.contDiffAt_jointV
#print axioms SL.Ell.smoothRisk_jointV
#print axioms SL.Ell.joint_test_fails
#print axioms SL.Ell.joint_better
