import SingleLevel.JointC

/-! Two additions to Proposition `prop:joint` (c). The joint violation is lower semicontinuous in the
right-hand sides and the decision everywhere, also where a spread vanishes or the correlation matrix is
singular. This is what the printed proof of Corollary 20 needs on the closed ball `K`. And an example in
which the hypotheses of (c) hold for all `(b, c)` in an open set. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace

namespace SL

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

namespace Ell
variable {n m : ℕ} {J : Type*} {L : Type} (P : Ell n m J L)

/-- The joint violation is lower semicontinuous in `(b, z)`, without any condition. -/
theorem lowerSemicontinuous_jointV :
    LowerSemicontinuous fun q : (L → ℝ) × (Rn n) => P.jointV q.1 q.2 := by
  intro q y hy
  let U : Set (((L → ℝ) × (Rn n)) × (Rn m)) :=
    {r | ∃ l, r.1.1 l < ⟪P.a l, r.1.2⟫_ℝ + ⟪P.B l r.1.2, r.2⟫_ℝ}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_exists]
    refine isOpen_iUnion fun l => isOpen_lt (by fun_prop) ?_
    have : Continuous fun r : ((L → ℝ) × (Rn n)) × (Rn m) => P.B l r.1.2 :=
      (P.B l).continuous.comp (by fun_prop)
    fun_prop
  rcases lt_or_ge y 0 with h0 | h0
  · exact Eventually.of_forall fun q' => h0.trans_le measureReal_nonneg
  have hA : IsOpen {v | (q, v) ∈ U} := hU.preimage (by fun_prop)
  have h1 : ENNReal.ofReal y < stdGaussian (Rn m) {v | (q, v) ∈ U} :=
    (ENNReal.ofReal_lt_iff_lt_toReal h0 (measure_ne_top _ _)).2 hy
  obtain ⟨K, hKs, hK, hlt⟩ := hA.exists_lt_isCompact h1
  obtain ⟨S, T, hS, -, hqS, hKT, hST⟩ := generalized_tube_lemma (isCompact_singleton (x := q)) hK hU
    (by rintro ⟨q', v⟩ ⟨h2, h3⟩; obtain rfl : q' = q := h2; exact hKs h3)
  filter_upwards [hS.mem_nhds (hqS rfl)] with q' hq'
  refine (ENNReal.ofReal_lt_iff_lt_toReal h0 (measure_ne_top _ _)).1 (hlt.trans_le ?_)
  exact measure_mono fun v hv => hST (Set.mk_mem_prod hq' (hKT hv))

/-- Two products, `u_l z_l ≤ b_l` with independent normal `u_l` of mean one and variance one. -/
noncomputable def exTwo : Ell 2 2 (Fin 0) (Fin 2) where
  d := Fin.elim0
  δ := Fin.elim0
  a l := EuclideanSpace.single l 1
  B l := (innerSL ℝ (EuclideanSpace.single l (1 : ℝ))).smulRight (EuclideanSpace.single l (1 : ℝ))

lemma exTwo_B (l : Fin 2) (z : Rn 2) : exTwo.B l z = z l • EuclideanSpace.single l (1 : ℝ) := by
  simp [exTwo, EuclideanSpace.inner_single_left]

lemma exTwo_spread (l : Fin 2) (z : Rn 2) : exTwo.spread l z = |z l| := by
  rw [spread, exTwo_B, norm_smul]; simp

/-- **The hypotheses of `prop:joint` (c) hold on an open set.** For every size `ρ > 0`, all `b > 0` and
all `c < 0` the decision of one size has positive spreads, a nonsingular correlation matrix and two
tight uncertain constraints. -/
theorem exTwo_hyps {ρ : ℝ} (hρ : 0 < ρ) {b : Fin 2 → ℝ} (hb : ∀ l, 0 < b l) {c : Rn 2}
    (hc : ∀ l, c l < 0) : ∃ z₀, exTwo.RCSol (fun _ => ρ) b c z₀ ∧ z₀ ∈ exTwo.regular ∧
      ∀ l, exTwo.Tight ρ b l z₀ := by
  have hin : ∀ (l : Fin 2) (z : Rn 2), ⟪exTwo.a l, z⟫_ℝ = z l := fun l z => by
    simp [exTwo, EuclideanSpace.inner_single_left]
  let z₀ : Rn 2 := WithLp.toLp 2 fun l => b l / (1 + ρ)
  have hz : ∀ l, z₀ l = b l / (1 + ρ) := fun l => rfl
  have hpos : ∀ l, 0 < z₀ l := fun l => by rw [hz]; exact div_pos (hb l) (by linarith)
  have hσ : ∀ l, 0 < exTwo.spread l z₀ := fun l => by
    rw [exTwo_spread]; exact abs_pos.2 (hpos l).ne'
  have ht : ∀ l, exTwo.Tight ρ b l z₀ := fun l => by
    rw [Tight, hin, exTwo_spread, abs_of_pos (hpos l), hz]
    have : 1 + ρ ≠ 0 := by linarith
    field_simp
  refine ⟨z₀, ⟨⟨fun j => j.elim0, fun l => (ht l).le⟩, fun z' hz' => ?_⟩, ⟨hσ, ?_⟩, ht⟩
  · have h1 : ∀ l, z' l ≤ z₀ l := fun l => by
      have h2 := hz'.2 l
      rw [hin, exTwo_spread] at h2
      rw [hz, le_div_iff₀ (by linarith)]
      nlinarith [le_abs_self (z' l)]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 0)) (neg_pos.2 (hc 0)).le,
      mul_nonneg (sub_nonneg.2 (h1 1)) (neg_pos.2 (hc 1)).le]
  · have h1 : exTwo.corr z₀ = 1 := by
      ext l k
      rw [corr, Matrix.of_apply, exTwo_B, exTwo_B, exTwo_spread, exTwo_spread,
        abs_of_pos (hpos l), abs_of_pos (hpos k), inner_smul_left, inner_smul_right,
        EuclideanSpace.inner_single_left]
      have h2 := (hpos l).ne'
      have h3 := (hpos k).ne'
      by_cases h : l = k
      · subst h; simp [h2]
      · rw [Matrix.one_apply_ne h]; simp [h]
    rw [h1]; simp

end Ell
end SL

#print axioms SL.Ell.lowerSemicontinuous_jointV
#print axioms SL.Ell.exTwo_hyps
