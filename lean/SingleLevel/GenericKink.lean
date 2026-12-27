import SingleLevel.GenericLocal

/-! The second exception (a constraint without uncertainty that is tight) at the end of Appendix `app:generic`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- The coordinate `z i` as a continuous linear map. -/
noncomputable def crd {n : ℕ} (i : Fin n) : (V n) →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Second exception: `z₁ + u₁ z₂ ≤ b₁` and `z₁ + u₂ z₃ ≤ b₂` in the variables `(z₁, z₂, z₃)`, with two
independent errors of variance one. There are no certain constraints. -/
noncomputable def exKink : Ell 3 2 Empty (Fin 2) where
  d := fun j => j.elim
  δ := fun j => j.elim
  a := fun _ => EuclideanSpace.single 0 1
  B := ![(crd 1).smulRight (EuclideanSpace.single 0 1), (crd 2).smulRight (EuclideanSpace.single 1 1)]

lemma exKink_spread0 (z : V 3) : exKink.spread 0 z = |z 1| := by
  simp [Ell.spread, exKink, crd, norm_smul]

lemma exKink_spread1 (z : V 3) : exKink.spread 1 z = |z 2| := by
  simp [Ell.spread, exKink, crd, norm_smul]

lemma exKink_a (l : Fin 2) (z : V 3) : ⟪exKink.a l, z⟫_ℝ = z 0 := by
  simp [exKink, EuclideanSpace.inner_single_left]

/-- A decision whose total risk is at most `T ρ < 1` is feasible for the size `ρ`. -/
lemma feas_of_risk {n m : ℕ} {J L : Type*} [Fintype L] (P : Ell n m J L) {T : ℝ → ℝ}
    (hT : NiceTail T) {ρ : ℝ} {b : L → ℝ} {z : V n} (hz : z ∈ P.Z) (h : P.risk T b z ≤ T ρ) :
    P.RCFeas (fun _ => ρ) b z := by
  refine ⟨hz, fun l => ?_⟩
  have h1 : P.rowRisk T b l z ≤ T ρ :=
    (Finset.single_le_sum (fun l _ => P.rowRisk_nonneg hT b l z) (Finset.mem_univ l)).trans h
  have h2 : T ρ < 1 := (hT.anti (by linarith : ρ - 1 < ρ)).trans_le (hT.le_one _)
  by_cases h0 : P.spread l z = 0
  · rw [h0, mul_zero, add_zero]
    by_contra hcon
    rw [Ell.rowRisk, ite_eq_left h0, ite_eq_right hcon] at h1
    linarith
  · have hσ : 0 < P.spread l z := lt_of_le_of_ne (P.spread_nonneg l z) (Ne.symm h0)
    rw [P.rowRisk_of_pos hσ, hT.anti.le_iff_ge, Ell.slack, le_div_iff₀ hσ] at h1
    linarith

/-- **The second exception of `app:generic`.** For every size `ρ > 0` there is a nonempty open set of
pairs `(b, c)` at which the decision of one size has both uncertain constraints tight, the first with
spread zero, and no decision with at most its total risk `T ρ` costs less. So the condition of
Corollary 20 on positive spreads cannot be dropped. The paper normalizes `k₁ = 1`, here `c = -k`. -/
theorem exception_kink {T : ℝ → ℝ} (hT : NiceTail T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : Set ((Fin 2 → ℝ) × (V 3)), IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O, ∃ z₀ : V 3,
      exKink.RCSol (fun _ => ρ) p.1 p.2 z₀ ∧ (∀ l, exKink.Tight ρ p.1 l z₀) ∧
      exKink.spread 0 z₀ = 0 ∧ 0 < exKink.spread 1 z₀ ∧ exKink.risk T p.1 z₀ = T ρ ∧
      ∀ z, exKink.risk T p.1 z ≤ T ρ → ⟪p.2, z₀⟫_ℝ ≤ ⟪p.2, z⟫_ℝ := by
  refine ⟨{p | p.1 0 < p.1 1 ∧ p.2 2 < 0 ∧ |p.2 1| - p.2 2 < -(ρ * p.2 0)}, ?_, ?_, ?_⟩
  · have o1 : IsOpen {p : (Fin 2 → ℝ) × (V 3) | p.1 0 < p.1 1} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have o2 : IsOpen {p : (Fin 2 → ℝ) × (V 3) | p.2 2 < 0} := isOpen_lt (by fun_prop) (by fun_prop)
    have o3 : IsOpen {p : (Fin 2 → ℝ) × (V 3) | |p.2 1| - p.2 2 < -(ρ * p.2 0)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact o1.inter (o2.inter o3)
  · refine ⟨(![0, 1], !₂[-(2 / ρ), 0, -1]), ?_⟩
    simp only [Set.mem_ofPred_eq]
    refine ⟨by simp, by simp, ?_⟩
    have : ρ * (2 / ρ) = 2 := by field_simp
    simp [this]
  · rintro ⟨b, c⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    set z₀ : V 3 := !₂[b 0, 0, (b 1 - b 0) / ρ] with hz₀
    have e0 : z₀ 0 = b 0 := by simp [z₀]
    have e1 : z₀ 1 = 0 := by simp [z₀]
    have e2 : z₀ 2 = (b 1 - b 0) / ρ := by simp [z₀]
    have hpos : 0 < (b 1 - b 0) / ρ := div_pos (by linarith) hρ
    have s0 : exKink.spread 0 z₀ = 0 := by rw [exKink_spread0, e1, abs_zero]
    have s1 : exKink.spread 1 z₀ = (b 1 - b 0) / ρ := by rw [exKink_spread1, e2, abs_of_pos hpos]
    have ht : ∀ l, exKink.Tight ρ b l z₀ := by
      intro l
      fin_cases l
      · change ⟪exKink.a 0, z₀⟫_ℝ + ρ * exKink.spread 0 z₀ = b 0
        rw [exKink_a, s0, e0]; ring
      · change ⟪exKink.a 1, z₀⟫_ℝ + ρ * exKink.spread 1 z₀ = b 1
        rw [exKink_a, s1, e0]; field_simp; ring
    have hZ : ∀ z : V 3, z ∈ exKink.Z := fun z j => j.elim
    have hopt : ∀ z, exKink.RCFeas (fun _ => ρ) b z → ⟪c, z₀⟫_ℝ ≤ ⟪c, z⟫_ℝ := by
      intro z hz
      have f0 : z 0 + ρ * |z 1| ≤ b 0 := by
        have := hz.2 0; rwa [exKink_a, exKink_spread0] at this
      have f1 : z 0 + ρ * |z 2| ≤ b 1 := by
        have := hz.2 1; rwa [exKink_a, exKink_spread1] at this
      have hin : ∀ y : V 3, ⟪c, y⟫_ℝ = c 0 * y 0 + c 1 * y 1 + c 2 * y 2 := fun y => by
        simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [hin, hin, e0, e1, e2]
      have g1 : -(c 1 * z 1) ≤ |c 1| * |z 1| := by
        rw [← abs_mul]; exact neg_le_abs _
      have g2 : z 2 ≤ |z 2| := le_abs_self _
      have g3 : 0 ≤ |z 1| := abs_nonneg _
      -- multiply the claim by `ρ`
      have key : ρ * (c 0 * b 0 + c 1 * 0 + c 2 * ((b 1 - b 0) / ρ)) ≤
          ρ * (c 0 * z 0 + c 1 * z 1 + c 2 * z 2) := by
        have e : ρ * (c 0 * b 0 + c 1 * 0 + c 2 * ((b 1 - b 0) / ρ)) =
            ρ * c 0 * b 0 + c 2 * (b 1 - b 0) := by field_simp; ring
        rw [e]
        have k0 : ρ * z 2 ≤ b 1 - z 0 := by nlinarith
        have k1 : ρ * (c 2 * z 2) ≥ c 2 * (b 1 - z 0) := by nlinarith
        have k2 : ρ * (c 1 * z 1) ≥ -(|c 1| * (b 0 - z 0)) := by
          have q1 := mul_nonneg (abs_nonneg (c 1)) (by linarith : 0 ≤ b 0 - z 0 - ρ * |z 1|)
          have q2 := mul_le_mul_of_nonneg_left g1 hρ.le
          linarith
        have k3 : 0 ≤ b 0 - z 0 := by nlinarith
        nlinarith [mul_nonneg k3 (by linarith : 0 ≤ -(ρ * c 0) - (|c 1| - c 2))]
      exact le_of_mul_le_mul_left key hρ
    refine ⟨z₀, ⟨⟨hZ _, fun l => (ht l).le⟩, hopt⟩, ht, s0, by rw [s1]; exact hpos, ?_,
      fun z hz => hopt z (feas_of_risk exKink hT (hZ z) hz)⟩
    rw [Ell.risk, Fin.sum_univ_two, exKink.rowRisk_of_zero s0 (by rw [exKink_a, e0]),
      exKink.rowRisk_of_pos (by rw [s1]; exact hpos), Ell.slack, exKink_a, e0, s1, zero_add]
    congr 1
    have := hpos.ne'
    field_simp

end SL

#print axioms SL.exception_kink
