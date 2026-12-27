import SingleLevel.MultiplyBasics

/-! Lemma 16 of the paper (`lem:failed`), from a failed first-order test to a better set. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

lemma convex_Z : Convex ℝ P.Z := by
  intro x hx y hy p q hp hq hpq j
  have h1 := mul_le_mul_of_nonneg_left (hx j) hp
  have h2 := mul_le_mul_of_nonneg_left (hy j) hq
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have : P.δ j = p * P.δ j + q * P.δ j := by rw [← add_mul, hpq, one_mul]
  linarith

lemma isClosed_Z : IsClosed P.Z := by
  have : P.Z = ⋂ j, {z | ⟪P.d j, z⟫_ℝ ≤ P.δ j} := by ext z; simp [Ell.Z, Feas]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

lemma isClosed_RCFeas (s b : L → ℝ) : IsClosed {z | P.RCFeas s b z} := by
  have : {z | P.RCFeas s b z} =
      P.Z ∩ ⋂ l, {z | ⟪P.a l, z⟫_ℝ + s l * P.spread l z ≤ b l} := by ext z; simp [Ell.RCFeas]
  rw [this]
  refine (isClosed_Z P).inter (isClosed_iInter fun l => isClosed_le ?_ continuous_const)
  have := spread_cont P l
  fun_prop

/-- `RC(s)` has a solution if `Z` is compact and `RC(s)` is feasible. -/
lemma exists_RCSol {s b : L → ℝ} (c : V n) (hc : IsCompact P.Z) {z : V n} (hz : P.RCFeas s b z) :
    ∃ z', P.RCSol s b c z' := by
  have h1 : IsCompact {z | P.RCFeas s b z} :=
    hc.of_isClosed_subset (isClosed_RCFeas P s b) fun z h => h.1
  obtain ⟨z', h2, h3⟩ := h1.exists_isMinOn ⟨z, hz⟩
    (f := fun z => ⟪c, z⟫_ℝ) (by fun_prop)
  exact ⟨z', h2, fun y hy => h3 hy⟩

/-- A failed test at a decision where the risk can still be reduced gives a point of `Z` toward which
both the cost and the risk fall. No property of the polyhedron except convexity is used. -/
lemma exists_better_point [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {c z₀ : V n}
    (hfail : ¬ P.Passes T b c z₀) (hred : -gradient (P.risk T b) z₀ ∉ P.normalCone z₀) :
    ∃ z₁ ∈ P.Z, ⟪c, z₁ - z₀⟫_ℝ < 0 ∧ ⟪gradient (P.risk T b) z₀, z₁ - z₀⟫_ℝ < 0 := by
  set v := gradient (P.risk T b) z₀ with hv
  by_contra hno
  push Not at hno
  let S : Set (ℝ × ℝ) := (fun z' => (⟪c, z' - z₀⟫_ℝ, ⟪v, z' - z₀⟫_ℝ)) '' P.Z
  have hS : Convex ℝ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p q hp hq hpq
    refine ⟨p • x + q • y, convex_Z P hx hy hp hq hpq, ?_⟩
    have : p • x + q • y - z₀ = p • (x - z₀) + q • (y - z₀) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hpq, one_smul]
    simp only [this, inner_add_right, inner_smul_right]
    rfl
  obtain ⟨w, hw, hw2⟩ : ∃ w ∈ P.Z, ⟪v, w - z₀⟫_ℝ < 0 := by
    simp only [Ell.normalCone, Set.mem_ofPred_eq, not_forall, not_le, inner_neg_left] at hred
    obtain ⟨w, hw, h⟩ := hred
    exact ⟨w, hw, by linarith⟩
  obtain ⟨κ, hκ, hall⟩ := one_multiplier hS (by
    rintro _ ⟨x, hx, rfl⟩ h
    by_contra h2
    exact absurd (hno x hx (not_le.1 h2)) (not_le.2 h)) ⟨w, hw, rfl⟩ hw2
  refine hfail ⟨κ, hκ, fun z' hz' => ?_⟩
  have := hall _ ⟨z', hz', rfl⟩
  rw [inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  linarith

/-- **Lemma 16 (`lem:failed`).** `z₀ ∈ Z` has positive spreads and a total risk that is differentiable
at `z₀`, fails the test, and `-∇R(z₀)` is not in the normal cone. Then every neighborhood of `z₀`
contains a decision `z' ∈ Z` with a lower cost and a lower total risk. Its slack vector is a better
protection vector: `C(s(z'))` is at most the cost of `z'`, every feasible decision of `RC(s(z'))` has at
most the risk of `z'`, and `RC(s(z'))` has a solution if `Z` is compact.
Of the elliptical law only `T ≥ 0` and `T` nonincreasing are used. The spreads of `z'` are positive. -/
theorem failed_test [Fintype L] {T : ℝ → ℝ} (h0 : ∀ x, 0 ≤ T x) (hT : Antitone T) {b : L → ℝ}
    {c z₀ : V n} (hz : z₀ ∈ P.Z) (hσ : ∀ l, 0 < P.spread l z₀)
    (hd : DifferentiableAt ℝ (P.risk T b) z₀) (hfail : ¬ P.Passes T b c z₀)
    (hred : -gradient (P.risk T b) z₀ ∉ P.normalCone z₀) {U : Set (V n)} (hU : U ∈ 𝓝 z₀) :
    ∃ z' ∈ U, z' ∈ P.Z ∧ (∀ l, 0 < P.spread l z') ∧
      ⟪c, z'⟫_ℝ < ⟪c, z₀⟫_ℝ ∧ P.risk T b z' < P.risk T b z₀ ∧
      val P (fun l => P.slack b l z') b c ≤ ((⟪c, z'⟫_ℝ : ℝ) : EReal) ∧
      (∀ z, P.RCFeas (fun l => P.slack b l z') b z → P.risk T b z ≤ P.risk T b z') ∧
      (IsCompact P.Z → ∃ z, P.RCSol (fun l => P.slack b l z') b c z) := by
  obtain ⟨z₁, hz₁, hc1, hv1⟩ := exists_better_point P hfail hred
  set w := z₁ - z₀ with hw
  have hline : Tendsto (fun t : ℝ => z₀ + t • w) (𝓝[>] 0) (𝓝 z₀) := by
    have : Continuous fun t : ℝ => z₀ + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, z₀ + t • w ∈ U := hline.eventually hU
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, 0 < P.spread l (z₀ + t • w) :=
    eventually_all.2 fun l =>
      hline.eventually ((spread_cont P l).continuousAt.eventually (lt_mem_nhds (hσ l)))
  have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, P.risk T b (z₀ + t • w) < P.risk T b z₀ := by
    have hder := (hasDerivAt_line hd w).tendsto_slope_zero_right
    rw [← inner_gradient_left] at hder
    filter_upwards [hder.eventually (eventually_lt_nhds hv1), self_mem_nhdsWithin] with t h1 h2
    have h2 : 0 < t := h2
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at h1
    by_contra h3
    push Not at h3
    have := mul_nonneg (inv_pos.2 h2).le (sub_nonneg.2 h3)
    linarith
  obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, ht⟩⟩ := (((e1.and e2).and e3).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have hZ' : z₀ + t • w ∈ P.Z := by
    have : z₀ + t • w = (1 - t) • z₀ + t • z₁ := by rw [hw]; module
    rw [this]
    exact convex_Z P hz hz₁ (by linarith [ht.2]) ht.1.le (by ring)
  have hf := feas_slack P (b := b) hZ' h2
  refine ⟨_, h1, hZ', h2, ?_, h3, val_le P hf, fun z hz' => ?_, fun hcomp =>
    exists_RCSol P c hcomp hf⟩
  · rw [inner_add_right, inner_smul_right]
    linarith [mul_neg_of_pos_of_neg ht.1 hc1]
  · refine (risk_le P h0 hT hz').trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun l _ => (rowRisk_pos_spread P T b (h2 l)).symm

/-- After Lemma 16: the risk can still be reduced at `z₀` if `0 ∈ Z`, all `b_l` are positive and
`T' < 0` at the slacks. The paper asks for normal data, which is not needed. -/
theorem can_reduce_of_zero_mem [Fintype L] [Nonempty L] {T : ℝ → ℝ} {b : L → ℝ} {z₀ : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hd : ∀ l, DifferentiableAt ℝ T (P.slack b l z₀))
    (hneg : ∀ l, deriv T (P.slack b l z₀) < 0) (h0 : (0 : V n) ∈ P.Z) (hb : ∀ l, 0 < b l) :
    -gradient (P.risk T b) z₀ ∉ P.normalCone z₀ := by
  intro hmem
  have h1 := hmem 0 h0
  rw [(hasGradientAt_risk P b hσ hd).gradient, zero_sub, inner_neg_neg, sum_inner] at h1
  refine absurd h1 (not_le.2 (Finset.sum_pos (fun l _ => ?_) Finset.univ_nonempty))
  have h2 : ⟪atilde P b l z₀, z₀⟫_ℝ = b l := by
    rw [atilde, inner_add_left, inner_smul_left, inner_gradient_spread_self P (hσ l), Ell.slack,
      RCLike.conj_to_real, div_mul_cancel₀ _ (hσ l).ne']
    ring
  rw [inner_smul_left, h2, RCLike.conj_to_real]
  exact mul_pos (div_pos (neg_pos.2 (hneg l)) (hσ l)) (hb l)

/-- After Lemma 16: the risk can still be reduced if `Z` allows a direction `k` that does not change
any spread, raises no mean and lowers one of them, such as raising the guaranteed cost `t`. -/
theorem can_reduce_of_mean_direction [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {z₀ k : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hd : ∀ l, DifferentiableAt ℝ T (P.slack b l z₀))
    (hneg : ∀ l, deriv T (P.slack b l z₀) < 0) (hk : z₀ + k ∈ P.Z) (hB : ∀ l, P.B l k = 0)
    (ha : ∀ l, ⟪P.a l, k⟫_ℝ ≤ 0) {l₀ : L} (ha0 : ⟪P.a l₀, k⟫_ℝ < 0) :
    -gradient (P.risk T b) z₀ ∉ P.normalCone z₀ := by
  intro hmem
  have h1 := hmem _ hk
  rw [(hasGradientAt_risk P b hσ hd).gradient, add_sub_cancel_left, inner_neg_left, sum_inner] at h1
  have h2 : ∀ l, ⟪atilde P b l z₀, k⟫_ℝ = ⟪P.a l, k⟫_ℝ := fun l => by
    rw [atilde, inner_add_left, inner_smul_left, inner_gradient_spread P (hσ l), hB]
    simp
  have h3 : ∀ l, 0 < -deriv T (P.slack b l z₀) / P.spread l z₀ := fun l =>
    div_pos (neg_pos.2 (hneg l)) (hσ l)
  have h4 : ∑ l, ⟪(-deriv T (P.slack b l z₀) / P.spread l z₀) • atilde P b l z₀, k⟫_ℝ < 0 := by
    refine Finset.sum_neg' (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, ?_⟩
    · rw [inner_smul_left, h2, RCLike.conj_to_real]
      exact mul_nonpos_of_nonneg_of_nonpos (h3 l).le (ha l)
    · rw [inner_smul_left, h2, RCLike.conj_to_real]
      exact mul_neg_of_pos_of_neg (h3 l₀) ha0
  linarith

end Mult
end SL

#print axioms SL.Mult.failed_test
#print axioms SL.Mult.can_reduce_of_zero_mem
#print axioms SL.Mult.can_reduce_of_mean_direction
