import SingleLevel.Theorem2Prob
import SingleLevel.MultiplyBasics

/-! Proposition 30 (`prop:k1`), one tight uncertain constraint. The law of the errors enters through
`NiceLaw`, which every positive log-concave density satisfies (Prekopa) and which `Normal.lean` proves
for independent normal errors. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A vector that is nonpositive on all directions `w` with `d_jᵀ w ≤ 0` lies in the cone of the `d_j`,
if these are linearly independent. -/
lemma mem_cone_of_indep {n : ℕ} {ι : Type*} [Fintype ι] {d : ι → V n}
    (hd : LinearIndependent ℝ d) {u : V n}
    (hu : ∀ w, (∀ j, ⟪d j, w⟫_ℝ ≤ 0) → ⟪u, w⟫_ℝ ≤ 0) :
    ∃ η : ι → ℝ, (∀ j, 0 ≤ η j) ∧ u = ∑ j, η j • d j := by
  have h1 : u ∈ Submodule.span ℝ (Set.range d) := by
    by_contra hn
    obtain ⟨w, hw, hlt⟩ := exists_descent _ hn
    have h2 := hu (-w) fun j => by
      rw [inner_neg_right, hw _ (Submodule.subset_span ⟨j, rfl⟩), neg_zero]
    rw [inner_neg_right] at h2
    linarith
  obtain ⟨η, hη⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  refine ⟨η, fun j => ?_, hη.symm⟩
  obtain ⟨w, hw, hlt⟩ := exists_descent _ (linearIndependent_iff_notMem_span.1 hd j)
  have h0 : ∀ k, k ≠ j → ⟪d k, w⟫_ℝ = 0 := fun k hk =>
    hw _ (Submodule.subset_span ⟨k, by simpa using hk, rfl⟩)
  have h2 := hu w fun k => by
    by_cases hk : k = j
    · rw [hk]; exact hlt.le
    · exact (h0 k hk).le
  rw [← hη, sum_inner, Finset.sum_eq_single j (fun k _ hk => by
    rw [inner_smul_left, h0 k hk, mul_zero]) (by simp), inner_smul_left, RCLike.conj_to_real] at h2
  by_contra hn
  linarith [mul_pos_of_neg_of_neg (not_le.1 hn) hlt]

namespace Prob
variable {n : ℕ} {J L : Type*} (P : Prob n J L) {μ : Measure (L → ℝ)} {ε : ℝ}

/-- The joint violation `V(z) = 1 - G(s(z))`. -/
noncomputable def viol (μ : Measure (L → ℝ)) (z : V n) : ℝ := 1 - jointCdf μ (P.slack z)

variable {P}

lemma mem_target_viol {z : V n} : z ∈ P.Target μ ε ↔ P.viol μ z ≤ ε := by
  simp only [Target, viol, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith

variable [Fintype L]

lemma viol_diff (hμ : NiceLaw μ) : Differentiable ℝ (P.viol μ) := by
  have h : P.viol μ = fun z => 1 - Real.exp (Real.log (1 - 0) - P.hfun μ 0 z) := by
    funext z; simp [viol, hfun, Real.exp_log (hμ.pos _)]
  rw [h]
  exact ((P.hfun_diff hμ).const_sub _).exp.const_sub _

/-- `∇V(z) = ∑_l ∂_l G(s(z)) a_l / σ_l`, the vector `v` of Proposition 30. -/
lemma gradient_viol [DecidableEq L] (hμ : NiceLaw μ) (z : V n) : gradient (P.viol μ) z =
    ∑ l, (fderiv ℝ (jointCdf μ) (P.slack z) (Pi.single l 1) / P.σ l) • P.a l := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left, sum_inner]
  let x : L → ℝ := fun l => -(⟪P.a l, w⟫_ℝ / P.σ l)
  have h1 : ∀ t : ℝ, P.slack (z + t • w) = P.slack z + t • x := fun t => by
    funext l
    simp only [slack, x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inner_add_right,
      inner_smul_right]
    ring
  have h2 := (hasDerivAt_line (hμ.diff (P.slack z)) x).const_sub 1
  have h3 := hasDerivAt_line (viol_diff (P := P) hμ z) w
  have h4 : (fun t : ℝ => P.viol μ (z + t • w)) =
      fun t : ℝ => 1 - jointCdf μ (P.slack z + t • x) := funext fun t => by rw [viol, h1]
  rw [h4] at h3
  rw [h3.unique h2]
  have h5 : x = ∑ l, x l • (Pi.single l (1 : ℝ) : L → ℝ) := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h5]
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  simp only [x]
  ring

/-- At a decision with violation `ε` the function `hfun` vanishes, and its gradient is `∇V / (1 - ε)`. -/
lemma fderiv_hfun (hμ : NiceLaw μ) {z₀ : V n} (hV : P.viol μ z₀ = ε) (w : V n) :
    P.hfun μ ε z₀ = 0 ∧
      fderiv ℝ (P.hfun μ ε) z₀ w = (1 - ε)⁻¹ * ⟪gradient (P.viol μ) z₀, w⟫_ℝ := by
  have hG : jointCdf μ (P.slack z₀) = 1 - ε := by simp only [viol] at hV; linarith
  refine ⟨by rw [hfun, hG, sub_self], ?_⟩
  have h1 : P.hfun μ ε = fun z => Real.log (1 - ε) - Real.log (1 - P.viol μ z) := by
    funext z; simp [hfun, viol]
  have h2 := (viol_diff (P := P) hμ z₀).hasFDerivAt
  have hne : 1 - P.viol μ z₀ ≠ 0 := by rw [hV, ← hG]; exact (hμ.pos _).ne'
  have h3 := ((h2.const_sub 1).log hne).const_sub (Real.log (1 - ε))
  rw [h1, h3.fderiv, hV, inner_gradient_left]
  simp

/-- Decisions that meet the target lie in the half-space of the gradient. -/
lemma inner_viol_nonpos (hμ : NiceLaw μ) (hε : ε < 1) {z₀ z : V n} (hV : P.viol μ z₀ = ε)
    (hz : z ∈ P.Target μ ε) : ⟪gradient (P.viol μ) z₀, z - z₀⟫_ℝ ≤ 0 := by
  have h1 := convex_tangent (P.hfun_convex (ε := ε) hμ) (P.hfun_diff hμ z₀) z
  obtain ⟨h2, h3⟩ := fderiv_hfun hμ hV (z - z₀)
  rw [P.target_eq hμ hε] at hz
  have hz : P.hfun μ ε z ≤ 0 := hz
  rw [h2, h3] at h1
  by_contra hn
  linarith [mul_pos (inv_pos.2 (sub_pos.2 hε)) (not_le.1 hn)]

/-- **Proposition 30(a) (`prop:k1`).** `z₀ ∈ Z` has joint violation `ε`, and the normals of the certain
constraints that are tight at `z₀` are linearly independent. For every cost `c`, `z₀` is cheapest among
the decisions of `Z` with violation at most `ε` if and only if `-c` lies in the cone of `∇V(z₀)` and of
these normals. -/
theorem k1_cone [Fintype J] (hμ : NiceLaw μ) (hε : ε < 1)
    (hS : ∃ zS, P.InZ zS ∧ 1 - ε < jointCdf μ (P.slack zS)) {z₀ : V n} (hZ : P.InZ z₀)
    (hV : P.viol μ z₀ = ε)
    (hind : LinearIndependent ℝ fun j : P.tightCertain z₀ => P.d j) (c : V n) :
    (∀ z, P.InZ z → z ∈ P.Target μ ε → ⟪c, z₀⟫_ℝ ≤ ⟪c, z⟫_ℝ) ↔
      ∃ κ : ℝ, 0 ≤ κ ∧ ∃ η : P.tightCertain z₀ → ℝ, (∀ j, 0 ≤ η j) ∧
        -c = κ • gradient (P.viol μ) z₀ + ∑ᶠ j, η j • P.d j := by
  classical
  have : Fintype (P.tightCertain z₀) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype]
  constructor
  · intro hopt
    obtain ⟨zS, hZS, hlt⟩ := hS
    have hSneg : P.hfun μ ε zS < 0 := by
      have := Real.log_lt_log (by linarith) hlt
      simp only [hfun]; linarith
    let S : Set (ℝ × ℝ) := {p | ∃ z, P.InZ z ∧ ⟪c, z - z₀⟫_ℝ ≤ p.1 ∧ P.hfun μ ε z ≤ p.2}
    have hS : Convex ℝ S := by
      rintro p ⟨x, hx, hx1, hx2⟩ p' ⟨y, hy, hy1, hy2⟩ α β hα hβ hab
      refine ⟨α • x + β • y, fun j => ?_, ?_, ?_⟩
      · have g1 := mul_le_mul_of_nonneg_left (hx j) hα
        have g2 := mul_le_mul_of_nonneg_left (hy j) hβ
        have : P.δ j = α * P.δ j + β * P.δ j := by rw [← add_mul, hab, one_mul]
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        linarith
      · have h1 : α • x + β • y - z₀ = α • (x - z₀) + β • (y - z₀) := by
          rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
        rw [h1, inner_add_right, inner_smul_right, inner_smul_right]
        exact add_le_add (mul_le_mul_of_nonneg_left hx1 hα) (mul_le_mul_of_nonneg_left hy1 hβ)
      · exact ((P.hfun_convex hμ).2 (Set.mem_univ x) (Set.mem_univ y) hα hβ hab).trans
          (add_le_add (mul_le_mul_of_nonneg_left hx2 hα) (mul_le_mul_of_nonneg_left hy2 hβ))
    obtain ⟨κ, hκ, hall⟩ := Mult.one_multiplier hS (by
      rintro p ⟨z, hz, h1, h2⟩ hneg
      have h3 := hopt z hz (by rw [P.target_eq hμ hε]; exact (h2.trans hneg.le))
      rw [inner_sub_right] at h1
      linarith) (p₀ := (⟪c, zS - z₀⟫_ℝ, P.hfun μ ε zS)) ⟨zS, hZS, le_rfl, le_rfl⟩ hSneg
    refine ⟨κ * (1 - ε)⁻¹, mul_nonneg hκ (inv_pos.2 (sub_pos.2 hε)).le, ?_⟩
    obtain ⟨η, h1, h2⟩ := mem_cone_of_indep hind
      (u := -c - (κ * (1 - ε)⁻¹) • gradient (P.viol μ) z₀) fun w hw => by
      have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, P.InZ (z₀ + t • w) :=
        eventually_feas hZ fun j hj => hw ⟨j, hj⟩
      have hder := (hasDerivAt_line (P.hfun_diff (ε := ε) hμ z₀) w).tendsto_slope_zero_right
      have h3 : 0 ≤ ⟪c, w⟫_ℝ + κ * fderiv ℝ (P.hfun μ ε) z₀ w := by
        refine ge_of_tendsto ((hder.const_mul κ).const_add ⟪c, w⟫_ℝ) ?_
        filter_upwards [e1, self_mem_nhdsWithin] with t h1 h2
        have h2 : 0 < t := h2
        have h4 := hall (⟪c, z₀ + t • w - z₀⟫_ℝ, P.hfun μ ε (z₀ + t • w)) ⟨_, h1, le_rfl, le_rfl⟩
        simp only [add_sub_cancel_left, inner_smul_right] at h4
        simp only [zero_add, zero_smul, add_zero, (fderiv_hfun hμ hV w).1, sub_zero, smul_eq_mul]
        have h5 := mul_nonneg (inv_pos.2 h2).le h4
        have h6 : t⁻¹ * (t * ⟪c, w⟫_ℝ + κ * P.hfun μ ε (z₀ + t • w)) =
            ⟪c, w⟫_ℝ + κ * (t⁻¹ * P.hfun μ ε (z₀ + t • w)) := by
          have := h2.ne'
          field_simp
        rwa [h6] at h5
      rw [(fderiv_hfun hμ hV w).2] at h3
      rw [inner_sub_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      linarith
    exact ⟨η, h1, by rw [← h2]; abel⟩
  · rintro ⟨κ, hκ, η, hη, heq⟩ z hz hzt
    have h1 := inner_viol_nonpos hμ hε hV hzt
    have h2 : ⟪-c, z - z₀⟫_ℝ ≤ 0 := by
      rw [heq, inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
      refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ h1) (Finset.sum_nonpos fun j _ => ?_)
      rw [inner_smul_left, RCLike.conj_to_real]
      refine mul_nonpos_of_nonneg_of_nonpos (hη j) ?_
      have h3 : ⟪P.d j, z₀⟫_ℝ = P.δ j := j.2
      rw [inner_sub_right, h3]; linarith [hz j]
    rw [inner_neg_left, inner_sub_right] at h2
    linarith

end Prob
end SL

#print axioms SL.Prob.gradient_viol
#print axioms SL.Prob.k1_cone
