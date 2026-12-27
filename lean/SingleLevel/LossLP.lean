import SingleLevel.LossBest
import SingleLevel.Theorem2Prob

/-! The optimal value `C(s)` of the linear program `LP(c, s)` of Section 2 satisfies what Theorem 10
asks of `C`, dual solutions give prices, and Theorem 10(d) for this program. Then Corollary 11
(`cor:entropy`) and the interval for constraints with slack (text after Theorem 10). -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Prob
variable {n : ℕ} {J L : Type*} (P : Prob n J L)

/-- The optimal value `C(s)` of `LP(c, s)`, `+∞` if it is infeasible. -/
noncomputable def cost (c : V n) (s : L → ℝ) : EReal :=
  ⨅ z ∈ {z | Feas P.row (P.rhs s) z}, ((⟪c, z⟫_ℝ : ℝ) : EReal)

variable {P} {c : V n}

lemma cost_eq {s : L → ℝ} {z : V n} (h : P.Robust s c z) :
    P.cost c s = ((⟪c, z⟫_ℝ : ℝ) : EReal) :=
  le_antisymm (iInf₂_le z h.1) (le_iInf₂ fun z' hz' => EReal.coe_le_coe_iff.2 (h.2 z' hz'))

/-- `C` does not decrease in the protections. -/
lemma cost_mono : Monotone (P.cost c) := fun _ _ h =>
  le_iInf₂ fun z hz => iInf₂_le z
    (P.feas_iff.2 ⟨(P.feas_iff.1 hz).1, fun l => (h l).trans ((P.feas_iff.1 hz).2 l)⟩)

/-- `C` is a convex function of the protections. -/
lemma convex_epi : Convex ℝ {p : (L → ℝ) × ℝ | P.cost c p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨s, r⟩ h1 ⟨s', r'⟩ h2 α β hα hβ hab
  change P.cost c (α • s + β • s') ≤ ((α * r + β * r' : ℝ) : EReal)
  have h1 : P.cost c s ≤ (r : EReal) := h1
  have h2 : P.cost c s' ≤ (r' : EReal) := h2
  refine EReal.le_of_forall_lt_iff_le.1 fun x hx => ?_
  have hx : α * r + β * r' < x := EReal.coe_lt_coe_iff.1 hx
  set e := x - (α * r + β * r') with he
  have he0 : 0 < e := by linarith
  have key : ∀ (s : L → ℝ) (r : ℝ), P.cost c s ≤ (r : EReal) → ∃ z, Feas P.row (P.rhs s) z ∧
      ((⟪c, z⟫_ℝ : ℝ) : EReal) < ((r + e : ℝ) : EReal) := fun s r h => by
    have h := h.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r he0))
    simpa only [cost, iInf_lt_iff, Set.mem_ofPred_eq, exists_prop] using h
  obtain ⟨z, hz, hzr⟩ := key s r h1
  obtain ⟨z', hz', hzr'⟩ := key s' r' h2
  have hf : Feas P.row (P.rhs (α • s + β • s')) (α • z + β • z') := by
    refine P.feas_iff.2 ⟨fun j => ?_, fun l => ?_⟩
    · have g1 := mul_le_mul_of_nonneg_left ((P.feas_iff.1 hz).1 j) hα
      have g2 := mul_le_mul_of_nonneg_left ((P.feas_iff.1 hz').1 j) hβ
      have : P.δ j = α * P.δ j + β * P.δ j := by rw [← add_mul, hab, one_mul]
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linarith
    · rw [P.slack_comb _ _ hab]
      exact add_le_add (mul_le_mul_of_nonneg_left ((P.feas_iff.1 hz).2 l) hα)
        (mul_le_mul_of_nonneg_left ((P.feas_iff.1 hz').2 l) hβ)
  refine (iInf₂_le _ hf).trans (EReal.coe_le_coe_iff.2 ?_)
  have g1 := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.1 hzr).le hα
  have g2 := mul_le_mul_of_nonneg_left (EReal.coe_lt_coe_iff.1 hzr').le hβ
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have : e = α * e + β * e := by rw [← add_mul, hab, one_mul]
  linarith

/-- A robust decision also solves the program for its own slack vector. So `C(s₀) = C(ρ 1)`. -/
lemma robust_slack {s : L → ℝ} {z₀ : V n} (h : P.Robust s c z₀) :
    P.Robust (P.slack z₀) c z₀ ∧ P.cost c (P.slack z₀) = P.cost c s := by
  have h1 : P.Robust (P.slack z₀) c z₀ :=
    ⟨P.feas_iff.2 ⟨(P.feas_iff.1 h.1).1, fun _ => le_rfl⟩, fun z' hz' => h.2 z' (P.feas_iff.2
      ⟨(P.feas_iff.1 hz').1, fun l => ((P.feas_iff.1 h.1).2 l).trans ((P.feas_iff.1 hz').2 l)⟩)⟩
  exact ⟨h1, by rw [cost_eq h1, cost_eq h]⟩

/-- `(y, η)` is an optimal dual solution of `LP(c, s)`: dual feasible, with the value of the primal. -/
structure DualOpt [Fintype J] [Fintype L] (P : Prob n J L) (c z₀ : V n) (s y : L → ℝ)
    (η : J → ℝ) : Prop where
  y_nn : ∀ l, 0 ≤ y l
  η_nn : ∀ j, 0 ≤ η j
  eq : -c = ∑ l, y l • P.a l + ∑ j, η j • P.d j
  value : ⟪c, z₀⟫_ℝ = -(∑ l, y l * (P.b l - s l * P.σ l) + ∑ j, η j * P.δ j)

/-- **Dual solutions give prices** (text after `eq:subgrad`). If `y` is an optimal dual solution of
`LP(c, ρ 1)`, then `g_l = y_l σ_l` is a vector of prices at `s₀`, and it is zero on constraints with
slack. -/
theorem DualOpt.isPrice [Fintype J] [Fintype L] {z₀ : V n} {s y : L → ℝ} {η : J → ℝ}
    (hz : P.Robust s c z₀) (h : DualOpt P c z₀ s y η) :
    Loss.IsPrice (P.cost c) (P.slack z₀) (fun l => y l * P.σ l) ∧
      ∀ l, s l < P.slack z₀ l → y l * P.σ l = 0 := by
  have hc : ∀ z : V n, ⟪c, z⟫_ℝ = -(∑ l, y l * ⟪P.a l, z⟫_ℝ + ∑ j, η j * ⟪P.d j, z⟫_ℝ) :=
    fun z => by
    have h1 : ⟪c, z⟫_ℝ = -⟪-c, z⟫_ℝ := by rw [inner_neg_left, neg_neg]
    rw [h1, h.eq, inner_add_left, sum_inner, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
  have hsl : ∀ (z : V n) l, ⟪P.a l, z⟫_ℝ = P.b l - P.slack z l * P.σ l := fun z l => by
    rw [slack, div_mul_cancel₀ _ (P.σ_pos l).ne']; ring
  have hd : ∀ z, P.InZ z → ∑ j, η j * ⟪P.d j, z⟫_ℝ ≤ ∑ j, η j * P.δ j := fun z hz =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (h.η_nn j)
  have hf := P.feas_iff.1 hz.1
  -- complementary slackness
  have hcs : ∑ l, y l * (P.σ l * (P.slack z₀ l - s l)) = 0 := by
    have h1 : ∀ l ∈ univ, 0 ≤ y l * (P.σ l * (P.slack z₀ l - s l)) := fun l _ =>
      mul_nonneg (h.y_nn l) (mul_nonneg (P.σ_pos l).le (sub_nonneg.2 (hf.2 l)))
    refine le_antisymm ?_ (Finset.sum_nonneg h1)
    have h2 := h.value
    rw [hc z₀] at h2
    have h3 : ∑ l, y l * (P.σ l * (P.slack z₀ l - s l)) =
        ∑ l, y l * (P.b l - s l * P.σ l) - ∑ l, y l * ⟪P.a l, z₀⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hsl]; ring
    linarith [hd z₀ hf.1]
  refine ⟨⟨fun l => mul_nonneg (h.y_nn l) (P.σ_pos l).le, fun s' => ?_⟩, fun l hl => ?_⟩
  · rw [cost_eq (robust_slack hz).1, ← EReal.coe_add]
    refine le_iInf₂ fun z hz' => EReal.coe_le_coe_iff.2 ?_
    have hf' := P.feas_iff.1 hz'
    have h4 : ∑ l, y l * P.σ l * (s' l - P.slack z₀ l) ≤
        ∑ l, y l * (P.b l - s l * P.σ l) - ∑ l, y l * ⟪P.a l, z⟫_ℝ := by
      rw [← Finset.sum_sub_distrib, ← sub_nonneg, ← Finset.sum_sub_distrib]
      have : ∑ l, (y l * (P.b l - s l * P.σ l) - y l * ⟪P.a l, z⟫_ℝ -
          y l * P.σ l * (s' l - P.slack z₀ l)) =
          ∑ l, y l * (P.σ l * (P.slack z₀ l - s l)) + ∑ l, y l * P.σ l * (P.slack z l - s' l) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by rw [hsl]; ring
      rw [this, hcs, zero_add]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (mul_nonneg (h.y_nn l) (P.σ_pos l).le)
        (sub_nonneg.2 (hf'.2 l))
    rw [h.value, hc z]
    linarith [hd z hf'.1]
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (h.y_nn l)
      (mul_nonneg (P.σ_pos l).le (sub_nonneg.2 (hf.2 l)))).1 hcs l (mem_univ l)
    have h2 := mul_pos (P.σ_pos l) (sub_pos.2 hl)
    rcases mul_eq_zero.1 h1 with h3 | h3
    · rw [h3, zero_mul]
    · exact absurd h3 h2.ne'

/-- **Theorem 10(d) for the linear program**, nothing assumed about `C` except that it is finite near
`s₀`, as in the paper. -/
theorem one_size_best_lp [Fintype L] [Nonempty L] {T : L → ℝ → ℝ} {ρ : ℝ} {z₀ : V n}
    (hz : P.Robust (fun _ => ρ) c z₀) (h : Loss.Tails T (P.slack z₀)) {I : L → Set ℝ}
    (hfin : ∀ᶠ s in 𝓝 (P.slack z₀), P.cost c s ≠ ⊤ ∧ P.cost c s ≠ ⊥)
    (hint : ∀ l, P.slack z₀ l ∈ interior (I l)) (hconv : ∀ l, ConvexOn ℝ (I l) (T l)) :
    (∀ s : L → ℝ, (∀ l, s l ∈ I l) → Loss.R T s ≤ Loss.R T (P.slack z₀) →
      P.cost c (fun _ => ρ) ≤ P.cost c s) ↔
      ∃ g, Loss.IsPrice (P.cost c) (P.slack z₀) g ∧
        (g = 0 ∨ Loss.q T (P.slack z₀) g = Loss.risk T (P.slack z₀)) := by
  rw [← (robust_slack hz).2]
  exact Loss.one_size_best_iff_price h convex_epi (cost_eq (robust_slack hz).1) hfin hint hconv

end Prob
end SL

#print axioms SL.Prob.DualOpt.isPrice
#print axioms SL.Prob.one_size_best_lp
