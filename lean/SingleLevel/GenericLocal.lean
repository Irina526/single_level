import SingleLevel.GenericA

/-! Local facts about the total risk near a decision, used for Corollary 20 (`cor:generic`). -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

lemma NiceTail.anti {T : ℝ → ℝ} (h : NiceTail T) : StrictAnti T := strictAnti_of_deriv_neg h.deriv_neg

lemma NiceTail.diff {T : ℝ → ℝ} (h : NiceTail T) : Differentiable ℝ T :=
  h.smooth.differentiable (by norm_num)

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The decisions at which every uncertain constraint has positive spread or strict slack. The total
risk is continuous there. -/
def Calm (b : L → ℝ) (z : V n) : Prop := ∀ l, 0 < P.spread l z ∨ ⟪P.a l, z⟫_ℝ < b l

lemma rowRisk_nonneg {T : ℝ → ℝ} (hT : NiceTail T) (b : L → ℝ) (l : L) (z : V n) :
    0 ≤ P.rowRisk T b l z := by
  unfold rowRisk
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact hT.nonneg _

lemma rowRisk_of_zero {T : ℝ → ℝ} {b : L → ℝ} {l : L} {z : V n} (h : P.spread l z = 0)
    (h' : ⟪P.a l, z⟫_ℝ ≤ b l) : P.rowRisk T b l z = 0 := by
  rw [rowRisk, ite_eq_left h, ite_eq_left h']

/-- Chebyshev's inequality for a constraint with positive mean slack. -/
lemma rowRisk_le {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {l : L} {z : V n}
    (h : ⟪P.a l, z⟫_ℝ < b l) :
    P.rowRisk T b l z ≤ P.spread l z ^ 2 / (b l - ⟪P.a l, z⟫_ℝ) ^ 2 := by
  have hpos : 0 < b l - ⟪P.a l, z⟫_ℝ := sub_pos.2 h
  by_cases h0 : P.spread l z = 0
  · rw [P.rowRisk_of_zero h0 h.le]; positivity
  · have hσ : 0 < P.spread l z := lt_of_le_of_ne (P.spread_nonneg l z) (Ne.symm h0)
    rw [P.rowRisk_of_pos hσ]
    refine (hT.cheb _ (div_pos hpos hσ)).trans (le_of_eq ?_)
    field_simp

lemma continuousAt_rowRisk {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {l : L} {z : V n}
    (h : 0 < P.spread l z ∨ ⟪P.a l, z⟫_ℝ < b l) : ContinuousAt (P.rowRisk T b l) z := by
  by_cases hσ : 0 < P.spread l z
  · have h1 : ContinuousAt (fun z => T (P.slack b l z)) z := (P.hasFDerivAt_row hT.diff hσ).continuousAt
    refine h1.congr ?_
    filter_upwards [P.eventually_spread hσ] with y hy
    exact (P.rowRisk_of_pos hy).symm
  · have h0 : P.spread l z = 0 := le_antisymm (not_lt.1 hσ) (P.spread_nonneg l z)
    have hlt : ⟪P.a l, z⟫_ℝ < b l := h.resolve_left hσ
    unfold ContinuousAt
    rw [P.rowRisk_of_zero h0 hlt.le]
    have hc : Continuous fun y : V n => ⟪P.a l, y⟫_ℝ := by fun_prop
    have h1 : ContinuousAt (fun y => P.spread l y ^ 2 / (b l - ⟪P.a l, y⟫_ℝ) ^ 2) z :=
      ((P.continuous_spread l).continuousAt.pow 2).div₀
        ((continuousAt_const.sub hc.continuousAt).pow 2) (pow_ne_zero 2 (sub_pos.2 hlt).ne')
    have h2 : Tendsto (fun y => P.spread l y ^ 2 / (b l - ⟪P.a l, y⟫_ℝ) ^ 2) (𝓝 z) (𝓝 0) := by
      have := h1.tendsto
      rwa [h0, zero_pow two_ne_zero, zero_div] at this
    refine squeeze_zero' (Eventually.of_forall fun y => P.rowRisk_nonneg hT b l y) ?_ h2
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with y hy
    exact P.rowRisk_le hT hy

lemma continuousAt_risk [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z : V n}
    (h : P.Calm b z) : ContinuousAt (P.risk T b) z := by
  unfold risk
  exact tendsto_finsetSum _ fun l _ => P.continuousAt_rowRisk hT (h l)

lemma isOpen_calm [Finite L] (b : L → ℝ) : IsOpen {z | P.Calm b z} := by
  have : {z | P.Calm b z} = ⋂ l, ({z | 0 < P.spread l z} ∪ {z | ⟪P.a l, z⟫_ℝ < b l}) := by
    ext z; simp [Calm]
  rw [this]
  refine isOpen_iInter_of_finite fun l => IsOpen.union ?_ ?_
  · exact isOpen_lt continuous_const (P.continuous_spread l)
  · exact isOpen_lt (by fun_prop) continuous_const

lemma isOpen_low [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) (b : L → ℝ) (ε : ℝ) :
    IsOpen {z | P.Calm b z ∧ P.risk T b z < ε} := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨h1, h2⟩
  filter_upwards [(P.isOpen_calm b).mem_nhds h1,
    (P.continuousAt_risk hT h1).eventually (gt_mem_nhds h2)] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- A larger right-hand side lowers the risk. -/
lemma rowRisk_mono {T : ℝ → ℝ} (hT : NiceTail T) {b b' : L → ℝ} (h : ∀ l, b l ≤ b' l) (l : L)
    (z : V n) : P.rowRisk T b' l z ≤ P.rowRisk T b l z := by
  by_cases h0 : P.spread l z = 0
  · by_cases h1 : ⟪P.a l, z⟫_ℝ ≤ b l
    · rw [P.rowRisk_of_zero h0 h1, P.rowRisk_of_zero h0 (h1.trans (h l))]
    · unfold rowRisk
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right h1]
      split_ifs <;> norm_num
  · have hσ : 0 < P.spread l z := lt_of_le_of_ne (P.spread_nonneg l z) (Ne.symm h0)
    rw [P.rowRisk_of_pos hσ, P.rowRisk_of_pos hσ]
    refine hT.anti.antitone ?_
    unfold slack
    gcongr
    exact h l

/-- The uncertain constraints with positive spread at `z`. -/
noncomputable def act [Fintype L] (z : V n) : Finset L := by
  classical exact Finset.univ.filter fun l => 0 < P.spread l z

lemma mem_act [Fintype L] {z : V n} {l : L} : l ∈ P.act z ↔ 0 < P.spread l z := by
  classical simp [act]

lemma risk_eq_part [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {z : V n} (h : P.Calm b z) :
    P.risk T b z = P.partRisk (P.act z) T b z := by
  classical
  unfold risk partRisk
  rw [← Finset.sum_subset (Finset.subset_univ (P.act z))]
  · exact Finset.sum_congr rfl fun l hl => P.rowRisk_of_pos (P.mem_act.1 hl)
  · intro l _ hl
    rw [P.mem_act] at hl
    exact P.rowRisk_of_zero (le_antisymm (not_lt.1 hl) (P.spread_nonneg l z))
      ((h l).resolve_left hl).le

/-- **Constraints without uncertainty do no harm.** Along a line the constraints with spread zero at
`z` add at most a constant times the square of the step, also after the right-hand side grows. -/
lemma risk_le_part [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z : V n}
    (h : P.Calm b z) (p : V n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b' : L → ℝ, (∀ l, b l ≤ b' l) →
      P.risk T b' (z + t • p) ≤ P.partRisk (P.act z) T b' (z + t • p) + C * t ^ 2 := by
  classical
  let δ : L → ℝ := fun l => (b l - ⟪P.a l, z⟫_ℝ) / 2
  let C : ℝ := ∑ l ∈ (P.act z)ᶜ, P.spread l p ^ 2 / δ l ^ 2
  have hline : Tendsto (fun t : ℝ => z + t • p) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous (fun t : ℝ => z + t • p) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have e1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l ∈ P.act z → 0 < P.spread l (z + t • p) :=
    eventually_all.2 fun l => by
      by_cases hl : l ∈ P.act z
      · exact (hline.eventually (P.eventually_spread (P.mem_act.1 hl))).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hl
  have e2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l, l ∉ P.act z → ⟪P.a l, z + t • p⟫_ℝ < b l - δ l :=
    eventually_all.2 fun l => by
      by_cases hl : l ∈ P.act z
      · exact Eventually.of_forall fun t h => absurd hl h
      · have hlt := (h l).resolve_left (fun h => hl (P.mem_act.2 h))
        have hc : Continuous fun y : V n => ⟪P.a l, y⟫_ℝ := by fun_prop
        have h3 : ⟪P.a l, z⟫_ℝ < b l - δ l := by simp only [δ]; linarith
        exact (hline.eventually (hc.continuousAt.eventually (gt_mem_nhds h3))).mono
          fun t ht _ => ht
  refine ⟨C, Finset.sum_nonneg fun l _ => by positivity, ?_⟩
  filter_upwards [e1, e2] with t h1 h2 b' hb'
  unfold risk partRisk
  rw [← Finset.sum_add_sum_compl (P.act z)]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun l hl => P.rowRisk_of_pos (h1 l hl))) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl : l ∉ P.act z := Finset.mem_compl.1 hl
  have h3 := h2 l hl
  have hδ : 0 < δ l := by
    have := (h l).resolve_left (fun h => hl (P.mem_act.2 h))
    simp only [δ]; linarith
  have h4 : ⟪P.a l, z + t • p⟫_ℝ < b' l := by linarith [hb' l]
  have h0 : P.B l z = 0 := by
    have : ¬ 0 < ‖P.B l z‖ := fun h => hl (P.mem_act.2 h)
    simpa using this
  have hs : P.spread l (z + t • p) ^ 2 = P.spread l p ^ 2 * t ^ 2 := by
    unfold spread
    rw [map_add, h0, zero_add, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  refine (P.rowRisk_le hT h4).trans ?_
  rw [hs, div_mul_eq_mul_div]
  gcongr
  linarith [hb' l]

end Ell
end SL
