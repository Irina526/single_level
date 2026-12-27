import SingleLevel.TargetsTest
import SingleLevel.MultiplyReduction

/-! Appendix `app:targets`, the remarks after Theorem `thm:test` on the convex case of part (b), and a
counterexample to one sentence there. -/

open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace SL.Targets

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- If `Z(x)`, the goal and the risk are convex, the convex case of Theorem `thm:test`(b) holds for
every `κ ≥ 0`. -/
theorem convex_case {Z : Set E} {h V : E → ℝ} (hh : ConvexOn ℝ Z h) (hV : ConvexOn ℝ Z V) (vbar : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) : ConvexOn ℝ {z | z ∈ Z ∧ V z ≤ vbar} fun z => h z + κ * V z :=
  (hh.add (hV.smul hκ)).subset (fun _ hz => hz.1) (hV.convex_le vbar)

/-- **The excess is convex** if the constraints are convex in the decision for every scenario. -/
theorem excess_convex {U L : Type*} [MeasurableSpace U] [Fintype L] [Nonempty L] {ν : Measure U}
    {Z : Set E} {ψ : L → E → U → ℝ} {α : ℝ} (hZ : Convex ℝ Z)
    (hψ : ∀ l u, ConvexOn ℝ Z fun z => ψ l z u)
    (hi : ∀ z ∈ Z, Integrable
      (fun u => max (Finset.univ.sup' Finset.univ_nonempty (fun l => ψ l z u) - α) 0) ν) :
    ConvexOn ℝ Z fun z => ∫ u, max (Finset.univ.sup' Finset.univ_nonempty (fun l => ψ l z u) - α) 0 ∂ν := by
  refine ⟨hZ, fun x hx y hy a b ha hb hab => ?_⟩
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b)]
  refine integral_mono (hi _ (hZ hx hy ha hb hab))
    (((hi x hx).const_mul a).add ((hi y hy).const_mul b)) fun u => ?_
  simp only
  set X := Finset.univ.sup' Finset.univ_nonempty (fun l => ψ l x u)
  set Y := Finset.univ.sup' Finset.univ_nonempty (fun l => ψ l y u)
  have h1 : Finset.univ.sup' Finset.univ_nonempty (fun l => ψ l (a • x + b • y) u) ≤ a * X + b * Y := by
    refine Finset.sup'_le _ _ fun l _ => ((hψ l u).2 hx hy ha hb hab).trans ?_
    have h2 : ψ l x u ≤ X := Finset.le_sup' (fun l => ψ l x u) (Finset.mem_univ l)
    have h3 : ψ l y u ≤ Y := Finset.le_sup' (fun l => ψ l y u) (Finset.mem_univ l)
    simp only [smul_eq_mul]
    gcongr
  have h2 : a * (X - α) ≤ a * max (X - α) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h3 : b * (Y - α) ≤ b * max (Y - α) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  have h4 : 0 ≤ a * max (X - α) 0 := mul_nonneg ha (le_max_right _ _)
  have h5 : 0 ≤ b * max (Y - α) 0 := mul_nonneg hb (le_max_right _ _)
  have h6 : α = a * α + b * α := by rw [← add_mul, hab, one_mul]
  refine max_le ?_ (by linarith)
  nlinarith

/-- **The total risk with errors on the right-hand side, corrected.** `s_l` is the slack of constraint
`l`, an affine function of the decision, and `I_l` is an interval that contains the slacks that occur
in `Z̄`. If each tail is convex on `I_l`, then `Z̄` is convex and the total risk is convex on it. -/
theorem total_convex {L : Type*} [Fintype L] {Z : Set E} (hZ : Convex ℝ Z) {s : L → E →ᵃ[ℝ] ℝ}
    {T : L → ℝ → ℝ} {I : L → Set ℝ} (hT : ∀ l, ConvexOn ℝ (I l) (T l)) {vbar : ℝ}
    (hm : ∀ z ∈ Z, ∑ l, T l (s l z) ≤ vbar → ∀ l, s l z ∈ I l) :
    ConvexOn ℝ {z | z ∈ Z ∧ ∑ l, T l (s l z) ≤ vbar} fun z => ∑ l, T l (s l z) := by
  have key : ∀ x ∈ {z | z ∈ Z ∧ ∑ l, T l (s l z) ≤ vbar}, ∀ y ∈ {z | z ∈ Z ∧ ∑ l, T l (s l z) ≤ vbar},
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∑ l, T l (s l (a • x + b • y)) ≤ a * ∑ l, T l (s l x) + b * ∑ l, T l (s l y) := by
    intro x hx y hy a b ha hb hab
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Convex.combo_affine_apply hab]
    exact (hT l).2 (hm x hx.1 hx.2 l) (hm y hy.1 hy.2 l) ha hb hab
  refine ⟨fun x hx y hy a b ha hb hab => ⟨hZ hx.1 hy.1 ha hb hab, ?_⟩, key⟩
  refine (key x hx y hy a b ha hb hab).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hx.2 ha
  have h2 := mul_le_mul_of_nonneg_left hy.2 hb
  have h3 : a * vbar + b * vbar = vbar := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Normal errors with a cap on the total risk of at most `1/2`.** -/
theorem total_convex_normal {L : Type*} [Fintype L] {Z : Set E} (hZ : Convex ℝ Z)
    {s : L → E →ᵃ[ℝ] ℝ} {vbar : ℝ} (hv : vbar ≤ 1 / 2) :
    ConvexOn ℝ {z | z ∈ Z ∧ ∑ l, Mult.normalTail (s l z) ≤ vbar}
      fun z => ∑ l, Mult.normalTail (s l z) := by
  refine total_convex (T := fun _ => Mult.normalTail) (I := fun _ => Ici 0) hZ
    (fun _ => Mult.normalTail_convexOn) fun z _ hz l => ?_
  by_contra hcon
  rw [mem_Ici, not_le] at hcon
  have hanti : StrictAnti Mult.normalTail := strictAnti_of_deriv_neg fun x => by
    rw [(Mult.normalTail_hasDeriv x).deriv]; exact neg_neg_of_pos (phi_pos x)
  have h1 := hanti hcon
  rw [Mult.ellTail_normal.half] at h1
  have h2 : Mult.normalTail (s l z) ≤ ∑ l, Mult.normalTail (s l z) :=
    Finset.single_le_sum (f := fun l => Mult.normalTail (s l z))
      (fun l _ => (Mult.normalTail_pos _).le) (Finset.mem_univ l)
  linarith

end

/-! ### The counterexample -/

/-- The tail of the law that is uniform on `[-1, 0]` with probability `0.7` and uniform on `[10, 11]`
with probability `0.3`. -/
noncomputable def biT (s : ℝ) : ℝ := 0.7 * min 1 (max 0 (-s)) + 0.3 * min 1 (max 0 (11 - s))

lemma biT_props : Continuous biT ∧ Antitone biT ∧ (∀ s ≤ -1, biT s = 1) ∧ ∀ s, 11 ≤ s → biT s = 0 := by
  refine ⟨by unfold biT; fun_prop, fun s t h => ?_, fun s h => ?_, fun s h => ?_⟩
  · unfold biT
    gcongr
  · rw [biT, max_eq_right (by linarith : (0 : ℝ) ≤ -s), max_eq_right (by linarith : (0 : ℝ) ≤ 11 - s),
      min_eq_left (by linarith), min_eq_left (by linarith)]
    norm_num
  · rw [biT, max_eq_left (by linarith : -s ≤ 0), max_eq_left (by linarith : 11 - s ≤ 0)]
    norm_num

/-- `biT` is convex near every point except `-1` and `10`. -/
lemma biT_locally_convex {s : ℝ} (h1 : s ≠ -1) (h2 : s ≠ 10) :
    ∃ r > 0, ConvexOn ℝ (Metric.ball s r) biT := by
  have c1 : ConvexOn ℝ univ fun s : ℝ => max 0 (-s) :=
    (convexOn_const 0 convex_univ).sup (concaveOn_id convex_univ).neg
  have c2 : ConvexOn ℝ univ fun s : ℝ => max 0 (11 - s) :=
    (convexOn_const 0 convex_univ).sup
      ((convexOn_const (11 : ℝ) convex_univ).sub (concaveOn_id convex_univ))
  -- each of the two terms is convex near `s`
  have k1 : ∃ r > 0, ConvexOn ℝ (Metric.ball s r) fun s => min 1 (max 0 (-s)) := by
    refine ⟨|s + 1|, abs_pos.2 fun h => h1 (by linarith), ?_⟩
    rcases lt_or_gt_of_ne h1 with h | h
    · refine (convexOn_const (1 : ℝ) (convex_ball _ _)).congr fun x hx => ?_
      rw [Real.ball_eq_Ioo, abs_of_neg (by linarith : s + 1 < 0)] at hx
      exact (min_eq_left (le_max_of_le_right (by linarith [hx.2]))).symm
    · refine (c1.subset (subset_univ _) (convex_ball _ _)).congr fun x hx => ?_
      rw [Real.ball_eq_Ioo, abs_of_pos (by linarith : 0 < s + 1)] at hx
      exact (min_eq_right (max_le zero_le_one (by linarith [hx.1]))).symm
  have k2 : ∃ r > 0, ConvexOn ℝ (Metric.ball s r) fun s => min 1 (max 0 (11 - s)) := by
    refine ⟨|s - 10|, abs_pos.2 fun h => h2 (by linarith), ?_⟩
    rcases lt_or_gt_of_ne h2 with h | h
    · refine (convexOn_const (1 : ℝ) (convex_ball _ _)).congr fun x hx => ?_
      rw [Real.ball_eq_Ioo, abs_of_neg (by linarith : s - 10 < 0)] at hx
      exact (min_eq_left (le_max_of_le_right (by linarith [hx.2]))).symm
    · refine (c2.subset (subset_univ _) (convex_ball _ _)).congr fun x hx => ?_
      rw [Real.ball_eq_Ioo, abs_of_pos (by linarith : 0 < s - 10)] at hx
      exact (min_eq_right (max_le zero_le_one (by linarith [hx.1]))).symm
  obtain ⟨r1, hr1, k1⟩ := k1
  obtain ⟨r2, hr2, k2⟩ := k2
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  have e1 := (k1.subset (Metric.ball_subset_ball (min_le_left r1 r2)) (convex_ball _ _)).smul
    (show (0 : ℝ) ≤ 0.7 by norm_num)
  have e2 := (k2.subset (Metric.ball_subset_ball (min_le_right r1 r2)) (convex_ball _ _)).smul
    (show (0 : ℝ) ≤ 0.3 by norm_num)
  exact e1.add e2

/-- **Counterexample to "It holds for the total risk with errors on the right-hand side and a tail that
is convex at every slack that occurs in `Z̄(x)`".** One decision `z ∈ ℝ`, the constraints
`ξ₁ ≤ z` and `ξ₂ ≤ 15 - z`, the tail `biT` and the cap `0.4`. The tail is convex near every slack that
occurs in `Z̄`, but `Z̄` is not convex. It contains `3` and `12` but not `7.5`. -/
theorem convex_case_counterexample :
    (∀ z, biT z + biT (15 - z) ≤ 0.4 → (∃ r > 0, ConvexOn ℝ (Metric.ball z r) biT) ∧
      ∃ r > 0, ConvexOn ℝ (Metric.ball (15 - z) r) biT) ∧
    ¬ Convex ℝ {z | biT z + biT (15 - z) ≤ 0.4} := by
  have v1 : biT (-1) = 1 := biT_props.2.2.1 _ le_rfl
  have v2 : biT 10 = 0.3 := by norm_num [biT]
  have v3 : biT 5 = 0.3 := by norm_num [biT]
  have v4 : biT 16 = 0 := biT_props.2.2.2 _ (by norm_num)
  constructor
  · intro z hz
    refine ⟨biT_locally_convex ?_ ?_, biT_locally_convex ?_ ?_⟩
    · rintro rfl
      rw [v1, show (15 : ℝ) - -1 = 16 by norm_num, v4] at hz; norm_num at hz
    · rintro rfl
      rw [v2, show (15 : ℝ) - 10 = 5 by norm_num, v3] at hz; norm_num at hz
    · intro h
      rw [h, v1, show z = 16 by linarith, v4] at hz; norm_num at hz
    · intro h
      rw [h, v2, show z = 5 by linarith, v3] at hz; norm_num at hz
  · intro hc
    have h3 : (3 : ℝ) ∈ {z | biT z + biT (15 - z) ≤ 0.4} := by
      change biT 3 + biT (15 - 3) ≤ 0.4; norm_num [biT]
    have h12 : (12 : ℝ) ∈ {z | biT z + biT (15 - z) ≤ 0.4} := by
      change biT 12 + biT (15 - 12) ≤ 0.4; norm_num [biT]
    have h : (1 / 2 : ℝ) • (3 : ℝ) + (1 / 2 : ℝ) • (12 : ℝ) ∈ {z | biT z + biT (15 - z) ≤ 0.4} :=
      hc h3 h12 (by norm_num) (by norm_num) (by norm_num)
    have h : biT ((1 / 2 : ℝ) • (3 : ℝ) + (1 / 2 : ℝ) • (12 : ℝ)) +
      biT (15 - ((1 / 2 : ℝ) • (3 : ℝ) + (1 / 2 : ℝ) • (12 : ℝ))) ≤ 0.4 := h
    norm_num [biT] at h

/-- **In the same example a passed test does not prove optimality.** The goal is `h(z) = z` and the
target is `0.33`. The decision `z₀ = 10.9` has risk `0.33`, and `h' + κ V' = 0` at `z₀` for `κ = 10/3`.
But `z = 0` has the lower risk `0.3` and the lower goal `0`. Both risks are below the cap `0.4`. -/
theorem passed_test_not_optimal :
    HasDerivAt (fun z => biT z + biT (15 - z)) (-0.3) 10.9 ∧ (1 : ℝ) + 10 / 3 * (-0.3) = 0 ∧
      biT 10.9 + biT (15 - 10.9) = 0.33 ∧ biT 0 + biT (15 - 0) = 0.3 := by
  refine ⟨?_, by norm_num, by norm_num [biT], by norm_num [biT]⟩
  have h1 : (fun z => biT z + biT (15 - z)) =ᶠ[𝓝 10.9] fun z => 0.3 * (11 - z) + 0.3 := by
    filter_upwards [Ioo_mem_nhds (show (10 : ℝ) < 10.9 by norm_num) (show (10.9 : ℝ) < 11 by norm_num)]
      with z hz
    simp only [biT]
    rw [max_eq_left (by linarith [hz.1] : -z ≤ 0), max_eq_right (by linarith [hz.2] : 0 ≤ 11 - z),
      max_eq_left (by linarith [hz.2] : -(15 - z) ≤ 0),
      max_eq_right (by linarith [hz.1] : 0 ≤ 11 - (15 - z)), min_eq_right (zero_le_one (α := ℝ)),
      min_eq_right (by linarith [hz.1] : 11 - z ≤ 1), min_eq_left (by linarith [hz.1])]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ h1
  have h2 := (((hasDerivAt_id (10.9 : ℝ)).const_sub 11).const_mul 0.3).add_const (0.3 : ℝ)
  refine h2.congr_deriv (by norm_num)

end SL.Targets

#print axioms SL.Targets.passed_test_not_optimal
#print axioms SL.Targets.convex_case
#print axioms SL.Targets.excess_convex
#print axioms SL.Targets.total_convex
#print axioms SL.Targets.total_convex_normal
#print axioms SL.Targets.convex_case_counterexample
