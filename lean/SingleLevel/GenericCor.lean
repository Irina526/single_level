import SingleLevel.GenericValue
import SingleLevel.Theorem2Main

/-! Corollary 20 (`cor:generic`), certain cost. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- Two uncertain constraints that are tight for a common size at a decision that the certain
constraints determine have right-hand sides on a fixed line. -/
lemma vertex_null [Fintype L] {S : Set J} (hS : Submodule.span ℝ (P.d '' S) = ⊤) {l k : L}
    (hlk : l ≠ k) :
    volume {b : L → ℝ | ∃ (z : V n) (ρ : ℝ), (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
      0 < P.spread l z ∧ 0 < P.spread k z ∧ P.Tight ρ b l z ∧ P.Tight ρ b k z} = 0 := by
  classical
  by_cases hne : ∃ z₁ : V n, (∀ j ∈ S, ⟪P.d j, z₁⟫_ℝ = P.δ j) ∧ 0 < P.spread l z₁ ∧
      0 < P.spread k z₁
  swap
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro b ⟨z, ρ, h1, h2, h3, _⟩
    exact hne ⟨z, h1, h2, h3⟩
  obtain ⟨z₁, hz₁, hl, hk⟩ := hne
  refine measure_mono_null (t := {b : L → ℝ | P.spread k z₁ * (b l - ⟪P.a l, z₁⟫_ℝ) =
    P.spread l z₁ * (b k - ⟪P.a k, z₁⟫_ℝ)}) ?_ ?_
  · rintro b ⟨z, ρ, h1, _, _, h4, h5⟩
    obtain rfl : z = z₁ := eq_of_rows hS fun j hj => by rw [h1 j hj, hz₁ j hj]
    have h4 : ⟪P.a l, z⟫_ℝ + ρ * P.spread l z = b l := h4
    have h5 : ⟪P.a k, z⟫_ℝ + ρ * P.spread k z = b k := h5
    change P.spread k z * (b l - ⟪P.a l, z⟫_ℝ) = P.spread l z * (b k - ⟪P.a k, z⟫_ℝ)
    rw [← h4, ← h5]; ring
  · refine null_of_lines (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet (Pi.single l 1)
      fun b u hu u' hu' => ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hlk.symm, smul_eq_mul, mul_one, mul_zero, add_zero] at hu hu'
    have : P.spread k z₁ * (u - u') = 0 := by linear_combination hu - hu'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk.ne'
    · linarith

/-- **From a better decision to a better protection vector.** The entries of `s'` are the slacks of `z'`,
and a common large number for the constraints whose spread vanishes at `z'`. -/
lemma exists_protection [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {z' : V n} {ε : ℝ}
    (hz : z' ∈ P.Z) (hcalm : P.Calm b z') (hr : P.risk T b z' < ε) :
    ∃ s' : L → ℝ, P.RCFeas s' b z' ∧ ∀ z'', P.RCFeas s' b z'' → P.risk T b z'' ≤ ε := by
  classical
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ Fintype.card L * (1 / M ^ 2) ≤ ε - P.risk T b z' := by
    have h1 : Tendsto (fun M : ℝ => (Fintype.card L : ℝ) * (1 / M ^ 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun M : ℝ => (1 : ℝ) / M ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      simpa using h2.const_mul (Fintype.card L : ℝ)
    obtain ⟨M, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (sub_pos.2 hr))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨M, h3, h2.le⟩
  refine ⟨fun l => if 0 < P.spread l z' then P.slack b l z' else M, ⟨hz, fun l => ?_⟩,
    fun z'' hz'' => ?_⟩
  · dsimp only
    split_ifs with h
    · have := h.ne'
      unfold slack
      rw [div_mul_cancel₀ _ this]; linarith
    · have h0 : P.spread l z' = 0 := le_antisymm (not_lt.1 h) (P.spread_nonneg l z')
      rw [h0, mul_zero, add_zero]
      exact ((hcalm l).resolve_left h).le
  · have hrow : ∀ l, P.rowRisk T b l z'' ≤ P.rowRisk T b l z' + 1 / M ^ 2 := by
      intro l
      have hM2 : 0 ≤ 1 / M ^ 2 := by positivity
      have hnn := P.rowRisk_nonneg hT b l z'
      have hf := hz''.2 l
      by_cases h0 : P.spread l z'' = 0
      · rw [h0, mul_zero, add_zero] at hf
        rw [P.rowRisk_of_zero h0 hf]; linarith
      · have hσ : 0 < P.spread l z'' := lt_of_le_of_ne (P.spread_nonneg l z'') (Ne.symm h0)
        have hs : (if 0 < P.spread l z' then P.slack b l z' else M) ≤ P.slack b l z'' := by
          unfold slack at hf ⊢
          rw [le_div_iff₀ hσ]; linarith
        rw [P.rowRisk_of_pos hσ]
        have h1 := hT.anti.antitone hs
        by_cases h : 0 < P.spread l z'
        · rw [ite_eq_left h] at h1
          rw [P.rowRisk_of_pos h]; linarith
        · rw [ite_eq_right h] at h1
          have := hT.cheb M hM0
          linarith
    calc P.risk T b z'' ≤ ∑ l, (P.rowRisk T b l z' + 1 / M ^ 2) := Finset.sum_le_sum fun l _ => hrow l
      _ = P.risk T b z' + Fintype.card L * (1 / M ^ 2) := by
        rw [Finset.sum_add_distrib]; simp [risk]
      _ ≤ ε := by linarith

lemma isClosed_rcFeas (s b : L → ℝ) : IsClosed {z | P.RCFeas s b z} := by
  have : {z | P.RCFeas s b z} = (⋂ j, {z | ⟪P.d j, z⟫_ℝ ≤ P.δ j}) ∩
      ⋂ l, {z | ⟪P.a l, z⟫_ℝ + s l * P.spread l z ≤ b l} := by
    ext z; simp [RCFeas, Z, Feas]
  rw [this]
  refine (isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_iInter fun l => isClosed_le ?_ continuous_const)
  exact (by fun_prop : Continuous fun z : V n => ⟪P.a l, z⟫_ℝ).add
    ((P.continuous_spread l).const_mul (s l))

/-- If `Z` is bounded, every feasible robust problem has a solution. -/
lemma exists_rcSol (hZ : Bornology.IsBounded P.Z) {s b : L → ℝ} {c z : V n} (h : P.RCFeas s b z) :
    ∃ z', P.RCSol s b c z' := by
  have hcomp : IsCompact {z | P.RCFeas s b z} :=
    Metric.isCompact_of_isClosed_isBounded (P.isClosed_rcFeas s b) (hZ.subset fun z hz => hz.1)
  obtain ⟨z', h1, h2⟩ := hcomp.exists_isMinOn ⟨z, h⟩
    (by fun_prop : Continuous fun z : V n => ⟪c, z⟫_ℝ).continuousOn
  exact ⟨z', h1, fun y hy => h2 hy⟩

/-- A decision of one size is calm if its tight uncertain constraints have positive spreads. -/
lemma calm_of_tight {b : L → ℝ} {ρ : ℝ} {z : V n} (hf : P.RCFeas (fun _ => ρ) b z)
    (hpos : ∀ l, P.Tight ρ b l z → 0 < P.spread l z) : P.Calm b z := by
  intro l
  by_cases hσ : 0 < P.spread l z
  · exact Or.inl hσ
  · refine Or.inr (lt_of_le_of_ne ?_ fun h => hσ (hpos l ?_))
    · have := hf.2 l
      rwa [le_antisymm (not_lt.1 hσ) (P.spread_nonneg l z), mul_zero, add_zero] at this
    · change ⟪P.a l, z⟫_ℝ + ρ * P.spread l z = b l
      rw [le_antisymm (not_lt.1 hσ) (P.spread_nonneg l z), mul_zero, add_zero, h]

/-- On a tight constraint with positive spread the slack is the size. -/
lemma slack_of_tight {b : L → ℝ} {ρ : ℝ} {l : L} {z : V n} (h : P.Tight ρ b l z)
    (hσ : 0 < P.spread l z) : P.slack b l z = ρ := by
  have h : ⟪P.a l, z⟫_ℝ + ρ * P.spread l z = b l := h
  rw [slack, div_eq_iff hσ.ne', ← h]; ring

/-- **Total risk equal to `ε`, first case.** If no combination of the cost and the gradient `v` of the
smooth part of the risk lies in the span `E` of the tight normals, and `v` is outside `E`, a small step
lowers the cost and the total risk. -/
lemma better_of_core [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : NiceTail T) {b : L → ℝ} {c z : V n}
    {ε : ℝ} (hz : z ∈ P.Z) (hcalm : P.Calm b z) (hr : P.risk T b z ≤ ε)
    (hcv : ∀ κ : ℝ, c + κ • P.partGrad (P.act z) T (fun l => P.slack b l z) z ∉
      Submodule.span ℝ (P.d '' tightSet P.d P.δ z))
    (hvE : P.partGrad (P.act z) T (fun l => P.slack b l z) z ∉
      Submodule.span ℝ (P.d '' tightSet P.d P.δ z)) :
    ∃ z' ∈ P.Z, P.Calm b z' ∧ P.risk T b z' < ε ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ := by
  set S := tightSet P.d P.δ z with hSdef
  set E := Submodule.span ℝ (P.d '' S) with hE
  set v := P.partGrad (P.act z) T (fun l => P.slack b l z) z with hvdef
  have hc' : c ∉ Submodule.span ℝ (insert v (P.d '' S)) := by
    intro hmem
    obtain ⟨κ, e, he, hsum⟩ := Submodule.mem_span_insert.1 hmem
    refine hcv (-κ) ?_
    rw [hsum]
    simpa using he
  obtain ⟨w, hw, hcw⟩ := exists_descent _ hc'
  obtain ⟨w', hw', hvw'⟩ := exists_descent E hvE
  have hwv : ⟪v, w⟫_ℝ = 0 := hw v (Submodule.subset_span (Set.mem_insert _ _))
  have hwd : ∀ j ∈ S, ⟪P.d j, w⟫_ℝ = 0 := fun j hj =>
    hw _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩))
  have hwd' : ∀ j ∈ S, ⟪P.d j, w'⟫_ℝ = 0 := fun j hj =>
    hw' _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  obtain ⟨θ, h1, h2⟩ := ((tendsto_line w w').eventually
    ((by fun_prop : Continuous fun y : V n => ⟪c, y⟫_ℝ).continuousAt.eventually
      (gt_mem_nhds hcw)) |>.and self_mem_nhdsWithin).exists
  have h2 : 0 < θ := h2
  refine P.better_of_dir hz hcalm (p := w + θ • w') (fun j hj => ?_) h1
    (P.risk_first hT hcalm hr ?_)
  · rw [inner_add_right, inner_smul_right, hwd j hj, hwd' j hj]; simp
  · rw [inner_add_right, inner_smul_right]
    change ⟪v, w⟫_ℝ + θ * ⟪v, w'⟫_ℝ < 0
    rw [hwv, zero_add]
    exact mul_neg_of_pos_of_neg h2 hvw'

/-- **The better decision of Corollary 20.** The decision `z₀` need not be optimal for one size, only
feasible, and nothing is said about the sign of the size. -/
theorem ae_exists_better [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : NiceTail T) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (z₀ : V n), P.RCFeas (fun _ => ρ) p.1 z₀ →
      P.risk T p.1 z₀ ≤ ε → (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z₀ ∧ P.Tight ρ p.1 k z₀) →
      (∀ l, P.Tight ρ p.1 l z₀ → 0 < P.spread l z₀) →
      ∃ z' ∈ P.Z, P.Calm p.1 z' ∧ P.risk T p.1 z' < ε ∧ ⟪p.2, z'⟫_ℝ < ⟪p.2, z₀⟫_ℝ := by
  classical
  have hgen : ∀ᵐ p : (L → ℝ) × (V n), Generic P.d p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (L → ℝ)))
      (ν := (volume : Measure (V n)))).ae (ae_generic P.d)
  have hver : ∀ᵐ p : (L → ℝ) × (V n), ∀ (S : Set J) (l k : L),
      Submodule.span ℝ (P.d '' S) = ⊤ → l ≠ k → ∀ (z : V n) (ρ : ℝ),
      (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → 0 < P.spread l z → 0 < P.spread k z →
      P.Tight ρ p.1 l z → ¬ P.Tight ρ p.1 k z := by
    refine (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (L → ℝ)))
      (ν := (volume : Measure (V n)))).ae (p := fun b => ∀ (S : Set J) (l k : L),
      Submodule.span ℝ (P.d '' S) = ⊤ → l ≠ k → ∀ (z : V n) (ρ : ℝ),
      (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → 0 < P.spread l z → 0 < P.spread k z →
      P.Tight ρ b l z → ¬ P.Tight ρ b k z) ?_
    refine ae_all_iff.2 fun S => ae_all_iff.2 fun l => ae_all_iff.2 fun k => ?_
    by_cases h : Submodule.span ℝ (P.d '' S) = ⊤ ∧ l ≠ k
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P.vertex_null h.1 h.2)]
        with b hb _ _ z ρ h1 h2 h3 h4 h5
      exact hb ⟨z, ρ, h1, h2, h3, h4, h5⟩
    · exact ae_of_all _ fun b h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hgen, hver, P.ae_core_a hT.smooth hT.deriv_neg ε, P.ae_critical hT ε]
    with p hg hv hcore hcrit ρ z₀ hf hr ⟨l, k, hlk, htl, htk⟩ hpos
  have hcalm := P.calm_of_tight hf hpos
  have hσl := hpos l htl
  have hσk := hpos k htk
  set S := tightSet P.d P.δ z₀ with hSdef
  set E := Submodule.span ℝ (P.d '' S) with hE
  -- the certain constraints do not determine the decision, so the cost is outside their span
  have hcE : p.2 ∉ E := fun hmem =>
    hv S l k (hg S hmem) hlk z₀ ρ (fun j hj => hj) hσl hσk htl htk
  have horth : ∀ w, (∀ x ∈ E, ⟪x, w⟫_ℝ = 0) → ∀ j ∈ S, ⟪P.d j, w⟫_ℝ = 0 := fun w hw j hj =>
    hw _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  rcases hr.lt_or_eq with hlt | heq
  · obtain ⟨w, hw, hcw⟩ := exists_descent E hcE
    exact P.better_of_dir hf.1 hcalm (fun j hj => (horth w hw j hj).le) hcw
      (P.risk_lt_of_lt hT hcalm hlt w)
  -- total risk equal to `ε`
  set v := P.partGrad (P.act z₀) T (fun l => P.slack p.1 l z₀) z₀ with hvdef
  have hcv : ∀ κ : ℝ, p.2 + κ • v ∉ E := hcore S (P.act z₀) z₀ (fun j hj => hj)
    (fun i hi => P.mem_act.1 hi) ⟨l, P.mem_act.2 hσl, k, P.mem_act.2 hσk, hlk, by
      rw [P.slack_of_tight htl hσl, P.slack_of_tight htk hσk]⟩ (by
      rw [← P.risk_eq_part hcalm, heq])
  by_cases hvE : v ∈ E
  · -- the risk cannot be reduced to first order: the value function
    obtain ⟨w, hw, hcw⟩ := exists_descent E hcE
    exact hcrit z₀ hf.1 hcalm w (fun j hj => (horth w hw j hj).le) hcw
      (P.risk_second hT hcalm hr hσl (hw v hvE))
  · exact P.better_of_core hT hf.1 hcalm hr hcv hvE

/-- **Corollary 20 (`cor:generic`), certain cost.** -/
theorem one_size_suboptimal [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : NiceTail T) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ) (z₀ : V n), P.RCSol (fun _ => ρ) p.1 p.2 z₀ →
      P.risk T p.1 z₀ ≤ ε → (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z₀ ∧ P.Tight ρ p.1 k z₀) →
      (∀ l, P.Tight ρ p.1 l z₀ → 0 < P.spread l z₀) →
      ∃ z' ∈ P.Z, ∃ s' : L → ℝ, ⟪p.2, z'⟫_ℝ < ⟪p.2, z₀⟫_ℝ ∧ P.RCFeas s' p.1 z' ∧
        (∀ z'', P.RCFeas s' p.1 z'' → P.risk T p.1 z'' ≤ ε) ∧
        (Bornology.IsBounded P.Z → (∃ z, P.RCSol s' p.1 p.2 z) ∧
          ∀ z, P.RCSol s' p.1 p.2 z → ⟪p.2, z⟫_ℝ < ⟪p.2, z₀⟫_ℝ ∧ P.risk T p.1 z ≤ ε) := by
  filter_upwards [P.ae_exists_better hT ε] with p hp ρ z₀ hsol hr htwo hpos
  obtain ⟨z', hz', hcalm, hr', hc⟩ := hp ρ z₀ hsol.1 hr htwo hpos
  obtain ⟨s', h1, h2⟩ := P.exists_protection hT hz' hcalm hr'
  exact ⟨z', hz', s', hc, h1, h2, fun hZ => ⟨P.exists_rcSol hZ h1, fun z hz =>
    ⟨(hz.2 z' h1).trans_lt hc, h2 z hz.1⟩⟩⟩

end Ell
end SL

#print axioms SL.Ell.one_size_suboptimal
