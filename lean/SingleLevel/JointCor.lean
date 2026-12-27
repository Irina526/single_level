import SingleLevel.JointValue

/-! Corollary 20 for an abstract risk, the better decision. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace SmoothRisk
variable {n m : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {P : Ell n m J L} {O : Set (V n)}
  {R : (L → ℝ) × (V n) → ℝ} (h : SmoothRisk P O R)
include h

/-- **Second order**, in place of inequality (eq:sqrt). If the risk is stationary in the direction `p`,
a step `τ` along `p` is paid for by a relaxation `θ τ²` of the right-hand side. -/
lemma second [Nonempty L] {b : L → ℝ} {z p : V n} (hz : z ∈ O) (hp : ⟪gradZ R (b, z), p⟫_ℝ = 0) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, R (b + (θ * τ ^ 2) • (fun _ => 1), z + τ • p) < R (b, z) := by
  let e : (L → ℝ) × (V n) := (fun _ => 1, 0)
  let w : (L → ℝ) × (V n) := (0, p)
  let Q := fderiv ℝ (fderiv ℝ R) (b, z) w w
  have he : fderiv ℝ R (b, z) e < 0 :=
    h.fderiv_neg hz (fun _ => zero_le_one) ⟨Classical.arbitrary L, zero_lt_one⟩
  have hw : fderiv ℝ R (b, z) w = 0 := by rw [← hp, h.inner_gradZ hz]
  obtain ⟨θ, hθ, hneg⟩ : ∃ θ : ℝ, 0 < θ ∧ Q + 2 * θ * fderiv ℝ R (b, z) e < 0 := by
    refine ⟨(|Q| + 1) / (-fderiv ℝ R (b, z) e), by have := abs_nonneg Q; apply div_pos <;> linarith, ?_⟩
    have h1 : (|Q| + 1) / (-fderiv ℝ R (b, z) e) * fderiv ℝ R (b, z) e = -(|Q| + 1) := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ he.ne]
    nlinarith [le_abs_self Q, abs_nonneg Q]
  refine ⟨θ, hθ, ?_⟩
  let c : ℝ → (L → ℝ) × (V n) := fun τ => (b, z) + (θ * τ ^ 2) • e + τ • w
  let c' : ℝ → (L → ℝ) × (V n) := fun τ => (2 * θ * τ) • e + w
  have hc : ∀ τ, HasDerivAt c (c' τ) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => θ * τ ^ 2) (2 * θ * τ) τ := by
      have := (hasDerivAt_pow 2 τ).const_mul θ
      convert this using 1; push_cast; ring
    have h2 := ((h1.smul_const e).const_add (b, z)).add ((hasDerivAt_id τ).smul_const w)
    rw [one_smul] at h2
    exact h2
  have hc0 : c 0 = (b, z) := by simp [c]
  have hc'0 : c' 0 = w := by simp [c']
  have hO : ∀ᶠ τ in 𝓝 (0 : ℝ), (c τ).2 ∈ O := by
    have h1 : ContinuousAt (fun τ => (c τ).2) 0 := (continuous_snd.continuousAt).comp (hc 0).continuousAt
    exact h1.eventually (h.isOpen.mem_nhds (by change (c 0).2 ∈ O; rw [hc0]; exact hz))
  have hf : ∀ᶠ τ in 𝓝 (0 : ℝ), HasDerivAt (fun τ => R (c τ)) (fderiv ℝ R (c τ) (c' τ)) τ := by
    filter_upwards [hO] with τ hτ
    exact (h.diffAt (b := (c τ).1) (z := (c τ).2) hτ).hasFDerivAt.comp_hasDerivAt τ (hc τ)
  have hd : HasDerivAt (fun τ => fderiv ℝ R (c τ) (c' τ)) (Q + 2 * θ * fderiv ℝ R (b, z) e) 0 := by
    have h1 : HasDerivAt (fun τ => fderiv ℝ R (c τ)) (fderiv ℝ (fderiv ℝ R) (b, z) w) 0 := by
      have h2 : HasFDerivAt (fderiv ℝ R) (fderiv ℝ (fderiv ℝ R) (b, z)) (c 0) := by
        rw [hc0]; exact (h.differentiableAt_fderiv (q := (b, z)) hz).hasFDerivAt
      have h3 := h2.comp_hasDerivAt (0 : ℝ) (hc 0)
      rwa [hc'0] at h3
    have h2 : HasDerivAt c' ((2 * θ) • e) 0 := by
      have h3 : HasDerivAt (fun τ : ℝ => 2 * θ * τ) (2 * θ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * θ)
      exact (h3.smul_const e).add_const w
    have h3 := h1.clm_apply h2
    rw [hc0, hc'0, map_smul, smul_eq_mul] at h3
    exact h3
  have hfin := falls_of_second hf (by rw [hc0, hc'0, hw]) hd hneg
  filter_upwards [hfin] with τ hτ
  rw [hc0] at hτ
  convert hτ using 2
  simp [c, e, w]

/-- A direction that stays in `Z`, lowers the cost and leads to risk below `ε` gives a better
decision. -/
lemma better_of_dir [Finite J] {b : L → ℝ} {c z p : V n} {ε : ℝ} (hz : z ∈ P.Z) (hO : z ∈ O)
    (hp : ∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, p⟫_ℝ ≤ 0) (hc : ⟪c, p⟫_ℝ < 0)
    (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, R (b, z + t • p) < ε) :
    ∃ z' ∈ P.Z ∩ O, R (b, z') < ε ∧ ⟪c, z'⟫_ℝ < ⟪c, z⟫_ℝ := by
  obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((eventually_feas hz hp).and
    ((Ell.tendsto_line z p).eventually (h.isOpen.mem_nhds hO))).and hr |>.and
      self_mem_nhdsWithin).exists
  have h4 : 0 < t := h4
  refine ⟨_, ⟨h1, h2⟩, h3, ?_⟩
  rw [inner_add_right, inner_smul_right]
  nlinarith [mul_neg_of_pos_of_neg h4 hc]

/-- A direction of negative derivative lowers the risk. -/
lemma first {b : L → ℝ} {z p : V n} (hz : z ∈ O) (hp : ⟪gradZ R (b, z), p⟫_ℝ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, R (b, z + t • p) < R (b, z) := by
  have h1 : HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add z
  have h2 : HasFDerivAt (fun z => R (b, z))
      ((fderiv ℝ R (b, z)).comp (ContinuousLinearMap.inr ℝ (L → ℝ) (V n))) (z + (0 : ℝ) • p) := by
    simpa using h.hasFDerivAt_z (b := b) hz
  have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).tendsto_slope_zero_right
  have h4 : (fderiv ℝ R (b, z)).comp (ContinuousLinearMap.inr ℝ (L → ℝ) (V n)) p < 0 := by
    rw [h.inner_gradZ hz] at hp; simpa using hp
  filter_upwards [h3.eventually (gt_mem_nhds h4), self_mem_nhdsWithin] with t ht hpos
  have hpos : 0 < t := hpos
  simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (inv_pos.2 hpos).le (sub_nonneg.2 hcon)
  linarith

/-- **Corollary 20 for an abstract risk, the better decision.** `z₀` has two uncertain constraints that
are tight for a common size, and it need not be optimal for one size. -/
theorem ae_exists_better [Finite J] (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (ρ : ℝ), ∀ z₀ ∈ P.Z, z₀ ∈ O → R (p.1, z₀) ≤ ε →
      (∃ l k, l ≠ k ∧ P.Tight ρ p.1 l z₀ ∧ P.Tight ρ p.1 k z₀) →
      ∃ z' ∈ P.Z ∩ O, R (p.1, z') < ε ∧ ⟪p.2, z'⟫_ℝ < ⟪p.2, z₀⟫_ℝ := by
  classical
  rcases isEmpty_or_nonempty L with hL | hL
  · exact ae_of_all _ fun p ρ z₀ _ _ _ ⟨l, _⟩ => (hL.false l).elim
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
  filter_upwards [hgen, hver, h.ae_core ε, h.ae_critical ε]
    with p hg hv hcore hcrit ρ z₀ hz hO hr ⟨l, k, hlk, htl, htk⟩
  have hσl := h.spread z₀ hO l
  have hσk := h.spread z₀ hO k
  set S := tightSet P.d P.δ z₀ with hSdef
  set E := Submodule.span ℝ (P.d '' S) with hE
  -- the certain constraints do not determine the decision, so the cost is outside their span
  have hcE : p.2 ∉ E := fun hmem =>
    hv S l k (hg S hmem) hlk z₀ ρ (fun j hj => hj) hσl hσk htl htk
  have horth : ∀ w, (∀ x ∈ E, ⟪x, w⟫_ℝ = 0) → ∀ j ∈ S, ⟪P.d j, w⟫_ℝ = 0 := fun w hw j hj =>
    hw _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  rcases hr.lt_or_eq with hlt | heq
  · obtain ⟨w, hw, hcw⟩ := exists_descent E hcE
    exact h.better_of_dir hz hO (fun j hj => (horth w hw j hj).le) hcw
      ((Ell.tendsto_line z₀ w).eventually
        ((h.hasFDerivAt_z (b := p.1) hO).continuousAt.eventually (gt_mem_nhds hlt)))
  -- risk equal to `ε`
  set v := gradZ R (p.1, z₀) with hvdef
  have hcv : ∀ κ : ℝ, p.2 + κ • v ∉ E := hcore S z₀ hO (fun j hj => hj) ⟨l, k, hlk, by
    rw [P.slack_of_tight htl hσl, P.slack_of_tight htk hσk]⟩ heq
  by_cases hvE : v ∈ E
  · -- the risk cannot be reduced to first order: the value function
    obtain ⟨w, hw, hcw⟩ := exists_descent E hcE
    obtain ⟨θ, hθ, hev⟩ := h.second (b := p.1) hO (hw v hvE)
    exact hcrit z₀ ⟨hz, hO⟩ w (fun j hj => (horth w hw j hj).le) hcw
      ⟨θ, hθ, hev.mono fun τ hτ => hτ.trans_le hr⟩
  · have hc' : p.2 ∉ Submodule.span ℝ (insert v (P.d '' S)) := by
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
    have hwd' := horth w' hw'
    obtain ⟨θ, h1, h2⟩ := ((Ell.tendsto_line w w').eventually
      ((by fun_prop : Continuous fun y : V n => ⟪p.2, y⟫_ℝ).continuousAt.eventually
        (gt_mem_nhds hcw)) |>.and self_mem_nhdsWithin).exists
    have h2 : 0 < θ := h2
    refine h.better_of_dir hz hO (p := w + θ • w') (fun j hj => ?_) h1
      ((h.first hO ?_).mono fun t ht => ht.trans_le hr)
    · rw [inner_add_right, inner_smul_right, hwd j hj, hwd' j hj]; simp
    · rw [inner_add_right, inner_smul_right]
      change ⟪v, w⟫_ℝ + θ * ⟪v, w'⟫_ℝ < 0
      rw [hwv, zero_add]
      exact mul_neg_of_pos_of_neg h2 hvw'

end SmoothRisk
end SL

#print axioms SL.SmoothRisk.ae_exists_better
