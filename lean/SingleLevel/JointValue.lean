import SingleLevel.JointAbstract

/-! Corollary 20 for an abstract risk. The value function is an infimum over a countable dense set of
decisions in `Z ∩ O`, so nothing about the risk outside `O` is needed. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A function that has a negative second derivative and a zero first derivative at zero falls. -/
lemma falls_of_second {f g : ℝ → ℝ} (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (h0 : g 0 = 0)
    {D : ℝ} (hg : HasDerivAt g D 0) (hD : D < 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, f t < f 0 := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, g t < 0 := by
    have hs := hg.tendsto_slope_zero_right
    filter_upwards [hs.eventually (gt_mem_nhds hD), self_mem_nhdsWithin] with t ht hpos
    have hpos : 0 < t := hpos
    simp only [zero_add, h0, sub_zero, smul_eq_mul] at ht
    by_contra hcon
    push Not at hcon
    have := mul_nonneg (inv_pos.2 hpos).le hcon
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hf
  obtain ⟨r', hr', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  have hr' : 0 < r' := hr'
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hr')] with t ht
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (g x) x := fun x hx => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (ht.2.trans_le (min_le_left _ _)))
  have hanti : StrictAntiOn f (Set.Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      (fun x hx => (hin x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hin x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact h2 ⟨hx.1, hx.2.trans (ht.2.trans_le (min_le_right _ _))⟩
  exact hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1

namespace SmoothRisk
variable {n m : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {P : Ell n m J L} {O : Set (V n)}
  {R : (L → ℝ) × (V n) → ℝ}

open Classical in
/-- The entry of the value function that belongs to the decision `x`. -/
noncomputable def term (R : (L → ℝ) × (V n) → ℝ) (ε : ℝ) (N : ℕ) (x : V n)
    (q : (L → ℝ) × (V n)) : ℝ := if R (q.1, x) < ε then ⟪q.2, x⟫_ℝ else N * ‖q.2‖

/-- The lowest cost of the decisions `x i` that have risk below `ε`. -/
noncomputable def value (R : (L → ℝ) × (V n) → ℝ) (ε : ℝ) (N : ℕ) (x : ℕ → V n)
    (q : (L → ℝ) × (V n)) : ℝ := ⨅ i, term R ε N (x i) q

omit [Fintype L] [DecidableEq L] in
lemma term_ge {ε : ℝ} {N : ℕ} {x : V n} (hx : ‖x‖ ≤ N) (q : (L → ℝ) × (V n)) :
    -(N * ‖q.2‖) ≤ term R ε N x q := by
  have h1 : |⟪q.2, x⟫_ℝ| ≤ N * ‖q.2‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr)
  have h2 : 0 ≤ (N : ℝ) * ‖q.2‖ := by positivity
  unfold term
  split_ifs
  · exact (abs_le.1 h1).1
  · linarith

omit [Fintype L] [DecidableEq L] in
lemma bddBelow_term {ε : ℝ} {N : ℕ} {x : ℕ → V n} (hx : ∀ i, ‖x i‖ ≤ N) (q : (L → ℝ) × (V n)) :
    BddBelow (Set.range fun i => term R ε N (x i) q) :=
  ⟨-(N * ‖q.2‖), by rintro _ ⟨i, rfl⟩; exact term_ge (hx i) q⟩

variable (h : SmoothRisk P O R)
include h

lemma measurable_term (ε : ℝ) (N : ℕ) {x : V n} (hx : x ∈ O) : Measurable (term R ε N x) := by
  have h1 : Continuous fun q : (L → ℝ) × (V n) => R (q.1, x) :=
    continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (g := R) (f := fun q : (L → ℝ) × (V n) => (q.1, x)) (h.continuousAt hx)
        (by fun_prop)
  exact Measurable.ite (measurableSet_lt h1.measurable measurable_const)
    (measurable_snd.inner measurable_const) (measurable_const.mul measurable_snd.norm)

lemma anti_ones [Nonempty L] {z : V n} (hz : z ∈ O) (b : L → ℝ) :
    StrictAnti fun t : ℝ => R (b + t • (fun _ => 1), z) :=
  h.strictAnti hz b (fun _ => zero_le_one) ⟨Classical.arbitrary L, zero_lt_one⟩

lemma value_antitone [Nonempty L] {ε : ℝ} {N : ℕ} {x : ℕ → V n} (hx : ∀ i, ‖x i‖ ≤ N)
    (hxO : ∀ i, x i ∈ O) (q : (L → ℝ) × (V n)) :
    Antitone fun t : ℝ => value R ε N x (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))) := by
  intro t t' htt
  refine ciInf_mono (bddBelow_term hx _) fun i => ?_
  have e1 : ∀ t : ℝ, (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).1 = q.1 + t • (fun _ => 1) :=
    fun t => by simp
  have e2 : ∀ t : ℝ, (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).2 = q.2 := fun t => by simp
  have h1 : |⟪q.2, x i⟫_ℝ| ≤ N * ‖q.2‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hx i)
  unfold term
  rw [e1, e1, e2, e2]
  by_cases hc : R (q.1 + t • (fun _ => 1), x i) < ε
  · rw [ite_eq_left hc, ite_eq_left (((h.anti_ones (hxO i) q.1).antitone htt).trans_lt hc)]
  · rw [ite_eq_right hc]
    split_ifs
    · exact (abs_le.1 h1).2
    · exact le_rfl

/-- **The critical case.** For almost every `(b, c)`, if a direction lowers the cost, keeps the tight
certain constraints and is paid for by a relaxation of the right-hand side of second order, then a
decision with a lower cost and a risk below `ε` exists. -/
lemma ae_critical [Nonempty L] [Finite J] (ε : ℝ) :
    ∀ᵐ q : (L → ℝ) × (V n), ∀ z ∈ P.Z ∩ O, ∀ p : V n,
      (∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, p⟫_ℝ ≤ 0) → ⟪q.2, p⟫_ℝ < 0 →
      (∃ θ : ℝ, 0 < θ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
        R (q.1 + (θ * τ ^ 2) • (fun _ => 1), z + τ • p) < ε) →
      ∃ z' ∈ P.Z ∩ O, R (q.1, z') < ε ∧ ⟪q.2, z'⟫_ℝ < ⟪q.2, z⟫_ℝ := by
  have hdense : ∀ N : ℕ, (P.Z ∩ O ∩ Metric.closedBall 0 N).Nonempty → ∃ x : ℕ → V n,
      (∀ i, x i ∈ P.Z ∩ O ∩ Metric.closedBall 0 N) ∧
      ∀ U : Set (V n), IsOpen U → (U ∩ (P.Z ∩ O ∩ Metric.closedBall 0 N)).Nonempty →
        ∃ i, x i ∈ U := by
    intro N hN
    have : Nonempty ↥(P.Z ∩ O ∩ Metric.closedBall (0 : V n) N) := hN.to_subtype
    let w : ℕ → ↥(P.Z ∩ O ∩ Metric.closedBall (0 : V n) N) := TopologicalSpace.denseSeq _
    refine ⟨fun i => w i, fun i => (w i).2, fun U hU ⟨y, hyU, hy⟩ => ?_⟩
    obtain ⟨_, h1, ⟨i, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq
      ↥(P.Z ∩ O ∩ Metric.closedBall (0 : V n) N)).inter_open_nonempty _
      (hU.preimage continuous_subtypeVal) ⟨⟨y, hy⟩, hyU⟩
    exact ⟨i, h1⟩
  have : (volume : Measure ((L → ℝ) × (V n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hae : ∀ N : ℕ, ∀ᵐ q : (L → ℝ) × (V n),
      ∀ hN : (P.Z ∩ O ∩ Metric.closedBall 0 (N : ℝ)).Nonempty,
      ∃ M : ℕ, ∀ j : ℕ, value R ε N (hdense N hN).choose q - M * (1 / ((j : ℝ) + 1)) ≤
        value R ε N (hdense N hN).choose
          (q + (1 / ((j : ℝ) + 1)) • ((fun _ => 1 : L → ℝ), (0 : V n))) := by
    intro N
    by_cases hN : (P.Z ∩ O ∩ Metric.closedBall (0 : V n) (N : ℝ)).Nonempty
    · have hx : ∀ i, ‖(hdense N hN).choose i‖ ≤ N := fun i => by
        simpa using ((hdense N hN).choose_spec.1 i).2
      have hxO : ∀ i, (hdense N hN).choose i ∈ O := fun i => ((hdense N hN).choose_spec.1 i).1.2
      have h0 := null_of_drop volume (f := value R ε N (hdense N hN).choose)
        (Measurable.iInf fun i => h.measurable_term ε N (hxO i)) ((fun _ => 1 : L → ℝ), (0 : V n))
        (h.value_antitone hx hxO)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq _
      by_contra hcon
      push Not at hcon
      exact hq hcon
    · exact ae_of_all _ fun q h => absurd h hN
  filter_upwards [ae_all_iff.2 hae] with q hq z hz p hp hc ⟨θ, hθ, hev⟩
  by_contra hno
  push Not at hno
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
  have hne : (P.Z ∩ O ∩ Metric.closedBall (0 : V n) (N : ℝ)).Nonempty :=
    ⟨z, hz, by simpa using hN.le⟩
  obtain ⟨M, hM⟩ := hq N hne
  obtain ⟨hx, hxd⟩ := (hdense N hne).choose_spec
  set x := (hdense N hne).choose with hxdef
  have hxN : ∀ i, ‖x i‖ ≤ N := fun i => by simpa using (hx i).2
  -- without relaxation the value is at least the cost of `z`
  have hlow : ⟪q.2, z⟫_ℝ ≤ value R ε N x q := by
    refine le_ciInf fun i => ?_
    unfold term
    split_ifs with h
    · exact hno _ (hx i).1 h
    · calc ⟪q.2, z⟫_ℝ ≤ ‖q.2‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ N * ‖q.2‖ := by rw [mul_comm]; gcongr
  -- the steps `τ_j = √(h_j / θ)`
  let h' : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let τ : ℕ → ℝ := fun j => √(h' j / θ)
  have hhpos : ∀ j, 0 < h' j := fun j => by simp only [h']; positivity
  have hτ2 : ∀ j, θ * τ j ^ 2 = h' j := fun j => by
    simp only [τ]; rw [Real.sq_sqrt (div_pos (hhpos j) hθ).le]; field_simp
  have hτ : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j =>
      Real.sqrt_pos.2 (div_pos (hhpos j) hθ)⟩
    have h1 : Tendsto (fun j : ℕ => h' j / θ) atTop (𝓝 (0 / θ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.div_const θ
    have h2 : Tendsto τ atTop (𝓝 √(0 / θ)) := (Real.continuous_sqrt.tendsto _).comp h1
    simpa using h2
  have hline := Ell.tendsto_line z p
  have e1 := eventually_feas hz.1 hp
  have e2 := hline.eventually (h.isOpen.mem_nhds hz.2)
  have e3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖z + t • p‖ < N :=
    hline.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hN))
  have e4 : ∀ᶠ t : ℝ in 𝓝[>] 0, M * θ * t < -⟪q.2, p⟫_ℝ / 2 := by
    have h1 : Tendsto (fun t : ℝ => M * θ * t) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => M * θ * t := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.eventually (gt_mem_nhds (by linarith))
  obtain ⟨j, ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := (hτ.eventually
    (((((e1.and e2).and e3).and e4).and hev).and self_mem_nhdsWithin)).exists
  have g6 : 0 < τ j := g6
  let b' : L → ℝ := q.1 + h' j • (fun _ => 1)
  let q' : (L → ℝ) × (V n) := q + h' j • ((fun _ => 1 : L → ℝ), (0 : V n))
  have hq1 : q'.1 = b' := by simp [q', b']
  have hq2 : q'.2 = q.2 := by simp [q']
  have hcO : ContinuousOn (fun y => R (b', y)) O := fun y hy =>
    (h.hasFDerivAt_z hy).continuousAt.continuousWithinAt
  let U : Set (V n) := (O ∩ (fun y => R (b', y)) ⁻¹' Set.Iio ε) ∩
    {y | ⟪q.2, y⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2}
  have hU : IsOpen U := (hcO.isOpen_inter_preimage h.isOpen isOpen_Iio).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hmem : z + τ j • p ∈ U := by
    refine ⟨⟨g2, ?_⟩, ?_⟩
    · change R (q.1 + h' j • (fun _ => 1), z + τ j • p) < ε
      rw [← hτ2 j]; exact g5
    · change ⟪q.2, z + τ j • p⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2
      rw [inner_add_right, inner_smul_right]
      linarith [mul_neg_of_pos_of_neg g6 hc]
  obtain ⟨i, hi⟩ := hxd U hU ⟨_, hmem, ⟨g1, g2⟩, by simpa using g3.le⟩
  have hup : value R ε N x q' ≤ ⟪q.2, x i⟫_ℝ := by
    refine (ciInf_le (bddBelow_term hxN q') i).trans (le_of_eq ?_)
    have hi1 : R (q'.1, x i) < ε := by rw [hq1]; exact hi.1.2
    unfold term
    rw [ite_eq_left hi1, hq2]
  have h1 := hM j
  have h2 : ⟪q.2, x i⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2 := hi.2
  have h3 : (M : ℝ) * h' j = M * θ * τ j * τ j := by rw [← hτ2 j]; ring
  change value R ε N x q - M * h' j ≤ value R ε N x q' at h1
  nlinarith

end SmoothRisk
end SL
