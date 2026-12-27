import SingleLevel.GenericDescent

/-! The critical case of Corollary 20. The lowest cost at a total risk below `ε` is a function that is
monotone along `b + t 1`, so it cannot fall by a multiple of `√t` except on a null set. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A measurable function that is antitone along `v` has bounded difference quotients at almost every
point (Lebesgue's theorem and Fubini's theorem). -/
lemma null_of_drop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}
    (hf : Measurable f) (v : E) (hanti : ∀ x, Antitone fun t : ℝ => f (x + t • v)) :
    μ {x | ∀ M : ℕ, ∃ j : ℕ, f (x + (1 / ((j : ℝ) + 1)) • v) < f x - M * (1 / ((j : ℝ) + 1))} = 0 := by
  set S : Set E :=
    {x | ∀ M : ℕ, ∃ j : ℕ, f (x + (1 / ((j : ℝ) + 1)) • v) < f x - M * (1 / ((j : ℝ) + 1))} with hS
  have hm : MeasurableSet S := by
    have : S = ⋂ M : ℕ, ⋃ j : ℕ,
        {x | f (x + (1 / ((j : ℝ) + 1)) • v) < f x - M * (1 / ((j : ℝ) + 1))} := by
      ext x; simp [hS]
    rw [this]
    refine MeasurableSet.iInter fun M => MeasurableSet.iUnion fun j => measurableSet_lt ?_ ?_
    · exact hf.comp (by fun_prop)
    · exact hf.sub_const _
  have key := ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E v) volume μ hm.compl
    (fun y => by
      have hmono : Monotone fun t : ℝ => -f (y + t • v) := fun _ _ h => neg_le_neg (hanti y h)
      filter_upwards [hmono.ae_differentiableAt] with t ht' hmem
      have ht : DifferentiableAt ℝ (fun t : ℝ => f (y + t • v)) t := by simpa using ht'.neg
      simp only [LinearMap.toSpanSingleton_apply] at hmem
      have hs := ht.hasDerivAt.tendsto_slope_zero_right
      have hj : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun j => by simp only [Set.mem_Ioi]; positivity⟩
      obtain ⟨B, hB⟩ := (hs.comp hj).bddBelow_range
      obtain ⟨j, h1⟩ := hmem ⌈-B⌉₊
      have h2 := hB ⟨j, rfl⟩
      simp only [Function.comp, smul_eq_mul] at h2
      have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      rw [le_inv_mul_iff₀ hpos] at h2
      rw [add_assoc, ← add_smul] at h1
      have h3 : -B ≤ ⌈-B⌉₊ := Nat.le_ceil _
      nlinarith [mul_le_mul_of_nonneg_right h3 hpos.le])
  exact measure_eq_zero_iff_ae_notMem.2 key

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

lemma calm_mono {b b' : L → ℝ} (h : ∀ l, b l ≤ b' l) {z : V n} (hz : P.Calm b z) : P.Calm b' z :=
  fun l => (hz l).imp id fun h' => h'.trans_le (h l)

lemma risk_mono [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {b b' : L → ℝ} (h : ∀ l, b l ≤ b' l)
    (z : V n) : P.risk T b' z ≤ P.risk T b z :=
  Finset.sum_le_sum fun l _ => P.rowRisk_mono hT h l z

open Classical in
/-- The entry of the value function that belongs to the decision `x`. -/
noncomputable def term [Fintype L] (T : ℝ → ℝ) (ε : ℝ) (N : ℕ) (x : V n)
    (q : (L → ℝ) × (V n)) : ℝ :=
  if P.Calm q.1 x ∧ P.risk T q.1 x < ε then ⟪q.2, x⟫_ℝ else N * ‖q.2‖

/-- The lowest cost of the decisions `x i` that have total risk below `ε`. -/
noncomputable def value [Fintype L] (T : ℝ → ℝ) (ε : ℝ) (N : ℕ) (x : ℕ → V n)
    (q : (L → ℝ) × (V n)) : ℝ := ⨅ i, P.term T ε N (x i) q

lemma measurable_term [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) (ε : ℝ) (N : ℕ) (x : V n) :
    Measurable (P.term T ε N x) := by
  have hrow : ∀ l, Measurable fun b : L → ℝ => P.rowRisk T b l x := by
    intro l
    unfold rowRisk
    split_ifs
    · exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply l))
        measurable_const measurable_const
    · refine hT.diff.continuous.measurable.comp ?_
      unfold slack
      exact ((measurable_pi_apply l).sub_const _).div_const _
  have hrisk : Measurable fun b : L → ℝ => P.risk T b x := by
    unfold risk
    exact Finset.measurable_fun_sum _ fun l _ => hrow l
  have hcalm : MeasurableSet {b : L → ℝ | P.Calm b x} := by
    have : {b : L → ℝ | P.Calm b x} =
        ⋂ l, {b | 0 < P.spread l x ∨ ⟪P.a l, x⟫_ℝ < b l} := by ext b; simp [Calm]
    rw [this]
    refine MeasurableSet.iInter fun l => ?_
    by_cases h : 0 < P.spread l x
    · simp [h]
    · simp only [h, false_or]
      exact measurableSet_lt measurable_const (measurable_pi_apply l)
  unfold term
  refine Measurable.ite ?_ ?_ ?_
  · exact measurable_fst (hcalm.inter (measurableSet_lt hrisk measurable_const))
  · exact (measurable_snd.inner measurable_const)
  · exact measurable_const.mul measurable_snd.norm

lemma term_ge [Fintype L] {T : ℝ → ℝ} {ε : ℝ} {N : ℕ} {x : V n} (hx : ‖x‖ ≤ N)
    (q : (L → ℝ) × (V n)) : -(N * ‖q.2‖) ≤ P.term T ε N x q := by
  have h1 : |⟪q.2, x⟫_ℝ| ≤ N * ‖q.2‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr)
  have h2 : 0 ≤ (N : ℝ) * ‖q.2‖ := by positivity
  unfold term
  split_ifs
  · exact (abs_le.1 h1).1
  · linarith

lemma bddBelow_term [Fintype L] {T : ℝ → ℝ} {ε : ℝ} {N : ℕ} {x : ℕ → V n} (hx : ∀ i, ‖x i‖ ≤ N)
    (q : (L → ℝ) × (V n)) : BddBelow (Set.range fun i => P.term T ε N (x i) q) :=
  ⟨-(N * ‖q.2‖), by rintro _ ⟨i, rfl⟩; exact P.term_ge (hx i) q⟩

lemma value_antitone [Fintype L] {T : ℝ → ℝ} (hT : NiceTail T) {ε : ℝ} {N : ℕ} {x : ℕ → V n}
    (hx : ∀ i, ‖x i‖ ≤ N) (q : (L → ℝ) × (V n)) :
    Antitone fun t : ℝ => P.value T ε N x (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))) := by
  intro t t' htt
  refine ciInf_mono (P.bddBelow_term hx _) fun i => ?_
  have hb : ∀ l, (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).1 l ≤
      (q + t' • ((fun _ => 1 : L → ℝ), (0 : V n))).1 l := fun l => by simp [htt]
  have h2 : (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).2 =
      (q + t' • ((fun _ => 1 : L → ℝ), (0 : V n))).2 := by simp
  have h1 : |⟪(q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).2, x i⟫_ℝ| ≤
      N * ‖(q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).2‖ :=
    (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr; exact hx i)
  unfold term
  by_cases h : P.Calm (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).1 (x i) ∧
      P.risk T (q + t • ((fun _ => 1 : L → ℝ), (0 : V n))).1 (x i) < ε
  · rw [ite_eq_left h, ite_eq_left ⟨P.calm_mono hb h.1, (P.risk_mono hT hb _).trans_lt h.2⟩, h2]
  · rw [ite_eq_right h, ← h2]
    split_ifs
    · exact (abs_le.1 h1).2
    · exact le_rfl

/-- **The critical case.** For almost every `(b, c)`, if a direction lowers the cost, keeps the tight
certain constraints and is paid for by a relaxation of the right-hand side of second order, then a
decision with a lower cost and a total risk below `ε` exists. -/
lemma ae_critical [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : NiceTail T) (ε : ℝ) :
    ∀ᵐ q : (L → ℝ) × (V n), ∀ z ∈ P.Z, P.Calm q.1 z → ∀ p : V n,
      (∀ j ∈ tightSet P.d P.δ z, ⟪P.d j, p⟫_ℝ ≤ 0) → ⟪q.2, p⟫_ℝ < 0 →
      (∃ θ : ℝ, 0 < θ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
        P.risk T (fun l => q.1 l + θ * τ ^ 2) (z + τ • p) < ε) →
      ∃ z' ∈ P.Z, P.Calm q.1 z' ∧ P.risk T q.1 z' < ε ∧ ⟪q.2, z'⟫_ℝ < ⟪q.2, z⟫_ℝ := by
  have hdense : ∀ N : ℕ, (P.Z ∩ Metric.closedBall 0 N).Nonempty → ∃ x : ℕ → V n,
      (∀ i, x i ∈ P.Z ∩ Metric.closedBall 0 N) ∧
      ∀ U : Set (V n), IsOpen U → (U ∩ (P.Z ∩ Metric.closedBall 0 N)).Nonempty → ∃ i, x i ∈ U := by
    intro N hN
    have : Nonempty ↥(P.Z ∩ Metric.closedBall (0 : V n) N) := hN.to_subtype
    let w : ℕ → ↥(P.Z ∩ Metric.closedBall (0 : V n) N) := TopologicalSpace.denseSeq _
    refine ⟨fun i => w i, fun i => (w i).2, fun U hU ⟨y, hyU, hy⟩ => ?_⟩
    obtain ⟨_, h1, ⟨i, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq
      ↥(P.Z ∩ Metric.closedBall (0 : V n) N)).inter_open_nonempty _
      (hU.preimage continuous_subtypeVal) ⟨⟨y, hy⟩, hyU⟩
    exact ⟨i, h1⟩
  have : (volume : Measure ((L → ℝ) × (V n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hae : ∀ N : ℕ, ∀ᵐ q : (L → ℝ) × (V n), ∀ hN : (P.Z ∩ Metric.closedBall 0 (N : ℝ)).Nonempty,
      ∃ M : ℕ, ∀ j : ℕ, P.value T ε N (hdense N hN).choose q - M * (1 / ((j : ℝ) + 1)) ≤
        P.value T ε N (hdense N hN).choose
          (q + (1 / ((j : ℝ) + 1)) • ((fun _ => 1 : L → ℝ), (0 : V n))) := by
    intro N
    by_cases hN : (P.Z ∩ Metric.closedBall (0 : V n) (N : ℝ)).Nonempty
    · have hx : ∀ i, ‖(hdense N hN).choose i‖ ≤ N := fun i => by
        simpa using ((hdense N hN).choose_spec.1 i).2
      have h0 := null_of_drop volume (f := P.value T ε N (hdense N hN).choose)
        (Measurable.iInf fun i => P.measurable_term hT ε N _) ((fun _ => 1 : L → ℝ), (0 : V n))
        (P.value_antitone hT hx)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with q hq _
      by_contra hcon
      push Not at hcon
      exact hq hcon
    · exact ae_of_all _ fun q h => absurd h hN
  filter_upwards [ae_all_iff.2 hae] with q hq z hz hcalm p hp hc ⟨θ, hθ, hev⟩
  by_contra hno
  push Not at hno
  obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
  have hne : (P.Z ∩ Metric.closedBall (0 : V n) (N : ℝ)).Nonempty := ⟨z, hz, by simpa using hN.le⟩
  obtain ⟨M, hM⟩ := hq N hne
  obtain ⟨hx, hxd⟩ := (hdense N hne).choose_spec
  set x := (hdense N hne).choose with hxdef
  have hxN : ∀ i, ‖x i‖ ≤ N := fun i => by simpa using (hx i).2
  -- without relaxation the value is at least the cost of `z`
  have hlow : ⟪q.2, z⟫_ℝ ≤ P.value T ε N x q := by
    refine le_ciInf fun i => ?_
    unfold term
    split_ifs with h
    · exact hno _ (hx i).1 h.1 h.2
    · calc ⟪q.2, z⟫_ℝ ≤ ‖q.2‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ N * ‖q.2‖ := by rw [mul_comm]; gcongr
  -- the steps `τ_j = √(h_j / θ)`
  let h : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let τ : ℕ → ℝ := fun j => √(h j / θ)
  have hhpos : ∀ j, 0 < h j := fun j => by simp only [h]; positivity
  have hτ2 : ∀ j, θ * τ j ^ 2 = h j := fun j => by
    simp only [τ]; rw [Real.sq_sqrt (div_pos (hhpos j) hθ).le]; field_simp
  have hτ : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j =>
      Real.sqrt_pos.2 (div_pos (hhpos j) hθ)⟩
    have h1 : Tendsto (fun j : ℕ => h j / θ) atTop (𝓝 (0 / θ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.div_const θ
    have h2 : Tendsto τ atTop (𝓝 √(0 / θ)) := (Real.continuous_sqrt.tendsto _).comp h1
    simpa using h2
  have hline := tendsto_line z p
  have e1 := eventually_feas hz hp
  have e2 := hline.eventually ((P.isOpen_calm q.1).mem_nhds hcalm)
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
  let q' : (L → ℝ) × (V n) := q + h j • ((fun _ => 1 : L → ℝ), (0 : V n))
  have hq1 : q'.1 = fun l => q.1 l + h j := by funext l; simp [q']
  have hq2 : q'.2 = q.2 := by simp [q']
  let U : Set (V n) := {y | P.Calm q'.1 y ∧ P.risk T q'.1 y < ε} ∩
    {y | ⟪q.2, y⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2}
  have hU : IsOpen U := (P.isOpen_low hT q'.1 ε).inter (isOpen_lt (by fun_prop) continuous_const)
  have hmem : z + τ j • p ∈ U := by
    refine ⟨⟨P.calm_mono (fun l => ?_) g2, ?_⟩, ?_⟩
    · rw [hq1]; exact le_add_of_nonneg_right (hhpos j).le
    · rw [hq1]; simpa only [hτ2 j] using g5
    · change ⟪q.2, z + τ j • p⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2
      rw [inner_add_right, inner_smul_right]
      linarith [mul_neg_of_pos_of_neg g6 hc]
  obtain ⟨i, hi⟩ := hxd U hU ⟨_, hmem, g1, by simpa using g3.le⟩
  have hup : P.value T ε N x q' ≤ ⟪q.2, x i⟫_ℝ := by
    refine (ciInf_le (P.bddBelow_term hxN q') i).trans (le_of_eq ?_)
    have hi1 : P.Calm q'.1 (x i) ∧ P.risk T q'.1 (x i) < ε := hi.1
    unfold term
    rw [ite_eq_left hi1, hq2]
  have h1 := hM j
  have h2 : ⟪q.2, x i⟫_ℝ < ⟪q.2, z⟫_ℝ + τ j * ⟪q.2, p⟫_ℝ / 2 := hi.2
  have h3 : (M : ℝ) * h j = M * θ * τ j * τ j := by rw [← hτ2 j]; ring
  change P.value T ε N x q - M * h j ≤ P.value T ε N x q' at h1
  nlinarith

end Ell
end SL
