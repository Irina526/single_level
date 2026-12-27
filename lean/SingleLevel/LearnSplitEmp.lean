import SingleLevel.LearnTrainEmp

/-! Empirical processes for a family of sets, elementary. This replaces Lemma 2 of
`research_group/learnmult_theorem/theorem.tex`, whose proof uses the theory of Vapnik-Chervonenkis
classes. The sets `A s` depend on a parameter `s` of a finite-dimensional space, and `A s` and `A s'`
differ only on a set `D s t` ("slab") of probability at most `K t` if `|s - s'| ≤ t`. Then with
probability tending to one `|G(s) - G(s₀)| ≤ η (|s - s₀| + N^{-1/2})` for all `s` near `s₀` at once, where
`G(s)` is the share of the data in `A s` minus its probability.

The proof uses balls of radius `2^j N^{-1/2}`, in each of them a finite net whose size does not depend on
the radius, and Chebyshev's inequality at the points of the net. -/

open scoped ENNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [MeasurableSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sets `A s`, `s` near `s₀`, and the slabs `D s t` that contain the points on which `A s` and `A s'`
differ if `|s - s'| ≤ t`. A slab of width `t` has probability at most `K t`. -/
structure SlabFamily (ν : Measure X) (A : E → Set X) (s₀ : E) (r₁ K : ℝ) (D : E → ℝ → Set X) :
    Prop where
  r_pos : 0 < r₁
  K_nonneg : 0 ≤ K
  meas : ∀ s, MeasurableSet (A s)
  measD : ∀ s t, MeasurableSet (D s t)
  sub : ∀ s s', ‖s - s₀‖ ≤ r₁ → ‖s' - s₀‖ ≤ r₁ → ∀ t, ‖s' - s‖ ≤ t → ∀ x, x ∉ D s t →
    (x ∈ A s ↔ x ∈ A s')
  prob : ∀ s, ‖s - s₀‖ ≤ r₁ → ∀ t, 0 ≤ t → t ≤ r₁ → ν.real (D s t) ≤ K * t

/-- The centered share of the first `N` data points in the set `B`. -/
noncomputable def cenSet (ν : Measure X) (Y : ℕ → Ω → X) (N : ℕ) (B : Set X) (ω : Ω) : ℝ :=
  cen ν Y N (B.indicator 1) ω

variable {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ν : Measure X} {Y : ℕ → Ω → X}
  {A : E → Set X} {D : E → ℝ → Set X} {s₀ : E} {r₁ K : ℝ}

lemma integrable_ind [IsFiniteMeasure ν] {B : Set X} (hB : MeasurableSet B) :
    Integrable (B.indicator (1 : X → ℝ)) ν :=
  (integrable_const (1 : ℝ)).indicator hB

lemma memLp_ind [IsFiniteMeasure ν] {B : Set X} (hB : MeasurableSet B) :
    MemLp (B.indicator (1 : X → ℝ)) 2 ν :=
  (memLp_const (1 : ℝ)).indicator hB.nullMeasurableSet

lemma measurable_ind {B : Set X} (hB : MeasurableSet B) : Measurable (B.indicator (1 : X → ℝ)) :=
  measurable_one.indicator hB

omit [MeasurableSpace X] in
lemma ind_sub_abs_le (B B' : Set X) (x : X) :
    |B.indicator (1 : X → ℝ) x - B'.indicator (1 : X → ℝ) x| ≤ 1 := by
  classical
  rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

omit [MeasurableSpace X] in
lemma ind_congr {B B' : Set X} {x : X} (h : x ∈ B ↔ x ∈ B') :
    B.indicator (1 : X → ℝ) x = B'.indicator (1 : X → ℝ) x := by
  classical
  rw [Set.indicator_apply, Set.indicator_apply]; simp only [h]

/-- One ball. The constant does not depend on `N` or on the radius `r`. -/
lemma SlabFamily.ball [ProperSpace E] (h : SlabFamily ν A s₀ r₁ K D) (hY : Sample Pr ν Y) {η : ℝ}
    (hη : 0 < η) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ r, 0 < r → r ≤ r₁ →
      Pr {ω | ∃ s, ‖s - s₀‖ ≤ r ∧ η * r < |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|} ≤
        ENNReal.ofReal (C / (N * r)) := by
  have := hY.isProbabilityMeasure
  have hK := h.K_nonneg
  obtain ⟨ε, hε, hε1, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * (K * ε) ≤ η / 4 := by
    refine ⟨min 1 (η / (8 * (K + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : K * min 1 (η / (8 * (K + 1))) ≤ (K + 1) * (η / (8 * (K + 1))) := by
      gcongr
      · linarith
      · exact min_le_right _ _
    have h2 : (K + 1) * (η / (8 * (K + 1))) = η / 8 := by field_simp
    linarith
  obtain ⟨F, hF, hFfin, hcov⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls hε
  refine ⟨hFfin.toFinset.card * (32 * K / η ^ 2), by positivity, fun N hN r hr hr1 => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let σ : E → E := fun y => s₀ + r • y
  have hσ : ∀ y ∈ F, ‖σ y - s₀‖ ≤ r := fun y hy => by
    have h1 : ‖y‖ ≤ 1 := by simpa using hF hy
    simp only [σ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  let U : E → Set X := fun y => D (σ y) (ε * r)
  let B₁ : E → Set Ω := fun y => {ω | η * r / 4 ≤ |cen ν Y N
    (fun x => (A (σ y)).indicator (1 : X → ℝ) x - (A s₀).indicator (1 : X → ℝ) x) ω|}
  let B₂ : E → Set Ω := fun y => {ω | η * r / 4 ≤ |cen ν Y N ((U y).indicator 1) ω|}
  have hεr : ε * r ≤ r := by nlinarith
  -- the event lies in the union of the events at the points of the net
  have hsub : {ω | ∃ s, ‖s - s₀‖ ≤ r ∧ η * r < |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|} ⊆
      ⋃ y ∈ hFfin.toFinset, (B₁ y ∪ B₂ y) := by
    rintro ω ⟨s, hs, hbig⟩
    have hmem : r⁻¹ • (s - s₀) ∈ Metric.closedBall (0 : E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hr]; linarith
    obtain ⟨y, hyF, hy⟩ : ∃ y ∈ F, r⁻¹ • (s - s₀) ∈ Metric.ball y ε := by
      simpa using hcov hmem
    have hsy : ‖s - σ y‖ ≤ ε * r := by
      have h1 : s - σ y = r • (r⁻¹ • (s - s₀) - y) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; simp only [σ]; abel
      rw [h1, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      gcongr
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact hy.le
    refine Set.mem_biUnion (hFfin.mem_toFinset.2 hyF) ?_
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [B₁, B₂, Set.mem_ofPred_eq, not_le] at hnot
    have henv : ∀ x, |(A s).indicator (1 : X → ℝ) x - (A (σ y)).indicator (1 : X → ℝ) x| ≤
        1 * (U y).indicator (1 : X → ℝ) x := by
      intro x
      by_cases hx : x ∈ U y
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        exact ind_sub_abs_le _ _ x
      · rw [ind_congr (h.sub (σ y) s ((hσ y hyF).trans hr1) (hs.trans hr1) _ hsy x hx), sub_self,
          abs_zero, one_mul]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h1 : |cenSet ν Y N (A s) ω - cenSet ν Y N (A (σ y)) ω| ≤
        1 * (cenSet ν Y N (U y) ω + 2 * ∫ x, (U y).indicator (1 : X → ℝ) x ∂ν) :=
      cen_sub_le (Y := Y) N (integrable_ind (h.meas s)) (integrable_ind (h.meas (σ y)))
        (integrable_ind (h.measD (σ y) (ε * r))) henv ω
    have h2 : ∫ x, (U y).indicator (1 : X → ℝ) x ∂ν ≤ K * (ε * r) := by
      rw [integral_indicator_one (h.measD _ _)]
      exact h.prob _ ((hσ y hyF).trans hr1) _ (by positivity) (hεr.trans hr1)
    have h3 : 2 * (K * (ε * r)) ≤ η / 4 * r := by
      calc 2 * (K * (ε * r)) = 2 * (K * ε) * r := by ring
        _ ≤ _ := by gcongr
    have h4 : |cenSet ν Y N (A (σ y)) ω - cenSet ν Y N (A s₀) ω| < η * r / 4 := by
      refine lt_of_eq_of_lt (congrArg _ ?_) hnot.1
      exact (cen_sub N (integrable_ind (h.meas _)) (integrable_ind (h.meas _)) ω).symm
    have h5 : cenSet ν Y N (U y) ω < η * r / 4 := (le_abs_self _).trans_lt hnot.2
    have h7 := mul_pos hη hr
    have h6 := abs_sub_le (cenSet ν Y N (A s) ω) (cenSet ν Y N (A (σ y)) ω) (cenSet ν Y N (A s₀) ω)
    linarith
  -- Chebyshev at each point of the net
  have hcheb : ∀ y ∈ F, Pr (B₁ y ∪ B₂ y) ≤ ENNReal.ofReal (32 * K / η ^ 2 / (N * r)) := by
    intro y hy
    have h1 : Pr.real (B₁ y) ≤ K * r / (N * (η * r / 4) ^ 2) := by
      refine (hY.cheb hN ((measurable_ind (h.meas _)).sub (measurable_ind (h.meas _))) ((memLp_ind (h.meas _)).sub (memLp_ind (h.meas _)))
        (by positivity)).trans ?_
      gcongr
      refine le_trans ?_ (h.prob s₀ (by simp [h.r_pos.le]) r hr.le hr1)
      rw [← integral_indicator_one (h.measD _ _)]
      refine integral_mono (((memLp_ind (h.meas _)).sub (memLp_ind (h.meas _))).integrable_sq)
        (integrable_ind (h.measD _ _)) fun x => ?_
      by_cases hx : x ∈ D s₀ r
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, Pi.sub_apply]
        exact (sq_le_one_iff_abs_le_one _).2 (ind_sub_abs_le _ _ x)
      · simp only [Pi.sub_apply]
        rw [ind_congr (h.sub s₀ (σ y) (by simp [h.r_pos.le]) ((hσ y hy).trans hr1) r (hσ y hy) x hx),
          sub_self, sq, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have h2 : Pr.real (B₂ y) ≤ K * r / (N * (η * r / 4) ^ 2) := by
      refine (hY.cheb hN (measurable_ind (h.measD _ _)) (memLp_ind (h.measD _ _))
        (by positivity)).trans ?_
      gcongr
      have h3 : ∀ x, (U y).indicator (1 : X → ℝ) x ^ 2 = (U y).indicator (1 : X → ℝ) x := fun x => by
        by_cases hx : x ∈ U y <;> simp [hx]
      rw [integral_congr_ae (ae_of_all _ h3), integral_indicator_one (h.measD _ _)]
      refine (h.prob _ ((hσ y hy).trans hr1) _ (by positivity) (hεr.trans hr1)).trans ?_
      gcongr
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    field_simp; ring
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun y hy => hcheb y (hFfin.mem_toFinset.1 hy)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Local bound for the empirical process, uniform in `s`.** For every `η > 0`, with probability tending
to one, `|G(s) - G(s₀)| ≤ η (|s - s₀| + N^{-1/2})` for all `s` with `|s - s₀| ≤ r₁ / 2`. -/
theorem SlabFamily.shells [ProperSpace E] (h : SlabFamily ν A s₀ r₁ K D) (hY : Sample Pr ν Y) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun N : ℕ => Pr {ω | ∃ s, ‖s - s₀‖ ≤ r₁ / 2 ∧ η * (‖s - s₀‖ + (√N)⁻¹) <
      |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hball⟩ := h.ball hY (half_pos hη)
  have hr₁ := h.r_pos
  -- the bound of the probability by a geometric series
  have hmain : ∀ N : ℕ, 0 < N → (√N)⁻¹ ≤ r₁ → Pr {ω | ∃ s, ‖s - s₀‖ ≤ r₁ / 2 ∧
      η * (‖s - s₀‖ + (√N)⁻¹) < |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|} ≤
        ENNReal.ofReal (2 * C * (√N)⁻¹) := by
    intro N hN hNr
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hsq : 0 < (√N)⁻¹ := by positivity
    let a : ℕ → ℝ := fun j => 2 ^ j * (√N)⁻¹
    have ha : ∀ j, 0 < a j := fun j => by positivity
    let B : ℕ → Set Ω := fun j => {ω | a j ≤ r₁ ∧ ∃ s, ‖s - s₀‖ ≤ a j ∧
      η / 2 * a j < |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|}
    have hsub : {ω | ∃ s, ‖s - s₀‖ ≤ r₁ / 2 ∧
        η * (‖s - s₀‖ + (√N)⁻¹) < |cenSet ν Y N (A s) ω - cenSet ν Y N (A s₀) ω|} ⊆ ⋃ j, B j := by
      rintro ω ⟨s, hs, hbig⟩
      have hex : ∃ j, ‖s - s₀‖ ≤ a j := by
        obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (‖s - s₀‖ / (√N)⁻¹) (one_lt_two (α := ℝ))
        exact ⟨j, by rw [div_lt_iff₀ hsq] at hj; exact hj.le⟩
      classical
      let j := Nat.find hex
      have hj : ‖s - s₀‖ ≤ a j := Nat.find_spec hex
      have hja : a j ≤ r₁ ∧ a j ≤ 2 * (‖s - s₀‖ + (√N)⁻¹) := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · have : a j = (√N)⁻¹ := by simp [a, h0]
          rw [this]
          exact ⟨hNr, by linarith [norm_nonneg (s - s₀)]⟩
        · have h1 : a (j - 1) < ‖s - s₀‖ :=
            not_le.1 (Nat.find_min hex (Nat.sub_lt h0 one_pos))
          have h2 : a j = 2 * a (j - 1) := by
            simp only [a]
            conv_lhs => rw [← Nat.sub_add_cancel h0, pow_succ]
            ring
          rw [h2]
          exact ⟨by linarith, by linarith⟩
      refine Set.mem_iUnion.2 ⟨j, hja.1, s, hj, lt_of_le_of_lt ?_ hbig⟩
      calc η / 2 * a j ≤ η / 2 * (2 * (‖s - s₀‖ + (√N)⁻¹)) := by gcongr; exact hja.2
        _ = _ := by ring
    have hB : ∀ j, Pr (B j) ≤ ENNReal.ofReal (C * (√N)⁻¹ * (1 / 2) ^ j) := by
      intro j
      by_cases hj : a j ≤ r₁
      · refine (measure_mono (fun ω (hω : ω ∈ B j) => hω.2)).trans ((hball N hN (a j) (ha j) hj).trans ?_)
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have h1 : (N : ℝ) = √N * √N := (Real.mul_self_sqrt hN'.le).symm
        have h2 : √(N : ℝ) ≠ 0 := by positivity
        have h3 : (2 : ℝ) ^ j ≠ 0 := by positivity
        simp only [a]
        rw [one_div, inv_pow]
        rw [div_eq_iff (by positivity)]
        field_simp
        rw [Real.sq_sqrt hN'.le]
      · have : B j = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hj hω.1
        rw [this, measure_empty]; exact zero_le
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((tsum_le_tsum hB).trans ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have hlim : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * C * (√(N : ℝ))⁻¹)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hlim.const_mul (2 * C))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_le_const hr₁] with N h1 h2
  exact hmain N h1 h2

end Learn
end SL

#print axioms SL.Learn.SlabFamily.shells
