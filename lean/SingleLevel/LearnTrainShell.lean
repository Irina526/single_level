import SingleLevel.LearnTrainBall

/-! The two bounds of display (D) of the note for the remainder of the positive part, that is for the
hinge function after its linear part is removed.

* `Sample.outside`: for every `η` the centered empirical mean of the remainder at `u` is at most
  `η max(‖u‖, M N^{-1/2})²` for all `u` in a fixed ball, with probability at least `1 - δ`, if `M` is
  large. This is the bound outside a ball of radius `M N^{-1/2}`. The proof sums the bound for one ball
  over dyadic shells.
* `Sample.inside`: for fixed `M`, `N` times the supremum over the ball of radius `M N^{-1/2}` tends to
  zero in probability.
* `Sample.fixed`: uniform convergence on a fixed ball. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]
variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [MeasurableSpace X]
variable {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ν : Measure X} {Y : ℕ → Ω → X}

/-- A countable union bound with geometric weights. -/
lemma measureReal_iUnion_le_geom {E : ℕ → Set Ω} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, Pr.real (E j) ≤ a * (1 / 4) ^ j) : Pr.real (⋃ j, E j) ≤ 2 * a := by
  have hs : Summable fun j : ℕ => a * (1 / 4 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left a
  have h1 : Pr (⋃ j, E j) ≤ ENNReal.ofReal (∑' j : ℕ, a * (1 / 4 : ℝ) ^ j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (h j)
  have h2 : ∑' j : ℕ, a * (1 / 4 : ℝ) ^ j = a * (4 / 3) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [h2] at h1
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans (by linarith)

/-- **First bound of (D), outside the small ball**, for the remainder of the positive part. -/
theorem Sample.outside (h : Sample Pr ν Y) {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    {w₀ : F} {C ρ : ℝ} (hC : 0 ≤ C) (hq : Quad ν y w₀ C ρ) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M → ∀ N : ℕ, 0 < N → cst F * (M / √N) ≤ ρ →
      Pr.real {ω | ∃ u : F, cst F * (2 * ‖u‖) ≤ ρ ∧
        η * max ‖u‖ (M / √N) ^ 2 < |cen ν Y N (remF y w₀ u) ω|} ≤ δ := by
  have := h.isProbabilityMeasure
  have hc := cst_pos (F := F)
  obtain ⟨K, hK, hb⟩ := h.ball hy hy2 hC hq (η := η / 4) (by positivity)
  set S : ℝ := ∫ x, ‖y x‖ ^ 2 ∂ν with hS
  have hS0 : 0 ≤ S := integral_nonneg fun _ => by positivity
  refine ⟨√(2 * (K * S) / δ) + 1, by positivity, fun M hM N hN hMN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hr0 : 0 < M / √N := by positivity
  set r₀ := M / √N with hr₀
  have hr0sq : N * r₀ ^ 2 = M ^ 2 := by
    rw [hr₀, div_pow, Real.sq_sqrt hN'.le]; field_simp
  set E : ℕ → Set Ω := fun j => {ω | cst F * (2 ^ j * r₀) ≤ ρ ∧ ∃ u : F, ‖u‖ ≤ 2 ^ j * r₀ ∧
    η / 4 * (2 ^ j * r₀) ^ 2 < |cen ν Y N (remF y w₀ u) ω|} with hE
  have hsub : {ω | ∃ u : F, cst F * (2 * ‖u‖) ≤ ρ ∧
      η * max ‖u‖ r₀ ^ 2 < |cen ν Y N (remF y w₀ u) ω|} ⊆ ⋃ j, E j := by
    rintro ω ⟨u, hu, hω⟩
    rw [Set.mem_iUnion]
    rcases le_or_gt ‖u‖ r₀ with h1 | h1
    · refine ⟨0, ?_, u, by simpa using h1, ?_⟩
      · simpa using hMN
      · rw [max_eq_right h1] at hω
        rw [pow_zero, one_mul]
        nlinarith [mul_pos hη (pow_pos hr0 2)]
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := ‖u‖ / r₀) (y := (2 : ℝ))
        (by rw [one_le_div hr0]; exact h1.le) (by norm_num)
      rw [le_div_iff₀ hr0] at hj1
      rw [div_lt_iff₀ hr0] at hj2
      have h2 : (2 : ℝ) ^ (j + 1) * r₀ ≤ 2 * ‖u‖ := by rw [pow_succ]; linarith
      refine ⟨j + 1, (mul_le_mul_of_nonneg_left h2 hc.le).trans hu, u, hj2.le, ?_⟩
      rw [max_eq_left h1.le] at hω
      refine lt_of_le_of_lt ?_ hω
      have h3 : ((2 : ℝ) ^ (j + 1) * r₀) ^ 2 ≤ (2 * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      nlinarith
  have hEj : ∀ j, Pr.real (E j) ≤ K * S / M ^ 2 * (1 / 4) ^ j := by
    intro j
    have hpos : 0 < 2 ^ j * r₀ := by positivity
    by_cases hj : cst F * (2 ^ j * r₀) ≤ ρ
    · have hsubj : E j ⊆ {ω | ∃ u : F, ‖u‖ ≤ 2 ^ j * r₀ ∧
          η / 4 * (2 ^ j * r₀) ^ 2 < |cen ν Y N (remF y w₀ u) ω|} := fun ω hω => hω.2
      refine (measureReal_mono hsubj).trans ((hb _ hpos hj N hN).trans ?_)
      have e : N * (2 ^ j * r₀) ^ 2 = M ^ 2 * 4 ^ j := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
        norm_num
        rw [← hr0sq]; ring
      rw [e]
      have h4 := mul_le_mul_of_nonneg_left (slab_le hy hy2 w₀ (cst F * (2 ^ j * r₀))) hK
      refine (div_le_div_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
      rw [one_div, inv_pow]; field_simp; rw [hS]
    · have : E j = ∅ := by
        ext ω; simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hj h.1
      rw [this, measureReal_empty]; positivity
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_le_geom (by positivity) hEj).trans ?_)
  have h5 : 2 * (K * S) / δ ≤ M ^ 2 := by
    have h6 : √(2 * (K * S) / δ) ≤ M := by linarith
    calc 2 * (K * S) / δ = √(2 * (K * S) / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h6 2
  rw [div_le_iff₀ hδ] at h5
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

/-- The slab mass tends to zero with the width of the slab. -/
lemma tendsto_slab {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) {w₀ : F}
    (h0 : ν {x | ⟪y x, w₀⟫_ℝ = 0} = 0) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun N => slab ν y w₀ (t N)) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun N x => sl w₀ (t N) (y x))
    (f := fun _ => (0 : ℝ)) (fun x => ‖y x‖ ^ 2)
    (fun N => ((measurable_sl w₀ (t N)).comp hy).aestronglyMeasurable) (integrable_normsq hy2)
    (fun N => ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sl_nonneg _ _ _)]; exact sl_le _ _ _)
    (by
      have h1 : ∀ᵐ x ∂ν, ⟪y x, w₀⟫_ℝ ≠ 0 := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [h1] with x hx
      have h2 : Tendsto (fun N => t N * ‖y x‖) atTop (𝓝 0) := by simpa using ht.mul_const ‖y x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2.eventually (gt_mem_nhds (abs_pos.2 hx))] with N hN
      rw [sl, ite_eq_right (not_le.2 hN)])
  simpa [slab] using this

/-- **Second bound of (D), inside the small ball**, for the remainder of the positive part. -/
theorem Sample.inside (h : Sample Pr ν Y) {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    {w₀ : F} (h0 : ν {x | ⟪y x, w₀⟫_ℝ = 0} = 0) {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hq : Quad ν y w₀ C ρ) {η M : ℝ} (hη : 0 < η) (hM : 0 < M) :
    Tendsto (fun N : ℕ => Pr.real {ω | ∃ u : F, ‖u‖ ≤ M / √N ∧
      η * (M / √N) ^ 2 < |cen ν Y N (remF y w₀ u) ω|}) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := h.ball hy hy2 hC hq hη
  have hr : Tendsto (fun N : ℕ => cst F * (M / √N)) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa using (this.const_div_atTop M).const_mul (cst F)
  have h1 : Tendsto (fun N : ℕ => K * slab ν y w₀ (cst F * (M / √N)) / M ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_slab hy hy2 h0 hr).const_mul K).div_const (M ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg) ?_ h1
  filter_upwards [hr.eventually (gt_mem_nhds hρ), eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  refine (hb _ (by positivity) hN.le N hN0).trans (le_of_eq ?_)
  congr 1
  rw [div_pow, Real.sq_sqrt hN'.le]; field_simp

/-- Uniform convergence on a fixed ball. -/
theorem Sample.fixed (h : Sample Pr ν Y) {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    {w₀ : F} {C ρ : ℝ} (hC : 0 ≤ C) (hq : Quad ν y w₀ C ρ) {η r : ℝ} (hη : 0 < η) (hr : 0 < r)
    (hrρ : cst F * r ≤ ρ) :
    Tendsto (fun N : ℕ => Pr.real {ω | ∃ u : F, ‖u‖ ≤ r ∧
      η < |cen ν Y N (remF y w₀ u) ω|}) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := h.ball hy hy2 hC hq (η := η / r ^ 2) (by positivity)
  have h1 : Tendsto (fun N : ℕ => K * slab ν y w₀ (cst F * r) / r ^ 2 / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun N => measureReal_nonneg) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with N hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h2 := hb r hr hrρ N hN0
  rw [div_mul_cancel₀ _ (by positivity)] at h2
  refine h2.trans (le_of_eq ?_)
  field_simp

end SL.Train
