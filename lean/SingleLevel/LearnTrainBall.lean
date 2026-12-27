import SingleLevel.LearnTrainNet

/-! The bound for one ball: the probability that the centered empirical mean of the remainder exceeds
`η r²` somewhere in the ball `‖u‖ ≤ r` is at most a constant times (slab mass) `/ (N r²)`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]
variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [MeasurableSpace X]
variable {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ν : Measure X} {Y : ℕ → Ω → X}

/-- The remainder as a function of the data point `x`. -/
noncomputable def remF (y : X → F) (w₀ u : F) (x : X) : ℝ := rem ⟪y x, w₀⟫_ℝ ⟪y x, u⟫_ℝ

lemma measurable_remF {y : X → F} (hy : Measurable y) (w₀ u : F) : Measurable (remF y w₀ u) :=
  measurable_rem.comp ((hy.inner_const (c := w₀)).prodMk (hy.inner_const (c := u)))

/-- The slab mass, a truncated second moment. -/
noncomputable def slab (ν : Measure X) (y : X → F) (w₀ : F) (t : ℝ) : ℝ := ∫ x, sl w₀ t (y x) ∂ν

lemma integrable_normsq {y : X → F} (hy2 : MemLp y 2 ν) : Integrable (fun x => ‖y x‖ ^ 2) ν := by
  simpa using hy2.integrable_norm_pow (by norm_num)

lemma integrable_sl {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ : F) (t : ℝ) :
    Integrable (fun x => sl w₀ t (y x)) ν := by
  refine (integrable_normsq hy2).mono ((measurable_sl w₀ t).comp hy).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sl_nonneg _ _ _), Real.norm_of_nonneg (by positivity)]
  exact sl_le _ _ _

lemma slab_nonneg (y : X → F) (w₀ : F) (t : ℝ) : 0 ≤ slab ν y w₀ t :=
  integral_nonneg fun _ => sl_nonneg _ _ _

lemma slab_le {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ : F) (t : ℝ) :
    slab ν y w₀ t ≤ ∫ x, ‖y x‖ ^ 2 ∂ν :=
  integral_mono (integrable_sl hy hy2 w₀ t) (integrable_normsq hy2) fun _ => sl_le _ _ _

lemma memLp_of_sq_le {f : X → ℝ} (hf : Measurable f) {g : X → ℝ} (hg : Integrable g ν)
    (h : ∀ x, f x ^ 2 ≤ g x) : MemLp f 2 ν := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    (hg.mono (hf.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (h x).trans (le_abs_self _)

lemma remF_sq_le (y : X → F) (w₀ : F) {t s : ℝ} (hts : t ≤ s) {u : F} (hu : ‖u‖ ≤ t) (x : X) :
    remF y w₀ u x ^ 2 ≤ t ^ 2 * sl w₀ s (y x) := rem_sq_le w₀ hts (y x) hu

lemma memLp_remF {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ u : F) :
    MemLp (remF y w₀ u) 2 ν :=
  memLp_of_sq_le (measurable_remF hy w₀ u) ((integrable_sl hy hy2 w₀ ‖u‖).const_mul (‖u‖ ^ 2))
    fun x => remF_sq_le y w₀ le_rfl le_rfl x

lemma measurable_env {y : X → F} (hy : Measurable y) (w₀ : F) (r : ℝ) :
    Measurable fun x => env ⟪y x, w₀⟫_ℝ r (y x) := by
  unfold env
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_remF hy w₀ _).add (measurable_remF hy w₀ _)

lemma memLp_env {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ : F) {r : ℝ} (hr : 0 ≤ r) :
    MemLp (fun x => env ⟪y x, w₀⟫_ℝ r (y x)) 2 ν :=
  memLp_of_sq_le (measurable_env hy w₀ r) ((integrable_sl hy hy2 w₀ (cst F * r)).const_mul _)
    fun x => env_sq_le w₀ hr (y x)

/-- The mean of the remainder is of second order. -/
def Quad (ν : Measure X) (y : X → F) (w₀ : F) (C ρ : ℝ) : Prop :=
  ∀ u : F, ‖u‖ ≤ ρ → ∫ x, remF y w₀ u x ∂ν ≤ C * ‖u‖ ^ 2

lemma integral_env_le [IsProbabilityMeasure ν] {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    {w₀ : F} {C ρ : ℝ} (hC : 0 ≤ C) (hq : Quad ν y w₀ C ρ) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : cst F * r ≤ ρ) :
    ∫ x, env ⟪y x, w₀⟫_ℝ r (y x) ∂ν ≤ cst F ^ 3 * C * r ^ 2 := by
  have hc := cst_pos (F := F)
  have hcr : 0 ≤ cst F * r := mul_nonneg hc.le hr
  have hI : ∀ u, Integrable (remF y w₀ u) ν := fun u =>
    (memLp_remF hy hy2 w₀ u).integrable (by norm_num)
  have h0 : ∀ k, ∀ s : ℝ, |s| = cst F * r →
      ∫ x, remF y w₀ (s • stdOrthonormalBasis ℝ F k) x ∂ν ≤ C * (cst F * r) ^ 2 := by
    intro k s hs
    have e : ‖s • stdOrthonormalBasis ℝ F k‖ = cst F * r := by
      rw [norm_smul, (stdOrthonormalBasis ℝ F).norm_eq_one, mul_one, Real.norm_eq_abs, hs]
    have := hq (s • stdOrthonormalBasis ℝ F k) (e ▸ hrρ)
    rwa [e] at this
  have e1 : ∫ x, env ⟪y x, w₀⟫_ℝ r (y x) ∂ν = ∑ k,
      (∫ x, remF y w₀ ((cst F * r) • stdOrthonormalBasis ℝ F k) x ∂ν +
        ∫ x, remF y w₀ ((-(cst F * r)) • stdOrthonormalBasis ℝ F k) x ∂ν) := by
    have e0 : (fun x => env ⟪y x, w₀⟫_ℝ r (y x)) = fun x => ∑ k,
        (remF y w₀ ((cst F * r) • stdOrthonormalBasis ℝ F k) x +
          remF y w₀ ((-(cst F * r)) • stdOrthonormalBasis ℝ F k) x) := rfl
    have e2 : ∀ k ∈ (univ : Finset (Fin (Module.finrank ℝ F))), Integrable (fun x =>
        remF y w₀ ((cst F * r) • stdOrthonormalBasis ℝ F k) x +
          remF y w₀ ((-(cst F * r)) • stdOrthonormalBasis ℝ F k) x) ν :=
      fun k _ => (hI _).add (hI _)
    rw [e0, integral_finsetSum _ e2]
    exact sum_congr rfl fun k _ => integral_add (hI _) (hI _)
  rw [e1]
  calc _ ≤ ∑ _k : Fin (Module.finrank ℝ F), (C * (cst F * r) ^ 2 + C * (cst F * r) ^ 2) :=
        sum_le_sum fun k _ => add_le_add (h0 k _ (abs_of_nonneg hcr))
          (h0 k _ (by rw [abs_neg, abs_of_nonneg hcr]))
    _ = 2 * Module.finrank ℝ F * (C * (cst F * r) ^ 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ cst F * (C * (cst F * r) ^ 2) :=
        mul_le_mul_of_nonneg_right (by unfold cst; linarith) (by positivity)
    _ = _ := by ring

/-- A finite net of the unit ball. -/
lemma exists_net {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset F, (∀ x ∈ t, ‖x‖ ≤ 1) ∧ ∀ x : F, ‖x‖ ≤ 1 → ∃ x' ∈ t, ‖x - x'‖ ≤ ε := by
  obtain ⟨t, ht, hfin, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : F) 1) hε
  refine ⟨hfin.toFinset, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using ht (hfin.mem_toFinset.1 hx)
  · have hx' : x ∈ Metric.closedBall (0 : F) 1 := by simpa using hx
    obtain ⟨x', hx'', h⟩ := Set.mem_iUnion₂.1 (hcov hx')
    exact ⟨x', hfin.mem_toFinset.2 hx'', by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 h).le⟩

/-- **The bound for one ball.** The constant `K` depends on `η` and the law and not on `r` and `N`. -/
theorem Sample.ball (h : Sample Pr ν Y) {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    {w₀ : F} {C ρ : ℝ} (hC : 0 ≤ C) (hq : Quad ν y w₀ C ρ) {η : ℝ} (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ r, 0 < r → cst F * r ≤ ρ → ∀ N : ℕ, 0 < N →
      Pr.real {ω | ∃ u : F, ‖u‖ ≤ r ∧ η * r ^ 2 < |cen ν Y N (remF y w₀ u) ω|} ≤
        K * slab ν y w₀ (cst F * r) / (N * r ^ 2) := by
  have := h.isProbabilityMeasure
  have hc := cst_pos (F := F)
  set c := cst F with hcdef
  set A : ℝ := 2 * (c ^ 3 * C) + 1 with hA
  have hApos : 0 < A := by positivity
  obtain ⟨t, ht1, ht2⟩ := exists_net (F := F) (ε := η / (2 * A)) (by positivity)
  refine ⟨t.card * (4 / η ^ 2) + (c * c) ^ 2, by positivity, fun r hr hrρ N hN => ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set U : X → ℝ := fun x => env ⟪y x, w₀⟫_ℝ r (y x) with hU
  have hUI : Integrable U ν := (memLp_env hy hy2 w₀ hr.le).integrable (by norm_num)
  have hUm := integral_env_le hy hy2 hC hq hr.le hrρ
  have hrc : r ≤ c * r := le_mul_of_one_le_left hr.le one_le_cst
  -- the event is contained in finitely many events of Chebyshev type
  have hsub : {ω | ∃ u : F, ‖u‖ ≤ r ∧ η * r ^ 2 < |cen ν Y N (remF y w₀ u) ω|} ⊆
      (⋃ x ∈ t, {ω | η / 2 * r ^ 2 ≤ |cen ν Y N (remF y w₀ (r • x)) ω|}) ∪
        {ω | r ^ 2 ≤ |cen ν Y N U ω|} := by
    rintro ω ⟨u, hu, hω⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨x, hx, hxu⟩ := ht2 (r⁻¹ • u) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]; exact hu)
    have h3 := h1 x hx
    have h4 : ‖u - r • x‖ ≤ η / (2 * A) * r := by
      have : u - r • x = r • (r⁻¹ • u - x) := by rw [smul_sub, smul_inv_smul₀ hr.ne']
      rw [this, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hxu hr.le
    have h5 : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (ht1 x hx)
    have h6 := cen_sub_le (Y := Y) N ((memLp_remF hy hy2 w₀ u).integrable (by norm_num))
      ((memLp_remF hy hy2 w₀ (r • x)).integrable (by norm_num)) hUI
      (fun z => rem_sub_le_env hr.le (by positivity) (y z) hu h5 h4) ω
    have h7 : cen ν Y N U ω + 2 * ∫ x, U x ∂ν ≤ A * r ^ 2 := by
      have := le_abs_self (cen ν Y N U ω)
      rw [hA]; nlinarith
    have h8 : η / (2 * A) * (cen ν Y N U ω + 2 * ∫ x, U x ∂ν) ≤ η / 2 * r ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h9 := abs_sub_abs_le_abs_sub (cen ν Y N (remF y w₀ u) ω) (cen ν Y N (remF y w₀ (r • x)) ω)
    linarith
  have hS := slab_nonneg (ν := ν) y w₀ (c * r)
  have hslab := integrable_sl hy hy2 w₀ (c * r)
  have hE1 : ∀ x ∈ t, Pr.real {ω | η / 2 * r ^ 2 ≤ |cen ν Y N (remF y w₀ (r • x)) ω|} ≤
      4 / η ^ 2 * slab ν y w₀ (c * r) / (N * r ^ 2) := by
    intro x hx
    have h5 : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (ht1 x hx)
    refine (h.cheb hN (measurable_remF hy w₀ _) (memLp_remF hy hy2 w₀ _) (by positivity)).trans ?_
    have h6 : ∫ z, remF y w₀ (r • x) z ^ 2 ∂ν ≤ r ^ 2 * slab ν y w₀ (c * r) := by
      rw [slab, ← integral_const_mul]
      exact integral_mono (memLp_remF hy hy2 w₀ _).integrable_sq (hslab.const_mul _)
        fun z => remF_sq_le y w₀ hrc h5 z
    refine (div_le_div_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num
  have hE2 : Pr.real {ω | r ^ 2 ≤ |cen ν Y N U ω|} ≤
      (c * c) ^ 2 * slab ν y w₀ (c * r) / (N * r ^ 2) := by
    refine (h.cheb hN (measurable_env hy w₀ r) (memLp_env hy hy2 w₀ hr.le) (by positivity)).trans ?_
    have h6 : ∫ z, U z ^ 2 ∂ν ≤ (c * c * r) ^ 2 * slab ν y w₀ (c * r) := by
      rw [slab, ← integral_const_mul]
      exact integral_mono (memLp_env hy hy2 w₀ hr.le).integrable_sq (hslab.const_mul _)
        fun z => env_sq_le w₀ hr.le (y z)
    refine (div_le_div_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
  calc _ ≤ Pr.real ((⋃ x ∈ t, {ω | η / 2 * r ^ 2 ≤ |cen ν Y N (remF y w₀ (r • x)) ω|}) ∪
        {ω | r ^ 2 ≤ |cen ν Y N U ω|}) := measureReal_mono hsub
    _ ≤ Pr.real (⋃ x ∈ t, {ω | η / 2 * r ^ 2 ≤ |cen ν Y N (remF y w₀ (r • x)) ω|}) +
        Pr.real {ω | r ^ 2 ≤ |cen ν Y N U ω|} := measureReal_union_le _ _
    _ ≤ (∑ x ∈ t, Pr.real {ω | η / 2 * r ^ 2 ≤ |cen ν Y N (remF y w₀ (r • x)) ω|}) +
        Pr.real {ω | r ^ 2 ≤ |cen ν Y N U ω|} :=
          add_le_add_left (measureReal_biUnion_finset_le _ _) _
    _ ≤ (∑ _x ∈ t, 4 / η ^ 2 * slab ν y w₀ (c * r) / (N * r ^ 2)) +
        (c * c) ^ 2 * slab ν y w₀ (c * r) / (N * r ^ 2) := add_le_add (sum_le_sum hE1) hE2
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end SL.Train
