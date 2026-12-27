import SingleLevel.LearnTrainShell

/-! Expansion of the centered empirical mean of a weighted sum of hinge functions whose parameters move
with `δ` in a normed space `E`. This is display (D) of the note for the functions `h_s` that occur there.
`Dd δ` is the increment of the centered empirical mean from `0` to `δ`, and `Sc δ` is its linear part,
the centered empirical mean of the derivative. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- `G N` holds with probability at least `1 - p` if `N` is large. `G N` need not be measurable, the
exceptional set is measured by outer measure. -/
def Ev (Pr : Measure Ω) (p : ℝ) (G : ℕ → Ω → Prop) : Prop :=
  ∀ᶠ N in atTop, Pr.real {ω | ¬ G N ω} ≤ p

lemma Ev.and {p q : ℝ} {G G' : ℕ → Ω → Prop} (h : Ev Pr p G) (h' : Ev Pr q G') :
    Ev Pr (p + q) fun N ω => G N ω ∧ G' N ω := by
  filter_upwards [h, h'] with N h1 h2
  refine le_trans ?_ (add_le_add h1 h2)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  exact hω hcon

lemma Ev.mono {p q : ℝ} (hpq : p ≤ q) {G G' : ℕ → Ω → Prop} (h : Ev Pr p G)
    (hG : ∀ᶠ N in atTop, ∀ ω, G N ω → G' N ω) : Ev Pr q G' := by
  filter_upwards [h, hG] with N h1 h2
  have h3 : {ω | ¬ G' N ω} ⊆ {ω | ¬ G N ω} := fun ω hω hc => hω (h2 ω hc)
  exact (measureReal_mono h3).trans (h1.trans hpq)

lemma ev_of_tendsto {G : ℕ → Ω → Prop} (h : Tendsto (fun N => Pr.real {ω | ¬ G N ω}) atTop (𝓝 0))
    {p : ℝ} (hp : 0 < p) : Ev Pr p G := (h.eventually (gt_mem_nhds hp)).mono fun _ h => h.le

lemma tendsto_of_ev {G : ℕ → Ω → Prop} (h : ∀ p > 0, Ev Pr p G) :
    Tendsto (fun N => Pr.real {ω | ¬ G N ω}) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  linarith [hN₀ N hN]

lemma ev_finset {ι : Type*} (s : Finset ι) {p : ℝ} {G : ι → ℕ → Ω → Prop}
    (h : ∀ i ∈ s, Ev Pr p (G i)) : Ev Pr (s.card * p) fun N ω => ∀ i ∈ s, G i N ω := by
  have h1 : ∀ᶠ N in atTop, ∀ i ∈ s, Pr.real {ω | ¬ G i N ω} ≤ p := (eventually_all_finset s).2 h
  filter_upwards [h1] with N hN
  have h2 : {ω | ¬ ∀ i ∈ s, G i N ω} ⊆ ⋃ i ∈ s, {ω | ¬ G i N ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, hω⟩ := hω
    exact Set.mem_iUnion₂.2 ⟨i, hi, hω⟩
  refine (measureReal_mono h2 (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum hN).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]

lemma ev_all {ι : Type*} [Fintype ι] {G : ι → ℕ → Ω → Prop} (h : ∀ i, ∀ p > 0, Ev Pr p (G i))
    {p : ℝ} (hp : 0 < p) : Ev Pr p fun N ω => ∀ i, G i N ω := by
  have h1 := ev_finset (Pr := Pr) (univ : Finset ι) (p := p / (Fintype.card ι + 1)) (G := G)
    fun i _ => h i _ (by positivity)
  refine h1.mono ?_ (Eventually.of_forall fun N ω h i => h i (mem_univ _))
  rw [card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {Y : ℕ → Ω → X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The inner product with `x` on the event that the error exceeds its threshold. -/
noncomputable def indF (y : X → F) (w₀ v : F) (x : X) : ℝ := if 0 < ⟪y x, w₀⟫_ℝ then ⟪y x, v⟫_ℝ else 0

lemma measurable_indF {y : X → F} (hy : Measurable y) (w₀ v : F) : Measurable (indF y w₀ v) :=
  Measurable.ite (measurableSet_lt measurable_const (hy.inner_const (c := w₀)))
    (hy.inner_const (c := v)) measurable_const

lemma memLp_indF {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ v : F) :
    MemLp (indF y w₀ v) 2 ν := by
  refine memLp_of_sq_le (measurable_indF hy w₀ v) ((integrable_normsq hy2).const_mul (‖v‖ ^ 2))
    fun x => ?_
  unfold indF
  split_ifs
  · rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (by rw [mul_comm])) 2
  · rw [zero_pow two_ne_zero]; positivity

/-- `∑_k |E_N[1{…} ⟪y, b_k⟫]|` for an orthonormal basis `b`, a bound for the linear part. -/
noncomputable def zz (ν : Measure X) (Y : ℕ → Ω → X) (y : X → F) (w₀ : F) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ k, |cen ν Y N (indF y w₀ (stdOrthonormalBasis ℝ F k)) ω|

lemma cen_indF_le [IsProbabilityMeasure ν] {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν)
    (w₀ v : F) (N : ℕ) (ω : Ω) :
    |cen ν Y N (indF y w₀ v) ω| ≤ zz ν Y y w₀ N ω * ‖v‖ := by
  set b := stdOrthonormalBasis ℝ F with hb
  have e : indF y w₀ v = fun x => ∑ k, ⟪b k, v⟫_ℝ * indF y w₀ (b k) x := by
    funext x
    unfold indF
    split_ifs
    · rw [← b.sum_inner_mul_inner]
      exact sum_congr rfl fun k _ => mul_comm _ _
    · simp
  have hI : ∀ k, Integrable (indF y w₀ (b k)) ν := fun k =>
    (memLp_indF hy hy2 w₀ _).integrable (by norm_num)
  rw [e, cen_sum N univ (fun k => (hI k).const_mul _), zz, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [cen_const_mul, abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [b.norm_eq_one, one_mul]

/-- A centered empirical mean is `O_p(N^{-1/2})`. -/
lemma Sample.ev_cen (h : Sample Pr ν Y) {f : X → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 ν)
    {p : ℝ} (hp : 0 < p) : ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      Ev Pr p fun N ω => |cen ν Y N f ω| ≤ M / √N := by
  set I := ∫ x, f x ^ 2 ∂ν
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  refine ⟨√(I / p) + 1, by positivity, fun M hM => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := h.cheb hN hf hf2 (t := M / √N) (by positivity)
  refine (measureReal_mono (s₂ := {ω | M / √N ≤ |cen ν Y N f ω|}) fun ω hω => ?_).trans
    (h1.trans ?_)
  · exact (not_le.1 hω).le
  · rw [div_pow, Real.sq_sqrt hN'.le, mul_div_cancel₀ _ hN'.ne', div_le_iff₀ (by positivity)]
    have h2 : I / p ≤ M ^ 2 := by
      calc I / p = √(I / p) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rw [div_le_iff₀ hp] at h2
    linarith

lemma Sample.ev_zz (h : Sample Pr ν Y) {y : X → F} (hy : Measurable y) (hy2 : MemLp y 2 ν) (w₀ : F)
    {p : ℝ} (hp : 0 < p) : ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      Ev Pr p fun N ω => zz ν Y y w₀ N ω ≤ M / √N := by
  set n := Module.finrank ℝ F
  have h1 := fun k => h.ev_cen (measurable_indF hy w₀ (stdOrthonormalBasis ℝ F k))
    (memLp_indF hy hy2 w₀ _) (p := p / (n + 1)) (by positivity)
  choose M₀ hM₀ hM using h1
  have hs : 0 ≤ ∑ k, M₀ k := sum_nonneg fun k _ => (hM₀ k).le
  refine ⟨(n + 1) * (∑ k, M₀ k + 1), by positivity, fun M hMM => ?_⟩
  have h2 := ev_finset (Pr := Pr) univ fun k _ => hM k (∑ k, M₀ k)
    (single_le_sum (fun k _ => (hM₀ k).le) (mem_univ k))
  refine h2.mono ?_ (Eventually.of_forall fun N ω hω => ?_)
  · rw [card_univ, Fintype.card_fin, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  · calc zz ν Y y w₀ N ω ≤ ∑ _k : Fin n, (∑ k, M₀ k) / √N := sum_le_sum fun k hk => hω k hk
      _ = n * (∑ k, M₀ k) / √N := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M / √N := by
          refine div_le_div_of_nonneg_right (le_trans ?_ hMM) (Real.sqrt_nonneg _)
          nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma tendsto_iff_real {A : ℕ → Set Ω} :
    Tendsto (fun N => Pr (A N)) atTop (𝓝 0) ↔ Tendsto (fun N => Pr.real (A N)) atTop (𝓝 0) := by
  rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top]; rfl

/-- Convergence in probability from events of high probability. -/
lemma tendstoInMeasure_of_ev {F : Type*} [NormedAddCommGroup F] {f : ℕ → Ω → F}
    (h : ∀ ε > 0, ∀ p > 0, Ev Pr p fun N ω => ‖f N ω‖ < ε) :
    TendstoInMeasure Pr f atTop fun _ => 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_iff_real.2 ?_
  have := tendsto_of_ev (h ε hε)
  simpa only [not_lt, sub_zero] using this

/-- Two sequences that agree almost everywhere for large `N` have the same limit in probability. -/
lemma tendstoInMeasure_congr_ae {F : Type*} [NormedAddCommGroup F] {f f' : ℕ → Ω → F} {G : Ω → Prop}
    (hG : ∀ᵐ ω ∂Pr, G ω) (hff : ∀ (N : ℕ) ω, G ω → 0 < N → f N ω = f' N ω)
    (h1 : TendstoInMeasure Pr f' atTop fun _ => 0) : TendstoInMeasure Pr f atTop fun _ => 0 := by
  intro ε hε
  refine Tendsto.congr' ?_ (h1 ε hε)
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine measure_congr ?_
  filter_upwards [hG] with ω hω
  rw [hff N ω hω hN]

end SL.Train
