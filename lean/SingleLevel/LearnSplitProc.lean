import SingleLevel.LearnSplitCalc
import SingleLevel.LearnSplitEmp
import SingleLevel.LearnSplitSlab

/-! The local bound for the empirical tails `T̂_l(s)`. This is what part (a) of
`research_group/learnmult_theorem/theorem.tex` needs of its Lemma 2, for every spherical law. -/

open scoped InnerProductSpace Matrix NNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `{v | ξ_l(z(s)) > s_l}`. -/
def failSet (S : Setup n m J L d) (l : L) (s : L → ℝ) : Set (V m) := {v | s l < S.err l (S.z s) v}

/-- The unit vector `e` with `ξ_l(z(s)) = ⟪v, e⟫`. -/
noncomputable def dir (S : Setup n m J L d) (l : L) (s : L → ℝ) : V m :=
  (S.P.spread l (S.z s))⁻¹ • S.P.B l (S.z s)

omit [Fintype L] [DecidableEq L] in
lemma err_eq_dir (l : L) (s : L → ℝ) (v : V m) : S.err l (S.z s) v = ⟪v, S.dir l s⟫_ℝ := by
  rw [err, dir, inner_smul_right, div_eq_inv_mul]

omit [Fintype L] [DecidableEq L] in
lemma measurable_err (l : L) (y : V n) : Measurable (S.err l y) := by
  unfold err; fun_prop

omit [Fintype L] [DecidableEq L] in
lemma measurableSet_failSet (l : L) (s : L → ℝ) : MeasurableSet (S.failSet l s) :=
  measurableSet_lt measurable_const (S.measurable_err l _)

omit [Fintype L] [DecidableEq L] in
lemma norm_dir {l : L} {s : L → ℝ} (h : 0 < S.P.spread l (S.z s)) : ‖S.dir l s‖ = 1 := by
  rw [dir, norm_smul, norm_inv, Real.norm_of_nonneg h.le]; exact inv_mul_cancel₀ h.ne'

omit [Fintype L] [DecidableEq L] in
/-- Under the law of the data `ξ_l(z(s))` has the tail `T`. -/
lemma Law.real_failSet (hS : S.Law) {l : L} {s : L → ℝ} (h : 0 < S.P.spread l (S.z s)) :
    S.μ.real (S.failSet l s) = S.T (s l) := by
  simp only [hS.tail _ (norm_dir h) (s l), failSet, err_eq_dir]

omit [Fintype L] [DecidableEq L] in
lemma empTail_eq (x : ℕ → V m) (N : ℕ) (l : L) (s : L → ℝ) :
    S.empTail x N l s = (∑ i ∈ Finset.range N, (S.failSet l s).indicator (1 : (V m) → ℝ) (x i)) / N := by
  classical
  rw [empTail, Finset.card_filter]
  push_cast
  congr 1

/-- `E_l(s) = T̂_l(s) - T(s_l)`. -/
noncomputable def E (S : Setup n m J L d) (x : ℕ → V m) (N : ℕ) (s : L → ℝ) (l : L) : ℝ :=
  S.empTail x N l s - S.T (s l)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

omit [Fintype L] [DecidableEq L] [MeasurableSpace Ω] in
lemma Law.E_eq (hS : S.Law) {s : L → ℝ} {l : L} (h : 0 < S.P.spread l (S.z s)) (N : ℕ) (ω : Ω) :
    S.E (fun i => v i ω) N s l = cenSet S.μ v N (S.failSet l s) ω := by
  have := hS.prob
  rw [E, cenSet, cen, emp, integral_indicator_one (measurableSet_failSet l s), hS.real_failSet h,
    empTail_eq]

lemma Assumption1.spread₀ (h : S.Assumption1) (l : L) : 0 < S.P.spread l (S.z S.s₀) :=
  h.spread_pos.self_of_nhds l

lemma Assumption1.contDiffAt_dir (h : S.Assumption1) (l : L) : ContDiffAt ℝ 1 (S.dir l) S.s₀ := by
  have h1 : ContDiffAt ℝ 1 (fun s => S.P.B l (S.z s)) S.s₀ :=
    (S.P.B l).contDiff.contDiffAt.comp S.s₀ h.smooth_z
  have h2 : S.P.B l (S.z S.s₀) ≠ 0 := norm_pos_iff.1 (h.spread₀ l)
  exact ((h1.norm ℝ h2).inv (h.spread₀ l).ne').smul h1

/-- The sets `{ξ_l(z(s)) > s_l}` form a family with slabs of linear probability. -/
lemma Assumption1.slabFamily (h : S.Assumption1) (hS : S.Law) (l : L) :
    ∃ r₁ K D, SlabFamily S.μ (S.failSet l) S.s₀ r₁ K D := by
  have := hS.prob
  -- the direction is Lipschitz in `s`
  obtain ⟨Λ, U, hU, hΛ⟩ :=
    ((h.contDiffAt_dir l).hasStrictFDerivAt_fderiv (by norm_num)).exists_lipschitzOnWith
  -- the tail is Lipschitz near `s⋆_l`
  obtain ⟨C, W, hW, hC⟩ := (h.strict_tail l).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r₀, hr₀, hW'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨K, hK, t₀, ht₀, hslab⟩ := slab_spherical hS.spherical hS.tail (a₀ := S.s₀ l) (C := C)
    C.coe_nonneg hr₀ (fun x y hx hy => by
      have := hC.dist_le_mul x (hW' (by rwa [Metric.mem_closedBall, Real.dist_eq])) y
        (hW' (by rwa [Metric.mem_closedBall, Real.dist_eq]))
      rwa [Real.dist_eq, Real.dist_eq] at this)
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hU h.spread_pos)
  have hΛ0 : (0 : ℝ) ≤ Λ := Λ.coe_nonneg
  refine ⟨min r₂ (t₀ / (Λ + 1)), K * (Λ + 1), fun s t => {v | |⟪v, S.dir l s⟫_ℝ - s l| ≤
    (Λ + 1) * t * (1 + ‖v‖)}, ?_⟩
  have hball : ∀ s, ‖s - S.s₀‖ ≤ min r₂ (t₀ / (Λ + 1)) →
      s ∈ U ∧ (∀ l, 0 < S.P.spread l (S.z s)) ∧ |s l - S.s₀ l| ≤ t₀ := fun s hs => by
    have h1 := hr₂' (show s ∈ _ by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hs.trans (min_le_left _ _))
    refine ⟨h1.1, h1.2, (norm_le_pi_norm (s - S.s₀) l).trans ((hs.trans (min_le_right _ _)).trans ?_)⟩
    exact div_le_self ht₀.le (by linarith)
  refine ⟨by positivity, by positivity, fun s => measurableSet_failSet l s, fun s t => ?_,
    fun s s' hs hs' t ht v hv => ?_, fun s hs t ht ht' => ?_⟩
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · have h1 : ‖S.dir l s' - S.dir l s‖ ≤ Λ * t := by
      rw [← dist_eq_norm]
      refine (hΛ.dist_le_mul s' (hball s' hs').1 s (hball s hs).1).trans ?_
      rw [dist_eq_norm]; gcongr
    have h2 : |(⟪v, S.dir l s'⟫_ℝ - s' l) - (⟪v, S.dir l s⟫_ℝ - s l)| ≤
        (Λ + 1) * t * (1 + ‖v‖) := by
      have h3 : (⟪v, S.dir l s'⟫_ℝ - s' l) - (⟪v, S.dir l s⟫_ℝ - s l) =
          ⟪v, S.dir l s' - S.dir l s⟫_ℝ - (s' - s) l := by
        rw [inner_sub_right, Pi.sub_apply]; ring
      have h4 : |⟪v, S.dir l s' - S.dir l s⟫_ℝ| ≤ ‖v‖ * (Λ * t) :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      have h5 : |(s' - s) l| ≤ t := (norm_le_pi_norm (s' - s) l).trans ht
      rw [h3]
      refine (abs_sub _ _).trans ?_
      have h6 : 0 ≤ t := (norm_nonneg _).trans ht
      have h7 : 0 ≤ t * ‖v‖ := by positivity
      have h8 : 0 ≤ Λ * t := by positivity
      nlinarith
    have hv : (Λ + 1) * t * (1 + ‖v‖) < |⟪v, S.dir l s⟫_ℝ - s l| := not_le.1 hv
    have h3 := h2.trans_lt hv
    simp only [failSet, Set.mem_ofPred_eq, err_eq_dir]
    rw [abs_lt] at h3
    constructor
    · intro h4
      rw [abs_of_pos (by linarith)] at h3
      linarith [h3.1]
    · intro h4
      by_contra h5
      rw [abs_of_nonpos (by linarith)] at h3
      linarith [h3.2]
  · have h1 := hball s hs
    have h2 := hslab (S.dir l s) (norm_dir (h1.2.1 l)) (s l) h1.2.2 ((Λ + 1) * t) (by positivity) (by
      have := ht'.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith)
    linarith

/-- **Lemma 2 of the note, in the form that part (a) uses.** There is a neighborhood `𝒰` of `s⋆` such that
for every `η > 0`, with probability tending to one,
`|E_l(s) - E_l(s⋆)| ≤ η (|s - s⋆| + N^{-1/2})` for all `s ∈ 𝒰` and all `l`. The neighborhood does not depend
on `η`. -/
theorem Assumption1.emp_local [IsProbabilityMeasure Pr] (h : S.Assumption1) (hS : S.Law)
    (hv : Sample Pr S.μ v) :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ η > 0, Tendsto (fun N : ℕ => Pr {ω | ∃ s ∈ 𝒰, ∃ l,
      η * (‖s - S.s₀‖ + (√N)⁻¹) < |S.E (fun i => v i ω) N s l - S.E (fun i => v i ω) N S.s₀ l|})
      atTop (𝓝 0) := by
  choose r₁ K D hfam using h.slabFamily hS
  let 𝒰 : Set (L → ℝ) := {s | (∀ l, 0 < S.P.spread l (S.z s)) ∧ ∀ l, ‖s - S.s₀‖ ≤ r₁ l / 2}
  have h𝒰 : 𝒰 ∈ 𝓝 S.s₀ := by
    refine h.spread_pos.and (eventually_all.2 fun l => ?_)
    have := Metric.closedBall_mem_nhds S.s₀ (half_pos (hfam l).r_pos)
    filter_upwards [this] with s hs
    rwa [Metric.mem_closedBall, dist_eq_norm] at hs
  refine ⟨𝒰, h𝒰, fun η hη => ?_⟩
  have hsum : Tendsto (fun N : ℕ => ∑ l, Pr {ω | ∃ s, ‖s - S.s₀‖ ≤ r₁ l / 2 ∧
      η * (‖s - S.s₀‖ + (√N)⁻¹) < |cenSet S.μ v N (S.failSet l s) ω -
        cenSet S.μ v N (S.failSet l S.s₀) ω|}) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun l _ => (hfam l).shells hv hη
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun N => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  rintro ω ⟨s, hs, l, hl⟩
  refine Set.mem_iUnion.2 ⟨l, s, hs.2 l, ?_⟩
  rwa [← hS.E_eq (hs.1 l), ← hS.E_eq (h.spread₀ l)]

/-- Chebyshev at `s⋆`: `√N |E_l(s⋆)| < M` for all `l` outside an event of probability at most `|L| / M²`. -/
lemma Assumption1.cheb₀ [IsProbabilityMeasure Pr] (h : S.Assumption1) (hS : S.Law)
    (hv : Sample Pr S.μ v) {N : ℕ} (hN : 0 < N) {M : ℝ} (hM : 0 < M) :
    Pr {ω | ∃ l, M * (√N)⁻¹ ≤ |S.E (fun i => v i ω) N S.s₀ l|} ≤
      ENNReal.ofReal (Fintype.card L / M ^ 2) := by
  have := hS.prob
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : ∀ l, Pr {ω | M * (√N)⁻¹ ≤ |S.E (fun i => v i ω) N S.s₀ l|} ≤
      ENNReal.ofReal (1 / M ^ 2) := fun l => by
    simp only [hS.E_eq (h.spread₀ l)]
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hv.cheb hN (measurable_ind (measurableSet_failSet l _))
      (memLp_ind (measurableSet_failSet l _)) (by positivity)).trans ?_)
    have h2 : ∫ x, (S.failSet l S.s₀).indicator (1 : (V m) → ℝ) x ^ 2 ∂S.μ ≤ 1 := by
      have h3 : ∀ x, (S.failSet l S.s₀).indicator (1 : (V m) → ℝ) x ^ 2 =
          (S.failSet l S.s₀).indicator (1 : (V m) → ℝ) x := fun x => by
        by_cases hx : x ∈ S.failSet l S.s₀ <;> simp [hx]
      rw [integral_congr_ae (ae_of_all _ h3), integral_indicator_one (measurableSet_failSet _ _)]
      exact measureReal_le_one
    calc _ ≤ 1 / (N * (M * (√N)⁻¹) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow, inv_pow, Real.sq_sqrt hN'.le]; field_simp
  have h2 : {ω | ∃ l, M * (√N)⁻¹ ≤ |S.E (fun i => v i ω) N S.s₀ l|} =
      ⋃ l, {ω | M * (√N)⁻¹ ≤ |S.E (fun i => v i ω) N S.s₀ l|} := by ext ω; simp
  rw [h2]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun l _ => h1 l).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.emp_local
