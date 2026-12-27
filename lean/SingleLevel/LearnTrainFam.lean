import SingleLevel.LearnTrainExp

/-! Weighted sums of hinge functions whose parameters `w₀ i + u i δ` move with `δ`. The three statements
used in part (b) of the note: outside a ball of radius `M N^{-1/2}` (`Fam.exp_out`), inside it
(`Fam.exp_in`), and uniform convergence on a fixed ball (`Fam.exp_fix`). -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {Y : ℕ → Ω → X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- A weighted family of hinge functions. `y` is the feature of a data point. -/
structure Fam (X F E ι : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  y : X → F
  wt : ι → ℝ
  w₀ : ι → F
  u : ι → E → F
  Du : ι → E →L[ℝ] F

/-- The conditions: a second moment, differentiable parameters, a mean of second order of the
remainder, and no mass on the thresholds. -/
structure Fam.Ok (A : Fam X F E ι) (ν : Measure X) : Prop where
  meas : Measurable A.y
  mem : MemLp A.y 2 ν
  u0 : ∀ i, A.u i 0 = 0
  du : ∀ i, HasFDerivAt (A.u i) (A.Du i) 0
  quad : ∀ i, ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ Quad ν A.y (A.w₀ i) C ρ
  null : ∀ i, ν {x | ⟪A.y x, A.w₀ i⟫_ℝ = 0} = 0

namespace Fam
variable (A : Fam X F E ι)

/-- The hinge function `h_{s⋆ + δ}`. -/
noncomputable def hh (δ : E) (x : X) : ℝ := ∑ i, A.wt i * max 0 ⟪A.y x, A.w₀ i + A.u i δ⟫_ℝ

/-- Its derivative at `s⋆` in the direction `δ`. -/
noncomputable def sc (δ : E) (x : X) : ℝ := ∑ i, A.wt i * indF A.y (A.w₀ i) (A.Du i δ) x

/-- The increment `D(s⋆ + δ)` of the centered empirical mean. -/
noncomputable def Dd (ν : Measure X) (Y : ℕ → Ω → X) (N : ℕ) (δ : E) (ω : Ω) : ℝ :=
  cen ν Y N (A.hh δ) ω - cen ν Y N (A.hh 0) ω

/-- Its linear part `⟨ζ_N, δ⟩`. -/
noncomputable def Sc (ν : Measure X) (Y : ℕ → Ω → X) (N : ℕ) (δ : E) (ω : Ω) : ℝ :=
  cen ν Y N (A.sc δ) ω

variable {A}

lemma cen_wsum (N : ℕ) {f : ι → X → ℝ} (hf : ∀ i, Integrable (f i) ν) (a : ι → ℝ) (ω : Ω) :
    cen ν Y N (fun x => ∑ i, a i * f i x) ω = ∑ i, a i * cen ν Y N (f i) ω := by
  rw [cen_sum N univ fun i => (hf i).const_mul _]
  exact sum_congr rfl fun i _ => cen_const_mul _ _ _ _

lemma integrable_pos (h : A.Ok ν) [IsProbabilityMeasure ν] (w : F) :
    Integrable (fun x => max 0 ⟪A.y x, w⟫_ℝ) ν :=
  (integrable_const (0 : ℝ)).sup ((h.mem.inner_const w).integrable (by norm_num))

lemma Ok.integrable_ind [IsProbabilityMeasure ν] (h : A.Ok ν) (w v : F) :
    Integrable (indF A.y w v) ν := (memLp_indF h.meas h.mem w v).integrable (by norm_num)

lemma Ok.integrable_rem [IsProbabilityMeasure ν] (h : A.Ok ν) (w v : F) :
    Integrable (remF A.y w v) ν := (memLp_remF h.meas h.mem w v).integrable (by norm_num)

lemma Sc_eq [IsProbabilityMeasure ν] (h : A.Ok ν) (N : ℕ) (δ : E) (ω : Ω) :
    A.Sc ν Y N δ ω = ∑ i, A.wt i * cen ν Y N (indF A.y (A.w₀ i) (A.Du i δ)) ω :=
  cen_wsum N (fun i => h.integrable_ind _ _) _ ω

lemma Dd_eq [IsProbabilityMeasure ν] (h : A.Ok ν) (N : ℕ) (δ : E) (ω : Ω) :
    A.Dd ν Y N δ ω = ∑ i, A.wt i * (cen ν Y N (indF A.y (A.w₀ i) (A.u i δ)) ω +
      cen ν Y N (remF A.y (A.w₀ i) (A.u i δ)) ω) := by
  unfold Dd hh
  rw [cen_wsum N (fun i => integrable_pos h _), cen_wsum N (fun i => integrable_pos h _),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← cen_sub N (integrable_pos h _) (integrable_pos h _),
    ← cen_add N (h.integrable_ind _ _) (h.integrable_rem _ _)]
  congr 2
  funext x
  rw [h.u0 i, add_zero, inner_add_right, indF, remF, rem]
  ring

/-- The pointwise bound of the error by the linear bound `zz` and the remainder. -/
lemma Dd_sub_Sc_le [IsProbabilityMeasure ν] (h : A.Ok ν) (N : ℕ) (δ : E) (ω : Ω) :
    |A.Dd ν Y N δ ω - A.Sc ν Y N δ ω| ≤ ∑ i, |A.wt i| *
      (zz ν Y A.y (A.w₀ i) N ω * ‖A.u i δ - A.Du i δ‖ +
        |cen ν Y N (remF A.y (A.w₀ i) (A.u i δ)) ω|) := by
  rw [Dd_eq h, Sc_eq h, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : indF A.y (A.w₀ i) (A.u i δ - A.Du i δ) = fun x =>
      indF A.y (A.w₀ i) (A.u i δ) x - indF A.y (A.w₀ i) (A.Du i δ) x := by
    funext x; unfold indF; split_ifs <;> simp [inner_sub_right]
  have h1 := cen_indF_le (Y := Y) h.meas h.mem (A.w₀ i) (A.u i δ - A.Du i δ) N ω
  rw [e, cen_sub N (h.integrable_ind _ _) (h.integrable_ind _ _)] at h1
  calc _ = |(cen ν Y N (indF A.y (A.w₀ i) (A.u i δ)) ω -
        cen ν Y N (indF A.y (A.w₀ i) (A.Du i δ)) ω) +
          cen ν Y N (remF A.y (A.w₀ i) (A.u i δ)) ω| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left h1 _)

lemma Dd_le [IsProbabilityMeasure ν] (h : A.Ok ν) (N : ℕ) (δ : E) (ω : Ω) :
    |A.Dd ν Y N δ ω| ≤ ∑ i, |A.wt i| * (zz ν Y A.y (A.w₀ i) N ω * ‖A.u i δ‖ +
        |cen ν Y N (remF A.y (A.w₀ i) (A.u i δ)) ω|) := by
  rw [Dd_eq h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_left (cen_indF_le h.meas h.mem _ _ N ω) _)) (abs_nonneg _)

lemma zz_nonneg (y : X → F) (w : F) (N : ℕ) (ω : Ω) : 0 ≤ zz ν Y y w N ω :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- All linear bounds are `O_p(N^{-1/2})` at once. -/
lemma Ok.ev_zz (h : A.Ok ν) (hY : Sample Pr ν Y) {p : ℝ} (hp : 0 < p) :
    ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M → Ev Pr p fun N ω => ∀ i, zz ν Y A.y (A.w₀ i) N ω ≤ M / √N := by
  have h1 := fun i => hY.ev_zz h.meas h.mem (A.w₀ i) (p := p / (Fintype.card ι + 1)) (by positivity)
  choose M₀ hM₀ hM using h1
  have hs : 0 ≤ ∑ i, M₀ i := sum_nonneg fun k _ => (hM₀ k).le
  refine ⟨∑ i, M₀ i + 1, by positivity, fun M hMM => ?_⟩
  have h2 := ev_finset (Pr := Pr) univ fun i _ => hM i M (by
    linarith [single_le_sum (f := M₀) (fun k _ => (hM₀ k).le) (mem_univ i)])
  refine h2.mono ?_ (Eventually.of_forall fun N ω hω i => hω i (mem_univ _))
  rw [card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Constants for the parameters near `δ = 0`. -/
lemma Ok.local (h : A.Ok ν) : ∃ K, 1 ≤ K ∧ ∀ τ > 0, ∃ ρ > 0, ∀ δ, ‖δ‖ ≤ ρ → ∀ i,
    ‖A.u i δ - A.Du i δ‖ ≤ τ * ‖δ‖ ∧ ‖A.u i δ‖ ≤ K * ‖δ‖ := by
  refine ⟨∑ i, ‖A.Du i‖ + 1, by linarith [sum_nonneg fun i (_ : i ∈ univ) => norm_nonneg (A.Du i)],
    fun τ hτ => ?_⟩
  have h1 : ∀ᶠ δ in 𝓝 (0 : E), ∀ i, ‖A.u i δ - A.Du i δ‖ ≤ min τ 1 * ‖δ‖ := by
    refine eventually_all.2 fun i => ?_
    have := (h.du i).isLittleO.def (c := min τ 1) (by positivity)
    simpa [h.u0 i] using this
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ρ / 2, by positivity, fun δ hδ i => ?_⟩
  have h2 := hb (y := δ) (by rw [dist_zero_right]; linarith) i
  have h3 : min τ 1 * ‖δ‖ ≤ τ * ‖δ‖ := by gcongr; exact min_le_left _ _
  have h4 : min τ 1 * ‖δ‖ ≤ 1 * ‖δ‖ := by gcongr; exact min_le_right _ _
  refine ⟨h2.trans h3, ?_⟩
  have h5 : ‖A.Du i‖ ≤ ∑ i, ‖A.Du i‖ :=
    single_le_sum (f := fun i => ‖A.Du i‖) (fun k _ => norm_nonneg _) (mem_univ i)
  calc ‖A.u i δ‖ = ‖(A.u i δ - A.Du i δ) + A.Du i δ‖ := by rw [sub_add_cancel]
    _ ≤ ‖A.u i δ - A.Du i δ‖ + ‖A.Du i δ‖ := norm_add_le _ _
    _ ≤ 1 * ‖δ‖ + (∑ i, ‖A.Du i‖) * ‖δ‖ := add_le_add (h2.trans h4)
        (((A.Du i).le_opNorm δ).trans (by gcongr))
    _ = _ := by ring

end Fam
end SL.Train
