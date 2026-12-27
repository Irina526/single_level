import SingleLevel.LearnSplitDet
import SingleLevel.LearnSplitProc

/-! Rate and expansion for every choice of price splits, part (a) of
`research_group/learnmult_theorem/theorem.tex`. The first theorem is deterministic. The second one gives
equation (6) of the note and the expansion of the loss for all price splits in one neighborhood. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- `½ x̂(e)ᵀ ℋ_B x̂(e)`. -/
noncomputable def Q (S : Setup n m J L d) (e : L → ℝ) : ℝ :=
  1 / 2 * (S.xlin e ⬝ᵥ S.restr S.H *ᵥ S.xlin e)

lemma xlin_add (a b : L → ℝ) : S.xlin (a + b) = S.xlin a + S.xlin b := by
  have : (fun l => S.g l / S.p l * (a + b) l) =
      (fun l => S.g l / S.p l * a l) + fun l => S.g l / S.p l * b l := by
    funext l; simp [mul_add]
  rw [xlin, this, Matrix.mulVec_add, Matrix.mulVec_add]; rfl

lemma xlin_smul (c : ℝ) (a : L → ℝ) : S.xlin (c • a) = c • S.xlin a := by
  have : (fun l => S.g l / S.p l * (c • a) l) = c • fun l => S.g l / S.p l * a l := by
    funext l; simp; ring
  rw [xlin, this, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

/-- `e ↦ B x̂(e)` as a continuous linear map. -/
noncomputable def Bx (S : Setup n m J L d) : (L → ℝ) →L[ℝ] (L → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => S.B *ᵥ S.xlin e
      map_add' := fun a b => by rw [xlin_add, Matrix.mulVec_add]
      map_smul' := fun c a => by rw [xlin_smul, Matrix.mulVec_smul]; rfl }

lemma Bx_apply (e : L → ℝ) : S.Bx e = S.B *ᵥ S.xlin e := rfl

lemma Assumption1.exists_Q (h : S.Assumption1) :
    ∃ q : (L → ℝ) →L[ℝ] (L → ℝ) →L[ℝ] ℝ, ∀ e, S.Q e = q e e := by
  obtain ⟨q, hq⟩ := h.exists_quad
  refine ⟨(1 / 2 : ℝ) • q.bilinearComp S.Bx S.Bx, fun e => ?_⟩
  rw [Q, ← quad_restr, hq]; rfl

lemma Q_smul (c : ℝ) (e : L → ℝ) : S.Q (c • e) = c ^ 2 * S.Q e := by
  rw [Q, Q, xlin_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Part (a) without probability.** There is a neighborhood `𝒰` of `s⋆` with the following property.
If a solution `s ∈ 𝒰` has an error `e` that differs from a vector `|E₀| ≤ M a` by at most
`η (|s - s⋆| + a)`, and if `η` and `a` are small, then `s - s⋆ = B x̂(E₀)` up to `ε a` and
`C(s) - C(s⋆) = ½ x̂(E₀)ᵀ ℋ_B x̂(E₀)` up to `ε a²`. Later `a = N^{-1/2}` and `E₀ = E(s⋆)`. -/
theorem Assumption1.det_core [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l) :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ M > 0, ∀ ε > 0, ∃ η > 0, ∃ a₀ > 0, ∀ a, 0 < a → a ≤ a₀ → ∀ s ∈ 𝒰, ∀ θ e E₀,
      S.Sol e s θ → ‖E₀‖ ≤ M * a → ‖e - E₀‖ ≤ η * (‖s - S.s₀‖ + a) →
      |S.cost s - S.cost S.s₀ - S.Q E₀| ≤ ε * a ^ 2 ∧ ‖(s - S.s₀) - S.B *ᵥ S.xlin E₀‖ ≤ ε * a := by
  obtain ⟨𝒰, h𝒰, K, hK, ρ₀, hρ₀, hrate⟩ := h.rate hp
  obtain ⟨q, hq⟩ := h.exists_Q
  refine ⟨𝒰 ∩ Metric.closedBall S.s₀ 1, inter_mem h𝒰 (Metric.closedBall_mem_nhds _ one_pos),
    fun M hM ε hε => ?_⟩
  obtain ⟨ρ₂, hρ₂, hexp⟩ := h.expansion hp hK (η := ε / (8 * (M + 2) ^ 2)) (by positivity)
  set D : ℝ := 2 * K * (M + 2) + 1 with hD
  have hDpos : 0 < D := by positivity
  set Z : ℝ := 3 * (M + 2) * ‖q‖ + ‖S.Bx‖ + 1 with hZ
  have hZpos : 0 < Z := by positivity
  refine ⟨min (min 1 (1 / (2 * K))) (min (ρ₀ / 4) (ε / (2 * D * Z))), by positivity,
    min 1 (min (ρ₀ / (2 * M)) (ρ₂ / (2 * (M + 2)))), by positivity, ?_⟩
  set η := min (min 1 (1 / (2 * K))) (min (ρ₀ / 4) (ε / (2 * D * Z)))
  intro a ha ha₀ s hs θ e E₀ hsol hE₀ heE
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηK : η * K ≤ 1 / 2 := by
    calc η * K ≤ 1 / (2 * K) * K := by
          gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
      _ = 1 / 2 := by field_simp
  have hηρ : η ≤ ρ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηZ : η * D * Z ≤ ε / 2 := by
    calc η * D * Z ≤ ε / (2 * D * Z) * D * Z := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = ε / 2 := by field_simp
  have ha1 : a ≤ 1 := ha₀.trans (min_le_left _ _)
  have ha2 : M * a ≤ ρ₀ / 2 := by
    have := ha₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have ha3 : 2 * (M + 2) * a ≤ ρ₂ := by
    have := ha₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hs1 : ‖s - S.s₀‖ ≤ 1 := by
    have := hs.2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have he : ‖e‖ ≤ ‖E₀‖ + ‖e - E₀‖ := by
    simpa using norm_add_le E₀ (e - E₀)
  have he1 : ‖e‖ ≤ ρ₀ := by
    have h1 : η * (‖s - S.s₀‖ + a) ≤ ρ₀ / 4 * (1 + 1) := by gcongr
    linarith
  obtain ⟨hr1, hr2⟩ := hrate s hs.1 θ e hsol he1
  have he2 : ‖e‖ ≤ 2 * (M + 2) * a := by
    have h1 : η * (‖s - S.s₀‖ + a) ≤ η * (K * ‖e‖ + a) := by gcongr
    have h2 : η * (K * ‖e‖) ≤ 1 / 2 * ‖e‖ := by
      rw [← mul_assoc]; gcongr
    have h3 : η * a ≤ 1 * a := by gcongr
    nlinarith
  have hD' : ‖e - E₀‖ ≤ η * D * a := by
    refine heE.trans ?_
    rw [mul_assoc]
    gcongr
    have : K * ‖e‖ ≤ K * (2 * (M + 2) * a) := by gcongr
    rw [hD]; linarith
  obtain ⟨hx1, hx2⟩ := hexp s θ e hsol hr1 hr2 (he2.trans ha3)
  have hE1 : ‖E₀‖ ≤ (M + 2) * a := hE₀.trans (by gcongr; linarith)
  constructor
  · have h1 : ε / (8 * (M + 2) ^ 2) * ‖e‖ ^ 2 ≤ ε / 2 * a ^ 2 := by
      calc _ ≤ ε / (8 * (M + 2) ^ 2) * (2 * (M + 2) * a) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    have h2 : |S.Q e - S.Q E₀| ≤ ε / 2 * a ^ 2 := by
      rw [hq, hq]
      calc _ ≤ ‖q‖ * ‖e - E₀‖ * (‖e‖ + ‖E₀‖) := quad_diff q e E₀
        _ ≤ ‖q‖ * (η * D * a) * (2 * (M + 2) * a + (M + 2) * a) := by gcongr
        _ = η * D * (3 * (M + 2) * ‖q‖) * a ^ 2 := by ring
        _ ≤ η * D * Z * a ^ 2 := by
            gcongr
            rw [hZ]; linarith [norm_nonneg S.Bx]
        _ ≤ _ := by gcongr
    have h3 : |S.cost s - S.cost S.s₀ - S.Q e| ≤ ε / 2 * a ^ 2 := hx2.trans h1
    calc |S.cost s - S.cost S.s₀ - S.Q E₀|
        = |(S.cost s - S.cost S.s₀ - S.Q e) + (S.Q e - S.Q E₀)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ ε * a ^ 2 := by linarith
  · have h1 : ε / (8 * (M + 2) ^ 2) * ‖e‖ ≤ ε / 2 * a := by
      calc _ ≤ ε / (8 * (M + 2) ^ 2) * (2 * (M + 2) * a) := by gcongr
        _ = ε / 2 * a * (1 / (2 * (M + 2))) := by field_simp; norm_num
        _ ≤ ε / 2 * a * 1 := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
    have h2 : ‖S.B *ᵥ S.xlin e - S.B *ᵥ S.xlin E₀‖ ≤ ε / 2 * a := by
      rw [← Bx_apply, ← Bx_apply, ← map_sub]
      calc _ ≤ ‖S.Bx‖ * ‖e - E₀‖ := S.Bx.le_opNorm _
        _ ≤ ‖S.Bx‖ * (η * D * a) := by gcongr
        _ = η * D * ‖S.Bx‖ * a := by ring
        _ ≤ η * D * Z * a := by
            gcongr
            rw [hZ]
            have : 0 ≤ 3 * (M + 2) * ‖q‖ := by positivity
            linarith
        _ ≤ _ := by gcongr
    calc ‖(s - S.s₀) - S.B *ᵥ S.xlin E₀‖
        = ‖((s - S.s₀) - S.B *ᵥ S.xlin e) + (S.B *ᵥ S.xlin e - S.B *ᵥ S.xlin E₀)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε * a := by linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

lemma tendsto_inv_sqrt : Tendsto (fun N : ℕ => (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Rate and expansion for every choice of price splits.** There is a neighborhood `𝒰` of `s⋆` such that
for every sequence `ρ_N → 0` and every choice `ŝ_N` of price splits in `𝒰`, measurable or not, with
probability tending to one
`|C(ŝ) - C(s⋆) - ½ x̂ᵀ ℋ_B x̂| ≤ ε / N` and `|ŝ - s⋆ - B x̂| ≤ ε N^{-1/2}`, where `x̂ = x̂(E(s⋆))` is the
leading term of equation (6). -/
theorem Assumption1.split_core [IsProbabilityMeasure Pr] [Nonempty L] (h : S.Assumption1) (hS : S.Law)
    (hv : Sample Pr S.μ v) :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
      S.IsPriceSplit S.haz ρ 𝒰 v Pr ŝ → ∀ ε > 0,
      Tendsto (fun N : ℕ => Pr {ω | ¬ (|S.cost (ŝ N ω) - S.cost S.s₀ -
          S.Q (S.E (fun i => v i ω) N S.s₀)| ≤ ε * (√N)⁻¹ ^ 2 ∧
        ‖(ŝ N ω - S.s₀) - S.B *ᵥ S.xlin (S.E (fun i => v i ω) N S.s₀)‖ ≤ ε * (√N)⁻¹)})
        atTop (𝓝 0) := by
  have hp := hS.p_pos h
  obtain ⟨𝒰₁, h𝒰₁, hdet⟩ := h.det_core hp
  obtain ⟨𝒰₂, h𝒰₂, hemp⟩ := h.emp_local hS hv
  refine ⟨𝒰₁ ∩ 𝒰₂, inter_mem h𝒰₁ h𝒰₂, fun ρ hρ ŝ hŝ ε hε => ?_⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  -- choose `M` by Chebyshev
  obtain ⟨M, hM, hMδ⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal (Fintype.card L / M ^ 2) ≤ δ / 2 := by
    have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (Fintype.card L / M ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop (α := ℝ) (two_ne_zero)).const_div_atTop (Fintype.card L : ℝ))
      simpa using this
    obtain ⟨M, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 (δ / 2) (ENNReal.half_pos hδ.ne')).and
      (eventually_gt_atTop 0)).exists
    exact ⟨M, h3, h2⟩
  obtain ⟨η, hη, a₀, ha₀, hdet⟩ := hdet M hM ε hε
  have hsum := (hŝ.add (hemp (η / 2) (half_pos hη)))
  rw [add_zero] at hsum
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hsum (δ / 2) (ENNReal.half_pos hδ.ne'),
    tendsto_inv_sqrt.eventually_le_const ha₀, hρ.eventually_le_const (half_pos hη),
    eventually_gt_atTop 0] with N h1 h2 h3 hN
  have ha : 0 < (√(N : ℝ))⁻¹ := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 hN
    positivity
  have hsub : {ω | ¬ (|S.cost (ŝ N ω) - S.cost S.s₀ -
      S.Q (S.E (fun i => v i ω) N S.s₀)| ≤ ε * (√N)⁻¹ ^ 2 ∧
        ‖(ŝ N ω - S.s₀) - S.B *ᵥ S.xlin (S.E (fun i => v i ω) N S.s₀)‖ ≤ ε * (√N)⁻¹)} ⊆
      ({ω | ¬ S.IsPriceSplitAt S.haz ρ (𝒰₁ ∩ 𝒰₂) (fun i => v i ω) N (ŝ N ω)} ∪
      {ω | ∃ s ∈ 𝒰₂, ∃ l, η / 2 * (‖s - S.s₀‖ + (√N)⁻¹) <
        |S.E (fun i => v i ω) N s l - S.E (fun i => v i ω) N S.s₀ l|}) ∪
      {ω | ∃ l, M * (√N)⁻¹ ≤ |S.E (fun i => v i ω) N S.s₀ l|} := by
    intro ω hω
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨⟨hA, hB⟩, hC⟩ := hno
    refine hω ?_
    have hA : S.IsPriceSplitAt S.haz ρ (𝒰₁ ∩ 𝒰₂) (fun i => v i ω) N (ŝ N ω) := not_not.1 hA
    obtain ⟨θ, hθ, hr⟩ := hA.eq
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hB
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hC
    let r : L → ℝ := S.resid S.haz (fun i => v i ω) N (ŝ N ω) θ
    let e : L → ℝ := S.E (fun i => v i ω) N (ŝ N ω) - r
    refine hdet _ ha h2 (ŝ N ω) hA.mem.1 θ e _ ⟨fun l => ?_, hA.size⟩ ?_ ?_
    · simp only [e, r, resid, E, w, Pi.sub_apply]; ring
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      rw [Real.norm_eq_abs]; exact (hC l).le
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      have h4 := hB (ŝ N ω) hA.mem.2 l
      have h5 : |r l| ≤ η / 2 * (√N)⁻¹ := (hr l).trans (by gcongr)
      rw [Real.norm_eq_abs]
      calc |(e - S.E (fun i => v i ω) N S.s₀) l|
          = |(S.E (fun i => v i ω) N (ŝ N ω) l - S.E (fun i => v i ω) N S.s₀ l) - r l| := by
            simp only [e, Pi.sub_apply]; congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ η / 2 * (‖ŝ N ω - S.s₀‖ + (√N)⁻¹) + η / 2 * (√N)⁻¹ := add_le_add h4 h5
        _ ≤ η * (‖ŝ N ω - S.s₀‖ + (√N)⁻¹) := by nlinarith [norm_nonneg (ŝ N ω - S.s₀)]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add ((measure_union_le _ _).trans h1)
        ((h.cheb₀ hS hv hN hM).trans hMδ)
    _ = δ := ENNReal.add_halves δ

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.det_core
#print axioms SL.Learn.Setup.Assumption1.split_core
