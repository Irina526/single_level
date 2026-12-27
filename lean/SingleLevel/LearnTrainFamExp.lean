import SingleLevel.LearnTrainFam

/-! The expansion of the hinge family, see `LearnTrainFam`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace F] [BorelSpace F]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {Y : ℕ → Ω → X}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

namespace Fam
variable {A : Fam X F E ι}

/-- The sum of the absolute weights. -/
noncomputable def Wt (A : Fam X F E ι) : ℝ := ∑ i, |A.wt i|

lemma Wt_nonneg : 0 ≤ A.Wt := sum_nonneg fun _ _ => abs_nonneg _

lemma sum_wt_le {f : ι → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : ∑ i, |A.wt i| * f i ≤ A.Wt * c := by
  rw [Wt, sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma tendsto_div_sqrt (M : ℝ) : Tendsto (fun N : ℕ => M / √N) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop M

/-- A common constant and radius for the second-order bound. -/
lemma Ok.quad' (h : A.Ok ν) : ∃ C ρ, 0 ≤ C ∧ 0 < ρ ∧ ∀ i, Quad ν A.y (A.w₀ i) C ρ := by
  choose C ρ hC hρ hq using h.quad
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 1, le_rfl, one_pos, fun i => (hι.false i).elim⟩
  obtain ⟨j, hj⟩ := Finite.exists_min ρ
  refine ⟨∑ i, C i, ρ j, sum_nonneg fun i _ => hC i, hρ j, fun i u hu => ?_⟩
  refine (hq i u (hu.trans (hj i))).trans ?_
  gcongr
  exact single_le_sum (f := C) (fun k _ => hC k) (mem_univ i)

/-- **Expansion outside a ball of radius `M N^{-1/2}`**, with the scale `max(‖δ‖, M N^{-1/2})`. The radius
`ρ` depends on `η` only, `M` on `η` and the probability `p`. -/
theorem Ok.exp_out (h : A.Ok ν) (hY : Sample Pr ν Y) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ p > 0, ∃ M₀ > 0, ∀ M, M₀ ≤ M → Ev Pr p fun N ω => ∀ δ, ‖δ‖ ≤ ρ →
      |A.Dd ν Y N δ ω - A.Sc ν Y N δ ω| ≤ η * max ‖δ‖ (M / √N) ^ 2 := by
  have := hY.isProbabilityMeasure
  obtain ⟨C, ρ₀, hC, hρ₀, hq⟩ := h.quad'
  obtain ⟨K, hK, hloc⟩ := h.local
  have hW := A.Wt_nonneg
  have hc := cst_pos (F := F)
  set τ := η / (2 * (A.Wt + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨ρ, hρ, hl⟩ := hloc τ hτ0
  have hK0 : 0 < K := by linarith
  refine ⟨min ρ (ρ₀ / (2 * cst F * K)), by positivity, fun p hp => ?_⟩
  set η' := τ / K ^ 2 with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨M₁, hM₁, hz⟩ := h.ev_zz hY (p := p / 2) (by positivity)
  have ho := fun i => hY.outside h.meas h.mem hC (hq i) hη'0
    (δ := p / 2 / (Fintype.card ι + 1)) (by positivity)
  choose M₂ hM₂ ho using ho
  have hs : 0 ≤ ∑ i, M₂ i := sum_nonneg fun k _ => (hM₂ k).le
  refine ⟨M₁ + ∑ i, M₂ i, by positivity, fun M hM => ?_⟩
  have hMpos : 0 < M := by linarith
  have h1 := hz M (by linarith)
  have h2 : Ev Pr (p / 2) fun N ω => ∀ i, ∀ u : F, cst F * (2 * ‖u‖) ≤ ρ₀ →
      |cen ν Y N (remF A.y (A.w₀ i) u) ω| ≤ η' * max ‖u‖ (M / √N) ^ 2 := by
    have h3 : ∀ i ∈ (univ : Finset ι), Ev Pr (p / 2 / (Fintype.card ι + 1)) fun N ω => ∀ u : F,
        cst F * (2 * ‖u‖) ≤ ρ₀ →
          |cen ν Y N (remF A.y (A.w₀ i) u) ω| ≤ η' * max ‖u‖ (M / √N) ^ 2 := fun i _ => by
      have h4 : ∀ᶠ N : ℕ in atTop, cst F * (M / √N) ≤ ρ₀ := by
        have := (tendsto_div_sqrt M).const_mul (cst F)
        rw [mul_zero] at this
        exact (this.eventually (gt_mem_nhds hρ₀)).mono fun _ h => h.le
      filter_upwards [h4, eventually_gt_atTop 0] with N hN hN0
      have hsub : {ω | ¬ ∀ u : F, cst F * (2 * ‖u‖) ≤ ρ₀ →
          |cen ν Y N (remF A.y (A.w₀ i) u) ω| ≤ η' * max ‖u‖ (M / √N) ^ 2} ⊆
          {ω | ∃ u : F, cst F * (2 * ‖u‖) ≤ ρ₀ ∧
            η' * max ‖u‖ (M / √N) ^ 2 < |cen ν Y N (remF A.y (A.w₀ i) u) ω|} := fun ω hω => by
        simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨u, hu, hω⟩ := hω
        exact ⟨u, hu, hω⟩
      refine (measureReal_mono hsub).trans (ho i M ?_ N hN0 hN)
      linarith [single_le_sum (f := M₂) (fun k _ => (hM₂ k).le) (mem_univ i)]
    refine (ev_finset univ h3).mono ?_ (Eventually.of_forall fun N ω hω i => hω i (mem_univ _))
    rw [card_univ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine (h1.and h2).mono (by linarith) (Eventually.of_forall fun N ω hω δ hδ => ?_)
  obtain ⟨g1, g2⟩ := hω
  set r := max ‖δ‖ (M / √N) with hr
  have hr1 : ‖δ‖ ≤ r := le_max_left _ _
  have hr2 : M / √N ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1
  refine (Dd_sub_Sc_le h N δ ω).trans ?_
  refine (sum_wt_le (c := 2 * τ * r ^ 2) fun i => ?_).trans ?_
  · obtain ⟨l1, l2⟩ := hl δ (hδ.trans (min_le_left _ _)) i
    have h5 : cst F * (2 * ‖A.u i δ‖) ≤ ρ₀ := by
      have h6 := hδ.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h6
      calc cst F * (2 * ‖A.u i δ‖) ≤ cst F * (2 * (K * ‖δ‖)) := by gcongr
        _ = ‖δ‖ * (2 * cst F * K) := by ring
        _ ≤ ρ₀ := h6
    have h7 : max ‖A.u i δ‖ (M / √N) ≤ K * r := max_le (l2.trans (by gcongr))
      (hr2.trans (le_mul_of_one_le_left hr0 hK))
    calc _ ≤ r * (τ * r) + η' * (K * r) ^ 2 := by
          refine add_le_add (mul_le_mul ((g1 i).trans hr2) (l1.trans (by gcongr)) (norm_nonneg _) hr0)
            ((g2 i _ h5).trans ?_)
          have : 0 ≤ max ‖A.u i δ‖ (M / √N) := (norm_nonneg _).trans (le_max_left _ _)
          gcongr
      _ = _ := by rw [hη']; field_simp; ring
  · have h8 : A.Wt * (2 * τ) ≤ η := by
      rw [hτ, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc A.Wt * (2 * τ * r ^ 2) = A.Wt * (2 * τ) * r ^ 2 := by ring
      _ ≤ η * r ^ 2 := by gcongr

/-- **Expansion inside a ball of radius `M N^{-1/2}`**, with an error `o_p(1/N)`. -/
theorem Ok.exp_in (h : A.Ok ν) (hY : Sample Pr ν Y) {η M p : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hp : 0 < p) : Ev Pr p fun N ω => ∀ δ, ‖δ‖ ≤ M / √N →
      |A.Dd ν Y N δ ω - A.Sc ν Y N δ ω| ≤ η * (M / √N) ^ 2 := by
  have := hY.isProbabilityMeasure
  obtain ⟨C, ρ₀, hC, hρ₀, hq⟩ := h.quad'
  obtain ⟨K, hK, hloc⟩ := h.local
  have hK0 : 0 < K := by linarith
  have hW := A.Wt_nonneg
  obtain ⟨M₁, hM₁, hz⟩ := h.ev_zz hY (p := p / 2) (by positivity)
  set σ := η / (2 * (A.Wt + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨ρ, hρ, hl⟩ := hloc (σ * M / M₁) (by positivity)
  have h2 : Ev Pr (p / 2) fun N ω => ∀ i, ∀ u : F, ‖u‖ ≤ K * M / √N →
      |cen ν Y N (remF A.y (A.w₀ i) u) ω| ≤ σ / K ^ 2 * (K * M / √N) ^ 2 := by
    refine ev_all (fun i q hq' => ev_of_tendsto ?_ hq') (by positivity)
    have h3 := hY.inside h.meas h.mem (h.null i) hC hρ₀ (hq i) (η := σ / K ^ 2) (M := K * M)
      (by positivity) (by positivity)
    refine h3.congr fun N => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  have h4 : ∀ᶠ N : ℕ in atTop, M / √N ≤ ρ :=
    ((tendsto_div_sqrt M).eventually (gt_mem_nhds hρ)).mono fun _ h => h.le
  refine ((hz M₁ le_rfl).and h2).mono (by linarith) (h4.mono fun N hN ω hω δ hδ => ?_)
  obtain ⟨g1, g2⟩ := hω
  set r := M / √N with hr
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hδ
  refine (Dd_sub_Sc_le h N δ ω).trans ?_
  refine (sum_wt_le (c := 2 * σ * r ^ 2) fun i => ?_).trans ?_
  · obtain ⟨l1, l2⟩ := hl δ (hδ.trans hN) i
    have h5 : ‖A.u i δ‖ ≤ K * M / √N := by
      rw [mul_div_assoc]; exact l2.trans (by gcongr)
    have h6 : 0 ≤ M₁ / √N := by positivity
    calc _ ≤ M₁ / √N * (σ * M / M₁ * r) + σ / K ^ 2 * (K * M / √N) ^ 2 :=
          add_le_add (mul_le_mul (g1 i) (l1.trans (by gcongr)) (norm_nonneg _) h6) (g2 i _ h5)
      _ = σ * r * r + σ / K ^ 2 * (K * r) ^ 2 := by
          rw [hr]; congr 1
          · field_simp
          · rw [mul_div_assoc]
      _ = _ := by field_simp; ring
  · have h8 : A.Wt * (2 * σ) ≤ η := by
      rw [hσ, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc A.Wt * (2 * σ * r ^ 2) = A.Wt * (2 * σ) * r ^ 2 := by ring
      _ ≤ η * r ^ 2 := by gcongr

/-- **Uniform convergence on a fixed ball.** -/
theorem Ok.exp_fix (h : A.Ok ν) (hY : Sample Pr ν Y) : ∃ ρ > 0, ∀ η > 0, ∀ p > 0,
    Ev Pr p fun N ω => ∀ δ, ‖δ‖ ≤ ρ → |A.Dd ν Y N δ ω| ≤ η := by
  have := hY.isProbabilityMeasure
  obtain ⟨C, ρ₀, hC, hρ₀, hq⟩ := h.quad'
  obtain ⟨K, hK, hloc⟩ := h.local
  have hK0 : 0 < K := by linarith
  have hW := A.Wt_nonneg
  have hc := cst_pos (F := F)
  obtain ⟨ρ, hρ, hl⟩ := hloc 1 one_pos
  set r := ρ₀ / cst F with hr
  have hr0 : 0 < r := by positivity
  refine ⟨min ρ (r / K), by positivity, fun η hη p hp => ?_⟩
  obtain ⟨M₁, hM₁, hz⟩ := h.ev_zz hY (p := p / 2) (by positivity)
  set σ := η / (2 * (A.Wt + 1)) with hσ
  have hσ0 : 0 < σ := by positivity
  have h2 : Ev Pr (p / 2) fun N ω => ∀ i, ∀ u : F, ‖u‖ ≤ r →
      |cen ν Y N (remF A.y (A.w₀ i) u) ω| ≤ σ := by
    refine ev_all (fun i q hq' => ev_of_tendsto ?_ hq') (by positivity)
    have h3 := hY.fixed h.meas h.mem hC (hq i) hσ0 hr0 (le_of_eq (by rw [hr]; field_simp))
    refine h3.congr fun N => ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
  have h4 : ∀ᶠ N : ℕ in atTop, M₁ / √N ≤ σ / r :=
    ((tendsto_div_sqrt M₁).eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  refine ((hz M₁ le_rfl).and h2).mono (by linarith) (h4.mono fun N hN ω hω δ hδ => ?_)
  obtain ⟨g1, g2⟩ := hω
  refine (Dd_le h N δ ω).trans ?_
  refine (sum_wt_le (c := 2 * σ) fun i => ?_).trans ?_
  · obtain ⟨-, l2⟩ := hl δ (hδ.trans (min_le_left _ _)) i
    have h5 : ‖A.u i δ‖ ≤ r := by
      have h6 := hδ.trans (min_le_right _ _)
      rw [le_div_iff₀ hK0] at h6
      linarith
    calc _ ≤ σ / r * r + σ := add_le_add
          (mul_le_mul ((g1 i).trans hN) h5 (norm_nonneg _) (by positivity)) (g2 i _ h5)
      _ = _ := by field_simp; ring
  · rw [hσ, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- The linear part is `O_p(N^{-1/2})`. -/
theorem Ok.ev_Sc (h : A.Ok ν) (hY : Sample Pr ν Y) {p : ℝ} (hp : 0 < p) :
    ∃ M₀ > 0, ∀ M, M₀ ≤ M → Ev Pr p fun N ω => ∀ δ, |A.Sc ν Y N δ ω| ≤ M / √N * ‖δ‖ := by
  have := hY.isProbabilityMeasure
  obtain ⟨M₁, hM₁, hz⟩ := h.ev_zz hY hp
  set K := ∑ i, ‖A.Du i‖ with hK
  have hK0 : 0 ≤ K := sum_nonneg fun i _ => norm_nonneg _
  have hW := A.Wt_nonneg
  refine ⟨M₁ * (A.Wt * K + 1), by positivity, fun M hM => ?_⟩
  refine (hz M₁ le_rfl).mono le_rfl (Eventually.of_forall fun N ω hω δ => ?_)
  rw [Sc_eq h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  refine (sum_wt_le (c := M₁ / √N * (K * ‖δ‖)) fun i => ?_).trans ?_
  · refine (cen_indF_le h.meas h.mem _ _ N ω).trans ?_
    have h5 : ‖A.Du i‖ ≤ K := single_le_sum (f := fun i => ‖A.Du i‖) (fun k _ => norm_nonneg _)
      (mem_univ i)
    refine mul_le_mul (hω i) (((A.Du i).le_opNorm δ).trans (by gcongr)) (norm_nonneg _)
      (by positivity)
  · have h6 : M₁ * (A.Wt * K) ≤ M := by linarith
    calc A.Wt * (M₁ / √N * (K * ‖δ‖)) = M₁ * (A.Wt * K) / √N * ‖δ‖ := by ring
      _ ≤ _ := by gcongr

end Fam
end SL.Train
