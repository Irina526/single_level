import SingleLevel.LearnSplitLimit

/-! Existence of price splits, part (a) of `research_group/learnmult_theorem/theorem.tex`, and part (a) as
one theorem. The price split is found by the inverse function theorem for the map `F` of the note at the
error `E(s⋆)`. -/

open scoped InnerProductSpace Matrix ENNReal
open Filter Topology MeasureTheory ProbabilityTheory SL.Train

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- A family of events whose probabilities tend to zero for every fixed `ε > 0` allows a sequence
`ρ_N → 0` in place of `ε`. This is the last sentence of the paragraph on existence in the note. -/
lemma exists_slow {A : ℕ → ℝ → ℝ≥0∞} (hA : ∀ ε > 0, Tendsto (fun N => A N ε) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, (∀ N, 0 < ρ N) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun N => A N (ρ N)) atTop (𝓝 0) := by
  have h1 : ∀ k : ℕ, ∃ N₀, ∀ N ≥ N₀, A N (1 / (k + 1)) ≤ ENNReal.ofReal (1 / (k + 1)) := fun k =>
    eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (hA _ (by positivity)) _
      (ENNReal.ofReal_pos.2 (by positivity)))
  choose N₀ hN₀ using h1
  classical
  let k : ℕ → ℕ := fun N => Nat.findGreatest (fun k => N₀ k ≤ N) N
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop (max K (N₀ K))] with N hN
    exact Nat.le_findGreatest ((le_max_left _ _).trans hN) ((le_max_right _ _).trans hN)
  have hρ : Tendsto (fun N => 1 / ((k N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨fun N => 1 / ((k N : ℝ) + 1), fun N => by positivity, hρ, ?_⟩
  have h2 : Tendsto (fun N => ENNReal.ofReal (1 / ((k N : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hρ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (N₀ 0)] with N hN
  exact hN₀ (k N) N (Nat.findGreatest_spec (P := fun k => N₀ k ≤ N) (Nat.zero_le _) hN)

namespace Setup
variable {n m d : ℕ} {J L : Type*} [Fintype L] [DecidableEq L] {S : Setup n m J L d}

/-- **Solutions by the inverse function theorem.** For every small error `e` there is a solution
`(s, θ) = σ(e)` with `s ∈ 𝒩`, `θ > 0` and `|s - s⋆| ≤ K |e|`, and it depends on `e` in a measurable way. -/
lemma Assumption1.solution_map [Nonempty L] (h : S.Assumption1) (hp : ∀ l, 0 < S.p l)
    {𝒩 : Set (L → ℝ)} (h𝒩 : 𝒩 ∈ 𝓝 S.s₀) :
    ∃ K > 0, ∃ ρ > 0, ∃ σ : (L → ℝ) → (L → ℝ) × ℝ, Measurable σ ∧ (∀ e, (σ e).1 ∈ 𝒩) ∧
      ∀ e, ‖e‖ < ρ → S.Sol e (σ e).1 (σ e).2 ∧ 0 < (σ e).2 ∧ ‖(σ e).1 - S.s₀‖ ≤ K * ‖e‖ := by
  obtain ⟨𝒰, h𝒰, K, hK, ρ₀, hρ₀, hrate⟩ := h.rate hp
  have hF : HasStrictFDerivAt S.F (h.eF hp : ((L → ℝ) × ℝ) →L[ℝ] ((L → ℝ) × ℝ)) (S.s₀, S.κ⁻¹) := by
    rw [h.eF_coe hp]; exact h.strict_F hp
  let Φ := hF.toOpenPartialHomeomorph S.F
  have hF₀ : S.F (S.s₀, S.κ⁻¹) = (0, S.R S.s₀) := (h.sol₀ hp).F_eq
  have htar : ((0 : L → ℝ), S.R S.s₀) ∈ Φ.target := by
    rw [← hF₀]; exact hF.image_mem_toOpenPartialHomeomorph_target
  have hsrc : (S.s₀, S.κ⁻¹) ∈ Φ.source := hF.mem_toOpenPartialHomeomorph_source
  have hinv₀ : Φ.symm (0, S.R S.s₀) = (S.s₀, S.κ⁻¹) := by
    rw [← hF₀]; exact Φ.left_inv hsrc
  let ι : (L → ℝ) → (L → ℝ) × ℝ := fun e => (e, S.R S.s₀)
  have hι : Continuous ι := by fun_prop
  -- a ball on which everything is fine
  have hgood : ∀ᶠ e in 𝓝 (0 : L → ℝ), ι e ∈ Φ.target ∧
      Φ.symm (ι e) ∈ (𝒩 ∩ 𝒰) ×ˢ Set.Ioi (0 : ℝ) := by
    have h1 : ∀ᶠ y in 𝓝 ((0 : L → ℝ), S.R S.s₀), y ∈ Φ.target ∧
        Φ.symm y ∈ (𝒩 ∩ 𝒰) ×ˢ Set.Ioi (0 : ℝ) := by
      refine Filter.Eventually.and (Φ.open_target.eventually_mem htar) ?_
      have h2 := Φ.symm.continuousAt htar
      refine h2.eventually_mem ?_
      rw [hinv₀]
      exact prod_mem_nhds (inter_mem h𝒩 h𝒰) (Ioi_mem_nhds (inv_pos.2 h.κ_pos))
    exact (hι.tendsto 0).eventually h1
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  classical
  let σ : (L → ℝ) → (L → ℝ) × ℝ := (Metric.ball (0 : L → ℝ) ρ₁).piecewise
    (fun e => Φ.symm (ι e)) fun _ => (S.s₀, S.κ⁻¹)
  have hcont : ContinuousOn (fun e => Φ.symm (ι e)) (Metric.ball (0 : L → ℝ) ρ₁) :=
    Φ.continuousOn_symm.comp hι.continuousOn fun e he => (hball e he).1
  refine ⟨K, hK, min ρ₁ ρ₀, lt_min hρ₁ hρ₀, σ, ?_, fun e => ?_, fun e he => ?_⟩
  · exact hcont.measurable_piecewise continuousOn_const Metric.isOpen_ball.measurableSet
  · by_cases h1 : e ∈ Metric.ball (0 : L → ℝ) ρ₁
    · simp only [σ, Set.piecewise_eq_of_mem _ _ _ h1]; exact (hball e h1).2.1.1
    · simp only [σ, Set.piecewise_eq_of_notMem _ _ _ h1]; exact mem_of_mem_nhds h𝒩
  · have h1 : e ∈ Metric.ball (0 : L → ℝ) ρ₁ := by
      rw [mem_ball_zero_iff]; exact he.trans_le (min_le_left _ _)
    have h2 : σ e = Φ.symm (ι e) := Set.piecewise_eq_of_mem _ _ _ h1
    have h3 : S.F (σ e) = (e, S.R S.s₀) := by
      rw [h2]; exact Φ.right_inv (hball e h1).1
    have h4 : S.Sol e (σ e).1 (σ e).2 := by
      refine ⟨fun l => ?_, congrArg Prod.snd h3⟩
      have := congrFun (congrArg Prod.fst h3) l
      simp only [F] at this
      linarith
    have h5 := (hball e h1).2
    rw [← h2] at h5
    exact ⟨h4, h5.2, (hrate _ h5.1.2 _ _ h4 (he.le.trans (min_le_right _ _))).1⟩

omit [Fintype L] [DecidableEq L] in
lemma measurable_E {Ω : Type*} [MeasurableSpace Ω] {v : ℕ → Ω → V m} (hv : ∀ i, Measurable (v i))
    (N : ℕ) (s : L → ℝ) : Measurable fun ω => S.E (fun i => v i ω) N s := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [E, empTail_eq]
  exact ((Finset.measurable_sum _ fun i _ =>
    (measurable_ind (measurableSet_failSet l s)).comp (hv i)).div_const _).sub_const _

/-- `C` of a measurable choice near `s⋆` is measurable. -/
lemma Assumption1.exists_cost_measurable (h : S.Assumption1) :
    ∃ W ∈ 𝓝 S.s₀, ∀ {Ω : Type*} [MeasurableSpace Ω] {f : Ω → L → ℝ}, Measurable f →
      (∀ ω, f ω ∈ W) → Measurable fun ω => S.cost (f ω) := by
  have h1 : ∀ᶠ s in 𝓝 S.s₀, ContinuousAt S.cost s :=
    (h.smooth_cost.eventually (by norm_num)).mono fun s hs => hs.continuousAt
  obtain ⟨W, hW, hWo, hsW⟩ := eventually_nhds_iff.1 h1
  refine ⟨W, hWo.mem_nhds hsW, fun {Ω} _ {f} hf hfW => ?_⟩
  classical
  have h2 : Measurable (W.piecewise S.cost fun _ => 0) :=
    ContinuousOn.measurable_piecewise (fun s hs => (hW s hs).continuousWithinAt) continuousOn_const
      hWo.measurableSet
  have h3 : (fun ω => S.cost (f ω)) = (W.piecewise S.cost fun _ => 0) ∘ f :=
    funext fun ω => (Set.piecewise_eq_of_mem _ _ _ (hfW ω)).symm
  rw [h3]
  exact h2.comp hf

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} {v : ℕ → Ω → V m}

/-- **Theorem 1(a) of the note, existence.** In every neighborhood `𝒩` of `s⋆` there is, with probability
tending to one, a price split, and it can be chosen as a random vector `ŝ_N`. It has remainders at most
`ρ₀_N N^{-1/2}` for one fixed sequence `ρ₀_N → 0`, so it is a price split for every sequence `ρ_N` that is
at least `ρ₀_N` for large `N`. -/
theorem Assumption1.price_split_exists [Nonempty L] (h : S.Assumption1) (hS : S.Law)
    (hv : IsSample S.μ v Pr) {𝒩 : Set (L → ℝ)} (h𝒩 : 𝒩 ∈ 𝓝 S.s₀) :
    ∃ ρ₀ : ℕ → ℝ, (∀ N, 0 < ρ₀ N) ∧ Tendsto ρ₀ atTop (𝓝 0) ∧ ∃ ŝ : ℕ → Ω → L → ℝ,
      (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
      ∀ ρ : ℕ → ℝ, (∀ᶠ N in atTop, ρ₀ N ≤ ρ N) → S.IsPriceSplit S.haz ρ 𝒩 v Pr ŝ := by
  have := hS.prob
  have : IsProbabilityMeasure Pr := (hv.law 0).isProbabilityMeasure
  have hp := hS.p_pos h
  obtain ⟨v', hv', hvv⟩ := hv.exists_measurable
  obtain ⟨𝒰₂, h𝒰₂, hemp⟩ := h.emp_local hS hv'
  obtain ⟨W, hW, hcost⟩ := h.exists_cost_measurable
  obtain ⟨K, hK, ρσ, hρσ, σ, hσm, hσ𝒩, hσ⟩ := h.solution_map hp (inter_mem (inter_mem h𝒩 h𝒰₂) hW)
  let ŝ : ℕ → Ω → L → ℝ := fun N ω => (σ (S.E (fun i => v' i ω) N S.s₀)).1
  have hŝm : ∀ N, Measurable (ŝ N) := fun N =>
    (hσm.comp (measurable_E hv'.meas N S.s₀)).fst
  -- for every fixed `ε` the vector `ŝ_N` is a price split with remainders at most `ε N^{-1/2}`
  have hfix : ∀ ε > 0, Tendsto (fun N => Pr {ω | ¬ S.IsPriceSplitAt S.haz (fun _ => ε) 𝒩
      (fun i => v' i ω) N (ŝ N ω)}) atTop (𝓝 0) := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    obtain ⟨M, hM, hMδ⟩ : ∃ M : ℝ, 0 < M ∧ ENNReal.ofReal (Fintype.card L / M ^ 2) ≤ δ / 2 := by
      have h1 : Tendsto (fun M : ℝ => ENNReal.ofReal (Fintype.card L / M ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal
          ((tendsto_pow_atTop (α := ℝ) (two_ne_zero)).const_div_atTop (Fintype.card L : ℝ))
        simpa using this
      obtain ⟨M, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 (δ / 2) (ENNReal.half_pos hδ.ne')).and
        (eventually_gt_atTop 0)).exists
      exact ⟨M, h3, h2⟩
    have hη : 0 < ε / (K * M + 1) := by positivity
    filter_upwards [ENNReal.tendsto_nhds_zero.1 (hemp _ hη) (δ / 2) (ENNReal.half_pos hδ.ne'),
      tendsto_inv_sqrt.eventually_lt_const (show 0 < ρσ / M by positivity),
      eventually_gt_atTop 0] with N h1 h2 hN
    have ha : 0 < (√(N : ℝ))⁻¹ := by
      have : (0 : ℝ) < N := Nat.cast_pos.2 hN
      positivity
    have hsub : {ω | ¬ S.IsPriceSplitAt S.haz (fun _ => ε) 𝒩 (fun i => v' i ω) N (ŝ N ω)} ⊆
        {ω | ∃ s ∈ 𝒰₂, ∃ l, ε / (K * M + 1) * (‖s - S.s₀‖ + (√N)⁻¹) <
          |S.E (fun i => v' i ω) N s l - S.E (fun i => v' i ω) N S.s₀ l|} ∪
        {ω | ∃ l, M * (√N)⁻¹ ≤ |S.E (fun i => v' i ω) N S.s₀ l|} := by
      intro ω hω
      by_contra hno
      simp only [Set.mem_union, not_or] at hno
      obtain ⟨hB, hC⟩ := hno
      refine hω ?_
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hB
      simp only [Set.mem_ofPred_eq, not_exists, not_le] at hC
      set e₀ := S.E (fun i => v' i ω) N S.s₀ with he₀
      have he : ‖e₀‖ ≤ M * (√N)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
        rw [Real.norm_eq_abs]; exact (hC l).le
      have he' : ‖e₀‖ < ρσ := by
        refine he.trans_lt ?_
        rw [lt_div_iff₀ hM] at h2; linarith
      obtain ⟨hsol, hθ, hdist⟩ := hσ e₀ he'
      refine ⟨(hσ𝒩 e₀).1.1, hsol.2, (σ e₀).2, hθ, fun l => ?_⟩
      have h3 := hB (σ e₀).1 (hσ𝒩 e₀).1.2 l
      have h4 : S.resid S.haz (fun i => v' i ω) N (σ e₀).1 (σ e₀).2 l =
          S.E (fun i => v' i ω) N (σ e₀).1 l - e₀ l := by
        have := hsol.1 l
        rw [w] at this
        rw [resid, this, E]; ring
      change |S.resid S.haz (fun i => v' i ω) N (σ e₀).1 (σ e₀).2 l| ≤ ε * (√N)⁻¹
      rw [h4]
      refine h3.trans ?_
      calc ε / (K * M + 1) * (‖(σ e₀).1 - S.s₀‖ + (√N)⁻¹)
          ≤ ε / (K * M + 1) * (K * (M * (√N)⁻¹) + (√N)⁻¹) := by
            gcongr; exact hdist.trans (by gcongr)
        _ = ε * (√N)⁻¹ := by field_simp
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add h1 ((h.cheb₀ hS hv' hN hM).trans hMδ)
      _ = δ := ENNReal.add_halves δ
  obtain ⟨ρ₀, hρ₀, hρ₀', hlim⟩ := exists_slow hfix
  refine ⟨ρ₀, hρ₀, hρ₀', ŝ, hŝm, fun N => hcost (hŝm N) fun ω => (hσ𝒩 _).2, fun ρ hρ => ?_⟩
  have h1 : S.IsPriceSplit S.haz ρ 𝒩 v' Pr ŝ := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hρ] with N hN
    refine measure_mono fun ω hω hc => hω ⟨hc.mem, hc.size, ?_⟩
    obtain ⟨θ, hθ, hr⟩ := hc.eq
    exact ⟨θ, hθ, fun l => (hr l).trans (by gcongr)⟩
  exact h1.congr (hvv.mono fun ω hω => hω.symm)

/-- **Theorem 1(a) of the note.** Under Assumption 1, for elliptical data and with the hazards `ω = λ`,
there is a neighborhood `𝒰` of `s⋆` such that for every neighborhood `𝒩 ⊆ 𝒰`, compact or not, the following
holds.
* If `ρ_N → 0` slowly enough, then with probability tending to one there is a price split in `𝒩`, and it
  can be chosen as a random vector.
* For every sequence `ρ_N → 0` and every choice `ŝ_N` of price splits in `𝒩` with measurable `C(ŝ_N)`,
  `N [C(ŝ_N) - C(s⋆)] ⇒ ½ Xᵀ ℋ_B X` with `X ~ N(0, 𝒜_B⁻¹ Γ_B 𝒜_B⁻¹)`.

Nothing else is assumed. The covariance of the data is not used, and the law of `v` need not have
moments. -/
theorem Assumption1.theorem1a [Nonempty L] (h : S.Assumption1) (hS : S.Law)
    (hv : IsSample S.μ v Pr) [IsProbabilityMeasure Pr] {Ω' : Type*} [MeasurableSpace Ω']
    {Pr' : Measure Ω'} [IsProbabilityMeasure Pr'] {X : Ω' → V d}
    (hX : HasLaw X (multivariateGaussian 0 (S.covX S.Gam)) Pr') :
    ∃ 𝒰 ∈ 𝓝 S.s₀, ∀ 𝒩 ∈ 𝓝 S.s₀, 𝒩 ⊆ 𝒰 →
      (∃ ρ₀ : ℕ → ℝ, (∀ N, 0 < ρ₀ N) ∧ Tendsto ρ₀ atTop (𝓝 0) ∧
        ∀ ρ : ℕ → ℝ, (∀ᶠ N in atTop, ρ₀ N ≤ ρ N) → ∃ ŝ : ℕ → Ω → L → ℝ,
          (∀ N, Measurable (ŝ N)) ∧ (∀ N, Measurable fun ω => S.cost (ŝ N ω)) ∧
            S.IsPriceSplit S.haz ρ 𝒩 v Pr ŝ) ∧
      ∀ ρ : ℕ → ℝ, Tendsto ρ atTop (𝓝 0) → ∀ ŝ : ℕ → Ω → L → ℝ,
        S.IsPriceSplit S.haz ρ 𝒩 v Pr ŝ → (∀ N, AEMeasurable (fun ω => S.cost (ŝ N ω)) Pr) →
        TendstoInDistribution (fun (N : ℕ) ω => (N : ℝ) * (S.cost (ŝ N ω) - S.cost S.s₀)) atTop
          (fun ω => S.half (X ω)) (fun _ => Pr) Pr' := by
  obtain ⟨𝒰, h𝒰, hlim⟩ := h.price_split_limit hS hv
  refine ⟨𝒰, h𝒰, fun 𝒩 h𝒩 h𝒩𝒰 => ⟨?_, fun ρ hρ ŝ hŝ hm => hlim ρ hρ ŝ (hŝ.mono h𝒩𝒰) hm hX⟩⟩
  obtain ⟨ρ₀, h1, h2, ŝ, h3, h4, h5⟩ := h.price_split_exists hS hv h𝒩
  exact ⟨ρ₀, h1, h2, fun ρ hρ => ⟨ŝ, h3, h4, h5 ρ hρ⟩⟩

end Setup
end Learn
end SL

#print axioms SL.Learn.Setup.Assumption1.price_split_exists
#print axioms SL.Learn.Setup.Assumption1.theorem1a
