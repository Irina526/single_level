import SingleLevel.LearnTrainCompare
import SingleLevel.LearnTrainFamExp

/-! The comparison with random functions. `Stoch` collects what the expansion of the empirical mean gives.
`Stoch.core` says that with high probability every candidate, that is every vector that is no more
expensive than any vector on a level set of `Ĥ`, is `b_N + o(N^{-1/2})`. It covers trained sets and
the minimizers in the proof of existence. -/

open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL.Train

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Random functions `D N` with linear part `ζ N` and the minimizers `b N` of the quadratic. -/
structure Stoch (Pr : Measure Ω) (G : Cfg E) (Ct Ht : E → ℝ) (D : ℕ → E → Ω → ℝ)
    (ζ : ℕ → Ω → E →L[ℝ] ℝ) (b : ℕ → Ω → E) (K Kb ρc : ℝ) : Prop where
  K_nn : 0 ≤ K
  Kb_nn : 0 ≤ Kb
  ρc_pos : 0 < ρc
  /-- second-order expansion of `C + κ H` and first-order expansion of `H` -/
  loc : ∀ ω > 0, ∃ ρ > 0, ∀ δ, ‖δ‖ ≤ ρ →
    |Ct δ + G.κ * Ht δ - 1 / 2 * G.A δ δ| ≤ ω * ‖δ‖ ^ 2 ∧ |Ht δ + G.g δ / G.κ| ≤ K * ‖δ‖ ^ 2
  out : ∀ η > 0, ∃ ρ > 0, ∀ p > 0, ∃ M₀ > 0, ∀ M, M₀ ≤ M → Ev Pr p fun N ω => ∀ δ, ‖δ‖ ≤ ρ →
    |D N δ ω - ζ N ω δ| ≤ η * max ‖δ‖ (M / √N) ^ 2
  inn : ∀ η > 0, ∀ M > 0, ∀ p > 0, Ev Pr p fun N ω => ∀ δ, ‖δ‖ ≤ M / √N →
    |D N δ ω - ζ N ω δ| ≤ η * (M / √N) ^ 2
  lin : ∀ p > 0, ∃ M₀ > 0, ∀ M, M₀ ≤ M → Ev Pr p fun N ω => ‖ζ N ω‖ ≤ M / √N
  isMin : ∀ N ω, G.IsMin (ζ N ω) (b N ω)
  b_le : ∀ N ω, ‖b N ω‖ ≤ Kb * ‖ζ N ω‖
  cont : ∀ N ω, ContinuousOn (fun δ => Ht δ + D N δ ω) (Metric.closedBall 0 ρc)

/-- `δ` is a candidate for the level `cc` at the scale `r₀`. -/
structure Cand (G : Cfg E) (Ct : E → ℝ) (Hh : E → ℝ) (Kg Kc r r₀ : ℝ) (δ : E) (cc : ℝ) : Prop where
  mem : ‖δ‖ ≤ r
  g_le : |G.g δ| ≤ Kg * max ‖δ‖ r₀ ^ 2
  c_le : |cc| ≤ Kc * max ‖δ‖ r₀ ^ 2
  lev : Hh δ ≤ cc
  min : ∀ δ', ‖δ'‖ ≤ r → Hh δ' = cc → Ct δ ≤ Ct δ'

namespace Stoch
variable {G : Cfg E} {Ct Ht : E → ℝ} {D : ℕ → E → Ω → ℝ} {ζ : ℕ → Ω → E →L[ℝ] ℝ} {b : ℕ → Ω → E}
  {K Kb ρc : ℝ}

/-- **The random comparison.** For all small radii `r`, with probability at least `1 - p`, the linear part
and `b_N` are at most `M N^{-1/2}`, `|D| ≤ 2 max(‖δ‖, M N^{-1/2})²` on the ball, and every candidate `δ`
is within `θ N^{-1/2}` of `b_N` with a cost within `θ / N` of `Φ(b_N) - κ cc`. -/
theorem core (h : Stoch Pr G Ct Ht D ζ b K Kb ρc) {Kg Kc : ℝ} (hKg : 0 ≤ Kg) (hKc : 0 ≤ Kc) :
    ∃ ρ₀ > 0, ρ₀ ≤ ρc ∧ ∀ r > 0, r ≤ ρ₀ → ∀ p > 0, ∃ M₀ > 0, ∀ M, M₀ ≤ M → ∀ θ > 0,
      Ev Pr p fun N ω => ‖ζ N ω‖ ≤ M / √N ∧ ‖b N ω‖ ≤ M / √N ∧
        (∀ δ, ‖δ‖ ≤ r → |D N δ ω| ≤ 2 * max ‖δ‖ (M / √N) ^ 2) ∧
        ∀ δ cc, Cand G Ct (fun x => Ht x + D N x ω) Kg Kc r (M / √N) δ cc →
          ‖δ - b N ω‖ ≤ θ / √N ∧
            |Ct δ - (G.Phi (ζ N ω) (b N ω) - G.κ * cc)| ≤ θ / N := by
  have hK := h.K_nn
  have hKb := h.Kb_nn
  obtain ⟨ε₁, hε₁, H1⟩ := G.compare hK hKg hKc one_pos
  obtain ⟨ρ₁, hρ₁, L1⟩ := h.loc ε₁ hε₁
  obtain ⟨ρ₂, hρ₂, O1⟩ := h.out (min ε₁ 1) (by positivity)
  have hρc := h.ρc_pos
  refine ⟨min (min ε₁ ρc) (min ρ₁ ρ₂), by positivity, (min_le_left _ _).trans (min_le_right _ _),
    fun r hr hrρ p hp => ?_⟩
  have r1 : r ≤ ε₁ := hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : r ≤ ρc := hrρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r3 : r ≤ ρ₁ := hrρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r4 : r ≤ ρ₂ := hrρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M₁, hM₁, O2⟩ := O1 (p / 3) (by positivity)
  obtain ⟨M₂, hM₂, Z1⟩ := h.lin (p / 3) (by positivity)
  refine ⟨M₁ + 4 * (Kb + 1) * M₂, by positivity, fun M hM θ hθ => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM1 : M₁ ≤ M := by have : 0 ≤ 4 * (Kb + 1) * M₂ := by positivity
                          linarith
  have hM2 : 4 * (Kb + 1) * M₂ ≤ M := by linarith
  -- second application, at the scale `2 M N^{-1/2}`
  set θ' := min (θ / (2 * M)) (θ / (4 * M ^ 2)) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  obtain ⟨ε₂, hε₂, H2⟩ := G.compare hK hKg hKc hθ'0
  obtain ⟨ρ₃, hρ₃, L2⟩ := h.loc ε₂ hε₂
  have I1 := h.inn ε₂ hε₂ (2 * M) (by positivity) (p / 3) (by positivity)
  have hlim : ∀ c > 0, ∀ᶠ N : ℕ in atTop, 2 * M / √N ≤ c := fun c hc =>
    ((Fam.tendsto_div_sqrt (2 * M)).eventually (gt_mem_nhds hc)).mono fun _ h => h.le
  refine (((O2 M hM1).and (Z1 M₂ le_rfl)).and I1).mono (by linarith) ?_
  filter_upwards [hlim r hr, hlim ε₂ hε₂, hlim ρ₃ hρ₃, eventually_gt_atTop 0]
    with N n1 n2 n3 n4 ω hω
  obtain ⟨⟨o, z⟩, i⟩ := hω
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 n4
  have hsq : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  set q := M / √(N : ℝ) with hq
  have hq0 : 0 < q := by positivity
  have e2 : 2 * M / √(N : ℝ) = 2 * q := by rw [hq]; ring
  rw [e2] at n1 n2 n3
  have hzq : 4 * (Kb + 1) * ‖ζ N ω‖ ≤ q := by
    calc 4 * (Kb + 1) * ‖ζ N ω‖ ≤ 4 * (Kb + 1) * (M₂ / √N) := by gcongr
      _ = 4 * (Kb + 1) * M₂ / √N := by ring
      _ ≤ q := by rw [hq]; gcongr
  have hz0 := norm_nonneg (ζ N ω)
  have hKz : 0 ≤ Kb * ‖ζ N ω‖ := by positivity
  have g1 : ‖ζ N ω‖ ≤ q := by nlinarith
  have g2 : ‖b N ω‖ ≤ q / 4 := by
    have := h.b_le N ω
    nlinarith
  have hD : ∀ δ, ‖δ‖ ≤ r → |D N δ ω| ≤ 2 * max ‖δ‖ q ^ 2 := fun δ hδ => by
    have h1 := o δ (hδ.trans r4)
    have h2 : |ζ N ω δ| ≤ max ‖δ‖ q * max ‖δ‖ q := ((ζ N ω).le_opNorm δ).trans
      (mul_le_mul (g1.trans (le_max_right _ _)) (le_max_left _ _) (norm_nonneg _)
        (hq0.le.trans (le_max_right _ _)))
    have h3 : min ε₁ 1 * max ‖δ‖ q ^ 2 ≤ 1 * max ‖δ‖ q ^ 2 := by gcongr; exact min_le_right _ _
    calc |D N δ ω| = |(D N δ ω - ζ N ω δ) + ζ N ω δ| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by nlinarith)
  refine ⟨g1, by linarith, hD, fun δ cc hc => ?_⟩
  -- first application
  have N1 : Near G Ct Ht (fun x => D N x ω) (ζ N ω) K ε₁ ε₁ q r :=
    { q := fun x hx => (L1 x (hx.trans r3)).1
      l := fun x hx => (L1 x (hx.trans r3)).2
      d := fun x hx => (o x (hx.trans r4)).trans (by gcongr; exact min_le_left _ _)
      cont := (h.cont N ω).mono (Metric.closedBall_subset_closedBall r2) }
  obtain ⟨k1, -⟩ := H1 Ct Ht _ _ _ _ _ _ cc _ δ N1 le_rfl le_rfl r1 hq0 (by linarith) hc.mem
    (h.isMin N ω) g2 g1 hc.g_le hc.c_le hc.lev hc.min
  have k2 : ‖δ‖ ≤ 2 * q := by
    have h4 : ‖δ‖ ≤ ‖δ - b N ω‖ + ‖b N ω‖ := by simpa using norm_add_le (δ - b N ω) (b N ω)
    linarith
  -- second application
  have hmax : max ‖δ‖ q ^ 2 ≤ max ‖δ‖ (2 * q) ^ 2 := by
    have : max ‖δ‖ q ≤ max ‖δ‖ (2 * q) := max_le_max le_rfl (by linarith)
    have h0 : 0 ≤ max ‖δ‖ q := hq0.le.trans (le_max_right _ _)
    gcongr
  have N2 : Near G Ct Ht (fun x => D N x ω) (ζ N ω) K ε₂ ε₂ (2 * q) (2 * q) :=
    { q := fun x hx => (L2 x (hx.trans n3)).1
      l := fun x hx => (L2 x (hx.trans n3)).2
      d := fun x hx => by
        have h5 := i x (by rw [e2]; exact hx)
        rw [e2] at h5
        rwa [max_eq_right hx]
      cont := (h.cont N ω).mono (Metric.closedBall_subset_closedBall (n1.trans r2)) }
  obtain ⟨m1, m2⟩ := H2 Ct Ht _ _ _ _ _ _ cc _ δ N2 le_rfl le_rfl n2 (by positivity) le_rfl k2
    (h.isMin N ω) (by linarith) (by linarith) (hc.g_le.trans (by gcongr))
    (hc.c_le.trans (by gcongr)) hc.lev fun δ' hδ' => hc.min δ' (hδ'.trans n1)
  constructor
  · refine m1.trans ?_
    calc θ' * (2 * q) ≤ θ / (2 * M) * (2 * q) := by gcongr; exact min_le_left _ _
      _ = θ / √N := by rw [hq]; field_simp
  · refine m2.trans ?_
    calc θ' * (2 * q) ^ 2 ≤ θ / (4 * M ^ 2) * (2 * q) ^ 2 := by gcongr; exact min_le_right _ _
      _ = θ / N := by
          rw [hq, mul_pow, div_pow, Real.sq_sqrt hN'.le]; field_simp; norm_num

end Stoch
namespace Cfg
variable {G : Cfg E}

/-- The set `{Ĥ ≤ c}` contains a multiple of `u`. -/
lemma exists_le_level {Ht D : E → ℝ} {K Kc r₀ cc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc) (hr0 : 0 < r₀)
    (hu : G.κ * (K + 2 + Kc) * r₀ * ‖G.u‖ ≤ 1)
    (hL : ∀ δ, ‖δ‖ ≤ r₀ → |Ht δ + G.g δ / G.κ| ≤ K * ‖δ‖ ^ 2)
    (hD : ∀ δ, ‖δ‖ ≤ r₀ → |D δ| ≤ 2 * max ‖δ‖ r₀ ^ 2) (hc : |cc| ≤ Kc * r₀ ^ 2) :
    ∃ δ, ‖δ‖ ≤ r₀ ∧ G.g δ = G.κ * (K + 2 + Kc) * r₀ ^ 2 ∧ Ht δ + D δ ≤ cc := by
  have hκ := G.κ_pos
  set Λ := G.κ * (K + 2 + Kc) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have h1 : ‖(Λ * r₀ ^ 2) • G.u‖ ≤ r₀ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc Λ * r₀ ^ 2 * ‖G.u‖ = (Λ * r₀ * ‖G.u‖) * r₀ := by ring
      _ ≤ 1 * r₀ := by gcongr
      _ = r₀ := one_mul _
  have h2 : G.g ((Λ * r₀ ^ 2) • G.u) = Λ * r₀ ^ 2 := by rw [map_smul, G.gu, smul_eq_mul, mul_one]
  refine ⟨(Λ * r₀ ^ 2) • G.u, h1, h2, ?_⟩
  have h3 := hL _ h1
  have h4 := hD _ h1
  rw [h2, show Λ * r₀ ^ 2 / G.κ = (K + 2 + Kc) * r₀ ^ 2 by rw [hΛ]; field_simp] at h3
  rw [max_eq_right h1] at h4
  have h5 : K * ‖(Λ * r₀ ^ 2) • G.u‖ ^ 2 ≤ K * r₀ ^ 2 := by gcongr
  rw [abs_le] at h3 h4 hc
  linarith [h3.2, h4.2, hc.1]

/-- A cheapest vector of `{Ĥ ≤ c}` is a candidate. -/
lemma cand_of_min {Ct Ht D : E → ℝ} {K Kc K₂ r r₀ cc : ℝ} (hK : 0 ≤ K) (hKc : 0 ≤ Kc) (hK₂ : 0 ≤ K₂)
    (hr0 : 0 < r₀) (hrr : r₀ ≤ r) (hu : G.κ * (K + 2 + Kc) * r₀ * ‖G.u‖ ≤ 1)
    (hL : ∀ δ, ‖δ‖ ≤ r → |Ht δ + G.g δ / G.κ| ≤ K * ‖δ‖ ^ 2)
    (hD : ∀ δ, ‖δ‖ ≤ r → |D δ| ≤ 2 * max ‖δ‖ r₀ ^ 2)
    (hC : ∀ δ, ‖δ‖ ≤ r → |Ct δ - G.g δ| ≤ K₂ * ‖δ‖ ^ 2) (hc : |cc| ≤ Kc * r₀ ^ 2) {δ : E}
    (hδ : ‖δ‖ ≤ r) (hle : Ht δ + D δ ≤ cc)
    (hmin : ∀ δ', ‖δ'‖ ≤ r → Ht δ' + D δ' ≤ cc → Ct δ ≤ Ct δ') :
    Cand G Ct (fun x => Ht x + D x) (G.κ * (K + 2 + Kc) + 2 * K₂) Kc r r₀ δ cc := by
  have hκ := G.κ_pos
  obtain ⟨δ₁, h1, h2, h3⟩ := exists_le_level hK hKc hr0 hu (fun x hx => hL x (hx.trans hrr))
    (fun x hx => hD x (hx.trans hrr)) hc
  set q := max ‖δ‖ r₀ with hq
  have q0 : r₀ ^ 2 ≤ q ^ 2 := by gcongr; exact le_max_right _ _
  have q1 : ‖δ‖ ^ 2 ≤ q ^ 2 := by gcongr; exact le_max_left _ _
  refine ⟨hδ, ?_, hc.trans (by gcongr), hle, fun δ' hδ' he => hmin δ' hδ' he.le⟩
  have h4 := hmin δ₁ (h1.trans hrr) h3
  have h5 := hC δ hδ
  have h6 := hC δ₁ (h1.trans hrr)
  have h7 := hL δ hδ
  have h8 := hD δ hδ
  have h9 : K₂ * ‖δ‖ ^ 2 ≤ K₂ * q ^ 2 := by gcongr
  have h10 : K₂ * ‖δ₁‖ ^ 2 ≤ K₂ * q ^ 2 := by
    gcongr; exact h1.trans (le_max_right _ _)
  have h11 : K * ‖δ‖ ^ 2 ≤ K * q ^ 2 := by gcongr
  have h12 : Kc * r₀ ^ 2 ≤ Kc * q ^ 2 := by gcongr
  have h13 : G.κ * (K + 2 + Kc) * r₀ ^ 2 ≤ G.κ * (K + 2 + Kc) * q ^ 2 := by gcongr
  have h14 : 0 ≤ K₂ * q ^ 2 := by positivity
  rw [abs_le] at h5 h6 h7 h8 hc ⊢
  constructor
  · have h15 : -(G.g δ / G.κ) ≤ (K + 2 + Kc) * q ^ 2 := by linarith [h7.1, h8.1, hc.2]
    have h16 : -G.g δ ≤ G.κ * ((K + 2 + Kc) * q ^ 2) := by
      have := mul_le_mul_of_nonneg_left h15 hκ.le
      have e : G.κ * -(G.g δ / G.κ) = -G.g δ := by field_simp
      linarith
    linarith
  · linarith [h5.1, h6.2]

end Cfg

end SL.Train
