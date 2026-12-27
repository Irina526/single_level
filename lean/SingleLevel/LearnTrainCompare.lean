import SingleLevel.LearnTrainDet

/-! The main deterministic comparison, see `LearnTrainDet`. -/

open Filter Topology Set

namespace SL.Train
namespace Cfg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Cfg E}

/-- One step of the comparison at the scale `r = max(‖δ‖, r₀)`. -/
lemma compare_step (G : Cfg E) {K Kg Kc θ : ℝ} (hK : 0 ≤ K) (hKg : 0 ≤ Kg) (hKc : 0 ≤ Kc)
    (hθ : 0 < θ) : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ∀ (Ct Ht D : E → ℝ) (ζ : E →L[ℝ] ℝ) (ω η r₀ ρ r cc : ℝ)
      (b δ : E), Near G Ct Ht D ζ K ω η r₀ ρ → ω ≤ ε → η ≤ ε → ρ ≤ ε → 0 < r₀ → r₀ ≤ r → r ≤ ρ →
      ‖δ‖ ≤ r → G.IsMin ζ b → ‖b‖ ≤ r₀ / 2 → ‖ζ‖ ≤ r₀ → |G.g δ| ≤ Kg * r ^ 2 → |cc| ≤ Kc * r ^ 2 →
      Ht δ + D δ ≤ cc → (∀ δ', ‖δ'‖ ≤ ρ → Ht δ' + D δ' = cc → Ct δ ≤ Ct δ') →
      ‖δ - b‖ ≤ θ * r ∧ |Ct δ - (G.Phi ζ b - G.κ * cc)| ≤ θ * r ^ 2 := by
  have hκ := G.κ_pos
  have hcp := G.c_pos
  have hU := norm_nonneg G.u
  set Λ := G.κ * (K + 2 + Kc) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have he1 := G.ee_nonneg hKg
  have he2 := G.ee_nonneg hΛ0
  set S := 2 * Λ * ‖G.u‖ + 2 * Kg * ‖G.u‖ + (2 + 2 * G.κ + G.ee Kg + G.ee Λ) with hS
  have hS1 : 1 ≤ S := by
    have h1 : 0 ≤ 2 * Λ * ‖G.u‖ := by positivity
    have h2 : 0 ≤ 2 * Kg * ‖G.u‖ := by positivity
    linarith
  set τ := min 1 (min (θ / 2) (G.c * θ ^ 2 / 8)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτ2 : τ ≤ θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ3 : τ ≤ G.c * θ ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hSε : S * (τ / S) = τ := by field_simp
  have hεpos : 0 < τ / S := by positivity
  have hε1 : τ / S ≤ 1 := (div_le_self hτ0.le hS1).trans hτ1
  refine ⟨τ / S, hεpos, hε1, ?_⟩
  set ε := τ / S with hε
  intro Ct Ht D ζ ω η r₀ ρ r cc b δ h hω hη hρ hr0 hr0r hrρ hδ hb hbr hζ hgδ hcc hlev hmin
  have hr : 0 < r := hr0.trans_le hr0r
  have hρ0 : 0 < ρ := hr.trans_le hrρ
  have hr2 : 0 < r ^ 2 := by positivity
  have hρ1 : ρ ≤ 1 := hρ.trans hε1
  -- the constants
  have c1 : 2 * Λ * ‖G.u‖ * ρ ≤ τ := by
    calc 2 * Λ * ‖G.u‖ * ρ ≤ S * ε := by
          have : 2 * Λ * ‖G.u‖ ≤ S := by
            have h2 : 0 ≤ 2 * Kg * ‖G.u‖ := by positivity
            linarith
          gcongr
      _ = τ := hSε
  have c2 : 2 * Kg * ‖G.u‖ * ρ ≤ τ := by
    calc 2 * Kg * ‖G.u‖ * ρ ≤ S * ε := by
          have : 2 * Kg * ‖G.u‖ ≤ S := by
            have h2 : 0 ≤ 2 * Λ * ‖G.u‖ := by positivity
            linarith
          gcongr
      _ = τ := hSε
  -- the approximation of the cost by the quadratic
  have happ : ∀ x, ‖x‖ ≤ r → |Ct x + G.κ * (Ht x + D x) - G.Phi ζ x| ≤
      (ε + G.κ * ε) * r ^ 2 := by
    intro x hx
    have h1 := h.q x (hx.trans hrρ)
    have h2 := h.d x (hx.trans hrρ)
    have h3 : ω * ‖x‖ ^ 2 ≤ ε * r ^ 2 := by gcongr
    have h4 : η * max ‖x‖ r₀ ^ 2 ≤ ε * r ^ 2 := by
      have : max ‖x‖ r₀ ≤ r := max_le hx hr0r
      gcongr
    have e : Ct x + G.κ * (Ht x + D x) - G.Phi ζ x =
        (Ct x + G.κ * Ht x - 1 / 2 * G.A x x) + G.κ * (D x - ζ x) := by unfold Phi; ring
    rw [e]
    calc _ ≤ |Ct x + G.κ * Ht x - 1 / 2 * G.A x x| + |G.κ * (D x - ζ x)| := abs_add_le _ _
      _ ≤ ε * r ^ 2 + G.κ * (ε * r ^ 2) := by
          rw [abs_mul, abs_of_pos hκ]
          exact add_le_add (h1.trans h3) (mul_le_mul_of_nonneg_left (h2.trans h4) hκ.le)
      _ = _ := by ring
  have c4 : (2 * (ε + G.κ * ε) + ρ * G.ee Kg + ρ * G.ee Λ) * r ^ 2 ≤ τ * r ^ 2 := by
    have : 2 * (ε + G.κ * ε) + ρ * G.ee Kg + ρ * G.ee Λ ≤ τ := by
      calc _ ≤ 2 * (ε + G.κ * ε) + ε * G.ee Kg + ε * G.ee Λ := by gcongr
        _ = (2 + 2 * G.κ + G.ee Kg + G.ee Λ) * ε := by ring
        _ ≤ S * ε := by
            have h1 : 0 ≤ 2 * Λ * ‖G.u‖ := by positivity
            have h2 : 0 ≤ 2 * Kg * ‖G.u‖ := by positivity
            have : 2 + 2 * G.κ + G.ee Kg + G.ee Λ ≤ S := by linarith
            gcongr
        _ = τ := hSε
    gcongr
  -- the competitor on the level set
  obtain ⟨a, ha, hna, hla⟩ := exists_level (cc := cc) (Kc := Kc) h hK hKc (hη.trans hε1) hr0 hr0r hrρ
    (c1.trans hτ1) hb.1 hbr hζ hcc
  have hcomp := hmin _ (hna.trans hrρ) hla
  have hbr' : ‖b‖ ≤ r := by linarith
  have x1 := phi_expand (w := 0) hb (map_zero _) hr.le hrρ hρ1 hΛ0 ha hbr' (hζ.trans hr0r)
    (by rw [norm_zero]; positivity)
  rw [add_zero, map_zero, mul_zero, sub_zero] at x1
  -- the decomposition of `δ`
  set t := G.g δ with ht
  set w := δ - b - t • G.u with hw
  have hδw : b + w + t • G.u = δ := by rw [hw]; abel
  have hgw : G.g w = 0 := by
    rw [hw, map_sub, map_sub, map_smul, hb.1, G.gu, smul_eq_mul]; ring
  have htu : |t| * ‖G.u‖ ≤ θ / 4 * r ∧ |t| * ‖G.u‖ ≤ r / 2 := by
    have h1 : |t| * ‖G.u‖ ≤ (Kg * ‖G.u‖ * ρ) * r := by
      calc |t| * ‖G.u‖ ≤ Kg * r ^ 2 * ‖G.u‖ := by gcongr
        _ = Kg * ‖G.u‖ * r * r := by ring
        _ ≤ _ := by gcongr
    constructor
    · have : Kg * ‖G.u‖ * ρ ≤ θ / 4 := by linarith
      exact h1.trans (by gcongr)
    · have : Kg * ‖G.u‖ * ρ ≤ 1 / 2 := by linarith
      exact h1.trans (by nlinarith)
  have hwr : ‖w‖ ≤ 2 * r := by
    calc ‖w‖ ≤ ‖δ‖ + ‖b‖ + ‖t • G.u‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ r + r / 2 + r / 2 := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr
          · linarith
          · exact htu.2
      _ = _ := by ring
  have x2 := phi_expand hb hgw hr.le hrρ hρ1 hKg hgδ hbr' (hζ.trans hr0r) hwr
  rw [hδw] at x2
  have y1 := happ δ hδ
  have y2 := happ _ hna
  rw [hla] at y2
  rw [abs_le] at x1 x2 y1 y2
  have hAw := G.pos w hgw
  have hκl := mul_le_mul_of_nonneg_left hlev hκ.le
  obtain ⟨x1a, x1b⟩ := x1
  obtain ⟨x2a, x2b⟩ := x2
  obtain ⟨y1a, y1b⟩ := y1
  obtain ⟨y2a, y2b⟩ := y2
  rw [add_mul, add_mul, mul_assoc 2] at c4
  set p1 := (ε + G.κ * ε) * r ^ 2
  set p2 := ρ * G.ee Kg * r ^ 2
  set p3 := ρ * G.ee Λ * r ^ 2
  set f0 := G.Phi ζ b
  set f1 := G.Phi ζ δ
  set f2 := G.Phi ζ (b + a • G.u)
  set C0 := Ct δ
  set C1 := Ct (b + a • G.u)
  have h6 : 0 ≤ p1 := by positivity
  have h7 : 0 ≤ p2 := by positivity
  have h8 : 0 ≤ p3 := by positivity
  constructor
  · have h1 : G.c * ‖w‖ ^ 2 ≤ 2 * (τ * r ^ 2) := by linarith
    have h2 : ‖w‖ ^ 2 ≤ (θ / 2 * r) ^ 2 := by
      have h3 : 2 * (τ * r ^ 2) ≤ G.c * (θ / 2 * r) ^ 2 := by
        calc 2 * (τ * r ^ 2) ≤ 2 * (G.c * θ ^ 2 / 8 * r ^ 2) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left (h1.trans h3) hcp
    have h4 : ‖w‖ ≤ θ / 2 * r := le_of_sq_le_sq h2 (by positivity)
    have h5 : δ - b = w + t • G.u := by rw [hw]; abel
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [htu.1, mul_pos hθ hr]
  · have h0 : 0 ≤ G.A w w := (by positivity : (0:ℝ) ≤ G.c * ‖w‖ ^ 2).trans hAw
    have h1 : τ * r ^ 2 ≤ θ * r ^ 2 := by
      have : τ ≤ θ := by linarith
      gcongr
    rw [abs_le]
    constructor <;> linarith

/-- **The deterministic comparison.** The rate and the expansion of a trained set. -/
theorem compare (G : Cfg E) {K Kg Kc θ : ℝ} (hK : 0 ≤ K) (hKg : 0 ≤ Kg) (hKc : 0 ≤ Kc)
    (hθ : 0 < θ) : ∃ ε, 0 < ε ∧ ∀ (Ct Ht D : E → ℝ) (ζ : E →L[ℝ] ℝ) (ω η r₀ ρ cc : ℝ)
      (b δ : E), Near G Ct Ht D ζ K ω η r₀ ρ → ω ≤ ε → η ≤ ε → ρ ≤ ε → 0 < r₀ → r₀ ≤ ρ →
      ‖δ‖ ≤ ρ → G.IsMin ζ b → ‖b‖ ≤ r₀ / 4 → ‖ζ‖ ≤ r₀ → |G.g δ| ≤ Kg * max ‖δ‖ r₀ ^ 2 →
      |cc| ≤ Kc * max ‖δ‖ r₀ ^ 2 →
      Ht δ + D δ ≤ cc → (∀ δ', ‖δ'‖ ≤ ρ → Ht δ' + D δ' = cc → Ct δ ≤ Ct δ') →
      ‖δ - b‖ ≤ θ * r₀ ∧ |Ct δ - (G.Phi ζ b - G.κ * cc)| ≤ θ * r₀ ^ 2 := by
  obtain ⟨ε, hε, -, h⟩ := G.compare_step hK hKg hKc (θ := min θ (1 / 2)) (by positivity)
  refine ⟨ε, hε, fun Ct Ht D ζ ω η r₀ ρ cc b δ hN hω hη hρ hr0 hr0ρ hδ hb hbr hζ hg hc hl hm => ?_⟩
  obtain ⟨h1, h2⟩ := h Ct Ht D ζ ω η r₀ ρ (max ‖δ‖ r₀) cc b δ hN hω hη hρ hr0 (le_max_right _ _)
    (max_le hδ hr0ρ) (le_max_left _ _) hb (by linarith) hζ hg hc hl hm
  have h3 : ‖δ‖ ≤ r₀ := by
    by_contra hcon
    push Not at hcon
    rw [max_eq_left hcon.le] at h1
    have h4 : ‖δ‖ ≤ ‖δ - b‖ + ‖b‖ := by simpa using norm_add_le (δ - b) b
    have h5 : min θ (1 / 2) * ‖δ‖ ≤ 1 / 2 * ‖δ‖ := by gcongr; exact min_le_right _ _
    linarith
  rw [max_eq_right h3] at h1 h2
  exact ⟨h1.trans (by gcongr; exact min_le_left _ _), h2.trans (by gcongr; exact min_le_left _ _)⟩

end Cfg
end SL.Train
