import SingleLevel.ConvexShutdown

/-! Example `ex:shutdown`, second part. One size is a strict local minimum of the cost at equal total
risk, shutting down one activity is better for `k` slightly above the size, at every level of risk. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult

/-- The normal tail is strictly convex on `[0, ∞)`. -/
lemma normalTail_strictConvexOn : StrictConvexOn ℝ (Set.Ici 0) normalTail := by
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0) ellTail_normal.cont.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  change 0 < deriv (deriv normalTail) x
  rw [(hasDerivAt_deriv_normalTail x).deriv]
  exact mul_pos hx (phi_pos x)

/-- **`ex:shutdown`, strict local minimum.** For `0 < ρ < k` every other vector `s ≥ 0` near `(ρ, ρ)` with
the same total risk has a strictly larger cost. "Near" is `s_l < k`. -/
theorem shut_strict_local {ρ k : ℝ} (hρ : 0 < ρ) (hk : ρ < k) :
    (∀ s ∈ surface normalTail (2 * normalTail ρ), (∀ l, s l < k) → s ≠ (fun _ => ρ) →
      val exShut (fun _ => ρ) 0 (cShut k) < val exShut s 0 (cShut k)) ∧
    ∀ᶠ s in 𝓝[surface normalTail (2 * normalTail ρ)] (fun _ : Fin 2 => ρ), s ≠ (fun _ => ρ) →
      val exShut (fun _ => ρ) 0 (cShut k) < val exShut s 0 (cShut k) := by
  have hk0 : 0 < k := hρ.trans hk
  have main : ∀ s ∈ surface normalTail (2 * normalTail ρ), (∀ l, s l < k) → s ≠ (fun _ => ρ) →
      val exShut (fun _ => ρ) 0 (cShut k) < val exShut s 0 (cShut k) := by
    intro s hs hsk hne
    rw [shut_val hk0 fun _ => hρ.le, shut_val hk0 hs.1, EReal.coe_lt_coe_iff, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hm : ∀ r, r < k → min 0 (r / k - 1) = r / k - 1 := fun r hr =>
      min_eq_right (by rw [sub_nonpos, div_le_one hk0]; exact hr.le)
    rw [hm _ hk, hm _ (hsk 0), hm _ (hsk 1)]
    have hR := hs.2
    rw [Fin.sum_univ_two] at hR
    have hsum : 2 * ρ < s 0 + s 1 := by
      by_cases h01 : s 0 = s 1
      · exfalso
        have h1 : normalTail (s 0) = normalTail ρ := by rw [← h01] at hR; linarith
        have h2 : s 0 = ρ := normalTail_strictAnti.injective h1
        exact hne (funext fun l => by fin_cases l <;> simp [← h01, h2])
      · have h1 := normalTail_strictConvexOn.2 (hs.1 0) (hs.1 1) h01
          (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        simp only [smul_eq_mul] at h1
        have h2 : normalTail (1 / 2 * s 0 + 1 / 2 * s 1) < normalTail ρ := by linarith
        have := normalTail_strictAnti.lt_iff_gt.1 h2
        linarith
    have : ρ / k + ρ / k < s 0 / k + s 1 / k := by
      rw [← add_div, ← add_div]; exact div_lt_div_of_pos_right (by linarith) hk0
    linarith
  refine ⟨main, ?_⟩
  have hopen : ∀ᶠ s in 𝓝 (fun _ : Fin 2 => ρ), ∀ l, s l < k := by
    rw [eventually_all]
    exact fun l => (continuous_apply l).continuousAt.eventually (gt_mem_nhds hk)
  filter_upwards [nhdsWithin_le_nhds hopen, self_mem_nhdsWithin] with s h1 h2 h3
  exact main s h2 h1 h3

/-- The decision that runs only the first activity, with a reserve `r`. -/
noncomputable def runOne (r : ℝ) : V 4 := !₂[1, 0, r, 0]

lemma runOne_risk (T : ℝ → ℝ) (r : ℝ) : exShut.risk T 0 (runOne r) = T r := by
  have h0 : exShut.spread 0 (runOne r) = 1 := by rw [shut_spread0]; simp [runOne]
  have h1 : exShut.spread 1 (runOne r) = 0 := by rw [shut_spread1]; simp [runOne]
  rw [Ell.risk, Fin.sum_univ_two, rowRisk_pos_spread _ _ _ (by rw [h0]; norm_num), Ell.slack, h0,
    shut_a0, Ell.rowRisk, ite_eq_left h1, ite_eq_left (by rw [shut_a1]; simp [runOne])]
  simp [runOne]

/-- **`ex:shutdown`, the main claim at every level of risk.** Let `0 < P < 1/2` and let `ρ` be the size at
which one size has the total risk `P`, that is `T(ρ) = P/2`. For every `k` slightly above `ρ`
* one size runs both activities and has total risk `P`,
* dual prices exist, and price shares equal risk shares for all of them,
* one size is a strict local minimum of the cost at equal total risk,
* the decision that shuts down the second activity and gives all the risk to the first one has the
  same total risk `P` and a lower cost, and
* a finite protection vector `s ≥ 0` with `R(s) = P` has a lower optimal cost. -/
theorem shutdown_every_level {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : ∃ ρ : ℝ, 0 < ρ ∧
    2 * normalTail ρ = p ∧ ∃ kbar > ρ, ∀ k, ρ < k → k < kbar →
      (exShut.RCSol (fun _ => ρ) 0 (cShut k) (runBoth ρ) ∧
        exShut.risk normalTail 0 (runBoth ρ) = p) ∧
      ((∃ ζ, Dual exShut 0 ρ (cShut k) (runBoth ρ) (fun _ => 1 / k) ζ) ∧
        ∀ y ζ, Dual exShut 0 ρ (cShut k) (runBoth ρ) y ζ →
          0 < bigW exShut normalTail 0 y (runBoth ρ) ∧
          qShare exShut normalTail 0 y (runBoth ρ) = piShare exShut normalTail 0 (runBoth ρ)) ∧
      (∀ᶠ s in 𝓝[surface normalTail p] (fun _ : Fin 2 => ρ), s ≠ (fun _ => ρ) →
        val exShut (fun _ => ρ) 0 (cShut k) < val exShut s 0 (cShut k)) ∧
      (∃ r, runOne r ∈ exShut.Z ∧ exShut.risk normalTail 0 (runOne r) = p ∧
        ⟪cShut k, runOne r⟫_ℝ < ⟪cShut k, runBoth ρ⟫_ℝ) ∧
      ∃ s ∈ surface normalTail p,
        val exShut s 0 (cShut k) < val exShut (fun _ => ρ) 0 (cShut k) := by
  have hT := ellTail_normal
  have hsa : StrictAntiOn normalTail (Set.Ici 0) := normalTail_strictAnti.strictAntiOn _
  obtain ⟨hρ0, hρ⟩ := tinv_spec hT (show 0 < p / 2 by linarith) (by linarith)
  obtain ⟨hr0, hr⟩ := tinv_spec hT hp0 hp.le
  set ρ := tinv normalTail (p / 2)
  set r := tinv normalTail p
  have h2ρ : 2 * normalTail ρ = p := by linarith
  have hrρ : r < ρ := normalTail_strictAnti.lt_iff_gt.1 (by rw [hr, hρ]; linarith)
  have hr0' : 0 < r := lt_of_le_of_ne hr0 fun h0 => by
    rw [← h0, hT.half] at hr; linarith
  have hρ0' : 0 < ρ := hr0'.trans hrρ
  refine ⟨ρ, hρ0', h2ρ, 2 * ρ - r, by linarith, fun k hk hk' => ?_⟩
  have hk0 : 0 < k := hρ0'.trans hk
  refine ⟨⟨shut_one_size hρ0 hk, by rw [shut_risk, h2ρ]⟩, ⟨shut_dual hρ0' hk, fun y ζ hy =>
    shut_shares hρ0' hk0 hy⟩, ?_, ⟨r, ?_, by rw [runOne_risk, hr], ?_⟩, ?_⟩
  · have := (shut_strict_local hρ0' hk).2; rwa [h2ρ] at this
  · rw [shut_Z]; simp [runOne, hr0]
  · rw [shut_c, shut_c]
    have h1 : r / k + 1 < ρ / k + ρ / k := by
      rw [← add_div, lt_div_iff₀ hk0, add_mul, div_mul_cancel₀ _ hk0.ne']; linarith
    simp [runOne, runBoth]; linarith
  · -- give the second constraint a large finite size `M`
    have hlim : Tendsto (fun M : ℝ => tinv normalTail (p - normalTail M)) atTop (𝓝 r) := by
      refine tendsto_tinv hT hsa hr0' ?_
      rw [hr]; simpa using hT.lim.const_sub p
    obtain ⟨M, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds (show r < 2 * ρ - k by linarith))).and
      ((eventually_ge_atTop k).and (hT.lim.eventually (gt_mem_nhds hp0)))).exists
    obtain ⟨h4, h5⟩ := tinv_spec hT (show 0 < p - normalTail M by linarith)
      (by linarith [hT.nonneg M])
    have hs0 : ∀ l, 0 ≤ (![tinv normalTail (p - normalTail M), M] : Fin 2 → ℝ) l := fun l => by
      fin_cases l
      · exact h4
      · exact hk0.le.trans h2
    refine ⟨![tinv normalTail (p - normalTail M), M], ⟨hs0, ?_⟩, ?_⟩
    · rw [Fin.sum_univ_two]; simp [h5]
    · rw [shut_val hk0 hs0, shut_val hk0 fun _ => hρ0, EReal.coe_lt_coe_iff, Fin.sum_univ_two,
        Fin.sum_univ_two]
      have e1 : min 0 (ρ / k - 1) = ρ / k - 1 :=
        min_eq_right (by rw [sub_nonpos, div_le_one hk0]; exact hk.le)
      rw [e1]
      refine lt_of_le_of_lt (add_le_add (min_le_right _ _) (min_le_left _ _)) ?_
      have h6 : tinv normalTail (p - normalTail M) / k + 1 < ρ / k + ρ / k := by
        rw [← add_div, lt_div_iff₀ hk0, add_mul, div_mul_cancel₀ _ hk0.ne']; linarith
      simp; linarith

/-- The risks of `ex:shutdown` are not convex at any level `0 < P < 1/2`. So the example does not contradict
`thm:convexrisk`(c). -/
theorem shut_not_convex {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ¬ ConvexRisks exShut normalTail 0 p := by
  intro hc
  obtain ⟨ρ, hρ, h2, kbar, hkb, h⟩ := shutdown_every_level hp0 hp
  obtain ⟨-, -, h3, -, s, hs, hlt⟩ := h ((ρ + kbar) / 2) (by linarith) (by linarith)
  have hk0 : 0 < (ρ + kbar) / 2 := by linarith
  have hv := shut_val hk0 (s := fun _ => ρ) fun _ => hρ.le
  have h0 : (fun _ : Fin 2 => ρ) ∈ surface normalTail p :=
    ⟨fun _ => hρ.le, by rw [Fin.sum_univ_two]; linarith⟩
  refine absurd (convexrisk_c ellTail_normal hc _ h0 (by rw [hv]; exact EReal.coe_ne_top _)
    (by rw [hv]; exact EReal.coe_ne_bot _) ?_ hs) (not_le.2 hlt)
  filter_upwards [h3] with t ht
  by_cases h4 : t = fun _ => ρ
  · rw [h4]
  · exact (ht h4).le

end Mult
end SL

#print axioms SL.Mult.shut_strict_local
#print axioms SL.Mult.shutdown_every_level
#print axioms SL.Mult.shut_not_convex
