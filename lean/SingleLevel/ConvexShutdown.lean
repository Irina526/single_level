import SingleLevel.ConvexRisk
import SingleLevel.ConvexHess

/-! Example `ex:shutdown` (shutting down an activity), as a problem of the form `Ell`. The decision is
`(z_1, z_2, v_1, v_2) ∈ ℝ^4`. Both uncertain constraints are `u_l z_l - v_l ≤ 0`. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult

/-- `Z = {0 ≤ z_l ≤ 1, v_l ≥ 0}` and the constraints `u_l z_l ≤ v_l`. -/
noncomputable def exShut : Ell 4 2 (Fin 6) (Fin 2) where
  d := ![!₂[1, 0, 0, 0], !₂[0, 1, 0, 0], !₂[-1, 0, 0, 0], !₂[0, -1, 0, 0], !₂[0, 0, -1, 0],
    !₂[0, 0, 0, -1]]
  δ := ![1, 1, 0, 0, 0, 0]
  a := ![!₂[0, 0, -1, 0], !₂[0, 0, 0, -1]]
  B := ![(EuclideanSpace.proj (0 : Fin 4) : (V 4) →L[ℝ] ℝ).smulRight (!₂[1, 0] : V 2),
    (EuclideanSpace.proj (1 : Fin 4) : (V 4) →L[ℝ] ℝ).smulRight (!₂[0, 1] : V 2)]

/-- The cost vector, minus the earnings plus the cost `1/k` of a unit of reserve. -/
noncomputable def cShut (k : ℝ) : V 4 := !₂[-1, -1, 1 / k, 1 / k]

lemma shut_Z (x : V 4) : x ∈ exShut.Z ↔
    (x 0 ≤ 1 ∧ x 1 ≤ 1) ∧ (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 := by
  have : x ∈ exShut.Z ↔ ∀ j, ⟪exShut.d j, x⟫_ℝ ≤ exShut.δ j := Iff.rfl
  rw [this, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_two]
  simp [exShut, PiLp.inner_apply, Fin.sum_univ_four]
  tauto

lemma shut_spread0 (x : V 4) : exShut.spread 0 x = |x 0| := by
  simp [exShut, Ell.spread, norm_smul, EuclideanSpace.norm_eq]

lemma shut_spread1 (x : V 4) : exShut.spread 1 x = |x 1| := by
  simp [exShut, Ell.spread, norm_smul, EuclideanSpace.norm_eq]

lemma shut_a0 (x : V 4) : ⟪exShut.a 0, x⟫_ℝ = -x 2 := by
  simp [exShut, PiLp.inner_apply, Fin.sum_univ_four]

lemma shut_a1 (x : V 4) : ⟪exShut.a 1, x⟫_ℝ = -x 3 := by
  simp [exShut, PiLp.inner_apply, Fin.sum_univ_four]

lemma shut_c (k : ℝ) (x : V 4) : ⟪cShut k, x⟫_ℝ = -x 0 - x 1 + x 2 / k + x 3 / k := by
  simp [cShut, PiLp.inner_apply, Fin.sum_univ_four]; ring

/-- `RC(s)`: the constraints are `s_l z_l ≤ v_l`. -/
lemma shut_feas (s : Fin 2 → ℝ) (x : V 4) : exShut.RCFeas s 0 x ↔
    ((x 0 ≤ 1 ∧ x 1 ≤ 1) ∧ (0 ≤ x 0 ∧ 0 ≤ x 1) ∧ 0 ≤ x 2 ∧ 0 ≤ x 3) ∧
      s 0 * x 0 ≤ x 2 ∧ s 1 * x 1 ≤ x 3 := by
  rw [Ell.RCFeas, shut_Z, Fin.forall_fin_two, shut_spread0, shut_spread1, shut_a0, shut_a1]
  refine and_congr_right fun h => ?_
  rw [abs_of_nonneg h.2.1.1, abs_of_nonneg h.2.1.2]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> simp at * <;> linarith

/-- One activity: the largest profit is reached at the scale `0` or `1`. -/
lemma scale_bound {z v s k : ℝ} (hk : 0 < k) (h0 : 0 ≤ z) (h1 : z ≤ 1) (h : s * z ≤ v) :
    min 0 (s / k - 1) ≤ -z + v / k := by
  have h2 : z * (s / k - 1) ≤ -z + v / k := by
    have : s * z / k ≤ v / k := by gcongr
    have e : z * (s / k - 1) = -z + s * z / k := by ring
    linarith
  refine le_trans ?_ h2
  rcases le_total 0 (s / k - 1) with h3 | h3
  · rw [min_eq_left h3]; positivity
  · rw [min_eq_right h3]; nlinarith

/-- **`ex:shutdown`, the cost.** `C(s) = ∑_l min(0, s_l/k - 1)` for `s ≥ 0`. -/
theorem shut_val {k : ℝ} (hk : 0 < k) {s : Fin 2 → ℝ} (hs : ∀ l, 0 ≤ s l) :
    val exShut s 0 (cShut k) = ((∑ l, min 0 (s l / k - 1) : ℝ) : EReal) := by
  rw [Fin.sum_univ_two]
  refine le_antisymm ?_ (le_iInf₂ fun x hx => EReal.coe_le_coe_iff.2 ?_)
  · have key : ∀ l, ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ -z + s l * z / k = min 0 (s l / k - 1) := fun l => by
      rcases le_total 0 (s l / k - 1) with h3 | h3
      · exact ⟨0, le_rfl, zero_le_one, by rw [min_eq_left h3]; simp⟩
      · exact ⟨1, zero_le_one, le_rfl, by rw [min_eq_right h3]; ring⟩
    obtain ⟨z, h1, h2, h3⟩ := key 0
    obtain ⟨z', h1', h2', h3'⟩ := key 1
    have hf : exShut.RCFeas s 0 (!₂[z, z', s 0 * z, s 1 * z'] : V 4) := by
      rw [shut_feas]
      simp
      exact ⟨⟨h2, h2'⟩, ⟨h1, h1'⟩, mul_nonneg (hs 0) h1, mul_nonneg (hs 1) h1'⟩
    refine (val_le exShut hf).trans (EReal.coe_le_coe_iff.2 ?_)
    rw [shut_c, ← h3, ← h3']
    simp
    linarith
  · have hx : exShut.RCFeas s 0 x := hx
    rw [shut_feas] at hx
    rw [shut_c]
    have h1 := scale_bound hk hx.1.2.1.1 hx.1.1.1 hx.2.1
    have h2 := scale_bound hk hx.1.2.1.2 hx.1.1.2 hx.2.2
    linarith

/-- Both activities run, with reserves of `ρ` standard deviations. -/
noncomputable def runBoth (ρ : ℝ) : V 4 := !₂[1, 1, ρ, ρ]

/-- For `0 ≤ ρ < k` one size runs both activities. -/
theorem shut_one_size {ρ k : ℝ} (hρ : 0 ≤ ρ) (hk : ρ < k) :
    exShut.RCSol (fun _ => ρ) 0 (cShut k) (runBoth ρ) := by
  have hk0 : 0 < k := hρ.trans_lt hk
  have hf : exShut.RCFeas (fun _ => ρ) 0 (runBoth ρ) := by
    rw [shut_feas]; simp [runBoth, hρ]
  refine ⟨hf, fun x hx => ?_⟩
  have h1 := val_le exShut (c := cShut k) hx
  rw [shut_val hk0 fun _ => hρ, EReal.coe_le_coe_iff, Fin.sum_univ_two] at h1
  have h2 : ρ / k - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hk0]; exact hk.le
  rw [min_eq_right h2] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [shut_c]; simp [runBoth]; ring

/-- The risks at `runBoth ρ`. -/
lemma shut_slack {ρ : ℝ} (l : Fin 2) : exShut.spread l (runBoth ρ) = 1 ∧
    exShut.slack 0 l (runBoth ρ) = ρ := by
  fin_cases l
  · have h : exShut.spread 0 (runBoth ρ) = 1 := by rw [shut_spread0]; simp [runBoth]
    refine ⟨h, ?_⟩
    change exShut.slack 0 0 (runBoth ρ) = ρ
    rw [Ell.slack, h, shut_a0]; simp [runBoth]
  · have h : exShut.spread 1 (runBoth ρ) = 1 := by rw [shut_spread1]; simp [runBoth]
    refine ⟨h, ?_⟩
    change exShut.slack 0 1 (runBoth ρ) = ρ
    rw [Ell.slack, h, shut_a1]; simp [runBoth]

lemma shut_risk (T : ℝ → ℝ) (ρ : ℝ) : exShut.risk T 0 (runBoth ρ) = 2 * T ρ := by
  have h : ∀ l, exShut.rowRisk T 0 l (runBoth ρ) = T ρ := fun l => by
    rw [rowRisk_pos_spread _ _ _ (by rw [(shut_slack l).1]; norm_num), (shut_slack l).2]
  rw [Ell.risk, Fin.sum_univ_two, h, h]; ring

/-- The dual prices at the one-size decision are unique, `y = (1/k, 1/k)`. -/
theorem shut_prices {ρ k : ℝ} (hρ : 0 < ρ) {y : Fin 2 → ℝ} {ζ : V 4}
    (hy : Dual exShut 0 ρ (cShut k) (runBoth ρ) y ζ) (l : Fin 2) : y l = 1 / k := by
  -- the reserves are not at a bound of `Z`, so `ζ` vanishes there
  have hbound : ∀ i : Fin 4, i = 2 ∨ i = 3 → ζ i = 0 := by
    have hZ : ∀ (r r' : ℝ), 0 ≤ r → 0 ≤ r' → (!₂[1, 1, r, r'] : V 4) ∈ exShut.Z := fun r r' h h' => by
      rw [shut_Z]; simp [h, h']
    have h1 : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → ζ 2 * (r - ρ) + ζ 3 * (r' - ρ) ≤ 0 := fun r r' h h' => by
      have := hy.mem _ (hZ r r' h h')
      simp [runBoth, PiLp.inner_apply, Fin.sum_univ_four] at this
      linarith
    rintro i (rfl | rfl)
    · have a := h1 0 ρ le_rfl hρ.le
      have b := h1 (2 * ρ) ρ (by linarith) hρ.le
      nlinarith
    · have a := h1 ρ 0 hρ.le le_rfl
      have b := h1 ρ (2 * ρ) hρ.le (by linarith)
      nlinarith
  have hgr : ∀ l : Fin 2, ∀ i : Fin 4, i = 2 ∨ i = 3 →
      gradient (exShut.spread l) (runBoth ρ) i = 0 := fun l i hi => by
    have h1 := inner_gradient_spread exShut (l := l) (z₀ := runBoth ρ)
      (by rw [(shut_slack l).1]; norm_num) (EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right] at h1
    have h2 : exShut.B l (EuclideanSpace.single i 1) = 0 := by
      fin_cases l <;> rcases hi with rfl | rfl <;> simp [exShut]
    rw [h2, inner_zero_right, zero_div] at h1
    simpa using h1
  have hc : ∀ i : Fin 4, i = 2 ∨ i = 3 → -(1 / k) = y 0 * exShut.a 0 i + y 1 * exShut.a 1 i :=
    fun i hi => by
    have h1 := congrArg (fun v : V 4 => v i) hy.eq
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbound i hi,
      hgr _ i hi, mul_zero, add_zero] at h1
    rw [← h1]
    rcases hi with rfl | rfl <;> simp [cShut]
  have hy0 : y 0 = 1 / k := by
    have := hc 2 (Or.inl rfl); simp [exShut] at this; simp; linarith
  have hy1 : y 1 = 1 / k := by
    have := hc 3 (Or.inr rfl); simp [exShut] at this; simp; linarith
  fin_cases l <;> assumption

/-- **Price shares equal risk shares.** For every vector of dual prices at the one-size decision, normal
data. The scale `W` is positive. -/
theorem shut_shares {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) {y : Fin 2 → ℝ} {ζ : V 4}
    (hy : Dual exShut 0 ρ (cShut k) (runBoth ρ) y ζ) : 0 < bigW exShut normalTail 0 y (runBoth ρ) ∧
      qShare exShut normalTail 0 y (runBoth ρ) = piShare exShut normalTail 0 (runBoth ρ) := by
  have hyl := shut_prices hρ hy
  have hg : Good exShut normalTail 0 (runBoth ρ) :=
    good_normal exShut fun l => by rw [(shut_slack l).1]; norm_num
  have hW : 0 < bigW exShut normalTail 0 y (runBoth ρ) :=
    Finset.sum_pos (fun l _ => div_pos (by
      rw [price, hyl, (shut_slack l).1]; positivity) (hg.haz_pos l)) univ_nonempty
  have hP := hg.bigP_pos
  refine ⟨hW, funext fun l => ?_⟩
  set T := normalTail
  have h1 : ∀ l, wt exShut T 0 y (runBoth ρ) l = wt exShut T 0 y (runBoth ρ) 0 := fun l => by
    simp only [wt, price, haz, (shut_slack _).1, (shut_slack _).2, hyl]
  have h2 : ∀ l, prob exShut T 0 (runBoth ρ) l = prob exShut T 0 (runBoth ρ) 0 := fun l => by
    simp only [prob, (shut_slack _).2]
  have h3 : bigW exShut T 0 y (runBoth ρ) = 2 * wt exShut T 0 y (runBoth ρ) 0 := by
    rw [bigW, Fin.sum_univ_two, h1 1]; ring
  have h4 : bigP exShut T 0 (runBoth ρ) = 2 * prob exShut T 0 (runBoth ρ) 0 := by
    rw [bigP, Fin.sum_univ_two, h2 1]; ring
  rw [h3] at hW
  rw [h4] at hP
  rw [qShare, piShare, h3, h4, h1, h2, div_eq_div_iff hW.ne' hP.ne']
  ring

/-- Dual prices exist, `y = (1/k, 1/k)`. -/
theorem shut_dual {ρ k : ℝ} (hρ : 0 < ρ) (hk : ρ < k) :
    ∃ ζ, Dual exShut 0 ρ (cShut k) (runBoth ρ) (fun _ => 1 / k) ζ := by
  have hk0 : 0 < k := hρ.trans hk
  have hle : ρ / k ≤ 1 := (div_le_one hk0).2 hk.le
  have hgr : ∀ l : Fin 2, ∀ i : Fin 4, gradient (exShut.spread l) (runBoth ρ) i =
      ⟪exShut.B l (runBoth ρ), exShut.B l (EuclideanSpace.single i 1)⟫_ℝ := fun l i => by
    have h1 := inner_gradient_spread exShut (l := l) (z₀ := runBoth ρ)
      (by rw [(shut_slack l).1]; norm_num) (EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right, (shut_slack l).1, div_one] at h1
    simpa using h1
  refine ⟨!₂[1 - ρ / k, 1 - ρ / k, 0, 0], ⟨fun _ => by positivity, fun l h => ?_, ?_, ?_⟩⟩
  · refine absurd ?_ h
    fin_cases l
    · change _ + _ = _
      simp only [Fin.zero_eta]
      rw [shut_a0, (shut_slack 0).1]; simp [runBoth]
    · change _ + _ = _
      simp only [Fin.mk_one]
      rw [shut_a1, (shut_slack 1).1]; simp [runBoth]
  · intro x hx
    rw [shut_Z] at hx
    simp [runBoth, PiLp.inner_apply, Fin.sum_univ_four]
    nlinarith [hx.1.1, hx.1.2]
  · ext i
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgr]
    fin_cases i <;> simp [exShut, cShut, runBoth, EuclideanSpace.norm_sq_eq] <;> ring

end Mult
end SL

#print axioms SL.Mult.shut_val
#print axioms SL.Mult.shut_one_size
#print axioms SL.Mult.shut_prices
#print axioms SL.Mult.shut_shares
#print axioms SL.Mult.shut_dual
