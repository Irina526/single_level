import SingleLevel.MultiplyReduction

/-! Theorem `thm:convexrisk` (the cost is convex in the risks). Part (b) is
`ConvexRisks.convex_target` in `MultiplyGain`. -/

open scoped InnerProductSpace
open Finset Filter Topology

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} {P : Ell n m J L}

/-- `T⁻¹(β)`, the size in `[0, ∞)` at which the tail equals `β`. -/
noncomputable def tinv (T : ℝ → ℝ) (β : ℝ) : ℝ := Function.invFunOn T (Set.Ici 0) β

/-- The inverse exists for `0 < β ≤ 1/2`. -/
lemma tinv_spec {T : ℝ → ℝ} (hT : EllTail T) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1 / 2) :
    0 ≤ tinv T β ∧ T (tinv T β) = β := by
  have key : ∃ r ∈ Set.Ici (0 : ℝ), T r = β := ?_
  · exact ⟨Function.invFunOn_mem key, Function.invFunOn_eq key⟩
  obtain ⟨M, hM1, hM2⟩ := ((hT.lim.eventually (eventually_lt_nhds h0)).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨r, h2, h3⟩ := intermediate_value_Icc' hM2 hT.cont.continuousOn
    (show β ∈ Set.Icc (T M) (T 0) from ⟨hM1.le, by rw [hT.half]; exact h1⟩)
  exact ⟨r, h2.1, h3⟩

/-- `T⁻¹(T(s)) = s` for `s ≥ 0`. -/
lemma tinv_tail {T : ℝ → ℝ} (hs : StrictAntiOn T (Set.Ici 0)) {s : ℝ} (h : 0 ≤ s) :
    tinv T (T s) = s :=
  hs.injOn (Function.invFunOn_apply_mem (show s ∈ Set.Ici 0 from h)) h
    (Function.invFunOn_apply_eq (show s ∈ Set.Ici 0 from h))

/-- `T⁻¹` is continuous at `T(s)`, `s > 0`. -/
lemma tendsto_tinv {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {s : ℝ}
    (h : 0 < s) {α : Type*} {F : Filter α} {f : α → ℝ} (hf : Tendsto f F (𝓝 (T s))) :
    Tendsto (fun x => tinv T (f x)) F (𝓝 s) := by
  have hsm : s ∈ Set.Ici (0 : ℝ) := h.le
  have hhalf : T s < 1 / 2 := by
    rw [← hT.half]; exact hs (Set.self_mem_Ici) hsm h
  have hpos : 0 < T s := (hT.nonneg (s + 1)).trans_lt
    (hs hsm (show s + 1 ∈ Set.Ici (0 : ℝ) by simp; linarith) (lt_add_one s))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set e := min ε s / 2 with he
  have he0 : 0 < e := by have := lt_min hε h; positivity
  have he1 : e < ε := by
    have := min_le_left ε s; have := lt_min hε h; linarith
  have he2 : e < s := by
    have := min_le_right ε s; have := lt_min hε h; linarith
  have hm1 : s - e ∈ Set.Ici (0 : ℝ) := by simp; linarith
  have hm2 : s + e ∈ Set.Ici (0 : ℝ) := by simp; linarith
  filter_upwards [hf.eventually (lt_mem_nhds (hs hsm hm2 (by linarith : s < s + e))),
    hf.eventually (gt_mem_nhds (hs hm1 hsm (by linarith : s - e < s))),
    hf.eventually (gt_mem_nhds hhalf), hf.eventually (lt_mem_nhds hpos)] with x h1 h2 h3 h4
  obtain ⟨h5, h6⟩ := tinv_spec hT h4 h3.le
  rw [← h6] at h1 h2
  have h7 := (hs.lt_iff_gt hm2 h5).1 h1
  have h8 := (hs.lt_iff_gt h5 hm1).1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- First step of the proof. A decision of `Z` is feasible for `RC(T⁻¹(β))` if and only if every
constraint `l` fails with probability at most `β_l`. -/
lemma feas_tinv_iff {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {β : L → ℝ}
    (h0 : ∀ l, 0 < β l) (h1 : ∀ l, β l < 1 / 2) (b : L → ℝ) (z : V n) :
    P.RCFeas (fun l => tinv T (β l)) b z ↔ z ∈ P.Z ∧ ∀ l, P.rowRisk T b l z ≤ β l := by
  refine and_congr Iff.rfl (forall_congr' fun l => ?_)
  obtain ⟨h2, h3⟩ := tinv_spec hT (h0 l) (h1 l).le
  constructor
  · intro h
    exact (rowRisk_le P hT.nonneg hT.anti h).trans h3.le
  · intro h
    have h4 := of_rowRisk_lt hT (h.trans_lt (h1 l))
    rcases (spread_nn P l z).eq_or_lt with h5 | h5
    · rw [← h5, mul_zero, add_zero]; exact h4.1 h5.symm
    · refine (le_slack_iff P h5).1 ?_
      rw [rowRisk_pos_spread P T b h5, ← h3] at h
      exact (hs.le_iff_ge (h4.2 h5).le h2).1 h

variable (P) in
/-- `C̃(β) = C(T⁻¹(β_1), …, T⁻¹(β_L))`, the cost as a function of the risks. -/
noncomputable def costRisk (T : ℝ → ℝ) (b : L → ℝ) (c : V n) (β : L → ℝ) : EReal :=
  val P (fun l => tinv T (β l)) b c

/-- **`thm:convexrisk`(a), convexity.** The points of `(0, P]^L × ℝ` above the graph of `C̃` form a
convex set. `C̃` can be `+∞` or `-∞`. -/
theorem convexrisk_a {T : ℝ → ℝ} (hT : EllTail T) {b : L → ℝ} {p : ℝ}
    (hc : ConvexRisks P T b p) (c : V n) :
    Convex ℝ {q : (L → ℝ) × ℝ | (∀ l, 0 < q.1 l ∧ q.1 l ≤ p) ∧
      costRisk P T b c q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨β, r⟩ ⟨hβ, h1⟩ ⟨β', r'⟩ ⟨hβ', h2⟩ t u ht hu htu
  have hbox : ∀ l, 0 < t * β l + u * β' l ∧ t * β l + u * β' l ≤ p := fun l => by
    constructor
    · have hm := lt_min (hβ l).1 (hβ' l).1
      have g1 := mul_le_mul_of_nonneg_left (min_le_left (β l) (β' l)) ht
      have g2 := mul_le_mul_of_nonneg_left (min_le_right (β l) (β' l)) hu
      have : min (β l) (β' l) = t * min (β l) (β' l) + u * min (β l) (β' l) := by
        rw [← add_mul, htu, one_mul]
      linarith
    · have g1 := mul_le_mul_of_nonneg_left (hβ l).2 ht
      have g2 := mul_le_mul_of_nonneg_left (hβ' l).2 hu
      have : p = t * p + u * p := by rw [← add_mul, htu, one_mul]
      linarith
  refine ⟨hbox, ?_⟩
  change costRisk P T b c (fun l => t * β l + u * β' l) ≤ ((t * r + u * r' : ℝ) : EReal)
  replace h1 : costRisk P T b c β ≤ (r : EReal) := h1
  replace h2 : costRisk P T b c β' ≤ (r' : EReal) := h2
  refine EReal.le_of_forall_lt_iff_le.1 fun x hx => ?_
  replace hx : t * r + u * r' < x := EReal.coe_lt_coe_iff.1 hx
  set e := x - (t * r + u * r') with he
  have he0 : 0 < e := by linarith
  have key : ∀ (β : L → ℝ) (r : ℝ), (∀ l, 0 < β l ∧ β l ≤ p) → costRisk P T b c β ≤ (r : EReal) →
      ∃ z, (z ∈ P.Z ∧ ∀ l, P.rowRisk T b l z ≤ β l) ∧ ⟪c, z⟫_ℝ < r + e := fun β r hβ h => by
    have h := h.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right r he0))
    simp only [costRisk, val, iInf_lt_iff, Set.mem_ofPred_eq, exists_prop] at h
    obtain ⟨z, hz, hz'⟩ := h
    exact ⟨z, (feas_tinv_iff hT hc.strict (fun l => (hβ l).1)
      (fun l => (hβ l).2.trans_lt hc.half) b z).1 hz, EReal.coe_lt_coe_iff.1 hz'⟩
  obtain ⟨z, hz, hzr⟩ := key β r hβ h1
  obtain ⟨z', hz', hzr'⟩ := key β' r' hβ' h2
  have hzD : z ∈ DP P T b p := ⟨hz.1, fun l => (hz.2 l).trans (hβ l).2⟩
  have hzD' : z' ∈ DP P T b p := ⟨hz'.1, fun l => (hz'.2 l).trans (hβ' l).2⟩
  have hf : P.RCFeas (fun l => tinv T (t * β l + u * β' l)) b (t • z + u • z') := by
    refine (feas_tinv_iff hT hc.strict (fun l => (hbox l).1)
      (fun l => (hbox l).2.trans_lt hc.half) b _).2 ⟨convex_Z P hz.1 hz'.1 ht hu htu, fun l => ?_⟩
    exact ((hc.conv l).2 hzD hzD' ht hu htu).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hz.2 l) ht) (mul_le_mul_of_nonneg_left (hz'.2 l) hu))
  refine (val_le P hf).trans (EReal.coe_le_coe_iff.2 ?_)
  have g1 := mul_le_mul_of_nonneg_left hzr.le ht
  have g2 := mul_le_mul_of_nonneg_left hzr'.le hu
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have : e = t * e + u * e := by rw [← add_mul, htu, one_mul]
  linarith

/-- **`thm:convexrisk`(a), monotonicity.** `C̃` is nonincreasing on `(0, P]^L`. Convexity of the risks
is not needed for this, only `P < 1/2`. -/
theorem convexrisk_a_anti {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {b : L → ℝ}
    {p : ℝ} (hp : p < 1 / 2) (c : V n) :
    AntitoneOn (costRisk P T b c) {β | ∀ l, 0 < β l ∧ β l ≤ p} := by
  intro β hβ β' hβ' hle
  refine le_iInf₂ fun z hz => val_le P ?_
  have h1 := (feas_tinv_iff hT hs (fun l => (hβ l).1) (fun l => (hβ l).2.trans_lt hp) b z).1 hz
  exact (feas_tinv_iff hT hs (fun l => (hβ' l).1) (fun l => (hβ' l).2.trans_lt hp) b z).2
    ⟨h1.1, fun l => (h1.2 l).trans (hle l)⟩

/-- **`thm:convexrisk`(b).** The decisions of `Z` with total risk at most `P` form a convex set, so the
minimization of the linear cost over them is a convex program. -/
theorem convexrisk_b [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) {b : L → ℝ} {p : ℝ}
    (hc : ConvexRisks P T b p) : Convex ℝ {z | z ∈ P.Z ∧ P.risk T b z ≤ p} :=
  hc.convex_target hT.nonneg

/-- The surface of the nonnegative protection vectors with `R(s) = p`. -/
def surface [Fintype L] (T : ℝ → ℝ) (p : ℝ) : Set (L → ℝ) := {s | (∀ l, 0 ≤ s l) ∧ ∑ l, T (s l) = p}

/-- On the surface each risk lies in `(0, p]`, each size is positive, and `T⁻¹` recovers the sizes. -/
lemma surface_pos [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) (hs : StrictAntiOn T (Set.Ici 0)) {p : ℝ}
    (hp : p < 1 / 2) {s : L → ℝ} (h : s ∈ surface T p) (l : L) :
    0 < s l ∧ 0 < T (s l) ∧ T (s l) ≤ p ∧ tinv T (T (s l)) = s l := by
  have h1 : T (s l) ≤ p := h.2 ▸ Finset.single_le_sum (f := fun l => T (s l))
    (fun k _ => hT.nonneg _) (Finset.mem_univ l)
  refine ⟨lt_of_le_of_ne (h.1 l) fun h0 => ?_, ?_, h1, tinv_tail hs (h.1 l)⟩
  · rw [← h0, hT.half] at h1; linarith
  · exact (hT.nonneg (s l + 1)).trans_lt
      (hs (h.1 l) (show s l + 1 ∈ Set.Ici (0 : ℝ) by have := h.1 l; simp; linarith) (lt_add_one _))

/-- **`thm:convexrisk`(c).** Every local minimum of `C` with a finite value on the surface of the
nonnegative protection vectors with `R(s) = P` is a global minimum on this surface. -/
theorem convexrisk_c [Fintype L] {T : ℝ → ℝ} (hT : EllTail T) {b : L → ℝ} {p : ℝ}
    (hc : ConvexRisks P T b p) (c : V n) {s₀ : L → ℝ} (h₀ : s₀ ∈ surface T p)
    (hfin : val P s₀ b c ≠ ⊤) (hbot : val P s₀ b c ≠ ⊥)
    (hloc : IsLocalMinOn (fun s => val P s b c) (surface T p) s₀) :
    IsMinOn (fun s => val P s b c) (surface T p) s₀ := by
  intro s hs
  by_contra hlt
  replace hlt : val P s b c < val P s₀ b c := not_le.1 hlt
  lift val P s₀ b c to ℝ using ⟨hfin, hbot⟩ with r₀ hr₀
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  replace hr2 : r < r₀ := EReal.coe_lt_coe_iff.1 hr2
  have e0 := surface_pos hT hc.strict hc.half h₀
  have e1 := surface_pos hT hc.strict hc.half hs
  have hmem0 : ((fun l => T (s₀ l), r₀) : (L → ℝ) × ℝ) ∈ {q : (L → ℝ) × ℝ |
      (∀ l, 0 < q.1 l ∧ q.1 l ≤ p) ∧ costRisk P T b c q.1 ≤ (q.2 : EReal)} :=
    ⟨fun l => ⟨(e0 l).2.1, (e0 l).2.2.1⟩, by
      simp only [costRisk, (e0 _).2.2.2]; exact hr₀.symm.le⟩
  have hmem1 : ((fun l => T (s l), r) : (L → ℝ) × ℝ) ∈ {q : (L → ℝ) × ℝ |
      (∀ l, 0 < q.1 l ∧ q.1 l ≤ p) ∧ costRisk P T b c q.1 ≤ (q.2 : EReal)} :=
    ⟨fun l => ⟨(e1 l).2.1, (e1 l).2.2.1⟩, by
      simp only [costRisk, (e1 _).2.2.2]; exact hr1.le⟩
  -- the path on the surface
  let β : ℝ → L → ℝ := fun t l => (1 - t) * T (s₀ l) + t * T (s l)
  let σ : ℝ → L → ℝ := fun t l => tinv T (β t l)
  have hβ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (∀ l, 0 < β t l ∧ β t l ≤ p) ∧
      val P (σ t) b c ≤ (((1 - t) * r₀ + t * r : ℝ) : EReal) := fun t ht =>
    convexrisk_a hT hc c hmem0 hmem1 (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
  have hσ : Tendsto σ (𝓝[>] 0) (𝓝 s₀) := by
    refine tendsto_pi_nhds.2 fun l => tendsto_tinv hT hc.strict (e0 l).1 ?_
    have h1 : Continuous fun t : ℝ => (1 - t) * T (s₀ l) + t * T (s l) := by fun_prop
    simpa [β] using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsurf : ∀ᶠ t : ℝ in 𝓝[>] 0, σ t ∈ surface T p := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h1 := fun l => tinv_spec hT ((hβ t ht).1 l).1 (((hβ t ht).1 l).2.trans hc.half.le)
    refine ⟨fun l => (h1 l).1, ?_⟩
    rw [Finset.sum_congr rfl fun l _ => (h1 l).2, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, h₀.2, hs.2]
    ring
  have hev := (tendsto_nhdsWithin_iff.2 ⟨hσ, hsurf⟩).eventually hloc
  obtain ⟨t, h1, h2⟩ := (hev.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  have h3 : ((r₀ : ℝ) : EReal) ≤ (((1 - t) * r₀ + t * r : ℝ) : EReal) :=
    hr₀.le.trans (h1.trans (hβ t h2).2)
  have h4 := EReal.coe_le_coe_iff.1 h3
  nlinarith [mul_pos h2.1 (sub_pos.2 hr2)]

/-- **Text after `thm:convexrisk`.** A half move in the risk shares keeps at least half of the gain. If
`β₀` costs `r₀` and `β` costs at most `r`, the midpoint of the risks costs at most `r₀ - (r₀ - r) / 2`. -/
theorem half_move {T : ℝ → ℝ} (hT : EllTail T) {b : L → ℝ} {p : ℝ} (hc : ConvexRisks P T b p)
    (c : V n) {β₀ β : L → ℝ} (h0 : ∀ l, 0 < β₀ l ∧ β₀ l ≤ p) (h1 : ∀ l, 0 < β l ∧ β l ≤ p)
    {r₀ r : ℝ} (hr₀ : costRisk P T b c β₀ = r₀) (hr : costRisk P T b c β ≤ r) :
    costRisk P T b c (fun l => (β₀ l + β l) / 2) ≤ ((r₀ - (r₀ - r) / 2 : ℝ) : EReal) := by
  have h := (convexrisk_a hT hc c (x := (β₀, r₀)) ⟨h0, hr₀.le⟩ (y := (β, r)) ⟨h1, hr⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).2
  convert h using 2
  · funext l; simp; ring
  · simp; ring

end Mult
end SL

#print axioms SL.Mult.convexrisk_a
#print axioms SL.Mult.convexrisk_a_anti
#print axioms SL.Mult.convexrisk_b
#print axioms SL.Mult.convexrisk_c
#print axioms SL.Mult.half_move
