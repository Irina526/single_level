import SingleLevel.MultiplyLaw

/-! Proposition `prop:reduceNL`, when one size is still enough for one constraint that is not linear in the
data. The decisions form an arbitrary type, and nothing is used of the cost. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Set

namespace SL.Grad

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- For a nondecreasing left-continuous `χ` the numbers with `χ ≤ 0` are empty, all numbers, or a closed
half line. This is the number `c(z)` of the proof, with the values `-∞` and `+∞`. -/
lemma sublevel {χ : ℝ → ℝ} (hm : Monotone χ) (hl : ∀ w, ContinuousWithinAt χ (Iic w) w) :
    (∀ w, 0 < χ w) ∨ (∀ w, χ w ≤ 0) ∨ ∃ c, ∀ w, χ w ≤ 0 ↔ w ≤ c := by
  by_cases h1 : ∀ w, 0 < χ w
  · exact Or.inl h1
  by_cases h2 : ∀ w, χ w ≤ 0
  · exact Or.inr (Or.inl h2)
  push Not at h1 h2
  obtain ⟨w₀, h1⟩ := h1
  obtain ⟨w₁, h2⟩ := h2
  refine Or.inr (Or.inr ⟨sSup {w | χ w ≤ 0}, fun w => ?_⟩)
  have hb : BddAbove {w | χ w ≤ 0} := ⟨w₁, fun w hw => by
    by_contra h; exact absurd (hm (not_le.1 h).le) (not_le.2 (lt_of_le_of_lt hw h2))⟩
  have hne : {w | χ w ≤ 0}.Nonempty := ⟨w₀, h1⟩
  constructor
  · exact fun hw => le_csSup hb hw
  · intro hw
    refine (hm hw).trans ?_
    set c := sSup {w | χ w ≤ 0} with hc
    by_contra hcon
    have h3 : ∀ᶠ w in 𝓝[≤] c, 0 < χ w := (hl c).eventually (lt_mem_nhds (not_le.1 hcon))
    obtain ⟨l, hlc, hI⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (sub_one_lt c)).1 h3
    obtain ⟨w', hw', hlw⟩ := exists_lt_of_lt_csSup hne hlc
    have h4 : 0 < χ w' := hI ⟨hlw, le_csSup hb hw'⟩
    exact absurd h4 (not_lt.2 hw')

/-- The ellipsoid `{ū + ρ B v | ‖v‖ ≤ 1}` of size `ρ` with center `ū` and shape `B`, for instance
`B = Σ^{1/2}`. -/
def Ellipsoid {m : ℕ} (c : V m) (B : (V m) →L[ℝ] (V m)) (ρ : ℝ) : Set (V m) :=
  {u | ∃ v, ‖v‖ ≤ 1 ∧ u = c + ρ • B v}

/-- **Proposition `prop:reduceNL` (a).** `ψ(z, u) = χ(d(z)ᵀ u + e(z), z)` with elliptical data
`u = ū + B v`, where `v` is spherical, `B = Σ^{1/2}` is symmetric and `T` is the tail. The size `ρ_ε` is
positive, and the decisions that are robust for it are those that meet the target. Continuity of `T` is
not needed once `ρ_ε` is given. -/
theorem reduce_a {m : ℕ} [NeZero m] {D : Type*} {Zs : Set D} {χ : ℝ → D → ℝ}
    (hm : ∀ z ∈ Zs, Monotone fun w => χ w z)
    (hl : ∀ z ∈ Zs, ∀ w, ContinuousWithinAt (fun w => χ w z) (Iic w) w) {d : D → V m} {e : D → ℝ}
    {c : V m} {B : (V m) →L[ℝ] (V m)} (hB : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    (hσ : ∀ z ∈ Zs, 0 < ‖B (d z)‖) {μ : Measure (V m)} [IsProbabilityMeasure μ]
    (hμ : Mult.Spherical μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T) (hanti : StrictAnti T) {ρ ε : ℝ}
    (hρ : T ρ = ε) (hε : ε < 1 / 2) :
    0 < ρ ∧ {z | z ∈ Zs ∧ ∀ u ∈ Ellipsoid c B ρ, χ (⟪d z, u⟫_ℝ + e z) z ≤ 0}
      = {z | z ∈ Zs ∧ μ.real {v | 0 < χ (⟪d z, c + B v⟫_ℝ + e z) z} ≤ ε} := by
  have hhalf := (hμ.ellTail hT).half
  have hρ0 : 0 < ρ := by
    rw [← hhalf, ← hρ] at hε; exact hanti.lt_iff_gt.1 hε
  refine ⟨hρ0, ?_⟩
  ext z
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hz => ?_
  set σ := ‖B (d z)‖ with hσd
  have hs := hσ z hz
  have hmem : c ∈ Ellipsoid c B ρ := ⟨0, by simp, by simp⟩
  rcases sublevel (hm z hz) (hl z hz) with h | h | ⟨w, h⟩
  · constructor
    · intro h1; exact absurd (h1 c hmem) (not_le.2 (h _))
    · intro h1
      have h2 : {v | 0 < χ (⟪d z, c + B v⟫_ℝ + e z) z} = univ := eq_univ_of_forall fun v => h _
      rw [h2, probReal_univ] at h1; linarith
  · constructor
    · intro _
      have h2 : {v | 0 < χ (⟪d z, c + B v⟫_ℝ + e z) z} = ∅ :=
        eq_empty_of_forall_notMem fun v hv => absurd hv (not_lt.2 (h _))
      rw [h2, measureReal_empty, ← hρ]; exact (hμ.ellTail hT).nonneg ρ
    · intro _ u _; exact h _
  · -- the linear case, the proof of Proposition `prop:one`
    have hin : ∀ v, ⟪d z, c + B v⟫_ℝ + e z = (⟪d z, c⟫_ℝ + e z) + σ * ⟪v, σ⁻¹ • B (d z)⟫_ℝ := by
      intro v
      rw [inner_add_right, ← hB, inner_smul_right, mul_inv_cancel_left₀ hs.ne', real_inner_comm v]
      ring
    have hunit : ‖σ⁻¹ • B (d z)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, ← hσd, inv_mul_cancel₀ hs.ne']
    have hset : {v | 0 < χ (⟪d z, c + B v⟫_ℝ + e z) z}
        = {v | (w - (⟪d z, c⟫_ℝ + e z)) / σ < ⟪v, σ⁻¹ • B (d z)⟫_ℝ} := by
      ext v
      simp only [mem_ofPred_eq]
      rw [← not_le, h, not_le, hin, div_lt_iff₀ hs]
      constructor <;> intro h' <;> linarith
    rw [hset, ← hT _ hunit, ← hρ, hanti.le_iff_ge, le_div_iff₀ hs]
    constructor
    · intro h1
      have h2 := (h _).1 (h1 (c + ρ • B (σ⁻¹ • B (d z))) ⟨σ⁻¹ • B (d z), hunit.le, rfl⟩)
      rw [← map_smul, hin, inner_smul_left, real_inner_self_eq_norm_sq, hunit] at h2
      simp only [RCLike.conj_to_real] at h2
      linarith
    · rintro h1 u ⟨v, hv, rfl⟩
      rw [h, ← map_smul, hin, inner_smul_left]
      have h3 : ⟪v, σ⁻¹ • B (d z)⟫_ℝ ≤ 1 :=
        (real_inner_le_norm _ _).trans (by rw [hunit, mul_one]; exact hv)
      simp only [RCLike.conj_to_real]
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hs hρ0).le]

/-! ### Case (b) -/

/-- The quantile of the paper, the smallest number `q` with `P(r(u) > q) ≤ ε`. -/
def IsQuantile {m : ℕ} (μ : Measure (V m)) (r : (V m) → ℝ) (ε q : ℝ) : Prop :=
  IsLeast {q | μ.real {u | q < r u} ≤ ε} q

/-- The quantile exists for every target strictly between zero and one. -/
theorem exists_quantile {m : ℕ} {μ : Measure (V m)} [IsProbabilityMeasure μ] {r : (V m) → ℝ}
    (hr : Measurable r) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : ∃ q, IsQuantile μ r ε q := by
  have : IsProbabilityMeasure (μ.map r) := inferInstanceAs (IsProbabilityMeasure (μ.map _))
  have hcdf : ∀ q, μ.real {u | q < r u} = 1 - cdf (μ.map r) q := fun q => by
    rw [cdf_eq_real, map_measureReal_apply hr measurableSet_Iic,
      ← probReal_compl_eq_one_sub (hr measurableSet_Iic)]
    congr 1; ext u; simp
  have hS : {q | μ.real {u | q < r u} ≤ ε} = {q | 1 - ε ≤ cdf (μ.map r) q} := by
    ext q; simp only [mem_ofPred_eq, hcdf]; constructor <;> intro h <;> linarith
  rw [show (∃ q, IsQuantile μ r ε q) ↔ ∃ q, IsLeast {q | 1 - ε ≤ cdf (μ.map r) q} q by
    simp only [IsQuantile, hS]]
  have hne : {q | 1 - ε ≤ cdf (μ.map r) q}.Nonempty := by
    obtain ⟨q, hq⟩ := ((tendsto_cdf_atTop (μ.map r)).eventually
      (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
    exact ⟨q, hq.le⟩
  have hbd : BddBelow {q | 1 - ε ≤ cdf (μ.map r) q} := by
    obtain ⟨q, hq⟩ := ((tendsto_cdf_atBot (μ.map r)).eventually
      (gt_mem_nhds (show 0 < 1 - ε by linarith))).exists
    refine ⟨q, fun x hx => ?_⟩
    by_contra h
    exact absurd (hx.trans (monotone_cdf _ (not_le.1 h).le)) (not_le.2 hq)
  refine ⟨sInf {q | 1 - ε ≤ cdf (μ.map r) q}, ?_, fun x hx => csInf_le hbd hx⟩
  set q := sInf {q | 1 - ε ≤ cdf (μ.map r) q} with hq
  have h2 : Tendsto (cdf (μ.map r)) (𝓝[>] q) (𝓝 (cdf (μ.map r) q)) :=
    ((cdf (μ.map r)).right_continuous q).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ge_of_tendsto h2 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hne hx
  exact hy.trans (monotone_cdf _ hyx.le)

section
variable {m : ℕ} {D : Type*} {χ : D → ℝ → ℝ} {r : (V m) → ℝ} {c : V m} {B : (V m) →L[ℝ] (V m)}
  {μ : Measure (V m)} [IsProbabilityMeasure μ] {ε q : ℝ}

/-- The chance constraint is `c(z) ≥ q̄`, that is `χ(z, q̄) ≤ 0`. -/
lemma chance_iff (hε : ε < 1) (h0 : 0 ≤ ε) (hq : IsQuantile μ r ε q) {z : D} (hm : Monotone (χ z))
    (hl : ∀ w, ContinuousWithinAt (χ z) (Iic w) w) :
    μ.real {u | 0 < χ z (r u)} ≤ ε ↔ χ z q ≤ 0 := by
  rcases sublevel hm hl with h | h | ⟨w, h⟩
  · have h2 : {u | 0 < χ z (r u)} = univ := eq_univ_of_forall fun v => h _
    rw [h2, probReal_univ]
    exact ⟨fun h1 => by linarith, fun h1 => absurd h1 (not_le.2 (h q))⟩
  · have h2 : {u | 0 < χ z (r u)} = ∅ := eq_empty_of_forall_notMem fun v hv =>
      absurd hv (not_lt.2 (h _))
    rw [h2, measureReal_empty]; exact ⟨fun _ => h q, fun _ => h0⟩
  · have h2 : {u | 0 < χ z (r u)} = {u | w < r u} := by
      ext u; simp only [mem_ofPred_eq]; rw [← not_le, h, not_le]
    rw [h2, h]
    constructor
    · intro h3; exact hq.2 h3
    · intro h3
      refine (measureReal_mono fun u hu => ?_).trans hq.1
      exact lt_of_le_of_lt h3 hu

/-- **Proposition `prop:reduceNL` (b).** `ψ(z, u) = χ(z, r(u))` with a continuous statistic `r` that does not
depend on the decision. The law of the data is arbitrary and `0 ≤ ε < 1` is enough. The shape `B` has to
be nonsingular, which the paper does not say. If `r` at the center is at most the quantile `q̄` and
`q̄` is below the supremum of `r`, some size has the feasible region of the chance constraint, and `q̄` is
the largest value of the statistic on that ellipsoid. -/
theorem reduce_b (hr : Continuous r) (hB : Function.Surjective B) (h0 : 0 ≤ ε) (hε : ε < 1)
    (hq : IsQuantile μ r ε q) (hsup : ∃ u, q < r u) (hc : r c ≤ q) :
    ∃ ρ, 0 ≤ ρ ∧ IsGreatest (r '' Ellipsoid c B ρ) q ∧
      ∀ z : D, Monotone (χ z) → (∀ w, ContinuousWithinAt (χ z) (Iic w) w) →
        ((∀ u ∈ Ellipsoid c B ρ, χ z (r u) ≤ 0) ↔ μ.real {u | 0 < χ z (r u)} ≤ ε) := by
  -- the largest value `r̄(ρ)` of the statistic on the ellipsoid
  let K : Set (V m) := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  let rb : ℝ → ℝ := fun ρ => sSup ((fun v => r (c + ρ • B v)) '' K)
  have hcont : Continuous rb := by
    have h1 : Continuous (fun p : ℝ × (V m) => r (c + p.1 • B p.2)) := by fun_prop
    exact hK.continuous_sSup h1
  have himg : ∀ ρ : ℝ, IsCompact ((fun v => r (c + ρ • B v)) '' K) := fun ρ =>
    hK.image (by fun_prop)
  have hgr : ∀ ρ : ℝ, IsGreatest ((fun v => r (c + ρ • B v)) '' K) (rb ρ) := fun ρ =>
    ⟨(himg ρ).sSup_mem (hKne.image _), fun x hx => le_csSup (himg ρ).bddAbove hx⟩
  have hEq : ∀ ρ : ℝ, r '' Ellipsoid c B ρ = (fun v => r (c + ρ • B v)) '' K := by
    intro ρ; ext x
    constructor
    · rintro ⟨u, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, by simpa [K] using hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨_, ⟨v, by simpa [K] using hv, rfl⟩, rfl⟩
  have hstart : rb 0 ≤ q := by
    obtain ⟨v, -, hv⟩ := (hgr 0).1
    rw [← hv]; simpa using hc
  obtain ⟨u, hu⟩ := hsup
  obtain ⟨x, hx⟩ := hB (u - c)
  have hend : q ≤ rb (‖x‖ + 1) := by
    have hp : 0 < ‖x‖ + 1 := by positivity
    have h1 : (‖x‖ + 1)⁻¹ • x ∈ K := by
      simp only [K, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hp.le]
      rw [inv_mul_le_iff₀ hp]; linarith
    have h2 := (hgr (‖x‖ + 1)).2 ⟨_, h1, rfl⟩
    simp only [map_smul, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, hx] at h2
    rw [add_sub_cancel] at h2; linarith
  obtain ⟨ρ, hρ, hρq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ ‖x‖ + 1)
    hcont.continuousOn ⟨hstart, hend⟩
  have hG : IsGreatest (r '' Ellipsoid c B ρ) q := by rw [hEq, ← hρq]; exact hgr ρ
  refine ⟨ρ, hρ.1, hG, fun z hm hl => ?_⟩
  rw [chance_iff hε h0 hq hm hl]
  constructor
  · intro h
    obtain ⟨u, hu, hu'⟩ := hG.1
    rw [← hu']; exact h u hu
  · intro h u hu; exact (hm (hG.2 ⟨u, hu, rfl⟩)).trans h

/-- **Proposition `prop:reduceNL`, last sentence.** If the statistic at the center is above the quantile,
every robust decision of every size satisfies the constraint up to a level of the statistic that is
above the quantile. In particular it meets the target. -/
theorem reduce_b_conservative (h0 : 0 ≤ ε) (hε : ε < 1) (hq : IsQuantile μ r ε q) (hc : q < r c)
    (ρ : ℝ) {z : D} (hm : Monotone (χ z)) (hl : ∀ w, ContinuousWithinAt (χ z) (Iic w) w)
    (h : ∀ u ∈ Ellipsoid c B ρ, χ z (r u) ≤ 0) :
    χ z (r c) ≤ 0 ∧ μ.real {u | 0 < χ z (r u)} ≤ ε := by
  have h1 : χ z (r c) ≤ 0 := h c ⟨0, by simp, by simp⟩
  exact ⟨h1, (chance_iff hε h0 hq hm hl).2 ((hm hc.le).trans h1)⟩

/-- The sentence after the proposition. The ellipsoid of case (b) covers at most as much of the data as the
sublevel set of the statistic at the quantile. -/
theorem reduce_b_cover {ρ : ℝ} (hG : IsGreatest (r '' Ellipsoid c B ρ) q) :
    μ.real (Ellipsoid c B ρ) ≤ μ.real {u | r u ≤ q} :=
  measureReal_mono fun u hu => hG.2 ⟨u, hu, rfl⟩

end

#print axioms reduce_a
#print axioms exists_quantile
#print axioms reduce_b
#print axioms reduce_b_conservative

end SL.Grad
