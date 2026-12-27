import SingleLevel.Theorem2Rhs

/-! Theorem 2(a') and (d), complete. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

/-- Two points that agree on rows spanning the space are equal. -/
lemma eq_of_rows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    {r : ι → E} {S : Set ι} (hS : Submodule.span ℝ (r '' S) = ⊤) {z z' : E}
    (h : ∀ i ∈ S, ⟪r i, z⟫_ℝ = ⟪r i, z'⟫_ℝ) : z = z' := by
  have key : ∀ x ∈ Submodule.span ℝ (r '' S), ⟪x, z - z'⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, hi, rfl⟩ := hx; rw [inner_sub_right, h i hi, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (key _ (hS ▸ Submodule.mem_top)))

/-- A cost is generic if it lies in no proper subspace spanned by rows. -/
def Generic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
    (r : ι → E) (c : E) : Prop :=
  ∀ S : Set ι, c ∈ Submodule.span ℝ (r '' S) → Submodule.span ℝ (r '' S) = ⊤

/-- For a generic cost the solution of a linear program is unique. -/
lemma IsSol.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {r : ι → E} {β : ι → ℝ} {c z z' : E}
    (hc : Generic r c) (h : IsSol r β c z) (h' : IsSol r β c z') : z = z' := by
  have hval : ⟪c, z⟫_ℝ = ⟪c, z'⟫_ℝ := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  let m : E := (1 / 2 : ℝ) • (z + z')
  have hin : ∀ x : E, ⟪x, m⟫_ℝ = (⟪x, z⟫_ℝ + ⟪x, z'⟫_ℝ) / 2 := fun x => by
    simp only [m, inner_smul_right, inner_add_right]; ring
  have hm : IsSol r β c m := ⟨fun i => by rw [hin]; linarith [h.1 i, h'.1 i], fun y hy => by
    rw [hin, ← hval]; linarith [h.2 y hy]⟩
  refine eq_of_rows (hc _ hm.mem_span) fun i hi => ?_
  have h1 : ⟪r i, m⟫_ℝ = β i := hi
  rw [hin] at h1
  linarith [h.1 i, h'.1 i]

variable {n : ℕ} {J L : Type*}

local notation "V" n => EuclideanSpace ℝ (Fin n)

lemma ae_generic {ι : Type*} [Finite ι] (r : ι → V n) : ∀ᵐ c : V n, Generic r c := by
  have : volume (⋃ S : Set ι, ⋃ (_ : Submodule.span ℝ (r '' S) ≠ ⊤),
      (Submodule.span ℝ (r '' S) : Set (V n))) = 0 :=
    measure_iUnion_null fun S => measure_iUnion_null fun hS => Measure.addHaar_submodule _ _ hS
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with c hc S hS
  by_contra hne
  exact hc (Set.mem_iUnion₂.2 ⟨S, hne, hS⟩)

namespace Prob

variable (P : Prob n J L)

lemma rhs_affine (t t' : ℝ) (i : J ⊕ L) : P.rhs (fun _ => t) i - P.rhs (fun _ => t') i =
    (t - t') * (P.rhs (fun _ => 1) i - P.rhs (fun _ => 0) i) := by
  cases i <;> simp [rhs]; ring

/-- For a generic cost the calibrated size is the smallest one allowed, or its decision meets the
target with equality. -/
lemma size_or_tight [Finite J] [Finite L] {G : (L → ℝ) → ℝ} (hG : Continuous G) {ε r₀ : ℝ}
    {c z : V n} {ρ : ℝ} (hgen : Generic P.row c)
    (hcal : P.Calibrated {z | 1 - ε ≤ G (P.slack z)} r₀ c ρ z) :
    ρ = r₀ ∨ G (P.slack z) = 1 - ε := by
  obtain ⟨hr, hsol, hzF, hmin⟩ := hcal
  by_contra hcon
  push Not at hcon
  have hlt : r₀ < ρ := lt_of_le_of_ne hr (Ne.symm hcon.1)
  have hGlt : 1 - ε < G (P.slack z) := lt_of_le_of_ne hzF (Ne.symm hcon.2)
  -- sizes that increase to `ρ`, and their decisions
  let t : ℕ → ℝ := fun k => ρ - (ρ - r₀) * (1 / ((k : ℝ) + 1))
  have hfrac : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact ⟨by positivity, by rw [div_le_one this]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  have ht1 : ∀ k, t k < ρ := fun k => by
    have := mul_pos (sub_pos.2 hlt) (hfrac k).1
    simp only [t]; linarith
  have ht0 : ∀ k, r₀ ≤ t k := fun k => by
    have := mul_le_mul_of_nonneg_left (hfrac k).2 (sub_pos.2 hlt).le
    simp only [t]; linarith
  have htinj : Function.Injective t := fun k k' h => by
    have h1 : (ρ - r₀) * (1 / ((k : ℝ) + 1)) = (ρ - r₀) * (1 / ((k' : ℝ) + 1)) := by
      simp only [t] at h; linarith
    have h2 := mul_left_cancel₀ (sub_pos.2 hlt).ne' h1
    have h3 : (k : ℝ) + 1 = (k' : ℝ) + 1 := by rw [one_div, one_div] at h2; exact inv_injective h2
    exact_mod_cast add_right_cancel h3
  have htlim : Tendsto t atTop (𝓝 ρ) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ρ - r₀)
    simpa [t] using this.const_sub ρ
  have hex : ∀ k, ∃ y, P.Robust (fun _ => t k) c y := fun k => by
    refine exists_isSol (fun w hw => IsSol.inner_nonneg hsol fun i _ => hw i) (z₀ := z) ?_
    rw [P.feas_iff]
    have := P.feas_iff.1 hsol.1
    exact ⟨this.1, fun l => (ht1 k).le.trans (this.2 l)⟩
  choose y hy using hex
  -- infinitely many of them have the same tight rows
  obtain ⟨S, hS⟩ := Finite.exists_infinite_fiber
    (fun k => tightSet P.row (P.rhs fun _ => t k) (y k))
  have hinf : {k | tightSet P.row (P.rhs fun _ => t k) (y k) = S}.Infinite :=
    Set.infinite_coe_iff.1 hS
  obtain ⟨k₂, hk₂⟩ := hinf.nonempty
  obtain ⟨k₁, hk₁, hne⟩ := (hinf.sdiff (Set.finite_singleton k₂)).nonempty
  have hk₂ : tightSet P.row (P.rhs fun _ => t k₂) (y k₂) = S := hk₂
  have hk₁ : tightSet P.row (P.rhs fun _ => t k₁) (y k₁) = S := hk₁
  have hspan : Submodule.span ℝ (P.row '' S) = ⊤ := hgen S (hk₂ ▸ (hy k₂).mem_span)
  have htne : t k₁ - t k₂ ≠ 0 := sub_ne_zero.2 fun h => hne (htinj h)
  let v : V n := (t k₁ - t k₂)⁻¹ • (y k₁ - y k₂)
  let x : ℝ → V n := fun s => y k₂ + (s - t k₂) • v
  have tight : ∀ k, tightSet P.row (P.rhs fun _ => t k) (y k) = S →
      ∀ i ∈ S, ⟪P.row i, y k⟫_ℝ = P.rhs (fun _ => t k) i := fun k hk i hi => by
    have : i ∈ tightSet P.row (P.rhs fun _ => t k) (y k) := hk ▸ hi
    exact this
  have hx : ∀ s, ∀ i ∈ S, ⟪P.row i, x s⟫_ℝ = P.rhs (fun _ => s) i := fun s i hi => by
    have e1 := tight k₁ hk₁ i hi
    have e2 := tight k₂ hk₂ i hi
    have e3 := P.rhs_affine (t k₁) (t k₂) i
    have e4 := P.rhs_affine s (t k₂) i
    simp only [x, v, inner_add_right, inner_smul_right, inner_sub_right]
    rw [e1, e2, e3, inv_mul_cancel_left₀ htne]
    linarith
  have hxy : ∀ k, tightSet P.row (P.rhs fun _ => t k) (y k) = S → x (t k) = y k := fun k hk =>
    eq_of_rows hspan fun i hi => by rw [hx _ i hi, tight k hk i hi]
  have hxc : Continuous x := by fun_prop
  have hfreq : ∃ᶠ k in atTop, tightSet P.row (P.rhs fun _ => t k) (y k) = S :=
    Nat.frequently_atTop_iff_infinite.2 hinf
  -- the limit is the decision at `ρ`
  have hfeas : Feas P.row (P.rhs fun _ => ρ) (x ρ) := fun i => by
    have hcl : IsClosed {s : ℝ | ⟪P.row i, x s⟫_ℝ ≤ P.rhs (fun _ => s) i} := by
      refine isClosed_le (continuous_const.inner hxc) ?_
      cases i <;> simp only [rhs, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
    refine hcl.mem_of_frequently_of_tendsto (hfreq.mono fun k hk => ?_) htlim
    change ⟪P.row i, x (t k)⟫_ℝ ≤ _
    rw [hxy k hk]; exact (hy k).1 i
  have hxsol : P.Robust (fun _ => ρ) c (x ρ) :=
    IsSol.transfer (hy k₂) hfeas fun i hi => hx ρ i (hk₂ ▸ hi)
  have hxz : x ρ = z := IsSol.unique hgen hxsol hsol
  -- so a slightly smaller size meets the target too
  have hsc : Continuous P.slack := continuous_pi fun l =>
    (continuous_const.sub (continuous_const.inner continuous_id)).div_const _
  have hev : ∀ᶠ k in atTop, 1 - ε < G (P.slack (x (t k))) := by
    have hc : Continuous fun s => G (P.slack (x s)) := hG.comp (hsc.comp hxc)
    have := (hc.tendsto ρ).comp htlim
    rw [hxz] at this
    exact this.eventually (eventually_gt_nhds hGlt)
  obtain ⟨k, hk, hk'⟩ := (hfreq.and_eventually hev).exists
  rw [hxy k hk] at hk'
  exact absurd (hmin (t k) (ht0 k) ⟨y k, hy k, hk'.le⟩) (not_le.2 (ht1 k))

/-- **Theorem 2(a').** For almost every right-hand side and almost every cost: if at least two
uncertain limits are tight at the decision of the calibrated size, one size is strictly suboptimal.
Nothing is assumed about degeneracy. -/
theorem one_size_suboptimal_ae_rhs [Fintype J] [Fintype L] {μ : Measure (L → ℝ)}
    [IsProbabilityMeasure μ] (hμ : NiceLaw μ) (hstrict : StrictMono (jointCdf μ)) {ε : ℝ}
    (hε : ε < 1) (r₀ : ℝ) :
    ∀ᵐ b : L → ℝ, (∃ zS, (P.withB b).InZ zS ∧ 1 - ε < jointCdf μ ((P.withB b).slack zS)) →
      ∀ᵐ c : V n, ∀ ρ z, (P.withB b).Calibrated ((P.withB b).Target μ ε) r₀ c ρ z →
        2 ≤ ((P.withB b).tightLimits ρ z).ncard → (P.withB b).Beaten μ ε c z := by
  classical
  have hnull : volume (⋃ T : Set J, ⋃ l₁ : L, ⋃ l₂ : L,
      ⋃ (_ : n ≤ Module.finrank ℝ (Submodule.span ℝ (P.d '' T)) + 1 ∧ l₁ ≠ l₂),
        P.Bad (jointCdf μ) ε r₀ T l₁ l₂) = 0 :=
    measure_iUnion_null fun T => measure_iUnion_null fun l₁ => measure_iUnion_null fun l₂ =>
      measure_iUnion_null fun h => P.bad_null hstrict hμ.diff.continuous ε r₀ h.1 h.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with b hb hS
  filter_upwards [(P.withB b).one_size_suboptimal_rank hμ hε hS r₀, ae_generic (P.withB b).row]
    with c hc hgen ρ z hcal h2
  refine hc ρ z hcal ?_
  by_contra hrank
  obtain ⟨l₁, h₁, l₂, h₂, hl⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h2
  refine hb ?_
  simp only [Set.mem_iUnion]
  refine ⟨P.tightCertain z, l₁, l₂, ⟨?_, hl⟩, ρ, z, fun j hj => hj, h₁, h₂,
    (P.withB b).size_or_tight hμ.diff.continuous hgen hcal⟩
  have : (P.withB b).d '' (P.withB b).tightCertain z = P.d '' P.tightCertain z := rfl
  rw [this] at hrank
  omega

/-- Right-hand sides for which rows of rank at least `n-1` and two limits with fixed protections can
be tight together. -/
lemma badFixed_null [Fintype L] [DecidableEq L] (s : L → ℝ) {T : Set J}
    (hT : n ≤ Module.finrank ℝ (Submodule.span ℝ (P.d '' T)) + 1) {l₁ l₂ : L} (hl : l₁ ≠ l₂) :
    volume {b : L → ℝ | ∃ z : V n, (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
      ⟪P.a l₁, z⟫_ℝ = b l₁ - s l₁ * P.σ l₁ ∧ ⟪P.a l₂, z⟫_ℝ = b l₂ - s l₂ * P.σ l₂} = 0 := by
  by_cases hne : ∃ z₀ : V n, ∀ j ∈ T, ⟪P.d j, z₀⟫_ℝ = P.δ j
  swap
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro b ⟨z, hz, _⟩
    exact hne ⟨z, hz⟩
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨w, hw⟩ := exists_line _ hT
  have hline : ∀ z : V n, (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) → ∃ t : ℝ, z = z₀ + t • w := by
    intro z hz
    obtain ⟨t, ht⟩ := hw (z - z₀) fun k hk => by
      induction hk using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        rw [inner_sub_right, hz j hj, hz₀ j hj, sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    exact ⟨t, by rw [← ht]; abel⟩
  -- a nonzero linear relation between `b l₁` and `b l₂`
  obtain ⟨p, q, k, hpq, hrel⟩ : ∃ p q k : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ (b : L → ℝ) (t : ℝ),
      ⟪P.a l₁, z₀ + t • w⟫_ℝ = b l₁ - s l₁ * P.σ l₁ →
      ⟪P.a l₂, z₀ + t • w⟫_ℝ = b l₂ - s l₂ * P.σ l₂ → p * b l₁ + q * b l₂ = k := by
    by_cases h : ⟪P.a l₁, w⟫_ℝ = 0 ∧ ⟪P.a l₂, w⟫_ℝ = 0
    · refine ⟨1, 0, ⟪P.a l₁, z₀⟫_ℝ + s l₁ * P.σ l₁, Or.inl one_ne_zero, fun b t h1 _ => ?_⟩
      rw [inner_add_right, inner_smul_right, h.1] at h1
      linarith
    · refine ⟨⟪P.a l₂, w⟫_ℝ, -⟪P.a l₁, w⟫_ℝ,
        ⟪P.a l₂, w⟫_ℝ * (⟪P.a l₁, z₀⟫_ℝ + s l₁ * P.σ l₁) -
          ⟪P.a l₁, w⟫_ℝ * (⟪P.a l₂, z₀⟫_ℝ + s l₂ * P.σ l₂), ?_, fun b t h1 h2 => ?_⟩
      · by_contra h'
        push Not at h'
        exact h ⟨neg_eq_zero.1 h'.2, h'.1⟩
      · rw [inner_add_right, inner_smul_right] at h1 h2
        linear_combination (-⟪P.a l₂, w⟫_ℝ) * h1 + ⟪P.a l₁, w⟫_ℝ * h2
  have hsub : {b : L → ℝ | ∃ z : V n, (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
      ⟪P.a l₁, z⟫_ℝ = b l₁ - s l₁ * P.σ l₁ ∧ ⟪P.a l₂, z⟫_ℝ = b l₂ - s l₂ * P.σ l₂} ⊆
      {b | p * b l₁ + q * b l₂ = k} := by
    rintro b ⟨z, hz, h1, h2⟩
    obtain ⟨t, rfl⟩ := hline z hz
    exact hrel b t h1 h2
  have hmeas : MeasurableSet {b : L → ℝ | p * b l₁ + q * b l₂ = k} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  refine measure_mono_null hsub ?_
  rcases hpq with hp | hq
  · refine null_of_lines hmeas (Pi.single l₁ 1) fun b u hu u' hu' => ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hl.symm, smul_eq_mul, mul_one, mul_zero, add_zero] at hu hu'
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (show p * (u - u') = 0 by linear_combination hu - hu')).resolve_left hp)
  · refine null_of_lines hmeas (Pi.single l₂ 1) fun b u hu u' hu' => ?_
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hl, smul_eq_mul, mul_one, mul_zero, add_zero] at hu hu'
    exact sub_eq_zero.1 ((mul_eq_zero.1
      (show q * (u - u') = 0 by linear_combination hu - hu')).resolve_left hq)

/-- **Theorem 2(d).** Fix any protections `s` before the cost is known. For almost every right-hand
side and almost every cost: if their robust decision meets the target and leaves two or more
uncertain limits tight, it is strictly suboptimal. -/
theorem fixed_set_suboptimal [Fintype J] [Fintype L] {μ : Measure (L → ℝ)}
    [IsProbabilityMeasure μ] (hμ : NiceLaw μ) {ε : ℝ} (hε : ε < 1) (s : L → ℝ) :
    ∀ᵐ b : L → ℝ, (∃ zS, (P.withB b).InZ zS ∧ 1 - ε < jointCdf μ ((P.withB b).slack zS)) →
      ∀ᵐ c : V n, ∀ z, (P.withB b).Robust s c z → z ∈ (P.withB b).Target μ ε →
        2 ≤ {l | ⟪P.a l, z⟫_ℝ = b l - s l * P.σ l}.ncard → (P.withB b).Beaten μ ε c z := by
  classical
  have hnull : volume (⋃ T : Set J, ⋃ l₁ : L, ⋃ l₂ : L,
      ⋃ (_ : n ≤ Module.finrank ℝ (Submodule.span ℝ (P.d '' T)) + 1 ∧ l₁ ≠ l₂),
        {b : L → ℝ | ∃ z : V n, (∀ j ∈ T, ⟪P.d j, z⟫_ℝ = P.δ j) ∧
          ⟪P.a l₁, z⟫_ℝ = b l₁ - s l₁ * P.σ l₁ ∧ ⟪P.a l₂, z⟫_ℝ = b l₂ - s l₂ * P.σ l₂}) = 0 :=
    measure_iUnion_null fun T => measure_iUnion_null fun l₁ => measure_iUnion_null fun l₂ =>
      measure_iUnion_null fun h => P.badFixed_null s h.1 h.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with b hb hS
  set Q := P.withB b with hQ
  obtain ⟨zS, hZS, hlt⟩ := hS
  have hSneg : Q.hfun μ ε zS < 0 := by
    have := Real.log_lt_log (by linarith) hlt
    simp only [hfun]; linarith
  have hN : volume (⋃ S : Set (J ⊕ L), ⋃ (_ : Submodule.span ℝ (Q.row '' S) = ⊤),
      ⋃ z ∈ {z : V n | ∀ i ∈ S, ⟪Q.row i, z⟫_ℝ = Q.rhs s i},
        ⋃ (_ : Q.coneSpan (Q.hfun μ ε) z ≠ ⊤), (Q.coneSpan (Q.hfun μ ε) z : Set (V n))) = 0 := by
    refine measure_iUnion_null fun S => measure_iUnion_null fun hS => ?_
    have hsub : {z : V n | ∀ i ∈ S, ⟪Q.row i, z⟫_ℝ = Q.rhs s i}.Subsingleton :=
      fun z hz z' hz' => eq_of_rows hS fun i hi => (hz i hi).trans (hz' i hi).symm
    exact (measure_biUnion_null_iff hsub.countable).2 fun z _ =>
      measure_iUnion_null fun hz => Measure.addHaar_submodule _ _ hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN, ae_generic Q.row] with c hcN hgen z hsol hzT h2
  have hproper : Q.coneSpan (Q.hfun μ ε) z ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Q.coneSpan (Q.hfun μ ε) z) ≤
        1 + Module.finrank ℝ (Submodule.span ℝ (Q.d '' Q.tightCertain z)) := by
      rw [coneSpan, Submodule.span_insert]
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      gcongr
      exact (finrank_span_le_card _).trans (by simp)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    obtain ⟨l₁, h₁, l₂, h₂, hl⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h2
    refine hb ?_
    simp only [Set.mem_iUnion]
    refine ⟨P.tightCertain z, l₁, l₂, ⟨?_, hl⟩, z, fun j hj => hj, h₁, h₂⟩
    have : Q.d '' Q.tightCertain z = P.d '' P.tightCertain z := rfl
    rw [this] at h1
    omega
  have hcz : c ∉ Q.coneSpan (Q.hfun μ ε) z := fun hmem => hcN <| by
    refine Set.mem_iUnion₂.2 ⟨_, hgen _ hsol.mem_span, Set.mem_iUnion₂.2 ⟨z, fun i hi => hi, ?_⟩⟩
    exact Set.mem_iUnion.2 ⟨hproper, hmem⟩
  have hzF : Q.hfun μ ε z ≤ 0 := by rw [Q.target_eq hμ hε] at hzT; exact hzT
  obtain ⟨z', g1, g2, g3⟩ := Q.exists_better (Q.hfun_convex hμ) (Q.hfun_diff hμ) hZS hSneg
    (Q.feas_iff.1 hsol.1).1 hzF hcz
  refine Q.beaten_of_better hsol g1 ?_ g3
  rw [Q.target_eq hμ hε]; exact g2

end Prob
end SL

#print axioms SL.Prob.one_size_suboptimal_ae_rhs
#print axioms SL.Prob.fixed_set_suboptimal
