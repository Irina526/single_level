import Mathlib

/-! Lyapunov's convexity theorem in the form that Step 1 of the proof of Theorem `thm:price` uses.
Mathlib has only the definition of a measure without atoms. The proof is the one of Lindenstrauss with
the lemma of Krein and Milman. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace SL.Targets

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A set of positive measure contains any number of disjoint sets of positive measure. -/
lemma exists_disjoint_pos {ν : Measure Ω} [IsFiniteMeasure ν] [NoAtoms ν] (k : ℕ) :
    ∀ {S : Set Ω}, MeasurableSet S → 0 < ν S → ∃ B : Fin k → Set Ω, (∀ j, MeasurableSet (B j)) ∧
      (∀ j, B j ⊆ S) ∧ (∀ j, 0 < ν (B j)) ∧ Pairwise fun i j => Disjoint (B i) (B j) := by
  induction k with
  | zero => intro S _ _; exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  | succ k ih =>
    intro S hS hpos
    obtain ⟨t, htS, ht, ht0, htlt⟩ := NoAtoms.exists_measurable_subset_lt hS hpos
    have h1 : 0 < ν (S \ t) := by
      rw [measure_sdiff htS ht.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt htlt
    obtain ⟨B, hB, hBS, hB0, hBd⟩ := ih (MeasurableSet.diff hS ht) h1
    refine ⟨Fin.cons t B, fun j => ?_, fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ht (fun j => ?_) j; exact hB j
    · refine Fin.cases htS (fun j => ?_) j; exact (hBS j).trans sdiff_subset
    · refine Fin.cases ht0 (fun j => ?_) j; exact hB0 j
    · have h2 : ∀ j, Disjoint t (B j) := fun j =>
        (disjoint_sdiff_right (s := t) (t := S)).mono_right (hBS j)
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; exact h2 j
      · intro _; exact (h2 i).symm
      · intro h; exact hBd fun h' => h (congrArg Fin.succ h')

section
variable (ν : Measure Ω)

/-- A square integrable function as an element of the weak dual. -/
noncomputable def toW (u : Lp ℝ 2 ν) : WeakDual ℝ (Lp ℝ 2 ν) :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν) u)

lemma toW_apply (u g : Lp ℝ 2 ν) : toW ν u g = ∫ x, u x * g x ∂ν := by
  change ⟪u, g⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

lemma integrable_mul (u g : Lp ℝ 2 ν) : Integrable (fun x => u x * g x) ν := by
  refine (L2.integrable_inner (𝕜 := ℝ) u g).congr (Eventually.of_forall fun x => by simp [mul_comm])

lemma toW_surj (x : WeakDual ℝ (Lp ℝ 2 ν)) : ∃ u, toW ν u = x :=
  ⟨(InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).symm (WeakDual.toStrongDual x), by simp [toW]⟩

/-- The functions with values in `[0, 1]` that have prescribed averages. -/
def K {ι : Type*} (φ : ι → Lp ℝ 2 ν) (c : ι → ℝ) : Set (WeakDual ℝ (Lp ℝ 2 ν)) :=
  {x | (∀ g : Lp ℝ 2 ν, 0 ≤ g → 0 ≤ x g ∧ x g ≤ ∫ t, g t ∂ν) ∧ ∀ i, x (φ i) = c i}

variable {ν} [IsFiniteMeasure ν] {ι : Type*} {φ : ι → Lp ℝ 2 ν} {c : ι → ℝ}

lemma mem_K_iff (u : Lp ℝ 2 ν) :
    toW ν u ∈ K ν φ c ↔ (∀ᵐ x ∂ν, 0 ≤ u x ∧ u x ≤ 1) ∧ ∀ i, ∫ x, u x * φ i x ∂ν = c i := by
  have hL : ∀ g : Lp ℝ 2 ν, Integrable g ν := fun g => (Lp.memLp g).integrable (by norm_num)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i => by rw [← toW_apply]; exact h2 i⟩
    have h3 : ∀ s, MeasurableSet s → 0 ≤ ∫ x in s, u x ∂ν ∧ ∫ x in s, u x ∂ν ≤ ∫ x in s, 1 ∂ν := by
      intro s hs
      have h4 := h1 (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ)) (by
        rw [← Lp.coeFn_nonneg]
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top ν s)
          (c := (1 : ℝ))] with x hx
        rw [hx]; exact indicator_nonneg (fun _ _ => zero_le_one) _)
      have h5 : toW ν u (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ)) =
          ∫ x in s, u x ∂ν := by
        change ⟪u, _⟫_ℝ = _
        rw [real_inner_comm, L2.inner_indicatorConstLp_one]
      rw [h5, integral_indicatorConstLp] at h4
      simpa using h4
    have h6 := ae_nonneg_of_forall_setIntegral_nonneg (hL u) fun s hs _ => (h3 s hs).1
    have h7 := ae_le_of_forall_setIntegral_le (hL u) (integrable_const (1 : ℝ))
      fun s hs _ => (h3 s hs).2
    filter_upwards [h6, h7] with x hx hx' using ⟨hx, hx'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => ?_, fun i => by rw [toW_apply]; exact h2 i⟩
    rw [← Lp.coeFn_nonneg] at hg
    rw [toW_apply]
    constructor
    · refine integral_nonneg_of_ae ?_
      filter_upwards [h1, hg] with x hx hx' using mul_nonneg hx.1 hx'
    · refine integral_mono_ae (integrable_mul ν u g) (hL g) ?_
      filter_upwards [h1, hg] with x hx hx'
      exact mul_le_of_le_one_left hx' hx.2

lemma isCompact_K : IsCompact (K ν φ c) := by
  refine WeakDual.isCompact_of_bounded_of_closed ?_ ?_
  · obtain ⟨one, hone⟩ : ∃ one : Lp ℝ 2 ν, one =ᵐ[ν] fun _ => (1 : ℝ) :=
      ⟨(memLp_const (1 : ℝ)).toLp _, MemLp.coeFn_toLp _⟩
    refine (WeakDual.isBounded_closedBall (𝕜 := ℝ) (E := Lp ℝ 2 ν) 0 ‖one‖).subset fun x hx => ?_
    obtain ⟨u, rfl⟩ := toW_surj ν x
    obtain ⟨h1, -⟩ := (mem_K_iff u).1 hx
    have h2 : ‖WeakDual.toStrongDual (toW ν u)‖ = ‖u‖ := (InnerProductSpace.toDual ℝ (Lp ℝ 2 ν)).norm_map u
    change dist (WeakDual.toStrongDual (toW ν u)) 0 ≤ ‖one‖
    rw [dist_zero_right]
    refine h2.trans_le ?_
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h1, hone] with x hx hx'
    rw [hx', Real.norm_eq_abs, abs_of_nonneg hx.1]; simpa using hx.2
  · have h1 : ∀ g, Continuous fun x : WeakDual ℝ (Lp ℝ 2 ν) => x g := fun g =>
      WeakDual.continuous_eval continuous_id g
    have h2 : K ν φ c = (⋂ g : Lp ℝ 2 ν, ⋂ _ : 0 ≤ g, {x | 0 ≤ x g} ∩ {x | x g ≤ ∫ t, g t ∂ν}) ∩
        ⋂ i, {x | x (φ i) = c i} := by
      ext x; simp [K]
    rw [h2]
    refine (isClosed_iInter fun g => isClosed_iInter fun _ => ?_).inter
      (isClosed_iInter fun i => isClosed_eq (h1 _) continuous_const)
    exact (isClosed_le continuous_const (h1 g)).inter (isClosed_le (h1 g) continuous_const)

/-- An extreme point is an indicator function. -/
lemma exists_set_of_K [NoAtoms ν] [Finite ι] (hne : (K ν φ c).Nonempty) :
    ∃ A, MeasurableSet A ∧ ∀ i, ∫ x in A, φ i x ∂ν = c i := by
  have := Fintype.ofFinite ι
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Lp ℝ 2 ν)) :=
    LinearMap.IsWeak.locallyConvexSpace (WeakDual.pairing ℝ (Lp ℝ 2 ν))
  obtain ⟨x, hx⟩ := isCompact_K.extremePoints_nonempty hne
  rw [mem_extremePoints] at hx
  obtain ⟨hxK, hext⟩ := hx
  obtain ⟨u, rfl⟩ := toW_surj ν x
  obtain ⟨h01, hav⟩ := (mem_K_iff u).1 hxK
  have hum : Measurable u := (Lp.stronglyMeasurable u).measurable
  -- `u` takes the values zero and one only
  have hmain : ∀ n : ℕ, ν {x | 1 / ((n : ℝ) + 1) ≤ u x ∧ u x ≤ 1 - 1 / ((n : ℝ) + 1)} = 0 := by
    intro n
    by_contra hpos
    set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hSm : MeasurableSet {x | δ ≤ u x ∧ u x ≤ 1 - δ} :=
      (measurableSet_le measurable_const hum).inter (measurableSet_le hum measurable_const)
    obtain ⟨B, hB, hBS, hB0, hBd⟩ := exists_disjoint_pos (ν := ν) (Fintype.card ι + 1) hSm
      (pos_iff_ne_zero.2 hpos)
    have hdep : ¬ LinearIndependent ℝ (fun j i => ∫ x in B j, φ i x ∂ν :
        Fin (Fintype.card ι + 1) → ι → ℝ) := fun h => by
      have := h.fintype_card_le_finrank
      simp at this
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨a, ha, j₀, hj₀⟩ := hdep
    set M : ℝ := ∑ j, |a j| with hM
    have hM0 : 0 < M := (abs_pos.2 hj₀).trans_le
      (Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j₀))
    let h : Ω → ℝ := fun x => ∑ j, (δ / M * a j) * (B j).indicator (fun _ => (1 : ℝ)) x
    have hhm : Measurable h := Finset.measurable_sum _ fun j _ =>
      (measurable_const.indicator (hB j)).const_mul _
    have hhS : ∀ x, x ∉ {x | δ ≤ u x ∧ u x ≤ 1 - δ} → h x = 0 := fun x hx =>
      Finset.sum_eq_zero fun j _ => by
        rw [indicator_of_notMem (fun h => hx (hBS j h)), mul_zero]
    have hhb : ∀ x, |h x| ≤ δ := by
      intro x
      calc |h x| ≤ ∑ j, |(δ / M * a j) * (B j).indicator (fun _ => (1 : ℝ)) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, δ / M * |a j| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_pos (div_pos hδ0 hM0)]
            refine mul_le_of_le_one_right (by positivity) ?_
            by_cases hj : x ∈ B j <;> simp [hj]
        _ = δ := by rw [← Finset.mul_sum, ← hM]; field_simp
    have hhL : MemLp h 2 ν := MemLp.of_bound hhm.aestronglyMeasurable δ
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hhb x)
    set v : Lp ℝ 2 ν := hhL.toLp h with hv
    have hvh : v =ᵐ[ν] h := hhL.coeFn_toLp
    -- integrals against `h`
    have hint : ∀ g : Lp ℝ 2 ν, ∫ x, h x * g x ∂ν = ∑ j, δ / M * a j * ∫ x in B j, g x ∂ν := by
      intro g
      have hgL : Integrable g ν := (Lp.memLp g).integrable (by norm_num)
      have h1 : ∀ x, h x * g x = ∑ j, (δ / M * a j) * (B j).indicator (fun x => g x) x := by
        intro x
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : x ∈ B j <;> simp [hj]
      simp_rw [h1]
      rw [integral_finsetSum _ fun j _ => (hgL.indicator (hB j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_indicator (hB j)]
    have hφ : ∀ i, ∫ x, v x * φ i x ∂ν = 0 := by
      intro i
      rw [integral_congr_ae (g := fun x => h x * φ i x)
        (by filter_upwards [hvh] with x hx; rw [hx]), hint]
      have h2 := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, h2, mul_zero]
    -- both perturbations stay in the set
    have hpert : ∀ s : ℝ, |s| = 1 → toW ν (u + s • v) ∈ K ν φ c := by
      intro s hs
      have hco : (u + s • v : Lp ℝ 2 ν) =ᵐ[ν] fun x => u x + s * h x := by
        filter_upwards [Lp.coeFn_add u (s • v), Lp.coeFn_smul s v, hvh] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
      refine (mem_K_iff _).2 ⟨?_, fun i => ?_⟩
      · filter_upwards [hco, h01] with x hx hx'
        rw [hx]
        by_cases hxS : x ∈ {x | δ ≤ u x ∧ u x ≤ 1 - δ}
        · have h1 : |s * h x| ≤ δ := by rw [abs_mul, hs, one_mul]; exact hhb x
          have h2 := abs_le.1 h1
          obtain ⟨h3, h4⟩ : δ ≤ u x ∧ u x ≤ 1 - δ := hxS
          constructor <;> linarith
        · rw [hhS x hxS, mul_zero, add_zero]; exact hx'
      · have h1 : (fun x => (u + s • v : Lp ℝ 2 ν) x * φ i x) =ᵐ[ν]
            fun x => u x * φ i x + s * (v x * φ i x) := by
          filter_upwards [Lp.coeFn_add u (s • v), Lp.coeFn_smul s v] with x h1 h2
          rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae h1, integral_add (integrable_mul ν u _)
          ((integrable_mul ν v _).const_mul s), integral_const_mul, hφ, hav]
        simp
    have hadd : ∀ s : ℝ, toW ν (u + s • v) = toW ν u + s • toW ν v := fun s => by
      simp [toW]
    have h3 := hext _ (hpert 1 (by simp)) _ (hpert (-1) (by simp))
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hadd, hadd]; module⟩
    have h4 : toW ν v = 0 := by
      have := h3.1
      rw [hadd, one_smul] at this
      simpa using this
    have h5 := toW_apply ν v (indicatorConstLp 2 (hB j₀) (measure_ne_top ν _) (1 : ℝ))
    rw [h4] at h5
    have h6 : ∫ x, v x * indicatorConstLp 2 (hB j₀) (measure_ne_top ν _) (1 : ℝ) x ∂ν =
        δ / M * a j₀ * ν.real (B j₀) := by
      have h7 : (fun x => v x * indicatorConstLp 2 (hB j₀) (measure_ne_top ν _) (1 : ℝ) x) =ᵐ[ν]
          (B j₀).indicator fun _ => δ / M * a j₀ := by
        filter_upwards [hvh, indicatorConstLp_coeFn (p := 2) (hs := hB j₀)
          (hμs := measure_ne_top ν (B j₀)) (c := (1 : ℝ))] with x h1 h2
        rw [h1, h2]
        by_cases hj : x ∈ B j₀
        · rw [indicator_of_mem hj, indicator_of_mem hj, mul_one]
          change ∑ j, _ = _
          rw [Finset.sum_eq_single j₀]
          · rw [indicator_of_mem hj, mul_one]
          · intro j _ hjj
            rw [indicator_of_notMem (fun h => (disjoint_left.1 (hBd hjj)) h hj), mul_zero]
          · simp
        · rw [indicator_of_notMem hj, indicator_of_notMem hj, mul_zero]
      rw [integral_congr_ae h7, integral_indicator (hB j₀), setIntegral_const, smul_eq_mul, mul_comm]
    rw [h6] at h5
    have h8 : 0 < ν.real (B j₀) := ENNReal.toReal_pos (hB0 j₀).ne' (measure_ne_top _ _)
    have h9 : δ / M * a j₀ * ν.real (B j₀) ≠ 0 := by positivity
    exact h9 h5.symm
  have h2 : ∀ᵐ x ∂ν, u x = 0 ∨ u x = 1 := by
    have h3 : ∀ᵐ x ∂ν, ∀ n : ℕ, ¬ (1 / ((n : ℝ) + 1) ≤ u x ∧ u x ≤ 1 - 1 / ((n : ℝ) + 1)) :=
      ae_all_iff.2 fun n => by rw [ae_iff]; simpa using hmain n
    filter_upwards [h01, h3] with x hx hx'
    by_contra hcon
    push Not at hcon
    have h4 : 0 < u x := lt_of_le_of_ne hx.1 (Ne.symm hcon.1)
    have h5 : u x < 1 := lt_of_le_of_ne hx.2 hcon.2
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min h4 (sub_pos.2 h5))
    exact hx' n ⟨(hn.trans_le (min_le_left _ _)).le, by
      have := hn.trans_le (min_le_right _ _); linarith⟩
  refine ⟨{x | u x = 1}, measurableSet_eq_fun hum measurable_const, fun i => ?_⟩
  rw [← hav i, ← integral_indicator (measurableSet_eq_fun hum measurable_const)]
  refine integral_congr_ae ?_
  filter_upwards [h2] with x hx
  rcases hx with hx | hx
  · rw [indicator_of_notMem, hx, zero_mul]
    intro (h : u x = 1); rw [hx] at h; exact zero_ne_one h
  · rw [indicator_of_mem (show x ∈ {x | u x = 1} from hx), hx, one_mul]

end

/-- **The convexity theorem of Lyapunov**, for a finite measure without atoms and finitely many
integrable functions. Some set carries the fraction `w` of every total. -/
theorem lyapunov_fraction {μ : Measure Ω} [IsFiniteMeasure μ] [NoAtoms μ] {ι : Type*} [Finite ι]
    {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ∃ A, MeasurableSet A ∧ ∀ i, ∫ x in A, f i x ∂μ = w * ∫ x, f i x ∂μ := by
  have := Fintype.ofFinite ι
  let g : ι → Ω → ℝ := fun i => (hf i).1.mk _
  have hg : ∀ i, StronglyMeasurable (g i) := fun i => (hf i).1.stronglyMeasurable_mk
  have hfg : ∀ i, f i =ᵐ[μ] g i := fun i => (hf i).1.ae_eq_mk
  have hgi : ∀ i, Integrable (g i) μ := fun i => (hf i).congr (hfg i)
  let d : Ω → NNReal := fun x => 1 + ∑ i, ‖g i x‖₊
  have hd : Measurable d := measurable_const.add
    (Finset.measurable_sum _ fun i _ => (hg i).measurable.nnNorm)
  have hd1 : ∀ x, 1 ≤ d x := fun x => le_self_add
  have hdg : ∀ i x, |g i x| ≤ d x := fun i x => by
    have h2 : ‖g i x‖₊ ≤ ∑ i, ‖g i x‖₊ :=
      Finset.single_le_sum (f := fun i => ‖g i x‖₊) (fun i _ => zero_le) (Finset.mem_univ i)
    have h3 : ‖g i x‖₊ ≤ d x := h2.trans le_add_self
    exact_mod_cast h3
  set ν : Measure Ω := μ.withDensity fun x => (d x : ℝ≥0∞) with hν
  have hfin : IsFiniteMeasure ν := by
    refine isFiniteMeasure_withDensity ?_
    have h2 : ∀ x, (d x : ℝ≥0∞) = 1 + ∑ i, ‖g i x‖ₑ := fun x => by
      simp only [d]; push_cast; rfl
    simp_rw [h2]
    rw [lintegral_add_left measurable_const, lintegral_finsetSum _ fun i _ => (hg i).measurable.eNorm]
    · refine ENNReal.add_ne_top.2 ⟨by simp, ENNReal.sum_ne_top.2 fun i _ => ?_⟩
      exact (hgi i).2.ne
  have hle : μ ≤ ν := by
    calc μ = μ.withDensity 1 := withDensity_one.symm
      _ ≤ ν := withDensity_mono (Eventually.of_forall fun x => by
        change (1 : ℝ≥0∞) ≤ d x; exact_mod_cast hd1 x)
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hna : NoAtoms ν := by
    rw [noAtoms_iff_forall_exists]
    intro s hs hpos
    have h2 : 0 < μ s := pos_iff_ne_zero.2 fun h => hpos.ne' (hac h)
    obtain ⟨t, hts, ht, ht0, htlt⟩ := NoAtoms.exists_measurable_subset_lt hs h2
    refine ⟨t, hts, ht, ht0.trans_le (hle t), ?_⟩
    have h3 : 0 < μ (s \ t) := by
      rw [measure_sdiff hts ht.nullMeasurableSet (measure_ne_top _ _)]
      exact tsub_pos_of_lt htlt
    rw [← tsub_pos_iff_lt, ← measure_sdiff hts ht.nullMeasurableSet (measure_ne_top _ _)]
    exact h3.trans_le (hle _)
  have hφL : ∀ i, MemLp (fun x => g i x / d x) 2 ν := fun i => by
    refine MemLp.of_bound ((hg i).measurable.div hd.coe_nnreal_real).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    have h2 : (0 : ℝ) < d x := zero_lt_one.trans_le (by exact_mod_cast hd1 x)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_one h2]
    exact hdg i x
  have hint : ∀ i, ∀ A, MeasurableSet A →
      ∫ x in A, (hφL i).toLp _ x ∂ν = ∫ x in A, f i x ∂μ := by
    intro i A hA
    rw [integral_congr_ae (ae_restrict_of_ae (hφL i).coeFn_toLp), hν,
      setIntegral_withDensity_eq_setIntegral_smul hd _ hA]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hfg i)] with x hx
    have h2 : (0 : ℝ) < d x := zero_lt_one.trans_le (by exact_mod_cast hd1 x)
    rw [hx, NNReal.smul_def, smul_eq_mul]
    field_simp
  have hne : (K ν (fun i => (hφL i).toLp _) fun i => w * ∫ x, f i x ∂μ).Nonempty := by
    refine ⟨toW ν ((memLp_const w).toLp _), (mem_K_iff _).2 ⟨?_, fun i => ?_⟩⟩
    · filter_upwards [(memLp_const (μ := ν) (p := 2) w).coeFn_toLp] with x hx
      rw [hx]; exact ⟨h0, h1⟩
    · have h2 := hint i univ MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at h2
      rw [← h2, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (μ := ν) (p := 2) w).coeFn_toLp] with x hx
      rw [hx]
  obtain ⟨A, hA, h⟩ := exists_set_of_K hne
  exact ⟨A, hA, fun i => by rw [← h i, hint i A hA]⟩

end SL.Targets

#print axioms SL.Targets.lyapunov_fraction
