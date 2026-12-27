import SingleLevel.MultiplyLaw

/-! The slab condition for spherical laws. For a spherical law whose tail is Lipschitz near `a₀`, the set
`{v | |⟪v, e⟫ - a| ≤ t (1 + |v|)}` has probability at most `K t`, uniformly over unit vectors `e` and `a` near
`a₀`. No moment and no density of the norm is needed. Large `v` are treated by a rotation argument: the
images of the slab under `1/t` rotations are disjoint. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ}

/-- The reflection that maps `e` to `cos φ e + sin φ f` and `f` to `sin φ e - cos φ f`. -/
lemma exists_reflection {e f : V m} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (φ : ℝ) :
    ∃ R : (V m) ≃ₗᵢ[ℝ] (V m), ∀ v, ⟪R v, e⟫_ℝ = Real.cos φ * ⟪v, e⟫_ℝ + Real.sin φ * ⟪v, f⟫_ℝ ∧
      ⟪R v, f⟫_ℝ = Real.sin φ * ⟪v, e⟫_ℝ - Real.cos φ * ⟪v, f⟫_ℝ := by
  set c := Real.cos (φ / 2)
  set s := Real.sin (φ / 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos φ = c ^ 2 - s ^ 2 := by
    rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul']
  have hs : Real.sin φ = 2 * s * c := by
    rw [show φ = 2 * (φ / 2) by ring, Real.sin_two_mul]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hff : ⟪f, f⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact hef
  let w : V m := s • e - c • f
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee, hff, hef,
      hfe, RCLike.conj_to_real]
    linarith
  refine ⟨(ℝ ∙ w)ᗮ.reflection, fun v => ?_⟩
  have hR : (ℝ ∙ w)ᗮ.reflection v = v - (2 * ⟪w, v⟫_ℝ) • w := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hw' : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    simp [hw', two_smul, two_mul, add_smul]
  have hwv : ⟪w, v⟫_ℝ = s * ⟪v, e⟫_ℝ - c * ⟪v, f⟫_ℝ := by
    rw [real_inner_comm]; simp only [w, inner_sub_right, inner_smul_right]
  rw [hR, hwv, hc, hs]
  simp only [w, inner_sub_left, inner_smul_left, hee, hff, hef, hfe, RCLike.conj_to_real]
  constructor
  · linear_combination (-⟪v, e⟫_ℝ) * hcs
  · linear_combination (-⟪v, f⟫_ℝ) * hcs

/-- **Rotation argument.** The part of the slab where `v` has a component of size `c |v|` in a direction
`f` orthogonal to `e`. -/
lemma slab_dir {μ : Measure (V m)} [IsProbabilityMeasure μ] (hμ : Mult.Spherical μ) {e f : V m}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (a : ℝ) {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (ht : 0 < t) :
    μ.real {v | v ≠ 0 ∧ |⟪v, e⟫_ℝ - a| ≤ 2 * t * ‖v‖ ∧ c * ‖v‖ ≤ ⟪v, f⟫_ℝ} ≤ 68 * t / c ^ 2 := by
  set S : Set (V m) := {v | v ≠ 0 ∧ |⟪v, e⟫_ℝ - a| ≤ 2 * t * ‖v‖ ∧ c * ‖v‖ ≤ ⟪v, f⟫_ℝ}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun v : V m => |⟪v, e⟫_ℝ - a| := by fun_prop
    have h2 : Measurable fun v : V m => 2 * t * ‖v‖ := by fun_prop
    have h3 : Measurable fun v : V m => c * ‖v‖ := by fun_prop
    have h4 : Measurable fun v : V m => ⟪v, f⟫_ℝ := by fun_prop
    exact (measurableSet_singleton (0 : V m)).compl.inter
      ((measurableSet_le h1 h2).inter (measurableSet_le h3 h4))
  rcases le_or_gt (c ^ 2) (68 * t) with h1 | h1
  · refine measureReal_le_one.trans ?_
    rwa [le_div_iff₀ (by positivity), one_mul]
  choose R hR using fun φ : ℝ => exists_reflection he hf hef φ
  let step : ℝ := 17 * t / c
  have hstep : 0 < step := by positivity
  let M : ℕ := ⌊c ^ 2 / (34 * t)⌋₊
  have hM : c ^ 2 / (68 * t) ≤ M := by
    have h2 : c ^ 2 / (34 * t) < M + 1 := Nat.lt_floor_add_one _
    have h3 : c ^ 2 / (34 * t) = 2 * (c ^ 2 / (68 * t)) := by field_simp; norm_num
    have h4 : 1 < c ^ 2 / (68 * t) := by rwa [one_lt_div (by positivity)]
    linarith
  have hM' : M * step ≤ c / 2 := by
    have h2 : (M : ℝ) ≤ c ^ 2 / (34 * t) := Nat.floor_le (by positivity)
    calc M * step ≤ c ^ 2 / (34 * t) * step := by gcongr
      _ = c / 2 := by simp only [step]; field_simp; norm_num
  -- the preimages are disjoint
  have hlt : ∀ i j : ℕ, i < j → j < M → ∀ v, R (i * step) v ∈ S → R (j * step) v ∈ S → False := by
    intro i j hij hjM v hi hj
    obtain ⟨hi0, hi1, hi2⟩ := hi
    obtain ⟨-, hj1, -⟩ := hj
    rw [LinearIsometryEquiv.norm_map] at hi1 hi2 hj1
    have hv : 0 < ‖v‖ := by
      rw [← (R (i * step)).norm_map v]; exact norm_pos_iff.2 hi0
    set δ : ℝ := (j - i : ℝ) * step with hδ
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hδ1 : step ≤ δ := by rw [hδ]; nlinarith
    have hδ2 : δ ≤ c / 2 := by
      refine le_trans ?_ hM'
      rw [hδ]
      gcongr
      have : (j : ℝ) ≤ M := by exact_mod_cast hjM.le
      have := Nat.cast_nonneg (α := ℝ) i
      linarith
    have hδ0 : 0 < δ := hstep.trans_le hδ1
    have hX : ⟪R (j * step) v, e⟫_ℝ = Real.cos δ * ⟪R (i * step) v, e⟫_ℝ -
        Real.sin δ * ⟪R (i * step) v, f⟫_ℝ := by
      rw [(hR _ v).1, (hR _ v).1, (hR _ v).2, show (j : ℝ) * step = i * step + δ by rw [hδ]; ring,
        Real.cos_add, Real.sin_add]
      ring
    have hsin : δ / 2 ≤ Real.sin δ := by
      have h2 := Real.mul_le_sin hδ0.le (by linarith [Real.pi_gt_three])
      refine le_trans ?_ h2
      have : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
      nlinarith
    have hcos := Real.one_sub_sq_div_two_le_cos (x := δ)
    have hcos1 := Real.cos_le_one δ
    have hXi : |⟪R (i * step) v, e⟫_ℝ| ≤ ‖v‖ := by
      have := abs_real_inner_le_norm (R (i * step) v) e
      rwa [he, mul_one, LinearIsometryEquiv.norm_map] at this
    set x := ⟪R (i * step) v, e⟫_ℝ
    set y := ⟪R (i * step) v, f⟫_ℝ
    rw [hX] at hj1
    rw [abs_le] at hi1 hj1 hXi
    -- `X(φ) - X(φ') ≥ δ c |v| / 4`, but it is at most `4 t |v|`
    have hy : δ / 2 * (c * ‖v‖) ≤ Real.sin δ * y := by
      apply mul_le_mul hsin hi2 (by positivity) (by linarith)
    have hx : -(δ ^ 2 / 2 * ‖v‖) ≤ (1 - Real.cos δ) * x := by
      have h2 : (1 - Real.cos δ) * -‖v‖ ≤ (1 - Real.cos δ) * x :=
        mul_le_mul_of_nonneg_left hXi.1 (by linarith)
      have h3 : (1 - Real.cos δ) * ‖v‖ ≤ δ ^ 2 / 2 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hv.le
      linarith
    have h4 : δ * c / 4 * ‖v‖ ≤ 4 * t * ‖v‖ := by
      have h5 : δ ^ 2 / 2 * ‖v‖ ≤ δ * c / 4 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hv.le
      linarith [hi1.2, hj1.1]
    have h6 : δ * c / 4 ≤ 4 * t := le_of_mul_le_mul_right h4 hv
    have h7 : step * c = 17 * t := by simp only [step]; field_simp
    nlinarith
  have hdisj : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint fun k : ℕ => R (k * step) ⁻¹' S := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun v hvi hvj => ?_
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact hlt i j h2 (Finset.mem_range.1 hj) v hvi hvj
    · exact hlt j i h2 (Finset.mem_range.1 hi) v hvj hvi
  have hsum := measureReal_biUnion_finset (μ := μ) hdisj
    (fun k _ => (R (k * step)).continuous.measurable hS)
  have heq : ∀ k : ℕ, μ.real (R (k * step) ⁻¹' S) = μ.real S := fun k => by
    conv_rhs => rw [← hμ.rot (R (k * step)), map_measureReal_apply (R _).continuous.measurable hS]
  rw [Finset.sum_congr rfl fun k _ => heq k, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h2 : (M : ℝ) * μ.real S ≤ 1 := hsum ▸ measureReal_le_one
  have h3 : c ^ 2 / (68 * t) * μ.real S ≤ 1 :=
    (mul_le_mul_of_nonneg_right hM measureReal_nonneg).trans h2
  rw [le_div_iff₀ (by positivity)]
  have h4 : c ^ 2 / (68 * t) * μ.real S * (68 * t) = μ.real S * c ^ 2 := by field_simp
  nlinarith

/-- **The slab condition holds for every spherical law** whose tail is Lipschitz near `a₀`. -/
theorem slab_spherical {μ : Measure (V m)} [IsProbabilityMeasure μ] (hμ : Mult.Spherical μ)
    {T : ℝ → ℝ} (hT : Mult.IsTail μ T) {a₀ : ℝ} {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀)
    (hLip : ∀ x y, |x - a₀| ≤ r₀ → |y - a₀| ≤ r₀ → |T x - T y| ≤ C * |x - y|) :
    ∃ K ≥ 0, ∃ t₀ > 0, ∀ e : V m, ‖e‖ = 1 → ∀ a, |a - a₀| ≤ t₀ → ∀ t, 0 ≤ t → t ≤ t₀ →
      μ.real {v | |⟪v, e⟫_ℝ - a| ≤ t * (1 + ‖v‖)} ≤ K * t := by
  let r : ℝ := 8 * (|a₀| + 1)
  have hr1 : 8 ≤ r := by simp only [r]; linarith [abs_nonneg a₀]
  let c : ℝ := 1 / (2 * (m + 1))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    simp only [c]; rw [div_le_one (by positivity)]; linarith
  let K : ℝ := C * (2 * (1 + r)) + 2 * m * (68 / c ^ 2)
  refine ⟨K, by positivity, min (1 / 16) (r₀ / (2 + r)), by positivity, fun e he a ha t ht0 ht => ?_⟩
  have ht1 : t ≤ 1 / 16 := ht.trans (min_le_left _ _)
  have ha1 : |a - a₀| ≤ 1 / 16 := ha.trans (min_le_left _ _)
  have ht2 : t * (2 + r) ≤ r₀ := by
    have := ht.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have ha2 : |a - a₀| * (2 + r) ≤ r₀ := by
    have := ha.trans (min_le_right _ _); rwa [le_div_iff₀ (by positivity)] at this
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; norm_num at he
  have hm1 : Measurable fun v : V m => ⟪v, e⟫_ℝ := by fun_prop
  -- `t = 0`: a hyperplane
  rcases ht0.eq_or_lt with h0 | htpos
  · rw [← h0]
    have : {v : V m | |⟪v, e⟫_ℝ - a| ≤ 0 * (1 + ‖v‖)} = {v | ⟪v, e⟫_ℝ = a} := by
      ext v; simp [abs_nonpos_iff, sub_eq_zero]
    rw [this, measureReal_def, hμ.hyper e he0 a]; simp
  -- the directions orthogonal to `e`
  let b := stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ
  set k := Module.finrank ℝ (ℝ ∙ e)ᗮ with hk
  have hkm : k ≤ m := by
    have := Submodule.finrank_le (ℝ ∙ e)ᗮ
    rwa [finrank_euclideanSpace_fin] at this
  let f : Fin k × Bool → V m := fun j => if j.2 then (b j.1 : V m) else -(b j.1 : V m)
  have hbn : ∀ i, ‖(b i : V m)‖ = 1 := fun i => by
    rw [Submodule.norm_coe]; exact b.orthonormal.1 i
  have hbo : ∀ i, ⟪e, (b i : V m)⟫_ℝ = 0 := fun i =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (b i).2
  have hfn : ∀ j, ‖f j‖ = 1 := fun j => by
    simp only [f]; split_ifs <;> simp [hbn]
  have hfo : ∀ j, ⟪e, f j⟫_ℝ = 0 := fun j => by
    simp only [f]; split_ifs <;> simp [hbo, inner_neg_right]
  let S₀ : Set (V m) := {v | a - t * (1 + r) ≤ ⟪v, e⟫_ℝ ∧ ⟪v, e⟫_ℝ ≤ a + t * (1 + r)}
  let S : Fin k × Bool → Set (V m) := fun j =>
    {v | v ≠ 0 ∧ |⟪v, e⟫_ℝ - a| ≤ 2 * t * ‖v‖ ∧ c * ‖v‖ ≤ ⟪v, f j⟫_ℝ}
  have hsub : {v : V m | |⟪v, e⟫_ℝ - a| ≤ t * (1 + ‖v‖)} ⊆ S₀ ∪ ⋃ j, S j := by
    intro v hv
    have hv : |⟪v, e⟫_ℝ - a| ≤ t * (1 + ‖v‖) := hv
    rcases le_or_gt ‖v‖ r with hvr | hvr
    · left
      have h1 : t * (1 + ‖v‖) ≤ t * (1 + r) := by gcongr
      have h2 := abs_le.1 (hv.trans h1)
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · right
      have hv0 : 0 < ‖v‖ := by linarith
      have h1 : t * (1 + ‖v‖) ≤ 2 * t * ‖v‖ := by nlinarith
      have h2 : |⟪v, e⟫_ℝ| ≤ ‖v‖ / 2 := by
        have h3 : |⟪v, e⟫_ℝ| ≤ |⟪v, e⟫_ℝ - a| + |a - a₀| + |a₀| := by
          calc |⟪v, e⟫_ℝ| = |(⟪v, e⟫_ℝ - a) + (a - a₀) + a₀| := by congr 1; ring
            _ ≤ _ := abs_add_three _ _ _
        have h4 : |a₀| + 1 ≤ ‖v‖ / 8 := by simp only [r] at hvr; linarith
        have h5 : 2 * t * ‖v‖ ≤ ‖v‖ / 8 := by nlinarith
        linarith [hv.trans h1]
      -- the component orthogonal to `e` is large, hence so is one of its coordinates
      let w : (ℝ ∙ e)ᗮ := ⟨v - ⟪v, e⟫_ℝ • e, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, he, real_inner_comm]; ring⟩
      have hw : ‖v‖ ^ 2 = ‖w‖ ^ 2 + ⟪v, e⟫_ℝ ^ 2 := by
        rw [← Submodule.norm_coe, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq e, he, RCLike.conj_to_real, real_inner_comm v e]
        ring
      have hbw : ∀ i, ⟪b i, w⟫_ℝ = ⟪v, (b i : V m)⟫_ℝ := fun i => by
        rw [Submodule.coe_inner]
        simp only [w, inner_sub_right, inner_smul_right]
        rw [real_inner_comm e (b i : V m), hbo, mul_zero, sub_zero, real_inner_comm]
      have hsumw : ∑ i, ⟪v, (b i : V m)⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
        rw [← b.sum_sq_norm_inner_right w]
        exact Finset.sum_congr rfl fun i _ => by rw [← hbw i, Real.norm_eq_abs, sq_abs]
      obtain ⟨i, hi⟩ : ∃ i, c * ‖v‖ ≤ |⟪v, (b i : V m)⟫_ℝ| := by
        by_contra hno
        push Not at hno
        have h3 : ∑ i, ⟪v, (b i : V m)⟫_ℝ ^ 2 ≤ ∑ _i : Fin k, (c * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hno i).le 2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumw] at h3
        have h4 : (k : ℝ) * (c * ‖v‖) ^ 2 ≤ ‖v‖ ^ 2 / 4 := by
          have h5 : (k : ℝ) ≤ m + 1 := by
            have : (k : ℝ) ≤ m := by exact_mod_cast hkm
            linarith
          have h6 : (m + 1) * c ^ 2 ≤ 1 / 4 := by
            have : (m + 1) * c ^ 2 = 1 / (4 * (m + 1)) := by simp only [c]; field_simp; norm_num
            rw [this]
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          calc (k : ℝ) * (c * ‖v‖) ^ 2 ≤ (m + 1) * (c * ‖v‖) ^ 2 := by gcongr
            _ = (m + 1) * c ^ 2 * ‖v‖ ^ 2 := by ring
            _ ≤ 1 / 4 * ‖v‖ ^ 2 := by gcongr
            _ = _ := by ring
        have h7 : ⟪v, e⟫_ℝ ^ 2 ≤ (‖v‖ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [pow_pos hv0 2]
      have hv1 : v ≠ 0 := norm_pos_iff.1 hv0
      rcases abs_cases ⟪v, (b i : V m)⟫_ℝ with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Set.mem_iUnion.2 ⟨(i, true), hv1, hv.trans h1, by rw [h3] at hi; exact hi⟩
      · exact Set.mem_iUnion.2 ⟨(i, false), hv1, hv.trans h1, by
          change c * ‖v‖ ≤ ⟪v, -(b i : V m)⟫_ℝ
          rw [inner_neg_right, ← h3]; exact hi⟩
  -- the part near the origin
  have hS₀ : μ.real S₀ ≤ C * (2 * (1 + r)) * t := by
    set x := a - t * (1 + r)
    set y := a + t * (1 + r)
    have hxy : x ≤ y := by
      have : 0 ≤ t * (1 + r) := by positivity
      simp only [x, y]; linarith
    have h1 : μ.real S₀ ≤ T x - T y := by
      have h2 : S₀ ⊆ ({v | x < ⟪v, e⟫_ℝ} \ {v | y < ⟪v, e⟫_ℝ}) ∪ {v | ⟪v, e⟫_ℝ = x} := by
        rintro v ⟨h3, h4⟩
        rcases h3.eq_or_lt with h5 | h5
        · exact Or.inr h5.symm
        · exact Or.inl ⟨h5, not_lt.2 h4⟩
      refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_)
      have h3 : μ.real {v : V m | ⟪v, e⟫_ℝ = x} = 0 := by
        rw [measureReal_def, hμ.hyper e he0 x]; rfl
      have h4 : {v : V m | y < ⟪v, e⟫_ℝ} ⊆ {v | x < ⟪v, e⟫_ℝ} := fun v hv => hxy.trans_lt hv
      rw [h3, add_zero, measureReal_sdiff h4 (measurableSet_lt measurable_const hm1), ← hT e he,
        ← hT e he]
    have hsplit := fun u : ℝ => abs_le.1 (abs_add_le (a - a₀) u)
    have hpos : 0 ≤ t * (1 + r) := by positivity
    have h5 : |a - a₀| + t * (1 + r) ≤ r₀ := by
      have h6 : |a - a₀| * (2 + r) + t * (2 + r) ≤ 2 * r₀ := by linarith
      rcases le_total |a - a₀| t with h7 | h7
      · nlinarith
      · have h8 : |a - a₀| + t * (1 + r) ≤ |a - a₀| * (2 + r) := by nlinarith
        linarith
    have hx : |x - a₀| ≤ r₀ := by
      refine le_trans ?_ h5
      calc |x - a₀| = |(a - a₀) + -(t * (1 + r))| := by congr 1; simp only [x]; ring
        _ ≤ |a - a₀| + |-(t * (1 + r))| := abs_add_le _ _
        _ = _ := by rw [abs_neg, abs_of_nonneg hpos]
    have hy : |y - a₀| ≤ r₀ := by
      refine le_trans ?_ h5
      calc |y - a₀| = |(a - a₀) + t * (1 + r)| := by congr 1; simp only [y]; ring
        _ ≤ |a - a₀| + |t * (1 + r)| := abs_add_le _ _
        _ = _ := by rw [abs_of_nonneg hpos]
    refine h1.trans ((le_abs_self _).trans ((hLip x y hx hy).trans (le_of_eq ?_)))
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    simp only [x, y]; ring
  -- the part far from the origin
  have hSj : ∀ j, μ.real (S j) ≤ 68 / c ^ 2 * t := fun j => by
    refine (slab_dir hμ he (hfn j) (hfo j) a hc hc1 htpos).trans (le_of_eq ?_)
    ring
  calc μ.real {v : V m | |⟪v, e⟫_ℝ - a| ≤ t * (1 + ‖v‖)} ≤ μ.real (S₀ ∪ ⋃ j, S j) :=
        measureReal_mono hsub
    _ ≤ μ.real S₀ + μ.real (⋃ j, S j) := measureReal_union_le _ _
    _ ≤ C * (2 * (1 + r)) * t + ∑ j : Fin k × Bool, 68 / c ^ 2 * t := by
        gcongr
        exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => hSj j)
    _ ≤ K * t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast
        have h1 : (k : ℝ) ≤ m := by exact_mod_cast hkm
        have h2 : (k : ℝ) * 2 * (68 / c ^ 2 * t) ≤ m * 2 * (68 / c ^ 2 * t) := by gcongr
        simp only [K]
        linarith

end Learn
end SL

#print axioms SL.Learn.slab_spherical
