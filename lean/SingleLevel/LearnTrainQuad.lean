import SingleLevel.LearnTrainLaw

/-! The mean of the remainder of the positive part is of second order for spherical data. The hinge
`max{0, ⟪v, e⟫ - t}` is the positive part of the inner product of `(v, -1)` and `(e, t)`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory

set_option linter.unusedSectionVars false

namespace SL.Train

local notation "V" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {μ : Measure (V m)}

/-- The space of the pairs `(e, t)` with the Euclidean norm. A definition of its own, so that Lean finds
its topology only through the norm. -/
def W (m : ℕ) := WithLp 2 ((V m) × ℝ)

noncomputable instance : NormedAddCommGroup (W m) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 ((V m) × ℝ)))
noncomputable instance : InnerProductSpace ℝ (W m) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 ((V m) × ℝ)))
instance : FiniteDimensional ℝ (W m) :=
  inferInstanceAs (FiniteDimensional ℝ (WithLp 2 ((V m) × ℝ)))
instance : MeasurableSpace (W m) := inferInstanceAs (MeasurableSpace (WithLp 2 ((V m) × ℝ)))
instance : BorelSpace (W m) := inferInstanceAs (BorelSpace (WithLp 2 ((V m) × ℝ)))

/-- The feature `(v, -1)`. -/
noncomputable def feat (v : V m) : W m := WithLp.toLp 2 (v, (-1 : ℝ))

/-- The pair `(e, t)`. -/
noncomputable def pr (e : V m) (t : ℝ) : W m := WithLp.toLp 2 (e, t)

/-- The first entry of a pair. -/
noncomputable def W.fst (w : W m) : V m := WithLp.fst w

/-- The second entry of a pair. -/
noncomputable def W.snd (w : W m) : ℝ := WithLp.snd w

lemma inner_feat (v : V m) (w : W m) : ⟪feat v, w⟫_ℝ = ⟪v, w.fst⟫_ℝ - w.snd := by
  refine (WithLp.prod_inner_apply (𝕜 := ℝ) (feat v) w).trans ?_
  simp [feat, sub_eq_add_neg, W.fst, W.snd]
  rfl

lemma inner_feat_pr (v e : V m) (t : ℝ) : ⟪feat v, pr e t⟫_ℝ = ⟪v, e⟫_ℝ - t := inner_feat v _

lemma measurable_feat : Measurable (feat (m := m)) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_id.prodMk measurable_const)

lemma norm_feat_sq (v : V m) : ‖feat v‖ ^ 2 = ‖v‖ ^ 2 + 1 := by
  refine (WithLp.prod_norm_sq_eq_of_L2 (feat v)).trans ?_
  simp [feat]

/-- `pr` as a continuous linear map. -/
noncomputable def prL (m : ℕ) : ((V m) × ℝ) →L[ℝ] W m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => pr p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma prL_apply {m : ℕ} (p : (V m) × ℝ) : prL m p = pr p.1 p.2 := rfl

lemma hasFDerivAt_pr {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → V m}
    {g : E → ℝ} {f' : E →L[ℝ] V m} {g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun x => pr (f x) (g x)) ((prL m).comp (f'.prod g')) x := by
  have h1 : HasFDerivAt (prL m) (prL m) (f x, g x) := (prL m).hasFDerivAt
  exact HasFDerivAt.comp x h1 (hf.prodMk hg)
lemma norm_fst_le (u : W m) : ‖u.fst‖ ≤ ‖u‖ := WithLp.norm_fst_le _ u
lemma norm_snd_le (u : W m) : |u.snd| ≤ ‖u‖ := WithLp.norm_snd_le _ u

variable [IsProbabilityMeasure μ]

lemma memLp_feat (h2 : MemLp id 2 μ) : MemLp (feat (m := m)) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm measurable_feat.aestronglyMeasurable).2 ?_
  simp only [norm_feat_sq]
  have h3 : Integrable (fun v : V m => ‖v‖ ^ 2) μ := by
    simpa using h2.integrable_norm_pow (by norm_num)
  exact h3.add (integrable_const _)

/-- The mean of a scaled hinge. -/
lemma integral_hinge (h : Mult.Spherical μ) {e : V m} (he : e ≠ 0) (t : ℝ) :
    ∫ v, max 0 (⟪v, e⟫_ℝ - t) ∂μ = ‖e‖ * mexc μ (t / ‖e‖) := by
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 he
  have h1 : ‖(‖e‖⁻¹ • e)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  rw [← mexc_eq h h1, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  change max 0 (⟪v, e⟫_ℝ - t) = ‖e‖ * max 0 (⟪v, ‖e‖⁻¹ • e⟫_ℝ - t / ‖e‖)
  rw [mul_max_of_nonneg _ _ hpos.le, mul_zero, real_inner_smul_right]
  congr 1
  field_simp

open Classical in
/-- `E 1{ξ > t} ξ = M(t) + t T(t)`. -/
lemma integral_ind_mul (h : Mult.Spherical μ) (h2 : MemLp id 2 μ) {T : ℝ → ℝ}
    (hT : Mult.IsTail μ T) {e : V m} (he : ‖e‖ = 1) (t : ℝ) (x : V m) :
    ∫ v, (if t < ⟪v, e⟫_ℝ then ⟪v, x⟫_ℝ else 0) ∂μ = ⟪x, e⟫_ℝ * (mexc μ t + t * T t) := by
  set f : V m := x - ⟪x, e⟫_ℝ • e with hf
  have hfe : ⟪f, e⟫_ℝ = 0 := by
    rw [hf, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have h3 := integral_orth h hfe fun s => if t < s then (1 : ℝ) else 0
  have e1 : (fun v : V m => if t < ⟪v, e⟫_ℝ then ⟪v, x⟫_ℝ else 0) = fun v =>
      ⟪x, e⟫_ℝ * (max 0 (⟪v, e⟫_ℝ - t) + t * (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0)) +
        (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, f⟫_ℝ := by
    funext v
    rw [hf, inner_sub_right, real_inner_smul_right]
    split_ifs with h4
    · rw [max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith)]; ring
  have i1 := integrable_exc h2 e t
  have i2 : Integrable (fun v : V m => if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) μ :=
    integrable_ind_mul e t (integrable_const _)
  have i3 : Integrable (fun v : V m => (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) * ⟪v, f⟫_ℝ) μ := by
    simpa using integrable_ind_mul e t (integrable_inner' h2 f)
  have i4 : Integrable (fun v : V m => ⟪x, e⟫_ℝ * (max 0 (⟪v, e⟫_ℝ - t) +
      t * (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0))) μ := (i1.add (i2.const_mul t)).const_mul _
  rw [e1, integral_add i4 i3, h3, add_zero, integral_const_mul,
    integral_add i1 (i2.const_mul t), integral_const_mul, mexc_eq h he, integral_ind hT he]

/-- The norm of `e + x` for a unit vector `e` to first order. -/
lemma norm_add_sub_le {e x : V m} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1 / 2) :
    |‖e + x‖ - 1 - ⟪x, e⟫_ℝ| ≤ ‖x‖ ^ 2 ∧ |‖e + x‖ - 1| ≤ ‖x‖ ∧ 1 / 2 ≤ ‖e + x‖ := by
  have h1 : |‖e + x‖ - 1| ≤ ‖x‖ := by
    have := abs_norm_sub_norm_le (e + x) e
    rwa [he, add_sub_cancel_left] at this
  have h2 : 1 / 2 ≤ ‖e + x‖ := by linarith [(abs_le.1 h1).1]
  refine ⟨?_, h1, h2⟩
  have h3 : ‖e + x‖ ^ 2 = 1 + 2 * ⟪x, e⟫_ℝ + ‖x‖ ^ 2 := by
    rw [@norm_add_sq_real, he, real_inner_comm]; ring
  have h4 : |⟪x, e⟫_ℝ| ≤ ‖x‖ := by simpa [he] using abs_real_inner_le_norm x e
  set a := ‖e + x‖
  set α := ⟪x, e⟫_ℝ
  obtain ⟨h5, h6⟩ := abs_le.1 h4
  have h7 : (a - 1 - α) * (a + 1 + α) = ‖x‖ ^ 2 - α ^ 2 := by nlinarith
  have h8 : α ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg x)])
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg ‖x‖]
  · by_contra hc
    push Not at hc
    nlinarith [sq_nonneg ‖x‖, sq_nonneg α]

/-- **The mean of the remainder is of second order** at every unit vector `e` and every `t` where the
tail has a derivative. -/
theorem quad_feat (h : Mult.Spherical μ) (h2 : MemLp id 2 μ) {T : ℝ → ℝ} (hT : Mult.IsTail μ T)
    {e : V m} (he : ‖e‖ = 1) {t : ℝ} (hd : DifferentiableAt ℝ T t) :
    ∃ C, 0 ≤ C ∧ Quad μ feat (pr e t) C (1 / 2) := by
  classical
  obtain ⟨C₀, hC₀, hq⟩ := mexc_quad h h2 hT he hd
  set J : ℝ := mexc μ t + t * T t with hJ
  refine ⟨|J| + 2 * C₀ * (1 + |t|) ^ 2, by positivity, fun u hu => ?_⟩
  set x := u.fst with hx
  set τ := u.snd with hτ
  have hxu : ‖x‖ ≤ ‖u‖ := norm_fst_le u
  have hτu : |τ| ≤ ‖u‖ := norm_snd_le u
  obtain ⟨n1, n2, n3⟩ := norm_add_sub_le he (hxu.trans hu)
  set a := ‖e + x‖ with ha
  have ha0 : 0 < a := by linarith
  have hne : e + x ≠ 0 := norm_pos_iff.1 ha0
  have e1 : ∀ v : V m, remF feat (pr e t) u v = max 0 (⟪v, e + x⟫_ℝ - (t + τ)) -
      max 0 (⟪v, e⟫_ℝ - t) - ((if t < ⟪v, e⟫_ℝ then ⟪v, x⟫_ℝ else 0) -
        τ * (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0)) := fun v => by
    rw [remF, inner_feat_pr, inner_feat, rem, inner_add_right]
    have e2 : ⟪v, e⟫_ℝ - t + (⟪v, x⟫_ℝ - τ) = ⟪v, e⟫_ℝ + ⟪v, x⟫_ℝ - (t + τ) := by ring
    rw [e2]
    congr 1
    by_cases h3 : t < ⟪v, e⟫_ℝ
    · rw [ite_eq_left (sub_pos.2 h3), ite_eq_left h3, ite_eq_left h3, mul_one]
    · rw [ite_eq_right (by linarith), ite_eq_right h3, ite_eq_right h3]; ring
  have i1 := integrable_exc h2 (e + x) (t + τ)
  have i2 := integrable_exc h2 e t
  have i3 := integrable_ind_mul e t (integrable_inner' h2 x)
  have i4 : Integrable (fun v : V m => if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0) μ :=
    integrable_ind_mul e t (integrable_const _)
  have i5 : Integrable (fun v : V m => max 0 (⟪v, e + x⟫_ℝ - (t + τ)) - max 0 (⟪v, e⟫_ℝ - t)) μ :=
    i1.sub i2
  have i6 : Integrable (fun v : V m => (if t < ⟪v, e⟫_ℝ then ⟪v, x⟫_ℝ else 0) -
      τ * (if t < ⟪v, e⟫_ℝ then (1 : ℝ) else 0)) μ := i3.sub (i4.const_mul τ)
  simp only [e1]
  rw [integral_sub i5 i6, integral_sub i1 i2,
    integral_sub i3 (i4.const_mul τ), integral_const_mul, integral_hinge h hne, mexc_eq h he,
    integral_ind_mul h h2 hT he, integral_ind hT he, ← hJ, ← ha]
  set α := ⟪x, e⟫_ℝ
  have h3 := mul_le_mul_of_nonneg_left (hq ((t + τ) / a)) ha0.le
  have h4 : a * (mexc μ t - ((t + τ) / a - t) * T t + C₀ * ((t + τ) / a - t) ^ 2) =
      a * mexc μ t - (t + τ - a * t) * T t + C₀ / a * (t + τ - a * t) ^ 2 := by
    field_simp
  rw [h4] at h3
  have h5 : |t + τ - a * t| ≤ (1 + |t|) * ‖u‖ := by
    calc |t + τ - a * t| = |τ - (a - 1) * t| := by congr 1; ring
      _ ≤ |τ| + |(a - 1) * t| := abs_sub _ _
      _ = |τ| + |a - 1| * |t| := by rw [abs_mul]
      _ ≤ ‖u‖ + ‖u‖ * |t| := add_le_add hτu
          (mul_le_mul_of_nonneg_right (n2.trans hxu) (abs_nonneg _))
      _ = _ := by ring
  have h6 : (t + τ - a * t) ^ 2 ≤ ((1 + |t|) * ‖u‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  have h7 : C₀ / a ≤ 2 * C₀ := by
    rw [div_le_iff₀ ha0]; nlinarith
  have h8 : C₀ / a * (t + τ - a * t) ^ 2 ≤ 2 * C₀ * ((1 + |t|) * ‖u‖) ^ 2 :=
    mul_le_mul h7 h6 (sq_nonneg _) (by positivity)
  have h9 : (a - 1 - α) * J ≤ |J| * ‖u‖ ^ 2 := by
    calc (a - 1 - α) * J ≤ |(a - 1 - α) * J| := le_abs_self _
      _ = |J| * |a - 1 - α| := by rw [abs_mul, mul_comm]
      _ ≤ |J| * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left
          (n1.trans (pow_le_pow_left₀ (norm_nonneg _) hxu 2)) (abs_nonneg _)
  have h10 : (a - 1 - α) * J = (a - 1 - α) * mexc μ t + (a - 1 - α) * (t * T t) := by
    rw [hJ]; ring
  nlinarith

end SL.Train
