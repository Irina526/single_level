import SingleLevel.DataLowerTheorem

/-! **Theorem 15(b), last sentence**: for fixed `P` and `q` the limit superior of `δ` is at most
`5 P max q` as `m → ∞`, `Δ → 0` and `Δ log m → 0`.

The proof is shorter than the one in the paper. It takes the explicit value `γ = 1/(1 - 3 P max q)`
and `ν = γ L/(2Δ)`. Then `γ m + ν = γ (m + L/(2Δ))` exactly, and the main term of `b(ν, γ)` is exactly
`(1/γ - 2P/L) Δ Δ_m/(Δ + Δ_m)`, which is at least `(1 - 5 P max q) Δ Δ_m/(Δ + Δ_m)`. -/

open Set Filter Topology

namespace SL.DL

/-! ### One constraint as `ν → ∞` -/

lemma tendsto_exp_decay {c : ℝ} (hc : 0 < c) : Tendsto (fun v : ℝ => Real.exp (-c * v)) atTop (𝓝 0) := by
  have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  simpa using this

lemma tendsto_mul_exp_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℝ => v * Real.exp (-c * v)) atTop (𝓝 0) := by
  have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  simpa using this

section one
variable {γ p a : ℝ}

lemma eps_eq (v : ℝ) : epsOne γ p (v * a)
    = Real.exp (-(a * phiFn (1 / gl γ p)) * v) + Real.exp (-(a * phiFn 2) * v) := by
  unfold epsOne; congr 2 <;> ring

lemma phi_pos (hg : 1 < gl γ p) : 0 < phiFn (1 / gl γ p) := by
  have h0 : 0 < gl γ p := by linarith
  refine phiFn_pos (one_div_pos.2 h0) fun h => ?_
  rw [div_eq_one_iff_eq h0.ne'] at h
  linarith

lemma phi_two_pos : 0 < phiFn 2 := phiFn_pos (by norm_num) (by norm_num)

lemma tendsto_eps (hg : 1 < gl γ p) (ha : 0 < a) :
    Tendsto (fun v => epsOne γ p (v * a)) atTop (𝓝 0) := by
  simp_rw [eps_eq]
  simpa using (tendsto_exp_decay (mul_pos ha (phi_pos hg))).add
    (tendsto_exp_decay (mul_pos ha phi_two_pos))

lemma tendsto_mul_eps (hg : 1 < gl γ p) (ha : 0 < a) :
    Tendsto (fun v => v * epsOne γ p (v * a)) atTop (𝓝 0) := by
  simp_rw [eps_eq, mul_add]
  simpa using (tendsto_mul_exp_decay (mul_pos ha (phi_pos hg))).add
    (tendsto_mul_exp_decay (mul_pos ha phi_two_pos))

end one

section
variable {ι : Type*} [Fintype ι] {P γ : ℝ} {q : ι → ℝ}

/-- An upper bound for `ν` times one of the functions whose maximum is `K(ν, γ)`. -/
noncomputable def kUp (P : ℝ) (q : ι → ℝ) (γ : ℝ) (j : ι) (v : ℝ) : ℝ :=
  v * epsOne γ (P * q j) (v * q j) * (1 - epsOne γ (P * q j) (v * q j))⁻¹
    + ∑ l, q l * (1 - epsOne γ (P * q l) (v * q l))⁻¹
      * (1 / (2 * q l) + 1 / (12 * q l ^ 2) * v⁻¹ + 2 * (v * Real.exp (-(q l * phiFn 2) * v)))

lemma tendsto_kUp (hq : ∀ l, 0 < q l) (hg : ∀ l, 1 < gl γ (P * q l)) (j : ι) :
    Tendsto (kUp P q γ j) atTop (𝓝 (Fintype.card ι / 2)) := by
  have h1 : ∀ l, Tendsto (fun v => (1 - epsOne γ (P * q l) (v * q l))⁻¹) atTop (𝓝 1) := fun l => by
    have := ((tendsto_eps (hg l) (hq l)).const_sub 1).inv₀ (by norm_num)
    simpa using this
  have h2 : ∀ l, Tendsto (fun v : ℝ => q l * (1 - epsOne γ (P * q l) (v * q l))⁻¹
      * (1 / (2 * q l) + 1 / (12 * q l ^ 2) * v⁻¹ + 2 * (v * Real.exp (-(q l * phiFn 2) * v))))
      atTop (𝓝 (q l * 1 * (1 / (2 * q l) + 1 / (12 * q l ^ 2) * 0 + 2 * 0))) := fun l =>
    ((h1 l).const_mul (q l)).mul (((tendsto_const_nhds).add
      (tendsto_inv_atTop_zero.const_mul _)).add
      ((tendsto_mul_exp_decay (mul_pos (hq l) phi_two_pos)).const_mul 2))
  have h3 := ((tendsto_mul_eps (hg j) (hq j)).mul (h1 j)).add
    (tendsto_finsetSum Finset.univ fun l _ => h2 l)
  have e : (0 : ℝ) * 1 + ∑ l, q l * 1 * (1 / (2 * q l) + 1 / (12 * q l ^ 2) * 0 + 2 * 0)
      = Fintype.card ι / 2 := by
    have : ∀ l, q l * 1 * (1 / (2 * q l) + 1 / (12 * q l ^ 2) * 0 + 2 * 0) = 1 / 2 := fun l => by
      have := hq l; field_simp; ring
    simp_rw [this]
    simp [div_eq_mul_inv]
  rw [e] at h3
  exact h3

/-- For large `ν` the pair `(ν, γ)` is allowed and `K(ν, γ) ≤ γ L/(2ν)`. -/
lemma eventually_feas [Nonempty ι] (hq : ∀ l, 0 < q l) (hγ : 1 < γ)
    (hg : ∀ l, 1 < gl γ (P * q l)) (htp : ∀ l, tp γ (P * q l) ≤ 1 / 2) :
    ∀ᶠ v in atTop, (v, γ) ∈ feasSet P q (γ * Fintype.card ι / (2 * v)) := by
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have e1 : ∀ᶠ v : ℝ in atTop, ∀ l, 1 / q l ≤ v := eventually_all.2 fun l => eventually_ge_atTop _
  have e2 : ∀ᶠ v : ℝ in atTop, ∀ l, epsOne γ (P * q l) (v * q l) < 1 :=
    eventually_all.2 fun l => (tendsto_eps (hg l) (hq l)).eventually_lt_const one_pos
  have e3 : ∀ᶠ v : ℝ in atTop, ∀ j, kUp P q γ j v < γ * Fintype.card ι / 2 :=
    eventually_all.2 fun j => (tendsto_kUp hq hg j).eventually_lt_const (by nlinarith)
  filter_upwards [e1, e2, e3, eventually_gt_atTop 0] with v h1 h2 h3 hv
  refine ⟨⟨hγ, hv, fun l => ?_, htp, hg⟩, h2, kFun_le_iff.2 fun j => ?_⟩
  · have := h1 l
    rwa [div_le_iff₀ (hq l)] at this
  · have hle : v * kOne P q j v γ ≤ kUp P q γ j v := by
      unfold kOne kUp
      rw [mul_add, Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun l _ => ?_)
      · have hpos : 0 < 1 - epsOne γ (P * q j) (v * q j) := by linarith [h2 j]
        have h4 := Real.log_le_sub_one_of_pos (one_div_pos.2 hpos)
        have h5 : 1 / (1 - epsOne γ (P * q j) (v * q j)) - 1
            = epsOne γ (P * q j) (v * q j) * (1 - epsOne γ (P * q j) (v * q j))⁻¹ := by
          rw [div_sub_one hpos.ne', sub_sub_cancel, div_eq_mul_inv]
        rw [h5] at h4
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h4 hv.le
      · have hpos : 0 < 1 - epsOne γ (P * q l) (v * q l) := by linarith [h2 l]
        have hql := hq l
        have h4 : omegaFn (v * q l) ≤ 1 / (2 * (v * q l)) + 1 / (12 * (v * q l) ^ 2) :=
          (omegaFn_upper (mul_pos hv hql)).le
        have h5 : v * (omegaFn (v * q l) + 2 * Real.exp (-(v * q l) * phiFn 2))
            ≤ 1 / (2 * q l) + 1 / (12 * q l ^ 2) * v⁻¹
              + 2 * (v * Real.exp (-(q l * phiFn 2) * v)) := by
          have h6 : v * (1 / (2 * (v * q l)) + 1 / (12 * (v * q l) ^ 2))
              = 1 / (2 * q l) + 1 / (12 * q l ^ 2) * v⁻¹ := by field_simp
          have h7 := mul_le_mul_of_nonneg_left h4 hv.le
          rw [h6] at h7
          have h8 : -(v * q l) * phiFn 2 = -(q l * phiFn 2) * v := by ring
          rw [h8]; linarith
        have h9 : v * (q l / (1 - epsOne γ (P * q l) (v * q l))
            * (omegaFn (v * q l) + 2 * Real.exp (-(v * q l) * phiFn 2)))
            = q l * (1 - epsOne γ (P * q l) (v * q l))⁻¹
              * (v * (omegaFn (v * q l) + 2 * Real.exp (-(v * q l) * phiFn 2))) := by
          rw [div_eq_mul_inv]; ring
        rw [h9]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have h4 := hle.trans (h3 j).le
    simp only
    rw [le_div_iff₀ (by positivity)]
    linarith

end

/-! ### Along a sequence of data sizes -/

section seq
variable {β : Type*} {F : Filter β} {m Δ : β → ℝ}

/-- `m e^{-c/Δ} → 0` if `Δ log m → 0`: the errors are smaller than every power of `1/m`. -/
lemma tendsto_m_exp (hm : Tendsto m F atTop) (hΔ0 : ∀ᶠ n in F, 0 < Δ n) (hΔ : Tendsto Δ F (𝓝 0))
    (hlog : Tendsto (fun n => Δ n * Real.log (m n)) F (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => m n * Real.exp (-c * (1 / Δ n))) F (𝓝 0) := by
  have hinv : Tendsto (fun n => 1 / Δ n) F atTop := by
    simp_rw [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hΔ, hΔ0⟩)
  have h1 : Tendsto (fun n => Real.exp (-(c / 2) * (1 / Δ n))) F (𝓝 0) :=
    (tendsto_exp_decay (half_pos hc)).comp hinv
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [hm.eventually_gt_atTop 0] with n hn
    positivity
  · filter_upwards [hm.eventually_gt_atTop 0, hΔ0, hlog.eventually_lt_const (half_pos hc)]
      with n hn hd hl
    rw [← Real.exp_log hn, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h2 : Real.log (m n) ≤ c / 2 * (1 / Δ n) := by
      rw [mul_one_div, le_div_iff₀ hd]; linarith
    linarith

end seq

end SL.DL

#print axioms SL.DL.eventually_feas
#print axioms SL.DL.tendsto_m_exp
