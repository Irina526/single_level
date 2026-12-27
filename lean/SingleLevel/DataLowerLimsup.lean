import SingleLevel.DataLowerLimit

/-! **Theorem 15(b), last sentence**, the limit superior of `δ`. See `DataLowerLimit.lean`. -/

open Set Filter Topology

namespace SL.DL

variable {ι : Type*} [Fintype ι] [Nonempty ι] {P : ℝ} {q : ι → ℝ}
  {β : Type*} {F : Filter β} {N : β → ℕ} {Δ : β → ℝ}

omit [Fintype ι] [Nonempty ι] in
/-- The errors of `b(ν, γ)` with `ν = C/Δ` vanish faster than `1/(m + ν/γ)`. -/
lemma tendsto_err {m : β → ℝ} (hm : Tendsto m F atTop) (hΔ0 : ∀ᶠ n in F, 0 < Δ n)
    (hΔ : Tendsto Δ F (𝓝 0)) (hlog : Tendsto (fun n => Δ n * Real.log (m n)) F (𝓝 0))
    {γ p a C D : ℝ} (hg : 1 < gl γ p) (ha : 0 < a) (hC : 0 < C) :
    Tendsto (fun n => (m n + D * (1 / Δ n)) * errOne γ p (C * (1 / Δ n) * a)) F (𝓝 0) := by
  have hinv : Tendsto (fun n => 1 / Δ n) F atTop := by
    simp_rw [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hΔ, hΔ0⟩)
  have key : ∀ c : ℝ, 0 < c →
      Tendsto (fun n => (m n + D * (1 / Δ n)) * Real.exp (-c * (1 / Δ n))) F (𝓝 0) := by
    intro c hc
    have h1 := (tendsto_m_exp hm hΔ0 hΔ hlog hc).add
      (((tendsto_mul_exp_decay hc).comp hinv).const_mul D)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]; ring
  have hc1 : 0 < C * (a * phiFn (1 / gl γ p)) := mul_pos hC (mul_pos ha (phi_pos hg))
  have hc2 : 0 < C * (a * phiFn 2) := mul_pos hC (mul_pos ha phi_two_pos)
  have hg0 : 0 < gl γ p - 1 := by linarith
  have h3 : Tendsto (fun n => 1 + 1 / (C * a * (gl γ p - 1)) * (1 / Δ n)⁻¹) F (𝓝 (1 + 1 / (C * a
      * (gl γ p - 1)) * 0)) :=
    tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp hinv).const_mul _)
  have h4 := (((h3.mul (key _ hc1)).add ((key _ hc2).const_mul 2)).const_mul (gl γ p))
  simp only [mul_zero, add_zero] at h4
  refine h4.congr fun n => ?_
  unfold errOne
  have e1 : -(C * (1 / Δ n) * a) * phiFn (1 / gl γ p)
      = -(C * (a * phiFn (1 / gl γ p))) * (1 / Δ n) := by ring
  have e2 : -(C * (1 / Δ n) * a) * phiFn 2 = -(C * (a * phiFn 2)) * (1 / Δ n) := by ring
  have e3 : 1 / (C * (1 / Δ n) * a * (gl γ p - 1))
      = 1 / (C * a * (gl γ p - 1)) * (1 / Δ n)⁻¹ := by
    rw [show C * (1 / Δ n) * a * (gl γ p - 1) = C * a * (gl γ p - 1) * (1 / Δ n) by ring,
      one_div, mul_inv, one_div (C * a * (gl γ p - 1))]
  rw [e1, e2, e3]
  ring

/-- **Theorem 15(b), the limit.** Let `qb` be the largest price share (or any upper bound of the price
shares) and `P qb ≤ 0.08`. If `m = N P → ∞`, `Δ → 0` and `Δ log m → 0`, then `δ` is eventually below
`5 P qb + ε` for every `ε > 0`. -/
theorem delta_limit (hP : 0 < P) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) {qb : ℝ}
    (hqb : ∀ l, q l ≤ qb) (hsmall : P * qb ≤ 0.08)
    (hm : Tendsto (fun n => (N n : ℝ) * P) F atTop) (hΔ0 : ∀ᶠ n in F, 0 < Δ n)
    (hΔ : Tendsto Δ F (𝓝 0)) (hlog : Tendsto (fun n => Δ n * Real.log (N n * P)) F (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in F, deltaErr P q (N n) (Δ n) ≤ 5 * (P * qb) + ε := by
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set L : ℝ := (Fintype.card ι : ℝ) with hLdef
  have hLq : 1 ≤ L * qb := by
    rw [← hq1]
    calc ∑ l, q l ≤ ∑ _l : ι, qb := Finset.sum_le_sum fun l _ => hqb l
      _ = L * qb := by simp [hLdef]
  have hqb0 : 0 < qb := pos_of_mul_pos_right (by linarith : 0 < L * qb) hL.le
  set x := P * qb with hx
  have hx0 : 0 < x := mul_pos hP hqb0
  have h3x : 0 < 1 - 3 * x := by linarith
  set γ := 1 / (1 - 3 * x) with hγdef
  have hγ : 1 < γ := by rw [hγdef, lt_div_iff₀ h3x]; linarith
  have hγ0 : 0 < γ := by linarith
  have hγi : γ * (1 - 3 * x) = 1 := one_div_mul_cancel h3x.ne'
  have hpx : ∀ l, P * q l ≤ x := fun l => mul_le_mul_of_nonneg_left (hqb l) hP.le
  have hγx : γ * x ≤ 1 / 9 * γ := by nlinarith
  have htp : ∀ l, tp γ (P * q l) ≤ 1 / 2 := fun l => by
    unfold tp
    have h1 : γ * (P * q l) ≤ γ * x := mul_le_mul_of_nonneg_left (hpx l) hγ0.le
    nlinarith
  have hg : ∀ l, 1 < gl γ (P * q l) := fun l => by
    unfold gl tp
    have h1 : γ * (P * q l) ≤ γ * x := mul_le_mul_of_nonneg_left (hpx l) hγ0.le
    have h2 : 1 < γ * (1 - 2 * (γ * x)) := by
      -- `γ (1 - 2 γ x) - 1 = γ² x (1 - 9 x)`
      have e : γ * (1 - 2 * (γ * x)) - 1 = γ ^ 2 * x * (1 - 9 * x) := by
        linear_combination (1 - 3 * γ * x) * hγi
      have : 0 < γ ^ 2 * x * (1 - 9 * x) := by
        have : 0 < 1 - 9 * x := by linarith
        positivity
      linarith
    have h3 : γ * (1 - 2 * (γ * x)) ≤ γ * (1 - 2 * γ * (P * q l)) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ0.le
    linarith
  have hinv : Tendsto (fun n => 1 / Δ n) F atTop := by
    simp_rw [one_div]
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hΔ, hΔ0⟩)
  have hC : 0 < γ * L / 2 := by positivity
  have hν : Tendsto (fun n => γ * L / 2 * (1 / Δ n)) F atTop := hinv.const_mul_atTop hC
  have hfe := hν.eventually (eventually_feas (P := P) hq hγ hg htp)
  -- the errors
  have hE : Tendsto (fun n => ∑ l, 2 / L * (q l * ((N n * P + L / 2 * (1 / Δ n))
      * errOne γ (P * q l) (γ * L / 2 * (1 / Δ n) * q l)))) F (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset ι) fun l _ =>
      ((tendsto_err (D := L / 2) hm hΔ0 hΔ hlog (hg l) (hq l) hC).const_mul (q l)).const_mul (2 / L)
    simpa using h1
  filter_upwards [hfe, hΔ0, hm.eventually_gt_atTop 0, hE.eventually_lt_const hε] with n h1 h2 h3 h4
  set M := (N n : ℝ) * P + L / 2 * (1 / Δ n) with hM
  have hM0 : 0 < M := by positivity
  have hΔe : γ * (Fintype.card ι : ℝ) / (2 * (γ * L / 2 * (1 / Δ n))) = Δ n := by
    rw [← hLdef]; field_simp
  rw [hΔe] at h1
  have hb := le_bBest (N := N n) hP hq h1
  have hNn : 0 < (N n : ℝ) := pos_of_mul_pos_left h3 hP.le
  have hrate : rate ι P (N n) (Δ n) = L / (2 * M) := by
    unfold rate deltaM
    rw [← hLdef, hM]
    field_simp
  have hbf : bFun P q (N n) (γ * L / 2 * (1 / Δ n)) γ
      = (L - 2 * γ * P) / (2 * (γ * M))
        - ∑ l, q l * errOne γ (P * q l) (γ * L / 2 * (1 / Δ n) * q l) := by
    unfold bFun
    rw [← hLdef, hM]
    congr 3; ring
  simp only at hb
  rw [hbf] at hb
  unfold deltaErr
  rw [hrate, div_div_eq_mul_div]
  have h5 : ∑ l, 2 / L * (q l * (M * errOne γ (P * q l) (γ * L / 2 * (1 / Δ n) * q l)))
      = (2 * M / L) * ∑ l, q l * errOne γ (P * q l) (γ * L / 2 * (1 / Δ n) * q l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h5] at h4
  set S := ∑ l, q l * errOne γ (P * q l) (γ * L / 2 * (1 / Δ n) * q l) with hS
  have h6 : (2 * M / L) * ((L - 2 * γ * P) / (2 * (γ * M)) - S) ≤ (2 * M / L) * bBest P q (N n) (Δ n) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h7 : (2 * M / L) * ((L - 2 * γ * P) / (2 * (γ * M))) = 1 / γ - 2 * P / L := by field_simp
  have h8 : 1 / γ = 1 - 3 * x := by rw [hγdef, one_div_one_div]
  have h9 : 2 * P / L ≤ 2 * x := by
    rw [div_le_iff₀ hL, hx]
    nlinarith
  have h10 : bBest P q (N n) (Δ n) * (2 * M) / L = 2 * M / L * bBest P q (N n) (Δ n) := by ring
  rw [h10]
  rw [mul_sub, h7, h8] at h6
  linarith

/-- The same as a limit superior, in the extended reals. -/
theorem limsup_delta (hP : 0 < P) (hq : ∀ l, 0 < q l) (hq1 : ∑ l, q l = 1) {qb : ℝ}
    (hqb : ∀ l, q l ≤ qb) (hsmall : P * qb ≤ 0.08)
    (hm : Tendsto (fun n => (N n : ℝ) * P) F atTop) (hΔ0 : ∀ᶠ n in F, 0 < Δ n)
    (hΔ : Tendsto Δ F (𝓝 0)) (hlog : Tendsto (fun n => Δ n * Real.log (N n * P)) F (𝓝 0)) :
    limsup (fun n => ((deltaErr P q (N n) (Δ n) : ℝ) : EReal)) F ≤ ((5 * (P * qb) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
  have hz' : 0 < z - 5 * (P * qb) := sub_pos.2 (EReal.coe_lt_coe_iff.1 hz)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [delta_limit hP hq hq1 hqb hsmall hm hΔ0 hΔ hlog hz'] with n hn
  exact EReal.coe_le_coe_iff.2 (by linarith)

end SL.DL

#print axioms SL.DL.delta_limit
#print axioms SL.DL.limsup_delta
