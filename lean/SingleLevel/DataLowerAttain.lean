import SingleLevel.DataLowerMax

/-! Theorem 15(b), Step 5: the maximum in `eq:delta` is attained if it is positive. -/

open Set MeasureTheory

namespace SL.DL

variable {ι : Type*} [Fintype ι] [Nonempty ι] {P : ℝ} {q : ι → ℝ} {N : ℕ}

/-- Where `b(ν, γ) ≥ c > 0`, `ν` is bounded and `γ_l` stays away from one. -/
lemma b_bounds (hP : 0 < P) (hq : ∀ l, 0 < q l) (hle : ∀ l, q l ≤ 1) {ν γ c : ℝ} (h : Allowed P q ν γ) (hc : 0 < c)
    (hb : c ≤ bFun P q N ν γ) (l0 : ι) :
    ν ≤ Fintype.card ι / (2 * c) ∧ γ ≤ 1 / (4 * (P * q l0)) ∧
      ∀ l, 1 + 2 * Real.exp (-(Fintype.card ι / (2 * c) * (1 / (4 * (P * q l0)))))
        / (Fintype.card ι * (Fintype.card ι / (2 * c))) ≤ gl γ (P * q l) := by
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hγ : 0 < γ := by linarith [h.hγ]
  have hν := h.hν
  have hok := h.ok hP hq
  have herr : ∀ l, 0 ≤ q l * errOne γ (P * q l) (ν * q l) := fun l =>
    mul_nonneg (hq l).le (errOne_nonneg (h.hgl l) (mul_pos hν (hq l)))
  have h1 := bFun_le (q := q) (N := N) hP hγ hν
  have hsum0 : 0 ≤ ∑ l, q l * errOne γ (P * q l) (ν * q l) := Finset.sum_nonneg fun l _ => herr l
  have hV : ν ≤ Fintype.card ι / (2 * c) := by
    have h2 : c ≤ Fintype.card ι / (2 * ν) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2 ⊢
    linarith
  have hG : γ ≤ 1 / (4 * (P * q l0)) := by
    have h2 := h.htp l0
    have h3 := mul_pos hP (hq l0)
    unfold tp at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hV, hG, fun l => ?_⟩
  set V := (Fintype.card ι : ℝ) / (2 * c) with hVdef
  set G := 1 / (4 * (P * q l0)) with hGdef
  have hV0 : 0 < V := by positivity
  have hα : 0 < ν * q l := mul_pos hν (hq l)
  have hg1 : 0 < gl γ (P * q l) - 1 := by linarith [h.hgl l]
  have hg0 : 0 < gl γ (P * q l) := by linarith
  have hql1 : 1 ≤ ν * q l := h.alpha l
  -- the error term of constraint `l` is at most `L/2`
  have e1 : errOne γ (P * q l) (ν * q l) ≤ Fintype.card ι / 2 := by
    have h2 : q l * errOne γ (P * q l) (ν * q l) ≤ Fintype.card ι / (2 * ν) := by
      have := Finset.single_le_sum (fun k _ => herr k) (Finset.mem_univ l)
      linarith
    rw [le_div_iff₀ (by positivity)] at h2 ⊢
    have h3 := errOne_nonneg (h.hgl l) hα
    nlinarith
  set E := Real.exp (-(ν * q l) * phiFn (1 / gl γ (P * q l))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e2 : 1 / (ν * q l * (gl γ (P * q l) - 1)) * E ≤ errOne γ (P * q l) (ν * q l) := by
    have t1 : 0 ≤ 1 / (ν * q l * (gl γ (P * q l) - 1)) := by positivity
    have t2 : 0 ≤ 2 * Real.exp (-(ν * q l) * phiFn 2) := by positivity
    have t3 : 1 / (ν * q l * (gl γ (P * q l) - 1)) * E
        ≤ (1 + 1 / (ν * q l * (gl γ (P * q l) - 1))) * E
          + 2 * Real.exp (-(ν * q l) * phiFn 2) := by nlinarith
    have t4 : 0 ≤ (1 + 1 / (ν * q l * (gl γ (P * q l) - 1))) * E
          + 2 * Real.exp (-(ν * q l) * phiFn 2) := by positivity
    refine t3.trans ?_
    unfold errOne
    exact le_mul_of_one_le_left t4 (h.hgl l).le
  have hαV : ν * q l ≤ V := (mul_le_of_le_one_right hν.le (hle l)).trans hV
  have hphi : phiFn (1 / gl γ (P * q l)) ≤ G := by
    unfold phiFn
    rw [Real.log_div one_ne_zero hg0.ne', Real.log_one]
    have t1 : 1 / gl γ (P * q l) ≤ 1 := (div_le_one hg0).2 (h.hgl l).le
    have t2 := Real.log_le_sub_one_of_pos hg0
    have t3 : gl γ (P * q l) ≤ γ := by
      unfold gl
      exact mul_le_of_le_one_right hγ.le (by linarith [(hok l).tp_pos])
    linarith
  have hphi0 := phiFn_nonneg (one_div_pos.2 hg0)
  have e3 : Real.exp (-(V * G)) ≤ E := by
    apply Real.exp_le_exp.2
    have : ν * q l * phiFn (1 / gl γ (P * q l)) ≤ V * G := mul_le_mul hαV hphi hphi0 hV0.le
    linarith
  have e4 : E ≤ Fintype.card ι / 2 * (V * (gl γ (P * q l) - 1)) := by
    have t1 := e2.trans e1
    have t2 : 0 < ν * q l * (gl γ (P * q l) - 1) := mul_pos hα hg1
    rw [one_div, inv_mul_le_iff₀ t2] at t1
    have t3 : ν * q l * (gl γ (P * q l) - 1) ≤ V * (gl γ (P * q l) - 1) :=
      mul_le_mul_of_nonneg_right hαV hg1.le
    have t4 := mul_le_mul_of_nonneg_right t3 (by positivity : (0 : ℝ) ≤ Fintype.card ι / 2)
    linarith
  have e5 : 2 * Real.exp (-(V * G)) / (Fintype.card ι * V) ≤ gl γ (P * q l) - 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **Step 5: the maximum is attained.** If `max {0, sup b}` is positive, some allowed `(ν, γ)` with
`K(ν, γ) ≤ Δ` attains it. -/
theorem bBest_attained (hP : 0 < P) (hq : ∀ l, 0 < q l) (hle : ∀ l, q l ≤ 1) {Δ : ℝ}
    (hpos : 0 < bBest P q N Δ) :
    ∃ x ∈ feasSet P q Δ, bFun P q N x.1 x.2 = bBest P q N Δ := by
  classical
  set S := insert 0 ((fun x : ℝ × ℝ => bFun P q N x.1 x.2) '' feasSet P q Δ) with hS
  -- some feasible value `c` is positive
  obtain ⟨c, hcS, hc⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _ : S.Nonempty) hpos
  rcases hcS with rfl | ⟨x1, hx1, rfl⟩
  · exact absurd hc (lt_irrefl _)
  set c := bFun P q N x1.1 x1.2 with hcdef
  change 0 < c at hc
  have l0 := Classical.arbitrary ι
  set V := (Fintype.card ι : ℝ) / (2 * c) with hV
  set G := 1 / (4 * (P * q l0)) with hG
  set η := 2 * Real.exp (-(V * G)) / (Fintype.card ι * V) with hη
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hV0 : 0 < V := by positivity
  have hη0 : 0 < η := by positivity
  -- the compact set
  set C1 := compSet P q G V η with hC1
  have hC1c : IsCompact C1 := compSet_compact P q G V η
  set C2 := C1 ∩ ⋂ l, (fun x : ℝ × ℝ => epsOne x.2 (P * q l) (x.1 * q l)) ⁻¹' Iic (1 - Real.exp (-Δ))
    with hC2
  have hC2c : IsCompact C2 := by
    have : C2 = ⋂ l, (C1 ∩ (fun x : ℝ × ℝ => epsOne x.2 (P * q l) (x.1 * q l))
        ⁻¹' Iic (1 - Real.exp (-Δ))) := by rw [hC2, inter_iInter]
    refine hC1c.of_isClosed_subset ?_ inter_subset_left
    rw [this]
    exact isClosed_iInter fun l =>
      (cont_eps hη0 hq l).preimage_isClosed_of_isClosed hC1c.isClosed isClosed_Iic
  have hC2e : ∀ x ∈ C2, ∀ l, epsOne x.2 (P * q l) (x.1 * q l) < 1 := fun x hx l => by
    have h1 : epsOne x.2 (P * q l) (x.1 * q l) ≤ 1 - Real.exp (-Δ) := mem_iInter.1 hx.2 l
    linarith [Real.exp_pos (-Δ)]
  set C := C2 ∩ ⋂ l, (fun x : ℝ × ℝ => kOne P q l x.1 x.2) ⁻¹' Iic Δ with hC
  have hCc : IsCompact C := by
    have : C = ⋂ l, (C2 ∩ (fun x : ℝ × ℝ => kOne P q l x.1 x.2) ⁻¹' Iic Δ) := by
      rw [hC, inter_iInter]
    refine hC2c.of_isClosed_subset ?_ inter_subset_left
    rw [this]
    exact isClosed_iInter fun l =>
      (cont_kOne hη0 hq l inter_subset_left hC2e).preimage_isClosed_of_isClosed hC2c.isClosed
        isClosed_Iic
  -- the points with value at least `c` lie in the compact set
  have hsub : ∀ x ∈ feasSet P q Δ, c ≤ bFun P q N x.1 x.2 → x ∈ C := by
    rintro x ⟨ha, he, hk⟩ hb
    obtain ⟨b1, b2, b3⟩ := b_bounds hP hq hle ha hc hb l0
    have hk' := kFun_le_iff.1 hk
    refine ⟨⟨⟨⟨⟨ha.hν.le, ha.hγ.le⟩, ⟨b1, b2⟩⟩, fun l => ⟨ha.alpha l, ha.htp l, b3 l⟩⟩,
      mem_iInter.2 fun l => ?_⟩, mem_iInter.2 fun l => hk' l⟩
    change epsOne x.2 (P * q l) (x.1 * q l) ≤ 1 - Real.exp (-Δ)
    have h1 := hk' l
    unfold kOne at h1
    have h2 : 0 ≤ ∑ l, q l / (1 - epsOne x.2 (P * q l) (x.1 * q l))
        * (omegaFn (x.1 * q l) + 2 * Real.exp (-(x.1 * q l) * phiFn 2)) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (div_nonneg (hq k).le (by linarith [he k]))
        (add_nonneg (omegaFn_pos (mul_pos ha.hν (hq k))).le (by positivity))
    have h3 : 0 < 1 - epsOne x.2 (P * q l) (x.1 * q l) := by linarith [he l]
    have h4 : Real.log (1 / (1 - epsOne x.2 (P * q l) (x.1 * q l))) ≤ Δ := by linarith
    rw [one_div, Real.log_inv, neg_le, Real.le_log_iff_exp_le h3] at h4
    linarith
  have hfeas : ∀ x ∈ C, x ∈ feasSet P q Δ := by
    rintro x ⟨hx2, hx3⟩
    refine ⟨⟨?_, (compSet_facts hη0 hq hx2.1 l0).1, fun l => (hx2.1.2 l).1,
      fun l => (hx2.1.2 l).2.1, fun l => (compSet_facts hη0 hq hx2.1 l).2.2⟩, hC2e x hx2,
      kFun_le_iff.2 fun l => mem_iInter.1 hx3 l⟩
    -- `γ > 1` because `γ_l > 1`
    have h1 := (compSet_facts hη0 hq hx2.1 l0).2.2
    have h2 : (1 : ℝ) ≤ x.2 := hx2.1.1.1.2
    have h3 := mul_pos hP (hq l0)
    unfold gl tp at h1
    have h4 : 0 < 2 * x.2 * (P * q l0) := by positivity
    nlinarith
  have hx1C := hsub x1 hx1 le_rfl
  have hCsub : C ⊆ compSet P q G V η := fun x hx => hx.1.1
  obtain ⟨x0, hx0, hmax⟩ := hCc.exists_isMaxOn ⟨x1, hx1C⟩ ((cont_b (N := N) hP hη0 hq).mono hCsub)
  refine ⟨x0, hfeas x0 hx0, ?_⟩
  have h1 : c ≤ bFun P q N x0.1 x0.2 := hmax hx1C
  have hgreat : IsGreatest S (bFun P q N x0.1 x0.2) := by
    refine ⟨Or.inr ⟨x0, hfeas x0 hx0, rfl⟩, ?_⟩
    rintro y (rfl | ⟨x, hx, rfl⟩)
    · exact hc.le.trans h1
    · by_cases h : c ≤ bFun P q N x.1 x.2
      · exact hmax (hsub x hx h)
      · exact (not_le.1 h).le.trans h1
  exact hgreat.csSup_eq.symm

omit [Nonempty ι] in
lemma feas_bdd (hP : 0 < P) (hq : ∀ l, 0 < q l) (Δ : ℝ) [Nonempty ι] :
    BddAbove (insert 0 ((fun x : ℝ × ℝ => bFun P q N x.1 x.2) '' feasSet P q Δ)) := by
  have l0 := Classical.arbitrary ι
  refine ⟨Fintype.card ι * q l0 / 2, ?_⟩
  have hL : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rintro y (rfl | ⟨x, ⟨ha, -, -⟩, rfl⟩)
  · have := hq l0; positivity
  · have hν := ha.hν
    have h1 := bFun_le (q := q) (N := N) (γ := x.2) hP (by linarith [ha.hγ]) hν
    have h2 : 0 ≤ ∑ l, q l * errOne x.2 (P * q l) (x.1 * q l) := Finset.sum_nonneg fun l _ =>
      mul_nonneg (hq l).le (errOne_nonneg (ha.hgl l) (mul_pos hν (hq l)))
    have h3 : (Fintype.card ι : ℝ) / (2 * x.1) ≤ Fintype.card ι * q l0 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left (ha.alpha l0) hL.le
      nlinarith
    have h4 : bFun P q N x.1 x.2 ≤ Fintype.card ι / (2 * x.1) :=
      h1.trans (sub_le_self _ h2)
    exact h4.trans h3

omit [Nonempty ι] in
lemma bBest_nonneg [Nonempty ι] (hP : 0 < P) (hq : ∀ l, 0 < q l) (Δ : ℝ) : 0 ≤ bBest P q N Δ :=
  le_csSup (feas_bdd hP hq Δ) (mem_insert _ _)

omit [Nonempty ι] in
lemma le_bBest [Nonempty ι] (hP : 0 < P) (hq : ∀ l, 0 < q l) {Δ : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ feasSet P q Δ) : bFun P q N x.1 x.2 ≤ bBest P q N Δ :=
  le_csSup (feas_bdd hP hq Δ) (Or.inr ⟨x, hx, rfl⟩)

end SL.DL

#print axioms SL.DL.bBest_attained
