import SingleLevel.DataLowerKL

/-! Theorem 15(b), Step 5: the maximum of `b(ν, γ)` under `K(ν, γ) ≤ Δ` is attained if it is
positive. This is the compactness argument of the paper: `b` tends to `-∞` as `γ_l → 1` and to a
limit of at most zero as `ν → ∞`. -/

open Set MeasureTheory

namespace SL.DL

section
variable {ι : Type*} [Fintype ι] {P : ℝ} {q : ι → ℝ} {N : ℕ}

/-- The values of `(ν, γ)` over which the inner maximum of `eq:delta` runs: the allowed ones with all
`ε_l < 1` and `K(ν, γ) ≤ Δ`. -/
def feasSet (P : ℝ) (q : ι → ℝ) (Δ : ℝ) : Set (ℝ × ℝ) :=
  {x | Allowed P q x.1 x.2 ∧ (∀ l, epsOne x.2 (P * q l) (x.1 * q l) < 1) ∧ kFun P q x.1 x.2 ≤ Δ}

/-- The right side of `eq:delta`, `max {0, max {b(ν, γ) | K(ν, γ) ≤ Δ}}`. -/
noncomputable def bBest (P : ℝ) (q : ι → ℝ) (N : ℕ) (Δ : ℝ) : ℝ :=
  sSup (insert 0 ((fun x : ℝ × ℝ => bFun P q N x.1 x.2) '' feasSet P q Δ))

lemma errOne_nonneg {γ p α : ℝ} (hg : 1 < gl γ p) (hα : 0 < α) : 0 ≤ errOne γ p α := by
  have : 0 < gl γ p - 1 := by linarith
  have : 0 < gl γ p := by linarith
  unfold errOne; positivity

lemma continuousOn_phiFn : ContinuousOn phiFn (Ioi 0) := by
  unfold phiFn
  exact ((continuousOn_id.sub continuousOn_const).sub
    (Real.continuousOn_log.mono fun x hx => (ne_of_gt hx : x ≠ 0)))

lemma continuousOn_omegaFn : ContinuousOn omegaFn (Ioi 0) :=
  omegaFn_convexOn.continuousOn isOpen_Ioi

/-- `b(ν, γ) ≤ L/(2ν) - ∑ q_l err_l`. -/
lemma bFun_le {ν γ : ℝ} (hP : 0 < P) (hγ : 0 < γ) (hν : 0 < ν) :
    bFun P q N ν γ ≤ Fintype.card ι / (2 * ν) - ∑ l, q l * errOne γ (P * q l) (ν * q l) := by
  unfold bFun
  have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h1 : 0 ≤ γ * (N * P) := by positivity
  have h2 : (Fintype.card ι - 2 * γ * P) / (2 * (γ * (N * P) + ν)) ≤ Fintype.card ι / (2 * ν) := by
    calc _ ≤ Fintype.card ι / (2 * (γ * (N * P) + ν)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 0 < γ * P := by positivity
          linarith
      _ ≤ _ := div_le_div_of_nonneg_left h0 (by positivity) (by linarith)
  linarith

/-- The compact set on which the maximum is taken. -/
def compSet (P : ℝ) (q : ι → ℝ) (G V η : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ Icc ((0 : ℝ), (1 : ℝ)) (V, G) ∧ ∀ l, 1 ≤ x.1 * q l ∧ tp x.2 (P * q l) ≤ 1 / 2 ∧
    1 + η ≤ gl x.2 (P * q l)}

omit [Fintype ι] in
lemma compSet_compact (P : ℝ) (q : ι → ℝ) (G V η : ℝ) : IsCompact (compSet P q G V η) := by
  have h1 : compSet P q G V η = Icc ((0 : ℝ), (1 : ℝ)) (V, G) ∩ ⋂ l, ({x : ℝ × ℝ | 1 ≤ x.1 * q l}
      ∩ ({x | tp x.2 (P * q l) ≤ 1 / 2} ∩ {x | 1 + η ≤ gl x.2 (P * q l)})) := by
    ext x; simp [compSet]
  rw [h1]
  refine isCompact_Icc.inter_right (isClosed_iInter fun l => ?_)
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le ?_ (by fun_prop)).inter (isClosed_le (by fun_prop) ?_))
  · unfold tp; fun_prop
  · unfold gl tp; fun_prop

section cont
variable {G V η : ℝ}

omit [Fintype ι] in
lemma compSet_facts (hη : 0 < η) (hq : ∀ l, 0 < q l) {x : ℝ × ℝ} (hx : x ∈ compSet P q G V η)
    (l : ι) : 0 < x.1 ∧ 0 < x.1 * q l ∧ 1 < gl x.2 (P * q l) := by
  have h1 := (hx.2 l).1
  have h2 := (hx.2 l).2.2
  have h3 : 0 < x.1 * q l := by linarith
  exact ⟨pos_of_mul_pos_left h3 (hq l).le, h3, by linarith⟩

omit [Fintype ι] in
lemma cont_gl (l : ι) : Continuous fun x : ℝ × ℝ => gl x.2 (P * q l) := by
  unfold gl tp; fun_prop

omit [Fintype ι] in
lemma cont_exp1 (hη : 0 < η) (hq : ∀ l, 0 < q l) (l : ι) :
    ContinuousOn (fun x : ℝ × ℝ => Real.exp (-(x.1 * q l) * phiFn (1 / gl x.2 (P * q l))))
      (compSet P q G V η) := by
  have h0 : ∀ x ∈ compSet P q G V η, gl x.2 (P * q l) ≠ 0 := fun x hx =>
    (by linarith [(compSet_facts hη hq hx l).2.2] : (0 : ℝ) < gl x.2 (P * q l)).ne'
  have h1 : ContinuousOn (fun x : ℝ × ℝ => 1 / gl x.2 (P * q l)) (compSet P q G V η) :=
    continuousOn_const.div (cont_gl l).continuousOn h0
  have h2 : ContinuousOn (fun x : ℝ × ℝ => phiFn (1 / gl x.2 (P * q l))) (compSet P q G V η) :=
    continuousOn_phiFn.comp h1 fun x hx => mem_Ioi.2 (one_div_pos.2 (by
      linarith [(compSet_facts hη hq hx l).2.2]))
  have h3 : ContinuousOn (fun x : ℝ × ℝ => -(x.1 * q l)) (compSet P q G V η) := by fun_prop
  exact (h3.mul h2).rexp

omit [Fintype ι] in
lemma cont_eps (hη : 0 < η) (hq : ∀ l, 0 < q l) (l : ι) :
    ContinuousOn (fun x : ℝ × ℝ => epsOne x.2 (P * q l) (x.1 * q l)) (compSet P q G V η) := by
  unfold epsOne
  exact (cont_exp1 hη hq l).add (by fun_prop)

omit [Fintype ι] in
lemma cont_err (hη : 0 < η) (hq : ∀ l, 0 < q l) (l : ι) :
    ContinuousOn (fun x : ℝ × ℝ => errOne x.2 (P * q l) (x.1 * q l)) (compSet P q G V η) := by
  have h1 : ContinuousOn (fun x : ℝ × ℝ => x.1 * q l * (gl x.2 (P * q l) - 1))
      (compSet P q G V η) :=
    ((continuous_fst.mul continuous_const).mul ((cont_gl l).sub continuous_const)).continuousOn
  have h2 : ContinuousOn (fun x : ℝ × ℝ => 1 / (x.1 * q l * (gl x.2 (P * q l) - 1)))
      (compSet P q G V η) := by
    refine continuousOn_const.div h1 fun x hx => ?_
    obtain ⟨-, h1, h2⟩ := compSet_facts hη hq hx l
    exact mul_ne_zero h1.ne' (sub_pos.2 h2).ne'
  have h3 : Continuous fun x : ℝ × ℝ => 2 * Real.exp (-(x.1 * q l) * phiFn 2) := by fun_prop
  unfold errOne
  exact (cont_gl l).continuousOn.mul (((continuousOn_const.add h2).mul (cont_exp1 hη hq l)).add
    h3.continuousOn)

lemma cont_b (hP : 0 < P) (hη : 0 < η) (hq : ∀ l, 0 < q l) [Nonempty ι] :
    ContinuousOn (fun x : ℝ × ℝ => bFun P q N x.1 x.2) (compSet P q G V η) := by
  have h1 : Continuous fun x : ℝ × ℝ => (Fintype.card ι : ℝ) - 2 * x.2 * P := by fun_prop
  have h2 : Continuous fun x : ℝ × ℝ => 2 * (x.2 * (N * P) + x.1) := by fun_prop
  have h3 : ContinuousOn (fun x : ℝ × ℝ => ((Fintype.card ι : ℝ) - 2 * x.2 * P)
      / (2 * (x.2 * (N * P) + x.1))) (compSet P q G V η) := by
    refine h1.continuousOn.div h2.continuousOn fun x hx => ?_
    have h1 := (compSet_facts hη hq hx (Classical.arbitrary ι)).1
    have h2 : (0 : ℝ) ≤ x.2 := by linarith [hx.1.1.2]
    positivity
  have h4 : ContinuousOn (fun x : ℝ × ℝ => ∑ l, q l * errOne x.2 (P * q l) (x.1 * q l))
      (compSet P q G V η) :=
    continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (cont_err hη hq l)
  exact h3.sub h4

/-- One of the functions whose maximum is `K`. -/
noncomputable def kOne (P : ℝ) (q : ι → ℝ) (l : ι) (ν γ : ℝ) : ℝ :=
  Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l)))
    + ∑ l, q l / (1 - epsOne γ (P * q l) (ν * q l))
      * (omegaFn (ν * q l) + 2 * Real.exp (-(ν * q l) * phiFn 2))

lemma kFun_le_iff [Nonempty ι] {ν γ Δ : ℝ} : kFun P q ν γ ≤ Δ ↔ ∀ l, kOne P q l ν γ ≤ Δ := by
  unfold kFun kOne
  constructor
  · intro h l
    have := le_ciSup (f := fun l => Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l))))
      (Set.finite_range _).bddAbove l
    linarith
  · intro h
    have : (⨆ l, Real.log (1 / (1 - epsOne γ (P * q l) (ν * q l))))
        ≤ Δ - ∑ l, q l / (1 - epsOne γ (P * q l) (ν * q l))
          * (omegaFn (ν * q l) + 2 * Real.exp (-(ν * q l) * phiFn 2)) :=
      ciSup_le fun l => by linarith [h l]
    linarith

lemma cont_kOne (hη : 0 < η) (hq : ∀ l, 0 < q l) (j : ι) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ compSet P q G V η) (he : ∀ x ∈ S, ∀ l, epsOne x.2 (P * q l) (x.1 * q l) < 1) :
    ContinuousOn (fun x : ℝ × ℝ => kOne P q j x.1 x.2) S := by
  have h1 : ∀ l, ContinuousOn (fun x : ℝ × ℝ => 1 - epsOne x.2 (P * q l) (x.1 * q l)) S := fun l =>
    continuousOn_const.sub ((cont_eps hη hq l).mono hS)
  have h2 : ∀ l, ∀ x ∈ S, 1 - epsOne x.2 (P * q l) (x.1 * q l) ≠ 0 := fun l x hx => by
    linarith [he x hx l]
  have h3 : ContinuousOn (fun x : ℝ × ℝ => 1 / (1 - epsOne x.2 (P * q j) (x.1 * q j))) S :=
    continuousOn_const.div (h1 j) (h2 j)
  have h4 : ContinuousOn (fun x : ℝ × ℝ => Real.log (1 / (1 - epsOne x.2 (P * q j) (x.1 * q j)))) S :=
    h3.log fun x hx => one_div_ne_zero (h2 j x hx)
  have h5 : ∀ l, ContinuousOn (fun x : ℝ × ℝ => q l / (1 - epsOne x.2 (P * q l) (x.1 * q l))) S :=
    fun l => continuousOn_const.div (h1 l) (h2 l)
  have h6 : ∀ l, ContinuousOn (fun x : ℝ × ℝ => omegaFn (x.1 * q l)) S := fun l => by
    have h : Continuous fun x : ℝ × ℝ => x.1 * q l := by fun_prop
    exact continuousOn_omegaFn.comp h.continuousOn fun x hx => (compSet_facts hη hq (hS hx) l).2.1
  have h7 : ∀ l, Continuous fun x : ℝ × ℝ => 2 * Real.exp (-(x.1 * q l) * phiFn 2) := fun l => by
    fun_prop
  exact h4.add (continuousOn_finsetSum _ fun l _ => (h5 l).mul ((h6 l).add (h7 l).continuousOn))

end cont

end

end SL.DL

#print axioms SL.DL.cont_b
#print axioms SL.DL.cont_kOne
