import Mathlib

/-! Empirical means of hinge functions, elementary part. The note "Learning a protection vector when
the data multiply the decision" uses in its display (D) two facts on Lipschitz classes from the
theory of empirical processes. For the functions that occur there, positive parts of linear
functions, this file and `LearnTrainShell` prove them with Chebyshev's inequality and a finite net.

`rem a b` is the error of the linear approximation of the positive part at `a` with increment `b`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Finset

set_option linter.unusedSectionVars false

namespace SL.Train

/-! ### One data point -/

/-- `(a + b)_+ - a_+ - 1{a > 0} b`. -/
noncomputable def rem (a b : ℝ) : ℝ := max 0 (a + b) - max 0 a - if 0 < a then b else 0

lemma rem_pos {a : ℝ} (h : 0 < a) (b : ℝ) : rem a b = max 0 (-(a + b)) := by
  rw [rem, ite_eq_left h, max_eq_right h.le]
  rcases le_total 0 (a + b) with h1 | h1
  · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h1, max_eq_right (by linarith)]; ring

lemma rem_neg {a : ℝ} (h : a ≤ 0) (b : ℝ) : rem a b = max 0 (a + b) := by
  rw [rem, ite_eq_right (not_lt.2 h), max_eq_left h]; ring

lemma rem_zero (a : ℝ) : rem a 0 = 0 := by simp [rem]

lemma rem_nonneg (a b : ℝ) : 0 ≤ rem a b := by
  rcases lt_or_ge 0 a with h | h
  · rw [rem_pos h]; exact le_max_left _ _
  · rw [rem_neg h]; exact le_max_left _ _

lemma rem_sub_le (a b b' : ℝ) : |rem a b - rem a b'| ≤ |b - b'| := by
  rcases lt_or_ge 0 a with h | h
  · rw [rem_pos h, rem_pos h]
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm b b']
    exact le_of_eq (congrArg _ (by ring))
  · rw [rem_neg h, rem_neg h]
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact le_of_eq (congrArg _ (by ring))

lemma rem_eq_zero {a b : ℝ} (h : |b| ≤ |a|) : rem a b = 0 := by
  rcases lt_or_ge 0 a with h1 | h1
  · rw [rem_pos h1, max_eq_left]
    rw [abs_of_pos h1] at h
    linarith [neg_abs_le b]
  · rw [rem_neg h1, max_eq_left]
    rw [abs_of_nonpos h1] at h
    linarith [le_abs_self b]

lemma rem_le (a b : ℝ) : rem a b ≤ |b| := by
  have h := rem_sub_le a b 0
  rw [rem_zero, sub_zero, sub_zero, abs_of_nonneg (rem_nonneg a b)] at h
  exact h

lemma rem_add_neg (a b : ℝ) : |b| - |a| ≤ rem a b + rem a (-b) := by
  have h0 := rem_nonneg a b
  have h0' := rem_nonneg a (-b)
  rcases lt_or_ge 0 a with h | h
  · rw [rem_pos h] at *
    rw [rem_pos h] at *
    rw [abs_of_pos h]
    rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith [le_max_right 0 (-(a + -b))]
    · linarith [le_max_right 0 (-(a + b))]
  · rw [rem_neg h] at *
    rw [rem_neg h] at *
    rw [abs_of_nonpos h]
    rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩
    · linarith [le_max_right 0 (a + b)]
    · linarith [le_max_right 0 (a + -b)]

lemma measurable_rem : Measurable fun p : ℝ × ℝ => rem p.1 p.2 := by
  unfold rem
  have h : Measurable fun p : ℝ × ℝ => if 0 < p.1 then p.2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_snd
      measurable_const
  fun_prop

/-! ### Chebyshev for one function -/

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [MeasurableSpace X]

/-- `Y 0, Y 1, …` are independent draws from the law `ν`. -/
structure Sample (Pr : Measure Ω) (ν : Measure X) (Y : ℕ → Ω → X) : Prop where
  meas : ∀ i, Measurable (Y i)
  law : ∀ i, Pr.map (Y i) = ν
  indep : iIndepFun Y Pr

/-- The empirical mean of the first `N` draws. -/
noncomputable def emp (Y : ℕ → Ω → X) (N : ℕ) (f : X → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ range N, f (Y i ω)) / N

/-- The empirical mean minus the mean. -/
noncomputable def cen (ν : Measure X) (Y : ℕ → Ω → X) (N : ℕ) (f : X → ℝ) (ω : Ω) : ℝ :=
  emp Y N f ω - ∫ x, f x ∂ν

variable {Pr : Measure Ω} [IsProbabilityMeasure Pr] {ν : Measure X} {Y : ℕ → Ω → X}

lemma Sample.isProbabilityMeasure (h : Sample Pr ν Y) : IsProbabilityMeasure ν := by
  rw [← h.law 0]; infer_instance

lemma Sample.mp (h : Sample Pr ν Y) (i : ℕ) : MeasurePreserving (Y i) Pr ν := ⟨h.meas i, h.law i⟩

lemma emp_add (N : ℕ) (f g : X → ℝ) (ω : Ω) :
    emp Y N (fun x => f x + g x) ω = emp Y N f ω + emp Y N g ω := by
  simp only [emp, sum_add_distrib, add_div]

lemma emp_const_mul (N : ℕ) (c : ℝ) (f : X → ℝ) (ω : Ω) :
    emp Y N (fun x => c * f x) ω = c * emp Y N f ω := by
  simp only [emp, ← mul_sum, mul_div_assoc]

lemma emp_mono (N : ℕ) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) (ω : Ω) : emp Y N f ω ≤ emp Y N g ω :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

lemma emp_abs_le (N : ℕ) (f : X → ℝ) (ω : Ω) : |emp Y N f ω| ≤ emp Y N (fun x => |f x|) ω := by
  rw [emp, emp, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma cen_add (N : ℕ) {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (ω : Ω) :
    cen ν Y N (fun x => f x + g x) ω = cen ν Y N f ω + cen ν Y N g ω := by
  rw [cen, cen, cen, emp_add, integral_add hf hg]; ring

lemma cen_const_mul (N : ℕ) (c : ℝ) (f : X → ℝ) (ω : Ω) :
    cen ν Y N (fun x => c * f x) ω = c * cen ν Y N f ω := by
  rw [cen, cen, emp_const_mul, integral_const_mul]; ring

lemma cen_sub (N : ℕ) {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (ω : Ω) :
    cen ν Y N (fun x => f x - g x) ω = cen ν Y N f ω - cen ν Y N g ω := by
  have h := cen_add (Y := Y) N hf (hg.const_mul (-1)) ω
  rw [cen_const_mul] at h
  rw [show (fun x => f x - g x) = fun x => f x + -1 * g x from funext fun x => by ring, h]; ring

lemma cen_sum (N : ℕ) {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i, Integrable (f i) ν)
    (ω : Ω) : cen ν Y N (fun x => ∑ i ∈ s, f i x) ω = ∑ i ∈ s, cen ν Y N (f i) ω := by
  simp only [cen, emp, integral_finsetSum s fun i _ => hf i, sum_sub_distrib]
  rw [sum_comm, sum_div]

/-- Two functions that are close in the sense of an envelope have close centered means. -/
lemma cen_sub_le (N : ℕ) {f g U : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hU : Integrable U ν) {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε * U x) (ω : Ω) :
    |cen ν Y N f ω - cen ν Y N g ω| ≤ ε * (cen ν Y N U ω + 2 * ∫ x, U x ∂ν) := by
  rw [← cen_sub N hf hg]
  have h1 : |emp Y N (fun x => f x - g x) ω| ≤ ε * emp Y N U ω := by
    rw [← emp_const_mul]
    exact (emp_abs_le N _ ω).trans (emp_mono N h ω)
  have h2 : |∫ x, (f x - g x) ∂ν| ≤ ε * ∫ x, U x ∂ν := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hf.sub hg).abs (hU.const_mul _) h)
  calc |cen ν Y N (fun x => f x - g x) ω| ≤ |emp Y N (fun x => f x - g x) ω|
        + |∫ x, (f x - g x) ∂ν| := abs_sub _ _
    _ ≤ ε * emp Y N U ω + ε * ∫ x, U x ∂ν := add_le_add h1 h2
    _ = _ := by rw [cen]; ring

lemma Sample.measurable_emp (h : Sample Pr ν Y) (N : ℕ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (emp Y N f) :=
  (Finset.measurable_sum _ fun i _ => hf.comp (h.meas i)).div_const _

lemma Sample.measurable_cen (h : Sample Pr ν Y) (N : ℕ) {f : X → ℝ} (hf : Measurable f) :
    Measurable (cen ν Y N f) := (h.measurable_emp N hf).sub_const _

/-- **Chebyshev's inequality** for the centered empirical mean. -/
theorem Sample.cheb (h : Sample Pr ν Y) {N : ℕ} (hN : 0 < N) {f : X → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 ν) {t : ℝ} (ht : 0 < t) :
    Pr.real {ω | t ≤ |cen ν Y N f ω|} ≤ (∫ x, f x ^ 2 ∂ν) / (N * t ^ 2) := by
  have := h.isProbabilityMeasure
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hL : ∀ i, MemLp (fun ω => f (Y i ω)) 2 Pr := fun i => hf2.comp_measurePreserving (h.mp i)
  have hS : MemLp (fun ω => ∑ i ∈ range N, f (Y i ω)) 2 Pr := memLp_finsetSum _ fun i _ => hL i
  have hE : MemLp (emp Y N f) 2 Pr := by
    have : emp Y N f = fun ω => (N : ℝ)⁻¹ * ∑ i ∈ range N, f (Y i ω) := by
      funext ω; rw [emp, div_eq_inv_mul]
    rw [this]; exact hS.const_mul _
  have hmean : ∫ ω, emp Y N f ω ∂Pr = ∫ x, f x ∂ν := by
    simp only [emp]
    rw [integral_div, integral_finsetSum _ fun i _ => (hL i).integrable (by norm_num)]
    have : ∀ i, ∫ ω, f (Y i ω) ∂Pr = ∫ x, f x ∂ν := fun i => by
      rw [← h.law i, integral_map (h.meas i).aemeasurable hf.aestronglyMeasurable]
    simp only [this, sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hvar : Var[emp Y N f; Pr] ≤ (∫ x, f x ^ 2 ∂ν) / N := by
    have e1 : emp Y N f = fun ω => (N : ℝ)⁻¹ * (∑ i ∈ range N, fun ω => f (Y i ω)) ω := by
      funext ω; rw [emp, div_eq_inv_mul, Finset.sum_apply]
    rw [e1, variance_const_mul, IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij =>
      ((h.indep.indepFun hij).comp hf hf))]
    have : ∀ i, Var[fun ω => f (Y i ω); Pr] ≤ ∫ x, f x ^ 2 ∂ν := fun i => by
      refine (variance_le_expectation_sq (hL i).aestronglyMeasurable).trans (le_of_eq ?_)
      rw [← h.law i, integral_map (h.meas i).aemeasurable (hf.pow_const 2).aestronglyMeasurable]
      rfl
    calc (N : ℝ)⁻¹ ^ 2 * ∑ i ∈ range N, Var[fun ω => f (Y i ω); Pr]
        ≤ (N : ℝ)⁻¹ ^ 2 * ∑ i ∈ range N, ∫ x, f x ^ 2 ∂ν := by gcongr with i; exact this i
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have h1 := meas_ge_le_variance_div_sq hE ht
  rw [hmean] at h1
  have h2 : Pr.real {ω | t ≤ |cen ν Y N f ω|} ≤ Var[emp Y N f; Pr] / t ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity)) h1
  refine h2.trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right hvar (by positivity)

end SL.Train
