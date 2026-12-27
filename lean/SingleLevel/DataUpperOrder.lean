import SingleLevel.BetaFacts

/-! Order statistics. The `k`-th largest of `N` numbers, the probability that at least `k` of `N`
independent observations fall into a set, and the beta law of the tail probability at the `k`-th
largest observation (first paragraph of the proof of Theorem `thm:data`(a)). -/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SL

/-- The `k`-th largest of the numbers `x 0, ..., x (N-1)`: entry number `k` (counted from one) after
sorting in decreasing order. Zero if there is no such entry. -/
noncomputable def kthLargest {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ N then x (Tuple.sortDesc x ⟨k - 1, by omega⟩) else 0

section order
variable {N k : ℕ}

open Classical in
/-- **Characterization of the `k`-th largest number.** It lies in an upper set (for example
`{y | s ≤ y}` or `{y | s < y}`) if and only if at least `k` of the numbers do. -/
theorem kthLargest_mem_iff (h1 : 1 ≤ k) (hN : k ≤ N) (x : Fin N → ℝ) {A : Set ℝ}
    (hA : IsUpperSet A) :
    kthLargest k x ∈ A ↔ k ≤ (Finset.univ.filter fun i => x i ∈ A).card := by
  have hdef : kthLargest k x = (x ∘ Tuple.sortDesc x) ⟨k - 1, by omega⟩ := by
    simp [kthLargest, h1, hN]
  have hanti := Tuple.antitone_sortDesc x
  have hcard : (Finset.univ.filter fun i => x i ∈ A).card
      = (Finset.univ.filter fun j => (x ∘ Tuple.sortDesc x) j ∈ A).card := by
    refine (Finset.card_equiv (Tuple.sortDesc x) fun j => ?_).symm
    simp
  rw [hdef, hcard]
  constructor
  · intro h
    have hsub : Finset.Iic (⟨k - 1, by omega⟩ : Fin N) ⊆
        Finset.univ.filter fun j => (x ∘ Tuple.sortDesc x) j ∈ A := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hA (hanti (Finset.mem_Iic.1 hj)) h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    simp only at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => (x ∘ Tuple.sortDesc x) j ∈ A) ⊆
        Finset.Iio (⟨k - 1, by omega⟩ : Fin N) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hj2
      exact hn (hA (hanti (not_lt.1 hj2)) hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    simp only at this
    omega

open Classical in
theorem le_kthLargest_iff (h1 : 1 ≤ k) (hN : k ≤ N) (x : Fin N → ℝ) (s : ℝ) :
    s ≤ kthLargest k x ↔ k ≤ (Finset.univ.filter fun i => s ≤ x i).card :=
  kthLargest_mem_iff h1 hN x (A := Ici s) (IsUpperSet.Ici s)

open Classical in
theorem lt_kthLargest_iff (h1 : 1 ≤ k) (hN : k ≤ N) (x : Fin N → ℝ) (s : ℝ) :
    s < kthLargest k x ↔ k ≤ (Finset.univ.filter fun i => s < x i).card :=
  kthLargest_mem_iff h1 hN x (A := Ioi s) (IsUpperSet.Ioi s)

/-- The `k`-th largest number is one of the numbers. -/
theorem kthLargest_mem_range (h1 : 1 ≤ k) (hN : k ≤ N) (x : Fin N → ℝ) :
    ∃ i, kthLargest k x = x i :=
  ⟨_, by simp only [kthLargest, h1, hN, and_self, dite_true]; rfl⟩

theorem measurable_kthLargest : Measurable (kthLargest k : (Fin N → ℝ) → ℝ) := by
  classical
  by_cases h : 1 ≤ k ∧ k ≤ N
  · refine measurable_of_Ici fun s => ?_
    have : kthLargest k ⁻¹' Ici s =
        {x : Fin N → ℝ | k ≤ ∑ i, if s ≤ x i then 1 else 0} := by
      ext x
      rw [mem_preimage, mem_Ici, le_kthLargest_iff h.1 h.2, Finset.card_filter]; rfl
    rw [this]
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ => ?_)
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
      measurable_const measurable_const
  · have : (kthLargest k : (Fin N → ℝ) → ℝ) = fun _ => 0 := by
      funext x; simp only [kthLargest, h, dite_false]
    rw [this]; exact measurable_const
end order

section count
/-- Probability that a binomial variable with parameters `N`, `p` is at least `k`. -/
noncomputable def binTail (N k : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), if k ≤ j then (N.choose j : ℝ) * (p ^ j * (1 - p) ^ (N - j)) else 0

open Classical in
/-- At least `k` of `N` independent observations fall into `A` with the binomial probability. -/
theorem count_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) (N k : ℕ) :
    (Measure.pi fun _ : Fin N => μ).real {D | k ≤ (Finset.univ.filter fun i => D i ∈ A).card}
      = binTail N k (μ.real A) := by
  let box : Finset (Fin N) → Set (Fin N → Ω) := fun F => univ.pi fun i => if i ∈ F then A else Aᶜ
  have hbox : ∀ F D, D ∈ box F ↔ (Finset.univ.filter fun i => D i ∈ A) = F := fun F D => by
    simp only [box, mem_univ_pi]
    constructor
    · intro h; ext i
      have := h i
      by_cases hi : i ∈ F <;> simp_all
    · rintro rfl i
      by_cases hi : D i ∈ A <;> simp [hi]
  have hset : {D : Fin N → Ω | k ≤ (Finset.univ.filter fun i => D i ∈ A).card}
      = ⋃ F ∈ (Finset.univ : Finset (Fin N)).powerset.filter fun F => k ≤ F.card, box F := by
    ext D
    simp only [mem_ofPred_eq, mem_iUnion, hbox, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, exists_prop, exists_eq_right']
  have hm : ∀ F, MeasurableSet (box F) := fun F => MeasurableSet.univ_pi fun i => by
    by_cases hi : i ∈ F <;> simp [hi, hA, hA.compl]
  have hprob : ∀ F, (Measure.pi fun _ : Fin N => μ).real (box F)
      = μ.real A ^ F.card * (1 - μ.real A) ^ (N - F.card) := fun F => by
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have : ∀ i, (μ (if i ∈ F then A else Aᶜ)).toReal
        = if i ∈ F then μ.real A else 1 - μ.real A := fun i => by
      by_cases hi : i ∈ F
      · simp [hi, measureReal_def]
      · simp only [hi, ite_false]; exact probReal_compl_eq_one_sub hA
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff]; simp
  rw [hset, measureReal_biUnion_finset]
  · simp only [hprob]
    rw [Finset.sum_filter, Finset.sum_powerset_apply_card
      (fun j => if k ≤ j then μ.real A ^ j * (1 - μ.real A) ^ (N - j) else 0)]
    simp only [Finset.card_univ, Fintype.card_fin, binTail, nsmul_eq_mul, mul_ite, mul_zero]
  · intro F _ G _ hFG
    refine Set.disjoint_left.2 fun D h1 h2 => hFG ?_
    rw [← (hbox F D).1 h1, (hbox G D).1 h2]
  · exact fun F _ => hm F

theorem binTail_eq_add {N k : ℕ} (hk : k ≤ N) (p : ℝ) :
    binTail N k p = (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k)) + binTail N (k + 1) p := by
  have h : (N.choose k : ℝ) * (p ^ k * (1 - p) ^ (N - k)) = ∑ j ∈ Finset.range (N + 1),
      if j = k then (N.choose j : ℝ) * (p ^ j * (1 - p) ^ (N - j)) else 0 := by
    rw [Finset.sum_ite_eq']; simp [hk]
  rw [h]; unfold binTail
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j k with h1 | h1 | h1
  · simp [h1.ne, not_le.2 h1, show ¬ k + 1 ≤ j by omega]
  · simp [h1]
  · simp [h1.ne', h1.le, show k + 1 ≤ j by omega]

theorem binTail_zero {N k : ℕ} (hk : 1 ≤ k) : binTail N k 0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · rw [zero_pow (by omega)]; simp
  · rfl

theorem binTail_one {N k : ℕ} (hk : k ≤ N) : binTail N k 1 = 1 := by
  unfold binTail
  rw [Finset.sum_eq_single N]
  · simp [hk]
  · intro j hj hjN
    have : j < N := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hjN
    rw [sub_self, zero_pow (by omega)]; simp
  · intro h; simp at h

/-- The derivative of the binomial tail in `p` telescopes to one term. -/
theorem binTail_hasDerivAt {N : ℕ} (p : ℝ) : ∀ d k : ℕ, k + d = N + 1 →
    HasDerivAt (binTail N k) (k * (N.choose k : ℝ) * (p ^ (k - 1) * (1 - p) ^ (N - k))) p := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have : binTail N k = fun _ => 0 := by
      funext q
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ite_eq_right]; have := Finset.mem_range.1 hj; omega
    rw [this, show k = N + 1 by omega, Nat.choose_succ_self]
    simpa using hasDerivAt_const p (0 : ℝ)
  | succ d ih =>
    intro k hk
    have hkN : k ≤ N := by omega
    have h1 := ih (k + 1) (by omega)
    have h2 : HasDerivAt (fun q : ℝ => (N.choose k : ℝ) * (q ^ k * (1 - q) ^ (N - k)))
        ((N.choose k : ℝ) * (k * p ^ (k - 1) * (1 - p) ^ (N - k)
          + p ^ k * (((N - k : ℕ) : ℝ) * (1 - p) ^ (N - k - 1) * (-1)))) p :=
      ((hasDerivAt_pow k p).mul (((hasDerivAt_id p).const_sub 1).pow (N - k))).const_mul _
    have h3 := h2.add h1
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)).congr_deriv ?_
    · exact binTail_eq_add hkN q
    · have hc : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq N k
      rw [show N - (k + 1) = N - k - 1 by omega, show k + 1 - 1 = k by omega]
      linear_combination (p ^ k * (1 - p) ^ (N - k - 1)) * hc
end count

end SL

#print axioms SL.kthLargest_mem_iff
#print axioms SL.count_prob
#print axioms SL.binTail_hasDerivAt
