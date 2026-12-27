import SingleLevel.DataLowerConcave

/-! Theorem 15(b): the class `𝓕` of Section 5.1 and Step 1, the hard laws belong to it. -/

open Set MeasureTheory ProbabilityTheory

namespace SL.DL

/-! ### The class of laws -/

section classF
variable {ι : Type*}

/-- `T_l(s) = Prob(ξ_l > s)` for the law `η` of the error vector. -/
noncomputable def tail (η : Measure (ι → ℝ)) (l : ι) (s : ℝ) : ℝ := η.real {x | s < x l}

/-- The class `𝓕` of Section 5.1: laws of the error vector with independent errors, log-concave tails
that are exponential with hazard `lam` on `[τ, ∞)`, and `T_l(τ) ≥ P q_l`.
The exponential form and `P q_l > 0` make every tail positive, so `Real.log 0` never occurs. -/
structure ClassF (P : ℝ) (q : ι → ℝ) (lam τ : ℝ) (η : Measure (ι → ℝ)) : Prop where
  prob : IsProbabilityMeasure η
  indep : iIndepFun (fun (l : ι) (x : ι → ℝ) => x l) η
  logconcave : ∀ l, ConcaveOn ℝ univ (fun s => Real.log (tail η l s))
  exponential : ∀ l s, τ ≤ s → tail η l s = tail η l τ * Real.exp (-lam * (s - τ))
  floor : ∀ l, P * q l ≤ tail η l τ

/-- `s*_l` for a law in `𝓕`: the point with `T_l(s*_l) = P q_l`. -/
noncomputable def sStar (P : ℝ) (q : ι → ℝ) (lam τ : ℝ) (η : Measure (ι → ℝ)) (l : ι) : ℝ :=
  τ + Real.log (tail η l τ / (P * q l)) / lam

variable {P lam τ : ℝ} {q : ι → ℝ} {η : Measure (ι → ℝ)}

/-- `s*` lies in the exponential region. -/
lemma ClassF.le_sStar (h : ClassF P q lam τ η) (hl : 0 < lam) {l : ι} (hq : 0 < P * q l) :
    τ ≤ sStar P q lam τ η l := by
  have h1 : 1 ≤ tail η l τ / (P * q l) := (one_le_div hq).2 (h.floor l)
  have := div_nonneg (Real.log_nonneg h1) hl.le
  unfold sStar; linarith

/-- `T_l(s*_l) = P q_l`, the definition of `s*` in the paper. -/
theorem ClassF.tail_sStar (h : ClassF P q lam τ η) (hl : 0 < lam) {l : ι} (hq : 0 < P * q l) :
    tail η l (sStar P q lam τ η l) = P * q l := by
  have ht : 0 < tail η l τ := hq.trans_le (h.floor l)
  rw [h.exponential l _ (h.le_sStar hl hq)]
  have h1 : -lam * (sStar P q lam τ η l - τ) = -Real.log (tail η l τ / (P * q l)) := by
    unfold sStar; field_simp; ring
  rw [h1, Real.exp_neg, Real.exp_log (div_pos ht hq)]
  field_simp

lemma tail_antitone (η : Measure (ι → ℝ)) [IsFiniteMeasure η] (l : ι) : Antitone (tail η l) :=
  fun _ _ hab => measureReal_mono (fun _ hx => lt_of_le_of_lt hab hx)

/-- `s*_l` is the only point with `T_l(s) = P q_l`, if `P q_l < 1`. -/
theorem ClassF.eq_sStar (h : ClassF P q lam τ η) (hl : 0 < lam) {l : ι} (hq : 0 < P * q l)
    (hq1 : P * q l < 1) {s : ℝ} (hs : tail η l s = P * q l) : s = sStar P q lam τ η l := by
  have := h.prob
  have ht : 0 < tail η l τ := hq.trans_le (h.floor l)
  have h0 := h.tail_sStar hl hq
  have h1 := h.le_sStar hl hq
  rcases lt_trichotomy s (sStar P q lam τ η l) with h2 | h2 | h2
  · -- a flat piece of a log-concave tail is impossible, because the tail tends to one on the left
    exfalso
    have hm : Measurable (fun x : ι → ℝ => x l) := measurable_pi_apply l
    have hcdf : ∀ r, tail η l r = 1 - cdf (η.map (fun x : ι → ℝ => x l)) r := by
      intro r
      rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, ← probReal_compl_eq_one_sub
        (hm measurableSet_Iic)]
      unfold tail; congr 1; ext x; simp
    have hlim : Filter.Tendsto (tail η l) Filter.atBot (nhds 1) := by
      have := (tendsto_cdf_atBot (η.map (fun x : ι → ℝ => x l))).const_sub 1
      rw [sub_zero] at this
      exact this.congr (fun r => (hcdf r).symm)
    obtain ⟨r, hr1, hr2⟩ := ((hlim.eventually (lt_mem_nhds hq1)).and
      (Filter.eventually_lt_atBot s)).exists
    set S := sStar P q lam τ η l with hS
    have hpos : 0 < S - r := by linarith
    have ha : 0 < (S - s) / (S - r) := div_pos (by linarith) hpos
    have hb : 0 ≤ (s - r) / (S - r) := div_nonneg (by linarith) hpos.le
    have hab : (S - s) / (S - r) + (s - r) / (S - r) = 1 := by field_simp; ring
    have hc := (h.logconcave l).2 (mem_univ r) (mem_univ S) ha.le hb hab
    simp only [smul_eq_mul] at hc
    have e1 : (S - s) / (S - r) * r + (s - r) / (S - r) * S = s := by field_simp; ring
    rw [e1, h0, hs] at hc
    have h6 := mul_lt_mul_of_pos_left (Real.log_lt_log hq hr1) ha
    have h7 : (S - s) / (S - r) * Real.log (P * q l) + (s - r) / (S - r) * Real.log (P * q l)
        = Real.log (P * q l) := by rw [← add_mul, hab, one_mul]
    linarith
  · exact h2
  · exfalso
    have h3 : tail η l s < tail η l (sStar P q lam τ η l) := by
      rw [h.exponential l s (h1.trans h2.le), h.exponential l _ h1]
      refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) ht
      nlinarith
    rw [h0, hs] at h3
    exact lt_irrefl _ h3

end classF

/-! ### Laws with the hard tails -/

/-- The uniform law on `(0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma unif_Iio {c : ℝ} (hc : 0 ≤ c) : unif.real (Iio c) = min 1 c := by
  unfold unif
  rw [measureReal_restrict_apply measurableSet_Iio, measureReal_def]
  rcases le_total c 1 with h | h
  · have : Iio c ∩ Ioc (0 : ℝ) 1 = Ioo 0 c := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, b.le.trans h⟩
    rw [this, Real.volume_Ioo, min_eq_right h, ENNReal.toReal_ofReal (by linarith)]; ring
  · have h1 : Ioo (0 : ℝ) 1 ⊆ Iio c ∩ Ioc (0 : ℝ) 1 :=
      fun x hx => ⟨hx.2.trans_le h, hx.1, hx.2.le⟩
    have h2 : volume (Iio c ∩ Ioc (0 : ℝ) 1) = 1 := by
      apply le_antisymm
      · refine (measure_mono inter_subset_right).trans (by simp)
      · refine le_trans (by simp) (measure_mono h1)
    rw [h2, min_eq_left h]; simp

/-- The law above `τ`: `τ` plus an exponential variable with hazard `lam`. -/
noncomputable def aboveLaw (τ lam : ℝ) : Measure ℝ := unif.map (fun v => τ - Real.log v / lam)

/-- The law below `τ`, with tail `min {1, β (e^{θ(τ-s)} - 1)}`. -/
noncomputable def belowLaw (τ lam γ p : ℝ) : Measure ℝ :=
  unif.map (fun v => τ - Real.log (1 + v / bt γ p) / th lam γ p)

/-- The hard law of one error, a mixture that does not depend on `t` except through the weights. -/
noncomputable def hardLaw (τ lam γ p t : ℝ) : Measure ℝ :=
  ENNReal.ofReal t • aboveLaw τ lam + ENNReal.ofReal (1 - t) • belowLaw τ lam γ p

variable {τ lam γ p t : ℝ}

lemma meas_above : Measurable (fun v : ℝ => τ - Real.log v / lam) := by fun_prop
lemma meas_below : Measurable (fun v : ℝ => τ - Real.log (1 + v / bt γ p) / th lam γ p) := by
  fun_prop

instance : IsProbabilityMeasure (aboveLaw τ lam) := by unfold aboveLaw; infer_instance
instance : IsProbabilityMeasure (belowLaw τ lam γ p) := by unfold belowLaw; infer_instance

lemma hardLaw_prob (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsProbabilityMeasure (hardLaw τ lam γ p t) := ⟨by
  simp only [hardLaw, FunLike.coe_add, Pi.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]; simp⟩

lemma unif_pos : ∀ᵐ v ∂unif, 0 < v ∧ v ≤ 1 := by
  unfold unif
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun v hv => hv)

lemma aboveLaw_Ioi (hl : 0 < lam) (s : ℝ) :
    (aboveLaw τ lam).real (Ioi s) = min 1 (Real.exp (-lam * (s - τ))) := by
  unfold aboveLaw
  rw [map_measureReal_apply meas_above measurableSet_Ioi, ← unif_Iio (Real.exp_pos _).le]
  refine measureReal_congr ?_
  filter_upwards [unif_pos] with v hv
  change s < τ - Real.log v / lam ↔ v < Real.exp (-lam * (s - τ))
  rw [← Real.log_lt_iff_lt_exp hv.1, lt_sub_comm, div_lt_iff₀ hl]
  constructor <;> intro h <;> linarith

/-- No mass at or below `τ`. -/
lemma aboveLaw_Iic (hl : 0 < lam) : aboveLaw τ lam (Iic τ) = 0 := by
  have h1 : (aboveLaw τ lam).real (Ioi τ) = 1 := by rw [aboveLaw_Ioi hl]; simp
  have h2 : (aboveLaw τ lam).real (Ioi τ)ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub measurableSet_Ioi, h1]; simp
  rw [compl_Ioi] at h2
  exact (measureReal_eq_zero_iff).1 h2

lemma belowLaw_Ioi (h : Ok γ p) (hl : 0 < lam) (s : ℝ) :
    (belowLaw τ lam γ p).real (Ioi s) = if τ ≤ s then 0 else lowTail τ lam γ p s := by
  have hβ := h.bt_pos
  have hθ := h.th_pos hl
  unfold belowLaw
  rw [map_measureReal_apply meas_below measurableSet_Ioi]
  have key : ∀ v : ℝ, 0 < v →
      (s < τ - Real.log (1 + v / bt γ p) / th lam γ p ↔
        v < bt γ p * (Real.exp (th lam γ p * (τ - s)) - 1)) := by
    intro v hv
    have h1 : 0 < 1 + v / bt γ p := by positivity
    rw [lt_sub_comm, div_lt_iff₀ hθ, mul_comm, Real.log_lt_iff_lt_exp h1, ← lt_sub_iff_add_lt',
      div_lt_iff₀ hβ, mul_comm (bt γ p)]
  split_ifs with hs
  · have e : (0 : ℝ) = unif.real ∅ := by simp
    rw [e]
    refine measureReal_congr ?_
    filter_upwards [unif_pos] with v hv
    refine iff_of_false (fun hc => ?_) (by simp)
    have h1 := (key v hv.1).1 hc
    have h2 : Real.exp (th lam γ p * (τ - s)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le (by linarith))
    nlinarith [hv.1]
  · push Not at hs
    unfold lowTail
    rw [← unif_Iio (mul_nonneg hβ.le (sub_nonneg.2 (Real.one_le_exp
      (mul_nonneg hθ.le (sub_nonneg.2 hs.le)))))]
    refine measureReal_congr ?_
    filter_upwards [unif_pos] with v hv
    exact key v hv.1

/-- No mass above `τ`. -/
lemma belowLaw_Ioi_tau (h : Ok γ p) (hl : 0 < lam) : belowLaw τ lam γ p (Ioi τ) = 0 := by
  have h1 : (belowLaw τ lam γ p).real (Ioi τ) = 0 := by rw [belowLaw_Ioi h hl]; simp
  exact (measureReal_eq_zero_iff).1 h1

/-- **Step 1: the hard law has the tail `T_l` printed in the paper.** -/
theorem hardLaw_Ioi (h : Ok γ p) (hl : 0 < lam) (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    (hardLaw τ lam γ p t).real (Ioi s) = hardTail τ lam γ p t s := by
  have e : (hardLaw τ lam γ p t).real (Ioi s)
      = t * (aboveLaw τ lam).real (Ioi s) + (1 - t) * (belowLaw τ lam γ p).real (Ioi s) := by
    simp only [measureReal_def, hardLaw, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
      smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]
  rw [e, aboveLaw_Ioi hl, belowLaw_Ioi h hl]
  unfold hardTail
  split_ifs with hs
  · rw [min_eq_right (Real.exp_le_one_iff.2 (by nlinarith))]; ring
  · push Not at hs
    rw [min_eq_left (Real.one_le_exp (by nlinarith))]; ring

/-! ### The law of the error vector -/

section vector
variable {ι : Type*} [Fintype ι] {P γ : ℝ} {q : ι → ℝ}

/-- The hard law of the error vector for the parameter `t`. -/
noncomputable def hardVec (τ lam γ P : ℝ) (q t : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun l => hardLaw τ lam γ (P * q l) (t l)

/-- The box `∏ [t⁻_l, t⁺_l]`. -/
def Box (γ P : ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {t | ∀ l, t l ∈ Icc (tm γ (P * q l)) (tp γ (P * q l))}

omit [Fintype ι] in
lemma Box.mem01 (hok : ∀ l, Ok γ (P * q l)) {t : ι → ℝ} (ht : t ∈ Box γ P q) (l : ι) :
    0 < t l ∧ t l ≤ 1 / 2 := ⟨(hok l).tm_pos.trans_le (ht l).1, (ht l).2.trans (hok l).htp⟩

lemma hardVec_tail (hok : ∀ l, Ok γ (P * q l)) (hl : 0 < lam) {t : ι → ℝ} (ht : t ∈ Box γ P q)
    (l : ι) (s : ℝ) : tail (hardVec τ lam γ P q t) l s = hardTail τ lam γ (P * q l) (t l) s := by
  have hp : ∀ k, IsProbabilityMeasure (hardLaw τ lam γ (P * q k) (t k)) := fun k =>
    hardLaw_prob (Box.mem01 hok ht k).1.le (by linarith [(Box.mem01 hok ht k).2])
  rw [← hardLaw_Ioi (hok l) hl (Box.mem01 hok ht l).1.le (by linarith [(Box.mem01 hok ht l).2])]
  have h1 := (measurePreserving_eval (fun k => hardLaw τ lam γ (P * q k) (t k)) l)
  unfold tail hardVec
  rw [← h1.map_eq, map_measureReal_apply h1.measurable measurableSet_Ioi]
  rfl

/-- **Step 1: every hard law belongs to `𝓕`.** -/
theorem hardVec_classF (hok : ∀ l, Ok γ (P * q l)) (hl : 0 < lam) {t : ι → ℝ}
    (ht : t ∈ Box γ P q) : ClassF P q lam τ (hardVec τ lam γ P q t) := by
  have hp : ∀ k, IsProbabilityMeasure (hardLaw τ lam γ (P * q k) (t k)) := fun k =>
    hardLaw_prob (Box.mem01 hok ht k).1.le (by linarith [(Box.mem01 hok ht k).2])
  refine ⟨by unfold hardVec; infer_instance, ?_, fun l => ?_, fun l s hs => ?_, fun l => ?_⟩
  · exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · simp_rw [hardVec_tail hok hl ht]
    exact hardTail_logconcave (hok l) hl (ht l)
  · rw [hardVec_tail hok hl ht, hardVec_tail hok hl ht, hardTail_tau, hardTail_of_ge hs]
  · rw [hardVec_tail hok hl ht, hardTail_tau]
    exact (hok l).p_lt_tm.le.trans (ht l).1

end vector

end SL.DL

#print axioms SL.DL.hardLaw_Ioi
#print axioms SL.DL.hardVec_classF
#print axioms SL.DL.ClassF.eq_sStar
