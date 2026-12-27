import SingleLevel.JointTurn

/-! The mixed second derivative of the normal distribution function in two limits is the joint density
of the two constraints at their limits times the probability that the others hold given both. -/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace SL.Gauss

local notation "Rn" n => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {L : Type}

/-- The density of two standard normal variables with correlation `K`. -/
noncomputable def dens2 (K x y : ℝ) : ℝ :=
  Real.exp (-(x ^ 2 - 2 * K * x * y + y ^ 2) / (2 * (1 - K ^ 2))) / (2 * Real.pi * √(1 - K ^ 2))

/-- `v` moved within the plane of the unit vectors `a` and `c` so that its inner products with them
become `x` and `y`. For a standard normal `v` this is the law of the data given these two values. -/
noncomputable def pin (a c : Rn m) (x y : ℝ) (v : Rn m) : Rn m :=
  v + (1 - ⟪a, c⟫ ^ 2)⁻¹ • (((x - ⟪a, v⟫) - ⟪a, c⟫ * (y - ⟪c, v⟫)) • a +
    ((y - ⟪c, v⟫) - ⟪a, c⟫ * (x - ⟪a, v⟫)) • c)

/-- `pin` does what it says. -/
lemma pin_inner {a c : Rn m} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (h : 1 - ⟪a, c⟫ ^ 2 ≠ 0) (x y : ℝ)
    (v : Rn m) : ⟪a, pin a c x y v⟫ = x ∧ ⟪c, pin a c x y v⟫ = y := by
  constructor <;>
  · rw [pin, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [real_inner_comm a c, ha, hc]
    field_simp; ring

/-- The probability that all constraints except `l` and `k` hold given that both are at their limits. -/
noncomputable def othersTwo (w : L → Rn m) (t : L → ℝ) (l k : L) : ℝ :=
  (stdGaussian (Rn m)).real
    {v | ∀ j, j ≠ l → j ≠ k → ⟪w j, pin (w l) (w k) (t l) (t k) v⟫ ≤ t j}

/-- `φ_{lk}`, the joint density at the limits times the probability that the others hold. -/
noncomputable def pairDens (w : L → Rn m) (t : L → ℝ) (l k : L) : ℝ :=
  dens2 ⟪w l, w k⟫ (t l) (t k) * othersTwo w t l k

lemma pairDens_nonneg (w : L → Rn m) (t : L → ℝ) (l k : L) : 0 ≤ pairDens w t l k := by
  rw [pairDens, dens2, othersTwo]; positivity

lemma pairDens_symm (w : L → Rn m) (t : L → ℝ) (l k : L) : pairDens w t l k = pairDens w t k l := by
  have h1 : ∀ v, pin (w l) (w k) (t l) (t k) v = pin (w k) (w l) (t k) (t l) v := fun v => by
    rw [pin, pin, real_inner_comm (w l) (w k)]; congr 2; exact add_comm _ _
  have h2 : dens2 ⟪w l, w k⟫ (t l) (t k) = dens2 ⟪w k, w l⟫ (t k) (t l) := by
    rw [dens2, dens2, real_inner_comm (w l) (w k)]; congr 3; ring
  rw [pairDens, pairDens, h2, othersTwo, othersTwo]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, h1]
  exact forall_congr' fun j => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- The other constraints given constraint `l`, as vectors and limits. -/
noncomputable def redW (w : L → Rn m) (l : L) (k : {k // k ≠ l}) : Rn m := w k - ⟪w k, w l⟫ • w l
/-- see `redW` -/
noncomputable def redT (w : L → Rn m) (t : L → ℝ) (l : L) (k : {k // k ≠ l}) : ℝ :=
  t k - t l * ⟪w k, w l⟫

lemma unit_eq {w : L → Rn m} {l : L} (h : ‖w l‖ = 1) : unit w l = w l := by simp [unit, h]

lemma dl_eq {w : L → Rn m} {l : L} (h : ‖w l‖ = 1) (t : L → ℝ) :
    dl w l t = phi (t l) * cdf (redW w l) (redT w t l) := by
  rw [dl, h, div_one, div_one, others_eq, unit_eq h]; rfl

lemma li_red {w : L → Rn m} (hw : LinearIndependent ℝ w) {l : L} (h : ‖w l‖ = 1) :
    LinearIndependent ℝ (redW w l) := by
  have := li_others hw l
  rw [unit_eq h] at this
  exact this

/-- Two of the vectors are not parallel. -/
lemma one_sub_sq_pos {w : L → Rn m} (hw : LinearIndependent ℝ w) (hu : ∀ l, ‖w l‖ = 1) {l k : L}
    (hk : k ≠ l) : 0 < 1 - ⟪w l, w k⟫ ^ 2 ∧ ‖redW w l ⟨k, hk⟩‖ ^ 2 = 1 - ⟪w l, w k⟫ ^ 2 := by
  have h1 : ‖redW w l ⟨k, hk⟩‖ ^ 2 = 1 - ⟪w l, w k⟫ ^ 2 := by
    rw [redW, norm_sub_sq_real, inner_smul_right, norm_smul, hu, hu, Real.norm_eq_abs, mul_one,
      sq_abs, real_inner_comm (w l) (w k)]; ring
  refine ⟨?_, h1⟩
  rw [← h1]
  have := norm_pos_iff.2 ((li_red hw (hu l)).ne_zero ⟨k, hk⟩)
  positivity

/-- The joint density is the density of one times the conditional density of the other. -/
lemma dens_mul {K σ a b : ℝ} (hσ : 0 < σ) (hn : σ ^ 2 = 1 - K ^ 2) :
    phi a * phi ((b - a * K) / σ) / σ = dens2 K a b := by
  have hpos : 0 < 1 - K ^ 2 := by rw [← hn]; positivity
  have hσs : √(1 - K ^ 2) = σ := by rw [← hn, Real.sqrt_sq hσ.le]
  have h2 : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have h3 : Real.exp (-a ^ 2 / 2) * Real.exp (-((b - a * K) / σ) ^ 2 / 2) =
      Real.exp (-(a ^ 2 - 2 * K * a * b + b ^ 2) / (2 * (1 - K ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, hn]
    have := hpos.ne'
    field_simp; ring
  rw [phi_eq, phi_eq, dens2, hσs, ← h3]
  calc _ = ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-a ^ 2 / 2) * Real.exp (-((b - a * K) / σ) ^ 2 / 2)) / σ := by ring
    _ = _ := by rw [h2]; field_simp

/-- One of the other constraints after the values of `l` and `k` are fixed one after the other. -/
lemma pin_iff {a c x v : Rn m} (ha : ‖a‖ = 1) {K σ s r : ℝ} (hK : ⟪a, c⟫ = K) (hσ : 0 < σ)
    (hn : σ ^ 2 = 1 - K ^ 2) (T : ℝ) :
    ⟪x - ⟪x, a⟫ • a, v - ⟪σ⁻¹ • (c - ⟪c, a⟫ • a), v⟫ • σ⁻¹ • (c - ⟪c, a⟫ • a) +
      ((r - s * ⟪c, a⟫) / σ) • σ⁻¹ • (c - ⟪c, a⟫ • a)⟫ ≤ T - s * ⟪x, a⟫ ↔ ⟪x, pin a c s r v⟫ ≤ T := by
  have hca : ⟪c, a⟫ = K := by rw [real_inner_comm, hK]
  have hpos : (1 : ℝ) - K ^ 2 ≠ 0 := by rw [← hn]; positivity
  have h1 : ∀ y : Rn m, ⟪c - ⟪c, a⟫ • a, y⟫ = ⟪c, y⟫ - K * ⟪a, y⟫ := fun y => by
    rw [inner_sub_left, inner_smul_left, hca]; simp
  have h2 : ∀ y : Rn m, ⟪x - ⟪x, a⟫ • a, y⟫ = ⟪x, y⟫ - ⟪x, a⟫ * ⟪a, y⟫ := fun y => by
    rw [inner_sub_left, inner_smul_left]; simp
  have h3 : ⟪x - ⟪x, a⟫ • a, c - ⟪c, a⟫ • a⟫ = ⟪x, c⟫ - K * ⟪x, a⟫ := by
    rw [h2, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right, hK, hca,
      real_inner_self_eq_norm_sq, ha]; ring
  have h4 : ⟪x - ⟪x, a⟫ • a, v - ⟪σ⁻¹ • (c - ⟪c, a⟫ • a), v⟫ • σ⁻¹ • (c - ⟪c, a⟫ • a) +
      ((r - s * ⟪c, a⟫) / σ) • σ⁻¹ • (c - ⟪c, a⟫ • a)⟫ =
      ⟪x, v⟫ - ⟪x, a⟫ * ⟪a, v⟫ + ((r - s * K) - (⟪c, v⟫ - K * ⟪a, v⟫)) / (1 - K ^ 2) *
        (⟪x, c⟫ - K * ⟪x, a⟫) := by
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_smul_right, h3, h2 v, inner_smul_left, h1 v, hca, ← hn]
    simp only [conj_trivial]
    have := hσ.ne'
    field_simp; ring
  have h5 : ⟪x, pin a c s r v⟫ = ⟪x, v⟫ + (1 - K ^ 2)⁻¹ * (((s - ⟪a, v⟫) - K * (r - ⟪c, v⟫)) * ⟪x, a⟫ +
      ((r - ⟪c, v⟫) - K * (s - ⟪a, v⟫)) * ⟪x, c⟫) := by
    rw [pin, hK, inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
      inner_smul_right]
  rw [h4, h5, ← sub_nonneg, ← sub_nonneg (b := _ + _)]
  refine iff_of_eq (congrArg _ ?_)
  field_simp; ring

lemma others_red {w : L → Rn m} {l k : L} (hl : ‖w l‖ = 1) (t : L → ℝ) (hk : k ≠ l)
    (hσ : 0 < ‖redW w l ⟨k, hk⟩‖) (hn : ‖redW w l ⟨k, hk⟩‖ ^ 2 = 1 - ⟪w l, w k⟫ ^ 2) :
    others (redW w l) (redT w t l) ⟨k, hk⟩ (redT w t l ⟨k, hk⟩ / ‖redW w l ⟨k, hk⟩‖) =
      othersTwo w t l k := by
  have h : ∀ (v : Rn m) (j : L) (hj : j ≠ l),
      ⟪redW w l ⟨j, hj⟩, v - ⟪unit (redW w l) ⟨k, hk⟩, v⟫ • unit (redW w l) ⟨k, hk⟩ +
        (redT w t l ⟨k, hk⟩ / ‖redW w l ⟨k, hk⟩‖) • unit (redW w l) ⟨k, hk⟩⟫ ≤ redT w t l ⟨j, hj⟩ ↔
      ⟪w j, pin (w l) (w k) (t l) (t k) v⟫ ≤ t j := by
    intro v j hj
    have h1 := pin_iff (x := w j) (v := v) (s := t l) (r := t k) hl rfl hσ hn (t j)
    exact h1
  rw [others, othersTwo]
  congr 1
  ext v
  constructor
  · intro hv j hj hjk
    exact (h v j hj).1 (hv ⟨j, hj⟩ fun h0 => hjk (congrArg Subtype.val h0))
  · intro hv j hjk
    exact (h v j j.2).2 (hv j j.2 fun h0 => hjk (Subtype.ext h0))

/-- **The mixed second derivative.** -/
lemma phi_mul_dl {w : L → Rn m} (hw : LinearIndependent ℝ w) (hu : ∀ l, ‖w l‖ = 1) (t : L → ℝ)
    {l k : L} (hk : k ≠ l) :
    phi (t l) * dl (redW w l) ⟨k, hk⟩ (redT w t l) = pairDens w t l k := by
  obtain ⟨hpos, hn⟩ := one_sub_sq_pos hw hu hk
  have hσ0 : 0 < ‖redW w l ⟨k, hk⟩‖ := by
    rw [← hn] at hpos
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at hpos; simp at hpos
  have ho := others_red (hu l) t hk hσ0 hn
  have hd := dens_mul (a := t l) (b := t k) hσ0 hn
  have hT : redT w t l ⟨k, hk⟩ = t k - t l * ⟪w l, w k⟫ := by rw [redT, real_inner_comm]
  rw [dl, ho, pairDens, ← hd, hT]
  ring

/-- The derivative of the distribution function along a direction of limits. -/
lemma hasDerivAt_cdf_dir [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (t c : L → ℝ) : HasDerivAt (fun α : ℝ => cdf w fun k => t k + α * c k) (∑ k, c k * dl w k t) 0 := by
  have hF : DifferentiableAt ℝ (cdf w) t := by
    have h1 := (contDiffAt_cdf hw t 1).differentiableAt (by norm_num)
    exact DifferentiableAt.comp t (g := fun p : (L → Rn m) × (L → ℝ) => cdf p.1 p.2)
      (f := fun t => (w, t)) h1 (by fun_prop)
  have hk : ∀ k, fderiv ℝ (cdf w) t (Pi.single k 1) = dl w k t := by
    intro k
    have h1 : HasFDerivAt (cdf w) (fderiv ℝ (cdf w) t) (Function.update t k (t k)) := by
      rw [Function.update_eq_self]; exact hF.hasFDerivAt
    exact (h1.comp_hasDerivAt (t k) (hasDerivAt_update t k (t k))).unique (hasDerivAt_cdf hw t k)
  have hc : HasDerivAt (fun α : ℝ => fun k => t k + α * c k) c 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c k)).const_add (t k)
  have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have h2 : fderiv ℝ (cdf w) t c = ∑ k, c k * dl w k t := by
    have h3 : c = ∑ k, c k • (Pi.single k 1 : L → ℝ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hk]
  rwa [h2] at h1

/-- **Plackett's identity with the density.** Unit vectors, and a direction `δ` that keeps `w_l` a unit
vector to first order. The rate is `∑_{k ≠ l} ⟪w_k, δ⟫ φ_{lk}`. -/
theorem plackett_pair [Fintype L] [DecidableEq L] {w : L → Rn m} (hw : LinearIndependent ℝ w)
    (hu : ∀ l, ‖w l‖ = 1) (t : L → ℝ) (l : L) {δ : Rn m} (hδ : ⟪w l, δ⟫ = 0) :
    HasDerivAt (fun h : ℝ => cdf (Function.update w l (w l + h • δ)) t)
      (∑ k ∈ Finset.univ.erase l, ⟪w k, δ⟫ * pairDens w t l k) 0 := by
  obtain ⟨D, h1, h2⟩ := plackett hw t l δ
  have h3 : (fun α : ℝ => dl w l fun k => t k + α * ⟪w k, δ⟫) = fun α : ℝ =>
      phi (t l) * cdf (redW w l) fun k => redT w t l k + α * ⟪w k, δ⟫ := by
    funext α
    rw [dl_eq (hu l)]
    simp only [hδ, mul_zero, add_zero]
    congr 2
    funext k
    simp only [redT, hδ, mul_zero, add_zero]
    ring
  rw [h3] at h2
  have h4 := (hasDerivAt_cdf_dir (li_red hw (hu l)) (redT w t l) fun k => ⟪w k, δ⟫).const_mul
    (phi (t l))
  have h5 := h2.unique h4
  have h6 : phi (t l) * ∑ k : {k // k ≠ l}, ⟪w k, δ⟫ * dl (redW w l) k (redT w t l) =
      ∑ k ∈ Finset.univ.erase l, ⟪w k, δ⟫ * pairDens w t l k := by
    rw [Finset.mul_sum, Finset.sum_subtype (Finset.univ.erase l) (p := fun k => k ≠ l) (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← phi_mul_dl hw hu t k.2]; ring
  rw [← h6, ← h5]; exact h1

end SL.Gauss

#print axioms SL.Gauss.plackett_pair
