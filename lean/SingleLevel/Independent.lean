import SingleLevel.Theorem2Main

/-! For independent errors the assumptions on the joint law follow from one-dimensional ones. -/

open MeasureTheory

namespace SL

variable {L : Type*} [Fintype L]

lemma jointCdf_pi (ν : L → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)] (s : L → ℝ) :
    jointCdf (Measure.pi ν) s = ∏ l, (ν l).real (Set.Iic (s l)) := by
  have : {ξ : L → ℝ | ∀ l, ξ l ≤ s l} = Set.univ.pi fun l => Set.Iic (s l) := by
    ext ξ; simp [Pi.le_def]
  rw [jointCdf, this, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Independent errors whose distribution functions are positive, log-concave and differentiable
satisfy `NiceLaw`. -/
theorem niceLaw_pi (ν : L → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)]
    (hpos : ∀ l x, 0 < (ν l).real (Set.Iic x))
    (hlog : ∀ l, ConcaveOn ℝ Set.univ fun x => Real.log ((ν l).real (Set.Iic x)))
    (hdiff : ∀ l, Differentiable ℝ fun x => (ν l).real (Set.Iic x)) : NiceLaw (Measure.pi ν) where
  pos s := by rw [jointCdf_pi]; exact Finset.prod_pos fun l _ => hpos l _
  logConcave := by
    have h : (fun s => Real.log (jointCdf (Measure.pi ν) s)) =
        fun s => ∑ l, Real.log ((ν l).real (Set.Iic (s l))) := by
      funext s
      rw [jointCdf_pi, Real.log_prod fun l _ => (hpos l _).ne']
    rw [h]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => by
      simpa using (hlog l).2 (Set.mem_univ (x l)) (Set.mem_univ (y l)) ha hb hab
  diff := by
    have h : jointCdf (Measure.pi ν) = fun s => ∏ l, (ν l).real (Set.Iic (s l)) :=
      funext (jointCdf_pi ν)
    rw [h]
    intro s
    classical
    have h1 : ∀ l ∈ (Finset.univ : Finset L),
        HasFDerivAt (fun s : L → ℝ => (ν l).real (Set.Iic (s l)))
          (fderiv ℝ (fun s : L → ℝ => (ν l).real (Set.Iic (s l))) s) s := fun l _ =>
      (DifferentiableAt.comp (g := fun x => (ν l).real (Set.Iic x)) s (hdiff l (s l))
        (differentiableAt_apply l s)).hasFDerivAt
    exact (HasFDerivAt.finsetProd h1).differentiableAt

/-- If each distribution function is also strictly increasing, so is the joint one. -/
theorem strictMono_pi (ν : L → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)]
    (hpos : ∀ l x, 0 < (ν l).real (Set.Iic x))
    (hs : ∀ l, StrictMono fun x => (ν l).real (Set.Iic x)) :
    StrictMono (jointCdf (Measure.pi ν)) := by
  intro s t hst
  obtain ⟨hle, l, hl⟩ := Pi.lt_def.1 hst
  rw [jointCdf_pi, jointCdf_pi]
  exact Finset.prod_lt_prod₀ (fun l _ => hpos l _) (fun l _ => (hs l).monotone (hle l))
    ⟨l, Finset.mem_univ l, hs l hl⟩

end SL
