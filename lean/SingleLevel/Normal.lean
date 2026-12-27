import SingleLevel.Independent

/-! Independent normal errors satisfy all assumptions of Theorem 2, so for them nothing is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SL

/-- standard normal density -/
noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
/-- standard normal distribution function -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

lemma phi_eq (x : ℝ) : phi x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [phi, gaussianPDFReal]

lemma phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero
lemma phi_int : Integrable phi := integrable_gaussianPDFReal 0 1
lemma phi_cont : Continuous phi := by
  have : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [this]; fun_prop

lemma Phi_eq (x : ℝ) : Phi x = ∫ t in Set.Iic x, phi t := by
  rw [Phi, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg fun t => (phi_pos t).le

lemma Phi_hasDeriv (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h : Phi = fun x => Phi 0 + ∫ t in (0 : ℝ)..x, phi t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic phi_int.integrableOn phi_int.integrableOn, Phi_eq,
      Phi_eq]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (phi_cont.intervalIntegrable _ _)
    (phi_cont.stronglyMeasurableAtFilter _ _) phi_cont.continuousAt).const_add _

lemma Phi_pos (x : ℝ) : 0 < Phi x := by
  rw [Phi_eq]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (phi_pos t).le)
    phi_int.integrableOn).2 ?_
  have : Function.support phi = Set.univ := Set.eq_univ_of_forall fun t => (phi_pos t).ne'
  rw [this, Set.univ_inter]; simp

lemma phi_hasDeriv (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [this]
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1; norm_num; ring
  have := (h1.exp).const_mul (√(2 * Real.pi))⁻¹
  convert this using 1; ring

lemma phi_tendsto : Tendsto phi atBot (𝓝 0) := by
  have : phi = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext phi_eq
  rw [this, show (0 : ℝ) = (√(2 * Real.pi))⁻¹ * 0 by ring]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have h : Tendsto (fun x : ℝ => x ^ 2) atBot atTop := by
    refine ((tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_abs_atBot_atTop).congr fun x => ?_
    simp
  have h2 := (h.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
  have h3 := tendsto_neg_atTop_atBot.comp h2
  refine h3.congr fun x => ?_
  simp only [Function.comp]; ring

/-- Mills' inequality `x Φ(x) + φ(x) ≥ 0`. -/
lemma mills (x : ℝ) : 0 ≤ x * Phi x + phi x := by
  rcases le_or_gt 0 x with hx | hx
  · exact add_nonneg (mul_nonneg hx (Phi_pos x).le) (phi_pos x).le
  · have hi : IntegrableOn (fun t => -t * phi t) (Set.Iic x) :=
      Integrable.integrableOn <| by
        refine ((integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
          (-(√(2 * Real.pi))⁻¹)).congr (ae_of_all _ fun t => ?_)
        simp only [phi_eq]
        rw [show -t ^ 2 / 2 = -(1 / 2) * t ^ 2 by ring]; ring
    have h1 : ∫ t in Set.Iic x, -t * phi t = phi x := by
      have := integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => phi_hasDeriv t) hi phi_tendsto
      simpa using this
    have h2 : ∫ t in Set.Iic x, -x * phi t ≤ ∫ t in Set.Iic x, -t * phi t :=
      setIntegral_mono_on (phi_int.integrableOn.const_mul _) hi measurableSet_Iic fun t ht =>
        mul_le_mul_of_nonneg_right (by have : t ≤ x := ht; linarith) (phi_pos t).le
    rw [integral_const_mul, ← Phi_eq, h1] at h2
    linarith

/-- The normal distribution function is log-concave. -/
lemma Phi_logConcave : ConcaveOn ℝ Set.univ fun x => Real.log (Phi x) := by
  have hd : ∀ x, HasDerivAt (fun x => Real.log (Phi x)) (phi x / Phi x) x := fun x =>
    (Phi_hasDeriv x).log (Phi_pos x).ne'
  have hderiv : deriv (fun x => Real.log (Phi x)) = fun x => phi x / Phi x :=
    funext fun x => (hd x).deriv
  have hd2 : ∀ x, HasDerivAt (fun x => phi x / Phi x)
      ((-x * phi x * Phi x - phi x * phi x) / Phi x ^ 2) x := fun x =>
    (phi_hasDeriv x).fun_div (Phi_hasDeriv x) (Phi_pos x).ne'
  refine Antitone.concaveOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
  rw [hderiv]
  refine antitone_of_deriv_nonpos (fun x => (hd2 x).differentiableAt) fun x => ?_
  rw [(hd2 x).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  nlinarith [mul_nonneg (phi_pos x).le (mills x)]

variable {L : Type*} [Fintype L]

/-- The law of independent standard normal errors. -/
noncomputable def normalLaw (L : Type*) [Fintype L] : Measure (L → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (normalLaw L) := by unfold normalLaw; infer_instance

theorem niceLaw_normal : NiceLaw (normalLaw L) :=
  niceLaw_pi _ (fun _ => Phi_pos) (fun _ => Phi_logConcave)
    fun _ x => (Phi_hasDeriv x).differentiableAt

theorem strictMono_normal : StrictMono (jointCdf (normalLaw L)) :=
  strictMono_pi _ (fun _ => Phi_pos) fun _ =>
    strictMono_of_deriv_pos fun x => by
      have := (Phi_hasDeriv x).deriv
      change 0 < deriv Phi x
      rw [this]; exact phi_pos x

namespace Prob
variable {n : ℕ} {J : Type*} (P : Prob n J L)
local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2(a) for independent normal errors, nothing assumed about the law.** -/
theorem one_size_suboptimal_normal [Fintype J] {ε : ℝ} (hε : ε < 1)
    (hS : ∃ zS, P.InZ zS ∧ 1 - ε < jointCdf (normalLaw L) (P.slack zS)) (r₀ : ℝ) :
    ∀ᵐ c : V n, ∀ ρ z, P.Calibrated (P.Target (normalLaw L) ε) r₀ c ρ z →
      (P.tightCertain z).ncard + (P.tightLimits ρ z).ncard = n →
      2 ≤ (P.tightLimits ρ z).ncard → P.Beaten (normalLaw L) ε c z :=
  P.one_size_suboptimal niceLaw_normal hε hS r₀

/-- **Theorem 2(a') for independent normal errors, nothing assumed about the law.** -/
theorem one_size_suboptimal_ae_rhs_normal [Fintype J] {ε : ℝ} (hε : ε < 1) (r₀ : ℝ) :
    ∀ᵐ b : L → ℝ, (∃ zS, (P.withB b).InZ zS ∧
        1 - ε < jointCdf (normalLaw L) ((P.withB b).slack zS)) →
      ∀ᵐ c : V n, ∀ ρ z, (P.withB b).Calibrated ((P.withB b).Target (normalLaw L) ε) r₀ c ρ z →
        2 ≤ ((P.withB b).tightLimits ρ z).ncard → (P.withB b).Beaten (normalLaw L) ε c z :=
  P.one_size_suboptimal_ae_rhs niceLaw_normal strictMono_normal hε r₀

end Prob
end SL

#print axioms SL.Prob.one_size_suboptimal_normal
#print axioms SL.Prob.one_size_suboptimal_ae_rhs_normal
