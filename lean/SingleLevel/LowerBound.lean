import Mathlib

/-! First part of the data lower bound (D1, Section 3, Steps 1 and 2): every rule that meets the
target on average over the data gives an estimator of the unknown shape, and its loss is at least a
multiple of the squared error of that estimator. No asymptotics. -/

open MeasureTheory
open scoped InnerProductSpace

namespace SL

/-- `ψ(y) = e^y - 1 - y`, the loss in units of `W`. -/
noncomputable def psi (y : ℝ) : ℝ := Real.exp y - 1 - y

lemma psi_nonneg (y : ℝ) : 0 ≤ psi y := by unfold psi; linarith [Real.add_one_le_exp y]

/-- `ψ(v) ≥ e^{-c} v²/2` for `|v| ≤ c`. -/
lemma psi_ge {v c : ℝ} (hv : |v| ≤ c) : Real.exp (-c) * v ^ 2 / 2 ≤ psi v := by
  -- `f(x) = ψ(x) - e^{-c} x²/2` is convex on `[-c, c]` with `f(0) = f'(0) = 0`
  have hc : 0 ≤ c := (abs_nonneg v).trans hv
  let f : ℝ → ℝ := fun x => psi x - Real.exp (-c) * x ^ 2 / 2
  let f' : ℝ → ℝ := fun x => Real.exp x - 1 - Real.exp (-c) * x
  have hf : ∀ x, HasDerivAt f (f' x) x := fun x => by
    have h1 : HasDerivAt psi (Real.exp x - 1) x := by
      have h := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
      exact h
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-c) * x ^ 2 / 2) (Real.exp (-c) * x) x := by
      have := (((hasDerivAt_id x).pow 2).const_mul (Real.exp (-c))).div_const 2
      refine this.congr_deriv ?_
      simp; ring
    exact h1.sub h2
  have hf' : ∀ x, HasDerivAt f' (Real.exp x - Real.exp (-c)) x := fun x => by
    have := ((Real.hasDerivAt_exp x).sub_const 1).sub ((hasDerivAt_id x).const_mul (Real.exp (-c)))
    refine this.congr_deriv ?_
    simp
  have hmono : MonotoneOn f' (Set.Icc (-c) c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (hf' x).continuousAt.continuousWithinAt)
      (fun x _ => (hf' x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hf' x).deriv, sub_nonneg]
    exact Real.exp_le_exp.2 (interior_subset hx).1
  have hconv : ConvexOn ℝ (Set.Icc (-c) c) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) ?_
    have : deriv f = f' := funext fun x => (hf x).deriv
    rw [this]
    exact hmono.mono interior_subset
  have h0 : (0 : ℝ) ∈ Set.Icc (-c) c := ⟨by linarith, hc⟩
  have hvm : v ∈ Set.Icc (-c) c := abs_le.1 hv
  have hd0 : HasDerivAt f 0 0 := by simpa [f'] using hf 0
  have hf0 : f 0 = 0 := by simp [f, psi]
  have key : 0 ≤ f v := by
    rcases lt_trichotomy v 0 with h | h | h
    · have := hconv.slope_le_of_hasDerivAt hvm h0 h hd0
      rw [slope_def_field, div_le_iff₀ (by linarith), hf0] at this
      linarith
    · rw [h, hf0]
    · have := hconv.le_slope_of_hasDerivAt h0 hvm h hd0
      rw [slope_def_field, le_div_iff₀ (by linarith), hf0] at this
      linarith
  simp only [f] at key
  linarith

/-- `ψ` grows away from zero: replacing the argument by one closer to zero, on the same side,
lowers it. -/
lemma psi_mono_abs {x y : ℝ} (h : (0 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ 0)) : psi x ≤ psi y := by
  have key : 0 ≤ (Real.exp x - 1) * (y - x) := by
    rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact mul_nonneg (by linarith [Real.one_le_exp h0]) (by linarith)
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0]) (by linarith)
  have h2 : Real.exp x * (1 + (y - x)) ≤ Real.exp y := by
    have := Real.add_one_le_exp (y - x)
    calc Real.exp x * (1 + (y - x)) ≤ Real.exp x * Real.exp (y - x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
      _ = Real.exp y := by rw [← Real.exp_add]; ring_nf
  unfold psi
  nlinarith

/-- Clip to `[-y, y]`. -/
noncomputable def clip (y t : ℝ) : ℝ := max (-y) (min y t)

lemma abs_clip_le {y : ℝ} (hy : 0 ≤ y) (t : ℝ) : |clip y t| ≤ y :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Step 1, pointwise.** One limit in one context. `τ` is its risk divided by `ε q`, convex from
the floor `low` on and exponential with level `sstar` from `u` on. Pricing the target turns the cost
of any protection `s` into at least a squared distance to the truth. -/
lemma priced_loss_ge {τ : ℝ → ℝ} {low u κ m y s : ℝ} (hconv : ConvexOn ℝ (Set.Ici low) τ)
    (hlow : low ≤ u) (hy : 0 ≤ y) (hm : |m| ≤ y) (hκ : y < κ)
    (hexp : ∀ s, u ≤ s → τ s = Real.exp (u + κ + m - s)) (hs : low ≤ s) :
    Real.exp (-(2 * y)) / 2 * (m - clip y (max s u - u - κ)) ^ 2 ≤
      (s - (u + κ + m)) + (τ s - 1) := by
  have hm' := abs_le.1 hm
  set sstar := u + κ + m with hsstar
  have hus : u < sstar := by rw [hsstar]; linarith
  have hstar : τ sstar = 1 := by rw [hexp _ hus.le]; simp
  let l : ℝ → ℝ := fun x => (x - sstar) + (τ x - 1)
  have hl : ∀ x, u ≤ x → l x = psi (sstar - x) := fun x hx => by
    simp only [l, psi, hexp x hx]; ring
  -- below `u` the priced loss is at least its value at `u`
  have hdown : l (max s u) ≤ l s := by
    rcases le_total u s with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      rcases h.eq_or_lt with h | h
      · rw [h]
      have hlc : ConvexOn ℝ (Set.Ici low) l := by
        refine ⟨convex_Ici _, fun a ha b hb p q hp hq hpq => ?_⟩
        have h1 := hconv.2 ha hb hp hq hpq
        simp only [smul_eq_mul, l] at h1 ⊢
        have h2 : sstar + 1 = p * (sstar + 1) + q * (sstar + 1) := by rw [← add_mul, hpq, one_mul]
        linarith
      have hz : l sstar = 0 := by simp only [l, hstar]; ring
      have hu0 : 0 ≤ l u := by rw [hl u le_rfl]; exact psi_nonneg _
      have hsl := hlc.slope_mono_adjacent (Set.mem_Ici.2 hs) (Set.mem_Ici.2 (hlow.trans hus.le)) h hus
      rw [hz, div_le_div_iff₀ (by linarith) (by linarith)] at hsl
      have h3 : 0 < sstar - u := by linarith
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos (sub_pos.2 hcon) h3, mul_nonneg hu0 (sub_pos.2 h).le]
  refine le_trans ?_ hdown
  have hu' : u ≤ max s u := le_max_right _ _
  rw [hl _ hu']
  set t := max s u - u - κ with ht
  have harg : sstar - max s u = m - t := by rw [hsstar, ht]; ring
  rw [harg]
  have hcl := abs_le.1 (abs_clip_le hy t)
  have h1 : psi (m - clip y t) ≤ psi (m - t) := by
    refine psi_mono_abs ?_
    unfold clip
    rcases le_total t y with h | h
    · rw [min_eq_right h]
      rcases le_total (-y) t with h' | h'
      · rw [max_eq_right h']
        rcases le_total 0 (m - t) with h0 | h0
        · exact Or.inl ⟨h0, le_rfl⟩
        · exact Or.inr ⟨le_rfl, h0⟩
      · rw [max_eq_left h']; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [min_eq_left h, max_eq_right (by linarith)]; exact Or.inr ⟨by linarith, by linarith⟩
  refine le_trans ?_ h1
  have h2 := psi_ge (v := m - clip y t) (c := 2 * y) (abs_le.2 ⟨by linarith, by linarith⟩)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

local notation "Θ" => EuclideanSpace ℝ (Fin k)

/-- The estimator that a rule `S` gives: project the clipped rule on the features. It uses `S`, the
threshold and the features, not the unknown `θ`. -/
noncomputable def estimator (Q : Measure Ω) (φ : Ω → Θ) (u κ y : ℝ) (S : Ω → ℝ) : Θ :=
  ∫ ω, clip y (max (S ω) u - u - κ) • φ ω ∂Q

/-- **Step 2, projection.** With orthonormal features the mean squared distance to a linear function
is at least the squared error of the projected coefficients. -/
lemma projection_ge {Q : Measure Ω} [IsProbabilityMeasure Q] {φ : Ω → Θ} {F y : ℝ}
    (hφm : Measurable φ) (hφ : ∀ ω, ‖φ ω‖ ≤ F)
    (horth : ∀ a b : Θ, ∫ ω, ⟪a, φ ω⟫_ℝ * ⟪b, φ ω⟫_ℝ ∂Q = ⟪a, b⟫_ℝ)
    (θ : Θ) {t : Ω → ℝ} (htm : Measurable t) (ht : ∀ ω, |t ω| ≤ y) :
    ‖θ - ∫ ω, t ω • φ ω ∂Q‖ ^ 2 ≤ ∫ ω, (⟪θ, φ ω⟫_ℝ - t ω) ^ 2 ∂Q := by
  set θ' := ∫ ω, t ω • φ ω ∂Q with hθ'
  have bdd : ∀ {f : Ω → ℝ} (C : ℝ), Measurable f → (∀ ω, |f ω| ≤ C) → Integrable f Q :=
    fun C hf h => Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall h)
  have him : ∀ a : Θ, Measurable fun ω => ⟪a, φ ω⟫_ℝ := fun a => measurable_const.inner hφm
  have hib : ∀ (a : Θ) ω, |⟪a, φ ω⟫_ℝ| ≤ ‖a‖ * F := fun a ω =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hφ ω) (norm_nonneg _))
  have mulb : ∀ {f g : Ω → ℝ} {A B : ℝ}, (∀ ω, |f ω| ≤ A) → (∀ ω, |g ω| ≤ B) →
      ∀ ω, |f ω * g ω| ≤ A * B := fun hf hg ω => by
    rw [abs_mul]
    exact mul_le_mul (hf ω) (hg ω) (abs_nonneg _) ((abs_nonneg _).trans (hf ω))
  have htφ : Integrable (fun ω => t ω • φ ω) Q := by
    refine Integrable.of_bound (htm.smul hφm).aestronglyMeasurable (y * F)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ht ω) (hφ ω) (norm_nonneg _) ((abs_nonneg _).trans (ht ω))
  have hcross : ∀ a : Θ, ∫ ω, ⟪a, φ ω⟫_ℝ * t ω ∂Q = ⟪a, θ'⟫_ℝ := fun a => by
    rw [hθ', ← integral_inner htφ a]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [inner_smul_right]; ring)
  have i1 : ∀ a b : Θ, Integrable (fun ω => ⟪a, φ ω⟫_ℝ * ⟪b, φ ω⟫_ℝ) Q := fun a b =>
    bdd _ ((him a).mul (him b)) (mulb (hib a) (hib b))
  have i2 : ∀ a : Θ, Integrable (fun ω => ⟪a, φ ω⟫_ℝ * t ω) Q := fun a =>
    bdd _ ((him a).mul htm) (mulb (hib a) ht)
  have i3 : Integrable (fun ω => t ω * t ω) Q := bdd _ (htm.mul htm) (mulb ht ht)
  have expand : ∀ a : Θ, ∫ ω, (⟪a, φ ω⟫_ℝ - t ω) ^ 2 ∂Q =
      ⟪a, a⟫_ℝ - 2 * ⟪a, θ'⟫_ℝ + ∫ ω, t ω * t ω ∂Q := fun a => by
    have e : (fun ω => (⟪a, φ ω⟫_ℝ - t ω) ^ 2) = fun ω =>
        (⟪a, φ ω⟫_ℝ * ⟪a, φ ω⟫_ℝ - 2 * (⟪a, φ ω⟫_ℝ * t ω)) + t ω * t ω := by
      funext ω; ring
    have i4 : Integrable (fun ω => ⟪a, φ ω⟫_ℝ * ⟪a, φ ω⟫_ℝ - 2 * (⟪a, φ ω⟫_ℝ * t ω)) Q :=
      (i1 a a).sub ((i2 a).const_mul 2)
    rw [e, integral_add i4 i3, integral_sub (i1 a a) ((i2 a).const_mul 2), integral_const_mul,
      horth, hcross]
  have hpos : 0 ≤ ∫ ω, (⟪θ', φ ω⟫_ℝ - t ω) ^ 2 ∂Q := integral_nonneg fun ω => sq_nonneg _
  rw [expand] at hpos
  rw [expand, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm θ θ']
  linarith

/-- **Steps 1 and 2 together.** `Q` is the price share over pairs (context, limit), `R` the law of the
data (and of the randomization of the rule). `τ ω s` is the risk at protection `s` divided by `ε q`.
If a rule `S` meets the target on average over the data, then its expected loss in units of `W` is at
least `e^{-2y}/2` times the mean squared error of `estimator`, as an estimator of `θ`. -/
theorem loss_ge_estimation {𝒟 : Type*} [MeasurableSpace 𝒟] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {R : Measure 𝒟} [IsProbabilityMeasure R] {φ : Ω → Θ} {F y u κ : ℝ} {low : Ω → ℝ}
    {τ : Ω → ℝ → ℝ} {θ : Θ} {S : 𝒟 → Ω → ℝ}
    (hφm : Measurable φ) (hφ : ∀ ω, ‖φ ω‖ ≤ F)
    (horth : ∀ a b : Θ, ∫ ω, ⟪a, φ ω⟫_ℝ * ⟪b, φ ω⟫_ℝ ∂Q = ⟪a, b⟫_ℝ)
    (hy : 0 ≤ y) (hθ : ∀ ω, |⟪θ, φ ω⟫_ℝ| ≤ y) (hκ : y < κ) (hlow : ∀ ω, low ω ≤ u)
    (hconv : ∀ ω, ConvexOn ℝ (Set.Ici (low ω)) (τ ω))
    (hexp : ∀ ω s, u ≤ s → τ ω s = Real.exp (u + κ + ⟪θ, φ ω⟫_ℝ - s))
    (hSm : Measurable (Function.uncurry S)) (hSlow : ∀ D ω, low ω ≤ S D ω)
    (hSint : Integrable (Function.uncurry fun D ω => S D ω - (u + κ + ⟪θ, φ ω⟫_ℝ)) (R.prod Q))
    (hτint : Integrable (Function.uncurry fun D ω => τ ω (S D ω)) (R.prod Q))
    (htarget : ∫ p, τ p.2 (S p.1 p.2) ∂(R.prod Q) ≤ 1) :
    Real.exp (-(2 * y)) / 2 * ∫ D, ‖θ - estimator Q φ u κ y (S D)‖ ^ 2 ∂R ≤
      ∫ p, (S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) ∂(R.prod Q) := by
  have hclipm : Measurable (clip y) := by unfold clip; fun_prop
  let t : 𝒟 → Ω → ℝ := fun D ω => clip y (max (S D ω) u - u - κ)
  have htm : Measurable (Function.uncurry t) :=
    hclipm.comp (((hSm.max measurable_const).sub_const u).sub_const κ)
  have hθm : Measurable fun ω => ⟪θ, φ ω⟫_ℝ := measurable_const.inner hφm
  let sq : 𝒟 × Ω → ℝ := fun p => (⟪θ, φ p.2⟫_ℝ - t p.1 p.2) ^ 2
  have hsqm : Measurable sq := ((hθm.comp measurable_snd).sub htm).pow_const 2
  have hsqb : ∀ p, ‖sq p‖ ≤ (2 * y) ^ 2 := fun p => by
    have h1 := abs_le.1 (hθ p.2)
    have h2 := abs_le.1 (abs_clip_le hy (max (S p.1 p.2) u - u - κ))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by simp only [t]; linarith) (by simp only [t]; linarith)
  have hsqi : Integrable sq (R.prod Q) :=
    Integrable.of_bound hsqm.aestronglyMeasurable _ (Filter.Eventually.of_forall hsqb)
  -- the loss is at least the mean square
  have h1 : Real.exp (-(2 * y)) / 2 * ∫ p, sq p ∂(R.prod Q) ≤
      ∫ p, (S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) ∂(R.prod Q) := by
    have hpt : ∀ p : 𝒟 × Ω, Real.exp (-(2 * y)) / 2 * sq p ≤
        (S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) + (τ p.2 (S p.1 p.2) - 1) := fun p =>
      priced_loss_ge (hconv p.2) (hlow p.2) hy (hθ p.2) hκ (hexp p.2) (hSlow p.1 p.2)
    have hτ1 : Integrable (fun p : 𝒟 × Ω => τ p.2 (S p.1 p.2) - 1) (R.prod Q) :=
      hτint.sub (integrable_const 1)
    have := integral_mono (hsqi.const_mul _) (hSint.add hτ1) hpt
    rw [integral_const_mul] at this
    have e : ∫ p : 𝒟 × Ω, ((S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) + (τ p.2 (S p.1 p.2) - 1))
        ∂(R.prod Q) = ∫ p, (S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) ∂(R.prod Q) +
          (∫ p, τ p.2 (S p.1 p.2) ∂(R.prod Q) - 1) := by
      rw [integral_add (f := fun p : 𝒟 × Ω => S p.1 p.2 - (u + κ + ⟪θ, φ p.2⟫_ℝ)) hSint hτ1,
        integral_sub (f := fun p : 𝒟 × Ω => τ p.2 (S p.1 p.2)) hτint (integrable_const 1)]
      simp
    have e' := this.trans_eq e
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
  -- the mean square is at least the squared error of the projection, for every data set
  rw [integral_prod _ hsqi]
  have hpr : ∀ D, ‖θ - estimator Q φ u κ y (S D)‖ ^ 2 ≤ ∫ ω, sq (D, ω) ∂Q := fun D =>
    projection_ge hφm hφ horth θ (htm.comp measurable_prodMk_left)
      fun ω => abs_clip_le hy _
  by_cases hi : Integrable (fun D => ‖θ - estimator Q φ u κ y (S D)‖ ^ 2) R
  · exact integral_mono hi hsqi.integral_prod_left hpr
  · rw [integral_undef hi]; exact integral_nonneg fun D => integral_nonneg fun ω => sq_nonneg _

end SL

#print axioms SL.loss_ge_estimation
