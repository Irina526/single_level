import Mathlib

/-! The deterministic comparison of part (b) of the note. All functions are increments from `s⋆`.

`Ct δ = C(s⋆ + δ) - C(s⋆)`, `Ht δ = H(s⋆ + δ) - H(s⋆)`, `D δ` is the increment of `Ĥ - H`, and
`Ht + D` is the increment of `Ĥ`. The vector `b` minimizes the quadratic `½ A(w, w) + κ ζ(w)` on the
kernel of `g`. The theorem `Cfg.compare` says that a vector `δ` that is no more expensive than any
vector on a level set of `Ĥ`, and whose component along `g` is of second order, is within `θ r₀` of `b`,
where `r₀` is the scale `M N^{-1/2}`. It gives the rate and the expansion at the same time. -/

open Filter Topology Set

namespace SL.Train

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed quantities. `u` is a direction with `g u = 1`, and `A` is positive definite on `ker g`. -/
structure Cfg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E →L[ℝ] ℝ
  u : E
  κ : ℝ
  A : E →L[ℝ] E →L[ℝ] ℝ
  c : ℝ
  gu : g u = 1
  κ_pos : 0 < κ
  symm : ∀ x y, A x y = A y x
  c_pos : 0 < c
  pos : ∀ w, g w = 0 → c * ‖w‖ ^ 2 ≤ A w w

/-- The approximations that hold in the ball `‖δ‖ ≤ ρ`. -/
structure Near (G : Cfg E) (Ct Ht D : E → ℝ) (ζ : E →L[ℝ] ℝ) (K ω η r₀ ρ : ℝ) : Prop where
  q : ∀ δ, ‖δ‖ ≤ ρ → |Ct δ + G.κ * Ht δ - 1 / 2 * G.A δ δ| ≤ ω * ‖δ‖ ^ 2
  l : ∀ δ, ‖δ‖ ≤ ρ → |Ht δ + G.g δ / G.κ| ≤ K * ‖δ‖ ^ 2
  d : ∀ δ, ‖δ‖ ≤ ρ → |D δ - ζ δ| ≤ η * max ‖δ‖ r₀ ^ 2
  cont : ContinuousOn (fun δ => Ht δ + D δ) (Metric.closedBall 0 ρ)

namespace Cfg
variable (G : Cfg E)

/-- The quadratic `½ A(δ, δ) + κ ζ(δ)`. -/
noncomputable def Phi (ζ : E →L[ℝ] ℝ) (δ : E) : ℝ := 1 / 2 * G.A δ δ + G.κ * ζ δ

/-- `b` minimizes `Phi` on `ker g`. -/
def IsMin (ζ : E →L[ℝ] ℝ) (b : E) : Prop := G.g b = 0 ∧ ∀ w, G.g w = 0 → G.A b w + G.κ * ζ w = 0

lemma A_le (x y : E) : |G.A x y| ≤ ‖G.A‖ * ‖x‖ * ‖y‖ := by
  simpa [Real.norm_eq_abs] using G.A.le_opNorm₂ x y

/-- Size of the terms that come from the component along `u`. -/
noncomputable def ee (T : ℝ) : ℝ := T * ‖G.u‖ * (3 * ‖G.A‖ + G.κ) + T ^ 2 * ‖G.A‖ * ‖G.u‖ ^ 2

lemma ee_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ G.ee T := by
  have := G.κ_pos; unfold ee; positivity

variable {G}

lemma phi_expand {ζ : E →L[ℝ] ℝ} {b w : E} {t T r ρ : ℝ} (hb : G.IsMin ζ b) (hw : G.g w = 0)
    (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : ρ ≤ 1) (hT : 0 ≤ T) (ht : |t| ≤ T * r ^ 2) (hbr : ‖b‖ ≤ r)
    (hζ : ‖ζ‖ ≤ r) (hwr : ‖w‖ ≤ 2 * r) :
    |G.Phi ζ (b + w + t • G.u) - G.Phi ζ b - 1 / 2 * G.A w w| ≤ ρ * G.ee T * r ^ 2 := by
  have hκ := G.κ_pos
  have e : G.Phi ζ (b + w + t • G.u) - G.Phi ζ b - 1 / 2 * G.A w w =
      t * (G.A b G.u + G.κ * ζ G.u + G.A w G.u) + 1 / 2 * t ^ 2 * G.A G.u G.u := by
    have h1 := hb.2 w hw
    simp only [Phi, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
    rw [G.symm w b, G.symm G.u b, G.symm G.u w]
    linear_combination h1
  rw [e]
  have hA := norm_nonneg G.A
  have hu := norm_nonneg G.u
  have h1 : |G.A b G.u| ≤ ‖G.A‖ * r * ‖G.u‖ := (G.A_le _ _).trans (by gcongr)
  have h2 : |G.A w G.u| ≤ ‖G.A‖ * (2 * r) * ‖G.u‖ := (G.A_le _ _).trans (by gcongr)
  have h3 : |G.κ * ζ G.u| ≤ G.κ * (r * ‖G.u‖) := by
    rw [abs_mul, abs_of_pos hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ.le
    exact (ζ.le_opNorm G.u).trans (by gcongr)
  have h4 : |G.A G.u G.u| ≤ ‖G.A‖ * ‖G.u‖ * ‖G.u‖ := G.A_le _ _
  have h5 : |G.A b G.u + G.κ * ζ G.u + G.A w G.u| ≤ ‖G.u‖ * (3 * ‖G.A‖ + G.κ) * r := by
    refine (abs_add_three _ _ _).trans ?_
    linarith
  have ht2 : t ^ 2 ≤ (T * r ^ 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hr1 : r ≤ 1 := hrρ.trans hρ
  have hρ0 : 0 ≤ ρ := hr.trans hrρ
  calc _ ≤ |t| * |G.A b G.u + G.κ * ζ G.u + G.A w G.u| + 1 / 2 * t ^ 2 * |G.A G.u G.u| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul (1 / 2 * t ^ 2), abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / 2 * t ^ 2)]
    _ ≤ T * r ^ 2 * (‖G.u‖ * (3 * ‖G.A‖ + G.κ) * r) +
        1 / 2 * (T * r ^ 2) ^ 2 * (‖G.A‖ * ‖G.u‖ * ‖G.u‖) := by gcongr
    _ = T * ‖G.u‖ * (3 * ‖G.A‖ + G.κ) * r ^ 2 * r +
        1 / 2 * (T ^ 2 * ‖G.A‖ * ‖G.u‖ ^ 2) * r ^ 2 * (r * r) := by ring
    _ ≤ T * ‖G.u‖ * (3 * ‖G.A‖ + G.κ) * r ^ 2 * ρ +
        1 * (T ^ 2 * ‖G.A‖ * ‖G.u‖ ^ 2) * r ^ 2 * (ρ * 1) := by gcongr; norm_num
    _ = _ := by unfold ee; ring

/-- The level set of `Ĥ` contains a point `b + a u` with a small `a`. -/
lemma exists_level {Ct Ht D : E → ℝ} {ζ : E →L[ℝ] ℝ} {K Kc ω η r₀ ρ r cc : ℝ} {b : E}
    (h : Near G Ct Ht D ζ K ω η r₀ ρ) (hK : 0 ≤ K) (hKc : 0 ≤ Kc) (hη : η ≤ 1) (hr0 : 0 < r₀)
    (hr0r : r₀ ≤ r) (hrρ : r ≤ ρ) (hρ : 2 * (G.κ * (K + 2 + Kc)) * ‖G.u‖ * ρ ≤ 1)
    (hgb : G.g b = 0) (hbr : ‖b‖ ≤ r₀ / 2) (hζ : ‖ζ‖ ≤ r₀) (hc : |cc| ≤ Kc * r ^ 2) :
    ∃ a : ℝ, |a| ≤ G.κ * (K + 2 + Kc) * r ^ 2 ∧ ‖b + a • G.u‖ ≤ r ∧
      Ht (b + a • G.u) + D (b + a • G.u) = cc := by
  have hκ := G.κ_pos
  have hr : 0 < r := hr0.trans_le hr0r
  set Λ := G.κ * (K + 2 + Kc) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hu := norm_nonneg G.u
  have hn : ∀ a : ℝ, |a| ≤ Λ * r ^ 2 → ‖b + a • G.u‖ ≤ r := fun a ha => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |a| * ‖G.u‖ ≤ Λ * r ^ 2 * ‖G.u‖ := by gcongr
    have h2 : Λ * r ^ 2 * ‖G.u‖ ≤ r / 2 := by
      have h3 : 2 * Λ * ‖G.u‖ * r ≤ 1 := le_trans (by gcongr) hρ
      nlinarith
    linarith
  have hf : ∀ a : ℝ, |a| ≤ Λ * r ^ 2 →
      |Ht (b + a • G.u) + D (b + a • G.u) + a / G.κ| ≤ (K + 2) * r ^ 2 := fun a ha => by
    have h1 := hn a ha
    have h2 := h.l _ (h1.trans hrρ)
    have h3 := h.d _ (h1.trans hrρ)
    have h4 : G.g (b + a • G.u) = a := by simp [hgb, G.gu]
    rw [h4] at h2
    have h5 : |ζ (b + a • G.u)| ≤ r * r := (ζ.le_opNorm _).trans (by
      have := hζ.trans hr0r; gcongr)
    have h6 : ‖b + a • G.u‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h7 : max ‖b + a • G.u‖ r₀ ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (le_max_of_le_right hr0.le) (max_le h1 hr0r) 2
    have h8 : η * max ‖b + a • G.u‖ r₀ ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (max ‖b + a • G.u‖ r₀)]
    have h9 : K * ‖b + a • G.u‖ ^ 2 ≤ K * r ^ 2 := by gcongr
    rw [abs_le] at h2 h3 h5 ⊢
    constructor <;> nlinarith
  have hb1 : (0 : ℝ) ≤ Λ * r ^ 2 := by positivity
  have hcont : ContinuousOn (fun a : ℝ => Ht (b + a • G.u) + D (b + a • G.u))
      (Icc (-(Λ * r ^ 2)) (Λ * r ^ 2)) := by
    refine h.cont.comp (t := Metric.closedBall 0 ρ) (f := fun a : ℝ => b + a • G.u)
      (by fun_prop) fun a ha => ?_
    simpa using (hn a (abs_le.2 ha)).trans hrρ
  have h1 := hf _ (abs_of_nonneg hb1).le
  have h2 := hf (-(Λ * r ^ 2)) (by rw [abs_neg, abs_of_nonneg hb1])
  have e1 : Λ * r ^ 2 / G.κ = (K + 2 + Kc) * r ^ 2 := by rw [hΛ]; field_simp
  rw [neg_div, e1] at h2
  rw [e1] at h1
  rw [abs_le] at h1 h2 hc
  obtain ⟨a, ha, hav⟩ := intermediate_value_Icc' (by linarith) hcont
    (show cc ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨a, abs_le.2 ha, hn a (abs_le.2 ha), hav⟩

end Cfg
end SL.Train
