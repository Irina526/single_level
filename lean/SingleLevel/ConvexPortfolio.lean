import SingleLevel.ConvexSegment

/-! Proposition `prop:portfolio` (weights that sum to one). The decision is `(z, t) ∈ ℝ^(n+1)` and the
cost constraint `-uᵀz - t ≤ 0` is a constraint of an `Ell` problem, so that the Hessian of `prop:hess`
applies. The returns are `u = ū + Sᵀ v` with a standard normal `v`, so that `Σ = SᵀS`, in the paper
`S = Σ^{1/2}`. -/

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap MeasureTheory ProbabilityTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n : ℕ}

/-- The weights `z` of the decision `(z, t)`. -/
noncomputable def wgt : (V (n + 1)) →L[ℝ] (V n) := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => x i.castSucc
    map_add' := fun x y => by ext i; simp
    map_smul' := fun r x => by ext i; simp }

@[simp] lemma wgt_apply (x : V (n + 1)) (i : Fin n) : wgt x i = x i.castSucc := rfl

/-- The decision `(z, t)`. -/
noncomputable def dec (z : V n) (t : ℝ) : V (n + 1) := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) z t)

@[simp] lemma wgt_dec (z : V n) (t : ℝ) : wgt (dec z t) = z := by ext i; simp [dec]

lemma inner_dec (z : V n) (t : ℝ) (x : V (n + 1)) :
    ⟪dec z t, x⟫_ℝ = ⟪z, wgt x⟫_ℝ + t * x (Fin.last n) := by
  simp [dec, PiLp.inner_apply, Fin.sum_univ_castSucc, mul_comm]

/-- The problem with the single constraint `-uᵀz - t ≤ 0`, mean returns `ū` and `S = Σ^{1/2}`. -/
noncomputable def port (ubar : V n) (S : (V n) →L[ℝ] (V n)) : Ell (n + 1) n Empty Unit where
  d := nofun
  δ := nofun
  a := fun _ => -dec ubar 1
  B := fun _ => -(S.comp wgt)

/-- The sum of the weights, `𝟙ᵀz`. -/
def tot (z : V n) : ℝ := ∑ i, z i

lemma tot_add (z w : V n) : tot (z + w) = tot z + tot w := by simp [tot, Finset.sum_add_distrib]
lemma tot_sub (z w : V n) : tot (z - w) = tot z - tot w := by simp [tot, Finset.sum_sub_distrib]
lemma tot_smul (r : ℝ) (z : V n) : tot (r • z) = r * tot z := by simp [tot, Finset.mul_sum]
lemma tot_cont : Continuous (tot : (V n) → ℝ) := by unfold tot; fun_prop

variable (ubar : V n) (S : (V n) →L[ℝ] (V n))

lemma port_spread (x : V (n + 1)) : (port ubar S).spread () x = ‖S (wgt x)‖ := by
  simp [Ell.spread, port]

lemma port_a (x : V (n + 1)) :
    ⟪(port ubar S).a (), x⟫_ℝ = -(⟪ubar, wgt x⟫_ℝ + x (Fin.last n)) := by
  rw [show (port ubar S).a () = -dec ubar 1 from rfl, inner_neg_left, inner_dec, one_mul]

/-- `rowRisk` of `port` is the probability that the realized cost `-uᵀz` is larger than `t`. -/
theorem port_prob (z : V n) (t : ℝ) : (port ubar S).rowRisk normalTail 0 () (dec z t) =
    (stdGaussian (V n)).real {v | t < -(⟪ubar, z⟫_ℝ + ⟪v, S z⟫_ℝ)} := by
  rw [← prob_fail (port ubar S) isTail_normal 0 () (dec z t), port_a]
  congr 1
  ext v
  have : (dec z t) (Fin.last n) = t := by simp [dec]
  simp only [Set.mem_ofPred_eq, port, neg_apply, comp_apply, wgt_dec, inner_neg_right, Pi.zero_apply,
    this]
  constructor <;> intro h <;> linarith

/-- The variance of the return `uᵀz = ūᵀz + ⟪v, S z⟫` is `‖S z‖²`. -/
theorem port_var (z : V n) :
    Var[fun v => ⟪ubar, z⟫_ℝ + ⟪v, S z⟫_ℝ; stdGaussian (V n)] = ‖S z‖ ^ 2 := by
  rw [variance_const_add (by fun_prop)]
  have h2 : (fun v : V n => ⟪v, S z⟫_ℝ) = innerSL ℝ (S z) := by
    funext v; rw [innerSL_apply_apply, real_inner_comm]
  rw [h2, variance_dual_stdGaussian, innerSL_apply_norm]

/-- `σ²_min`, the smallest variance over the weights that sum to one. -/
def IsMinVar (v : ℝ) : Prop := IsLeast {v | ∃ z : V n, tot z = 1 ∧ ‖S z‖ ^ 2 = v} v

/-- It exists and is positive for a nonsingular `Σ` and `n ≥ 1`. -/
lemma exists_minVar (hn : 0 < n) (hS : Function.Injective S) : ∃ v, 0 < v ∧ IsMinVar S v := by
  let K : Set (V n) := {z | tot z = 1}
  have hK : IsClosed K := isClosed_eq tot_cont continuous_const
  have hKc : Convex ℝ K := fun x hx y hy a b _ _ hab => by
    have hx : tot x = 1 := hx
    have hy : tot y = 1 := hy
    change tot _ = 1
    rw [tot_add, tot_smul, tot_smul, hx, hy]; linarith
  have hemb : IsClosedEmbedding S := LinearMap.isClosedEmbedding_of_injective
    (f := (S : (V n) →ₗ[ℝ] (V n))) (LinearMap.ker_eq_bot.2 hS)
  have hne : (S '' K).Nonempty := ⟨_, EuclideanSpace.single ⟨0, hn⟩ 1, by
    change tot _ = 1
    simp [tot], rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, h1⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (hemb.isClosedMap K hK).isComplete (hKc.linear_image (S : (V n) →ₗ[ℝ] (V n))) 0
  have hz : tot z = 1 := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [tot] at hz
  refine ⟨‖S z‖ ^ 2, ?_, ⟨z, hz, rfl⟩, ?_⟩
  · have : S z ≠ 0 := fun h => hz0 (hS (by rw [h, map_zero]))
    positivity
  · rintro _ ⟨y, hy, rfl⟩
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h2 : (⨅ w : S '' K, ‖(0 : V n) - w‖) ≤ ‖(0 : V n) - S y‖ :=
      ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨S y, y, hy, rfl⟩ : S '' K)
    rw [← h1] at h2
    simpa using h2

variable {S}

/-- The portfolio of smallest variance is uncorrelated with every zero-sum change of the weights. -/
lemma minVar_orth {z₀ : V n} (h0 : tot z₀ = 1) (hmin : IsMinVar S (‖S z₀‖ ^ 2)) {w : V n}
    (hw : tot w = 0) : ⟪S z₀, S w⟫_ℝ = 0 := by
  set c := ⟪S z₀, S w⟫_ℝ with hc
  set N := ‖S w‖ ^ 2 with hN
  have hN0 : 0 < N + 1 := by positivity
  have h1 : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * N := fun t => by
    have h2 := hmin.2 ⟨z₀ + t • w, by rw [tot_add, tot_smul, h0, hw]; ring, rfl⟩
    rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← hc, ← hN] at h2
    linarith
  have h2 := h1 (-c / (N + 1))
  have h3 : 2 * (-c / (N + 1)) * c + (-c / (N + 1)) ^ 2 * N = -(c ^ 2 * (N + 2)) / (N + 1) ^ 2 := by
    field_simp; ring
  rw [h3, neg_div] at h2
  have h4 : 0 ≤ c ^ 2 * (N + 2) / (N + 1) ^ 2 := by positivity
  have h5 : c ^ 2 * (N + 2) / (N + 1) ^ 2 = 0 := le_antisymm (by linarith) h4
  have h6 : N + 2 ≠ 0 := by positivity
  simpa [hN0.ne', h6] using h5

/-- `s a² - 2 μ a + s (N - μ²) ≥ 0` for all real `a` if and only if `(1 + s²) μ² ≤ s² N`. -/
lemma quad_iff {s μ N : ℝ} (hs : 0 < s) :
    (∀ a : ℝ, 0 ≤ s * a ^ 2 - 2 * μ * a + s * (N - μ ^ 2)) ↔ (1 + s ^ 2) * μ ^ 2 ≤ s ^ 2 * N := by
  constructor
  · intro h
    have h1 := mul_nonneg hs.le (h (μ / s))
    have h2 : s * (s * (μ / s) ^ 2 - 2 * μ * (μ / s) + s * (N - μ ^ 2)) =
        s ^ 2 * N - (1 + s ^ 2) * μ ^ 2 := by field_simp; ring
    linarith
  · intro h a
    refine nonneg_of_mul_nonneg_right (a := s) ?_ hs
    nlinarith [sq_nonneg (s * a - μ)]

/-- **`prop:portfolio`, the condition.** `Σ` nonsingular, `𝟙ᵀz = 1`, slack `s > 0`. The Hessian of the risk
of the cost constraint is nonnegative in all directions `(w, τ)` with `𝟙ᵀw = 0` if and only if
`σ(z)² ≤ (1 + s²) σ²_min`. -/
theorem portfolio_iff (hS : Function.Injective S) {v : ℝ} (hv : IsMinVar S v) {x : V (n + 1)}
    (hx : tot (wgt x) = 1) (hs : 0 < (port ubar S).slack 0 () x) :
    (∀ w : V (n + 1), tot (wgt w) = 0 → 0 ≤ ⟪hessN (port ubar S) 0 () x w, w⟫_ℝ) ↔
      (port ubar S).spread () x ^ 2 ≤ (1 + (port ubar S).slack 0 () x ^ 2) * v := by
  have hz0 : wgt x ≠ 0 := fun h => by rw [h] at hx; simp [tot] at hx
  have hσ : 0 < (port ubar S).spread () x := by
    rw [port_spread]
    exact norm_pos_iff.2 fun h => hz0 (hS (by rw [h, map_zero]))
  obtain ⟨⟨z₀, h0, rfl⟩, hmin⟩ := id hv
  set s := (port ubar S).slack 0 () x with hsdef
  set σ := (port ubar S).spread () x with hσdef
  have hσ2 : σ ^ 2 = ‖S (wgt x)‖ ^ 2 := by rw [hσdef, port_spread]
  -- `μ` and `‖M w‖²` in terms of the weights
  have hμ : ∀ w : V (n + 1), ⟪gradient ((port ubar S).spread ()) x, w⟫_ℝ =
      ⟪S (wgt x), S (wgt w)⟫_ℝ / σ := fun w => by
    rw [inner_gradient_spread _ hσ]; simp [port, hσdef]
  have hN : ∀ w : V (n + 1), ‖(port ubar S).B () w‖ ^ 2 = ‖S (wgt w)‖ ^ 2 := fun w => by
    simp [port]
  -- first step, `τ` is free
  have key : (∀ w : V (n + 1), tot (wgt w) = 0 → 0 ≤ ⟪hessN (port ubar S) 0 () x w, w⟫_ℝ) ↔
      ∀ w : V n, tot w = 0 →
        (1 + s ^ 2) * (⟪S (wgt x), S w⟫_ℝ / σ) ^ 2 ≤ s ^ 2 * ‖S w‖ ^ 2 := by
    have hp : 0 < phi s / σ ^ 2 := div_pos (phi_pos _) (by positivity)
    constructor
    · intro h w hw
      refine (quad_iff hs).1 fun a => ?_
      -- choose `τ` so that `hᵀ(w, τ) = a`
      have h1 := h (dec w (s * (⟪S (wgt x), S w⟫_ℝ / σ) - ⟪ubar, w⟫_ℝ - a)) (by rw [wgt_dec, hw])
      rw [inner_hessN, inner_atilde, hμ, hN, port_a, wgt_dec, ← hsdef, ← hσdef] at h1
      have h2 := nonneg_of_mul_nonneg_right h1 hp
      have h3 : (dec w (s * (⟪S (wgt x), S w⟫_ℝ / σ) - ⟪ubar, w⟫_ℝ - a)) (Fin.last n) =
        s * (⟪S (wgt x), S w⟫_ℝ / σ) - ⟪ubar, w⟫_ℝ - a := by simp [dec]
      rw [h3] at h2
      convert h2 using 2
      ring
    · intro h w hw
      rw [inner_hessN, hμ, hN, ← hsdef, ← hσdef]
      exact mul_nonneg hp.le ((quad_iff hs).2 (h _ hw) _)
  rw [key]
  -- second step, the largest value of `μ² / ‖M w‖²`
  have hd0 : tot (wgt x - z₀) = 0 := by rw [tot_sub, hx, h0, sub_self]
  have ho := minVar_orth h0 hv hd0
  have hsplit : S (wgt x) = S z₀ + S (wgt x - z₀) := by rw [← map_add, add_sub_cancel]
  have hD : ‖S (wgt x - z₀)‖ ^ 2 = σ ^ 2 - ‖S z₀‖ ^ 2 := by
    rw [hσ2, hsplit, norm_add_sq_real, ho]; ring
  constructor
  · intro h
    have h1 := h _ hd0
    rw [hsplit, inner_add_left, ho, zero_add, real_inner_self_eq_norm_sq, hD, div_pow] at h1
    set D := σ ^ 2 - ‖S z₀‖ ^ 2 with hDdef
    have hD0 : 0 ≤ D := by rw [← hD]; positivity
    rcases hD0.eq_or_lt with h2 | h2
    · nlinarith [sq_nonneg s, sq_nonneg ‖S z₀‖, mul_nonneg (sq_nonneg s) (sq_nonneg ‖S z₀‖)]
    · rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
      have h3 : (1 + s ^ 2) * D ≤ s ^ 2 * σ ^ 2 := by
        refine le_of_mul_le_mul_right ?_ h2
        nlinarith
      nlinarith
  · intro h w hw
    have h1 : ⟪S (wgt x), S w⟫_ℝ = ⟪S (wgt x - z₀), S w⟫_ℝ := by
      nth_rewrite 1 [hsplit]
      rw [inner_add_left, minVar_orth h0 hv hw, zero_add]
    have h2 : ⟪S (wgt x), S w⟫_ℝ ^ 2 ≤ (σ ^ 2 - ‖S z₀‖ ^ 2) * ‖S w‖ ^ 2 := by
      rw [h1, ← hD, ← mul_pow]
      exact sq_le_sq' (abs_le.1 (abs_real_inner_le_norm _ _)).1 (real_inner_le_norm _ _)
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + s ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖S w‖)]

/-- **`prop:portfolio`, convexity.** The risk of the cost constraint is convex on every convex set of
decisions with `𝟙ᵀz = 1` on which the slack is at least `s̄ > 0` and `σ(z)² ≤ (1 + s̄²) σ²_min`. -/
theorem portfolio_convex (hS : Function.Injective S) {v : ℝ} (hv : IsMinVar S v) {sbar : ℝ}
    (hs : 0 < sbar) {C : Set (V (n + 1))} (hC : Convex ℝ C) (h1 : ∀ x ∈ C, tot (wgt x) = 1)
    (h2 : ∀ x ∈ C, sbar ≤ (port ubar S).slack 0 () x)
    (h3 : ∀ x ∈ C, (port ubar S).spread () x ^ 2 ≤ (1 + sbar ^ 2) * v) :
    ConvexOn ℝ C ((port ubar S).rowRisk normalTail 0 ()) := by
  have hv0 : 0 ≤ v := by obtain ⟨⟨z₀, -, rfl⟩, -⟩ := hv; positivity
  refine ⟨hC, fun x hx y hy α β hα hβ hab => ?_⟩
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ C := fun t ht => by
    have := hC hx hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (by ring)
    rwa [show (1 - t) • x + t • y = x + t • (y - x) by module] at this
  have hσ : ∀ x ∈ C, 0 < (port ubar S).spread () x := fun x hx => by
    rw [port_spread]
    refine norm_pos_iff.2 fun h => ?_
    have h4 := h1 x hx
    rw [show wgt x = 0 from hS (by rw [h, map_zero])] at h4
    simp [tot] at h4
  refine convex_segment (H := hessN (port ubar S) 0 ()) (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => ?_) hα hβ hab
  · exact (hess_formula _ _ (hσ _ (hseg t ht))).1.differentiableAt
  · exact (hess_formula _ _ (hσ _ (hseg t ht))).2
  · have hm := hseg t ht
    refine (portfolio_iff ubar hS hv (h1 _ hm) (hs.trans_le (h2 _ hm))).2 ?_ _ ?_
    · have h5 := pow_le_pow_left₀ hs.le (h2 _ hm) 2
      nlinarith [h3 _ hm, mul_le_mul_of_nonneg_right h5 hv0]
    · rw [map_sub, tot_sub, h1 x hx, h1 y hy, sub_self]

end Mult
end SL

#print axioms SL.Mult.port_prob
#print axioms SL.Mult.port_var
#print axioms SL.Mult.exists_minVar
#print axioms SL.Mult.portfolio_iff
#print axioms SL.Mult.portfolio_convex
