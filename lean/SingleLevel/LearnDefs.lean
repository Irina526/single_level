import SingleLevel.MultiplyLaw

/-! Common definitions for the working note `research_group/learnmult_theorem/theorem.tex`,
"Learning a protection vector when the data multiply the decision". Used by the files `Learn*.lean`.

Correspondence with the note.
* The data are `u = Σ^{1/2} v` with `v` spherical, as in `Ell.lean`. Only `v ∈ ℝ^m` appears here, its
  law is `S.μ`, and `A_l u` is `(B_l)ᵀ v` with `B_l = Σ^{1/2} A_lᵀ`.
* `s ∈ ℝ^L` is a function `L → ℝ`. The matrix `B` of Assumption 1(iv) is `S.B`, its columns are indexed
  by `Fin d`, and `d = |L| - 1` follows from the fields `span` and `inj` of `Setup.Assumption1`.
* `S.cost` is the optimal value of `RC(s)` as defined in `MultiplyBasics.lean`, and `S.z` is any
  function that solves `RC(s)` for `s` near `s⋆`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Everything that the note fixes in Section 1: the problem `P`, the right-hand sides `b`, the cost
vector `c`, the law `μ` of the spherical `v`, its tail `T`, the vector `s₀ = s⋆`, the solution map `z`,
the multiplier `κ` and the matrix `B` of Assumption 1(iv). -/
structure Setup (n m : ℕ) (J L : Type*) (d : ℕ) where
  P : Ell n m J L
  b : L → ℝ
  c : V n
  μ : Measure (V m)
  T : ℝ → ℝ
  s₀ : L → ℝ
  z : (L → ℝ) → V n
  κ : ℝ
  B : Matrix L (Fin d) ℝ

/-- The matrix of second derivatives of `f` at `s`. -/
noncomputable def hess {L : Type*} [Fintype L] [DecidableEq L] (f : (L → ℝ) → ℝ) (s : L → ℝ) :
    Matrix L L ℝ :=
  Matrix.of fun l k => fderiv ℝ (fderiv ℝ f) s (Pi.single l 1) (Pi.single k 1)

/-- The data `v 0, v 1, …` are independent random vectors with the law `μ`. -/
structure IsSample {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (V m)) (v : ℕ → Ω → V m)
    (Pr : Measure Ω) : Prop where
  law : ∀ i, HasLaw (v i) μ Pr
  indep : iIndepFun v Pr

namespace Setup
variable {n m d : ℕ} {J L : Type*} (S : Setup n m J L d)

/-- `C(s)`, the optimal value of `RC(s)`. -/
noncomputable def cost (s : L → ℝ) : ℝ := (Mult.val S.P s S.b S.c).toReal

/-- `ξ_l(z)` for the data point `v`, that is `(A_l u)ᵀ z / σ_l(z)`. -/
noncomputable def err (l : L) (z : V n) (v : V m) : ℝ := ⟪v, S.P.B l z⟫_ℝ / S.P.spread l z

/-- `p_l = T(s⋆_l)`. -/
noncomputable def p (l : L) : ℝ := S.T (S.s₀ l)

/-- The hazard `λ_l = -T'(s⋆_l) / p_l`. -/
noncomputable def haz (l : L) : ℝ := -deriv S.T (S.s₀ l) / S.p l

open Classical in
/-- `1_l = 1{ξ_l(z⋆) > s⋆_l}`. -/
noncomputable def ind (l : L) (v : V m) : ℝ :=
  if S.s₀ l < S.err l (S.z S.s₀) v then 1 else 0

open Classical in
/-- `T̂_l(s)`, the share of the first `N` data points `x 0, …, x (N-1)` with `ξ_l(z(s)) > s_l`. -/
noncomputable def empTail (x : ℕ → V m) (N : ℕ) (l : L) (s : L → ℝ) : ℝ :=
  (((Finset.range N).filter fun i => s l < S.err l (S.z s) (x i)).card : ℝ) / N

section
variable [Fintype L]

/-- `R(s) = ∑_l T(s_l)`. The target of the note is `P = R(s⋆) = S.R S.s₀`. -/
noncomputable def R (s : L → ℝ) : ℝ := ∑ l, S.T (s l)

/-- `∑_l ω_l max{0, ξ_l(z(s)) - s_l}` for one data point `v`. -/
noncomputable def hinge (w : L → ℝ) (s : L → ℝ) (v : V m) : ℝ :=
  ∑ l, w l * max 0 (S.err l (S.z s) v - s l)

/-- `Ĥ(s)`, the average weighted excess in the first `N` data points. -/
noncomputable def empHinge (w : L → ℝ) (x : ℕ → V m) (N : ℕ) (s : L → ℝ) : ℝ :=
  (∑ i ∈ Finset.range N, S.hinge w s (x i)) / N

variable [DecidableEq L]

/-- `∂_l C(s)`. -/
noncomputable def dcost (s : L → ℝ) (l : L) : ℝ := fderiv ℝ S.cost s (Pi.single l 1)

/-- The price `g_l = ∂_l C(s⋆)`. -/
noncomputable def g (l : L) : ℝ := S.dcost S.s₀ l

/-- `ℋ = C'' + κ diag(T''(s⋆_l))`. -/
noncomputable def H : Matrix L L ℝ :=
  hess S.cost S.s₀ + S.κ • Matrix.diagonal fun l => deriv (deriv S.T) (S.s₀ l)

/-- `𝒜 = C'' + diag(g_l λ_l)`. -/
noncomputable def A : Matrix L L ℝ :=
  hess S.cost S.s₀ + Matrix.diagonal fun l => S.g l * S.haz l

/-- `M_B = Bᵀ M B`. -/
noncomputable def restr (M : Matrix L L ℝ) : Matrix (Fin d) (Fin d) ℝ := S.Bᵀ * M * S.B

/-- `ψ = ∑_l (g_l / p_l) 1_l e_l`. -/
noncomputable def psi (v : V m) (l : L) : ℝ := S.g l / S.p l * S.ind l v

/-- `Γ = E[ψ ψᵀ]`. -/
noncomputable def Gam : Matrix L L ℝ :=
  Matrix.of fun l k => ∫ v, S.psi v l * S.psi v k ∂S.μ

/-- `Y = Dz(s⋆)`. -/
noncomputable def Y : (L → ℝ) →L[ℝ] V n := fderiv ℝ S.z S.s₀

/-- `ψ^tr = ∑_k (g_k / p_k) 1_k (e_k - Yᵀ ∇ξ_k(z⋆))`. The entry `l` of `Yᵀ ∇ξ_k(z⋆)` is the derivative
of `ξ_k` at `z⋆` in the direction `Y e_l`. -/
noncomputable def psiTr (v : V m) (l : L) : ℝ :=
  S.psi v l - ∑ k, S.psi v k *
    fderiv ℝ (fun y => S.err k y v) (S.z S.s₀) (S.Y (Pi.single l 1))

/-- `Γ^tr = E[ψ^tr (ψ^tr)ᵀ]`. -/
noncomputable def GamTr : Matrix L L ℝ :=
  Matrix.of fun l k => ∫ v, S.psiTr v l * S.psiTr v k ∂S.μ

/-- `Γ' = ∑_l (g_l² / p_l) τ_l Yᵀ Ψ_l Y` with `Ψ_l = (A_l Σ A_lᵀ - ∇σ_l ∇σ_lᵀ) / σ_l²` at `z⋆`, where
`A_l Σ A_lᵀ = B_lᵀ B_l`. For normal data `τ_l = 1`. -/
noncomputable def GamExtra (τ : L → ℝ) : Matrix L L ℝ :=
  Matrix.of fun j k => ∑ l, S.g l ^ 2 / S.p l * τ l * ((S.P.spread l (S.z S.s₀) ^ 2)⁻¹ *
    (⟪S.P.B l (S.Y (Pi.single j 1)), S.P.B l (S.Y (Pi.single k 1))⟫_ℝ -
      ⟪gradient (S.P.spread l) (S.z S.s₀), S.Y (Pi.single j 1)⟫_ℝ *
        ⟪gradient (S.P.spread l) (S.z S.s₀), S.Y (Pi.single k 1)⟫_ℝ))

/-- The covariance `𝒜_B⁻¹ M_B 𝒜_B⁻¹` of the limit `X`, with `M = Γ` for the price split and
`M = Γ^tr` for trained sets. -/
noncomputable def covX (M : Matrix L L ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (S.restr S.A)⁻¹ * S.restr M * (S.restr S.A)⁻¹

/-- The limit `½ Xᵀ ℋ_B X` of the loss, as a function of `X`. -/
noncomputable def half (x : V d) : ℝ := 1 / 2 * (x.ofLp ⬝ᵥ S.restr S.H *ᵥ x.ofLp)

end

/-- The law of the data. `v` has a spherical law without mass on hyperplanes, and `T` is the tail of
its projections. This is what the note calls elliptical data with a density. No moments are asked for
here, see `Moments`. -/
structure Law : Prop where
  prob : IsProbabilityMeasure S.μ
  spherical : Mult.Spherical S.μ
  tail : Mult.IsTail S.μ S.T

/-- The rest of what the note says of the data: `u` has mean zero and covariance `Σ`, so `v` has mean
zero and covariance `I`. Only part (b) needs it. -/
structure Moments : Prop where
  memLp : MemLp id 2 S.μ
  mean : ∫ v, v ∂S.μ = 0
  cov : ∀ x y : V m, cov[fun v => ⟪v, x⟫_ℝ, fun v => ⟪v, y⟫_ℝ; S.μ] = ⟪x, y⟫_ℝ

/-- **Assumption 1 of the note.** `sol`, `unique`, `spread_pos`, `smooth_z`, `smooth_cost` are (i),
`smooth_tail`, `deriv_tail` are (ii), `price_pos`, `κ_pos`, `crit` are (iii), and `span`, `inj`,
`posDef_H`, `posDef_A` are (iv). The target `P` is `R(s⋆)`. -/
structure Assumption1 [Fintype L] [DecidableEq L] : Prop where
  sol : ∀ᶠ s in 𝓝 S.s₀, S.P.RCSol s S.b S.c (S.z s)
  unique : ∀ᶠ s in 𝓝 S.s₀, ∀ y, S.P.RCSol s S.b S.c y → y = S.z s
  spread_pos : ∀ᶠ s in 𝓝 S.s₀, ∀ l, 0 < S.P.spread l (S.z s)
  smooth_z : ContDiffAt ℝ 1 S.z S.s₀
  smooth_cost : ContDiffAt ℝ 2 S.cost S.s₀
  smooth_tail : ∀ l, ContDiffAt ℝ 2 S.T (S.s₀ l)
  deriv_tail : ∀ l, deriv S.T (S.s₀ l) < 0
  price_pos : ∀ l, 0 < S.g l
  κ_pos : 0 < S.κ
  /-- `∇C(s⋆) = -κ ∇R(s⋆)`, entry by entry. -/
  crit : ∀ l, S.g l = -S.κ * deriv S.T (S.s₀ l)
  /-- The columns of `B` span `{η | gᵀ η = 0}` … -/
  span : ∀ η : L → ℝ, S.g ⬝ᵥ η = 0 ↔ ∃ x : Fin d → ℝ, η = S.B *ᵥ x
  /-- … and are linearly independent. -/
  inj : Function.Injective S.B.mulVec
  posDef_H : (S.restr S.H).PosDef
  posDef_A : (S.restr S.A).PosDef

/-! The two methods. Both use numbers `w l > 0` (`ω_l` in the note) in place of the hazards, and a fixed
sequence `ρ N → 0`. `x` is a sequence of data points, and method number `N` sees `x 0, …, x (N-1)`. The
target of the total risk is `P = R(s⋆)`. -/

section
variable [Fintype L] [DecidableEq L]

/-- The remainder `r_l = T̂_l(s) - θ ∂_l C(s) / ω_l` of equation (1). -/
noncomputable def resid (w : L → ℝ) (x : ℕ → V m) (N : ℕ) (s : L → ℝ) (θ : ℝ) (l : L) : ℝ :=
  S.empTail x N l s - θ * (S.dcost s l / w l)

/-- **`s` is a price split** for the first `N` points of `x`: `s ∈ 𝒩`, `R(s) = P`, and for some `θ > 0`
`|T̂_l(s) - θ ∂_l C(s) / ω_l| ≤ ρ_N N^{-1/2}` for all `l`. -/
structure IsPriceSplitAt (w : L → ℝ) (ρ : ℕ → ℝ) (𝒩 : Set (L → ℝ)) (x : ℕ → V m) (N : ℕ)
    (s : L → ℝ) : Prop where
  mem : s ∈ 𝒩
  size : S.R s = S.R S.s₀
  eq : ∃ θ > 0, ∀ l, |S.resid w x N s θ l| ≤ ρ N * (√N)⁻¹

omit [DecidableEq L] in
/-- **`s` is a trained set** for the first `N` points of `x`: `s ∈ 𝒩`, `|R(s) - P| ≤ ρ_N / N`, and `s`
minimizes `C` over `{s' ∈ 𝒩 | Ĥ(s') ≤ Ĥ(s)}`. -/
structure IsTrainedAt (w : L → ℝ) (ρ : ℕ → ℝ) (𝒩 : Set (L → ℝ)) (x : ℕ → V m) (N : ℕ)
    (s : L → ℝ) : Prop where
  mem : s ∈ 𝒩
  size : |S.R s - S.R S.s₀| ≤ ρ N / N
  min : ∀ s' ∈ 𝒩, S.empHinge w x N s' ≤ S.empHinge w x N s → S.cost s ≤ S.cost s'

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A choice of price splits**: with probability tending to one `ŝ_N` is a price split for the data
`v 0, …, v (N-1)`. Nothing is said about measurability of `ŝ_N`, and `Pr` of a set that is not measurable
is its outer measure. -/
def IsPriceSplit (w : L → ℝ) (ρ : ℕ → ℝ) (𝒩 : Set (L → ℝ)) (v : ℕ → Ω → V m) (Pr : Measure Ω)
    (ŝ : ℕ → Ω → L → ℝ) : Prop :=
  Tendsto (fun N => Pr {ω | ¬ S.IsPriceSplitAt w ρ 𝒩 (fun i => v i ω) N (ŝ N ω)}) atTop (𝓝 0)

omit [DecidableEq L] in
/-- **A choice of trained sets**: with probability tending to one `ŝ_N` is a trained set for the data
`v 0, …, v (N-1)`. -/
def IsTrained (w : L → ℝ) (ρ : ℕ → ℝ) (𝒩 : Set (L → ℝ)) (v : ℕ → Ω → V m) (Pr : Measure Ω)
    (ŝ : ℕ → Ω → L → ℝ) : Prop :=
  Tendsto (fun N => Pr {ω | ¬ S.IsTrainedAt w ρ 𝒩 (fun i => v i ω) N (ŝ N ω)}) atTop (𝓝 0)

end

end Setup
end Learn
end SL
