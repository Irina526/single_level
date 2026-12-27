import SingleLevel.Theorem2

/-! Definitions for Section 6 of the paper (data that multiply the decision), fixed once so that all
files use the same ones. Statements about them are proved in `Multiply.lean` and `Generic.lean`.

A problem has certain constraints `⟪d j, z⟫ ≤ δ j` (the polyhedron `Z`) and uncertain constraints
`(ā l + A l u)ᵀ z ≤ b l` with `u = Σ^{1/2} v`, `v` spherical. Only two things of an uncertain
constraint matter: its mean `a l` and the linear map `B l = Σ^{1/2} (A l)ᵀ`, because its spread is
`‖B l z‖` and it fails with probability `T (slack)`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- Everything except the right-hand side `b` and the cost `c`. -/
structure Ell (n m : ℕ) (J L : Type*) where
  d : J → V n
  δ : J → ℝ
  a : L → V n
  B : L → ((V n) →L[ℝ] (V m))

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The polyhedron `Z`. -/
def Z : Set (V n) := {z | Feas P.d P.δ z}

/-- `σ_l(z) = ‖Σ^{1/2} A_lᵀ z‖`. -/
noncomputable def spread (l : L) (z : V n) : ℝ := ‖P.B l z‖

/-- `s_l(z)`, used where the spread is positive. -/
noncomputable def slack (b : L → ℝ) (l : L) (z : V n) : ℝ := (b l - ⟪P.a l, z⟫_ℝ) / P.spread l z

open Classical in
/-- Probability that constraint `l` fails: `T (s_l(z))`, and zero or one without uncertainty. -/
noncomputable def rowRisk (T : ℝ → ℝ) (b : L → ℝ) (l : L) (z : V n) : ℝ :=
  if P.spread l z = 0 then (if ⟪P.a l, z⟫_ℝ ≤ b l then 0 else 1) else T (P.slack b l z)

/-- The total risk `R(z)`. -/
noncomputable def risk [Fintype L] (T : ℝ → ℝ) (b : L → ℝ) (z : V n) : ℝ := ∑ l, P.rowRisk T b l z

/-- Feasible for `RC(s)`. -/
def RCFeas (s b : L → ℝ) (z : V n) : Prop := z ∈ P.Z ∧ ∀ l, ⟪P.a l, z⟫_ℝ + s l * P.spread l z ≤ b l

/-- A solution of `RC(s)`. -/
def RCSol (s b : L → ℝ) (c z : V n) : Prop :=
  P.RCFeas s b z ∧ ∀ z', P.RCFeas s b z' → ⟪c, z⟫_ℝ ≤ ⟪c, z'⟫_ℝ

/-- Constraint `l` is tight at `z` for the size `ρ`. -/
def Tight (ρ : ℝ) (b : L → ℝ) (l : L) (z : V n) : Prop := ⟪P.a l, z⟫_ℝ + ρ * P.spread l z = b l

/-- The normal cone of `Z` at `z`. -/
def normalCone (z : V n) : Set (V n) := {v | ∀ z' ∈ P.Z, ⟪v, z' - z⟫_ℝ ≤ 0}

/-- `z` passes the first-order test (10). -/
def Passes [Fintype L] (T : ℝ → ℝ) (b : L → ℝ) (c z : V n) : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ -c - κ • gradient (P.risk T b) z ∈ P.normalCone z

end Ell

/-- What the paper assumes on the tail of the standardized error in Theorem 19 and Corollary 20. The
two bounds are Chebyshev's inequality for a law with mean zero and variance one. -/
structure NiceTail (T : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 T
  deriv_neg : ∀ x, deriv T x < 0
  nonneg : ∀ x, 0 ≤ T x
  le_one : ∀ x, T x ≤ 1
  cheb : ∀ x, 0 < x → T x ≤ 1 / x ^ 2
  cheb' : ∀ x, x < 0 → 1 - T x ≤ 1 / x ^ 2

end SL
