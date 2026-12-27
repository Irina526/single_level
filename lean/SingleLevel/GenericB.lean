import SingleLevel.GenericA

/-! Theorem 19(b) (`thm:generic`), uncertain cost.

The problem "minimize `t` subject to `(c + A₀ u)ᵀ z ≤ t` and the constraints of (rows)" is written as an
instance of the same structure `Ell` in dimension `n + 1`, as in the text of the paper. The entry `0` of
a decision `x` is `t`, and `prj x` is `z`. The cost constraint has the name `none`, the constraint `l`
of the original problem has the name `some l`. -/

open scoped InnerProductSpace
open Filter Topology MeasureTheory

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- The decision `(z, t)`. -/
noncomputable def pair {n : ℕ} (z : V n) (t : ℝ) : V (n + 1) := WithLp.toLp 2 (Fin.cons t z)

/-- The part `z` of the decision `(z, t)`. -/
noncomputable def prj (n : ℕ) : (V (n + 1)) →L[ℝ] (V n) := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => x i.succ
    map_add' := fun x y => by ext i; simp
    map_smul' := fun r x => by ext i; simp }

@[simp] lemma prj_apply {n : ℕ} (x : V (n + 1)) (i : Fin n) : prj n x i = x i.succ := rfl

@[simp] lemma prj_pair {n : ℕ} (z : V n) (t : ℝ) : prj n (pair z t) = z := by
  ext i; simp [pair]

@[simp] lemma pair_zero {n : ℕ} (z : V n) (t : ℝ) : pair z t 0 = t := by simp [pair]

lemma inner_pair {n : ℕ} (v : V n) (r : ℝ) (x : V (n + 1)) :
    ⟪pair v r, x⟫_ℝ = ⟪v, prj n x⟫_ℝ + r * x 0 := by
  simp [pair, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

namespace Ell
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- The problem with the uncertain cost `(c + A₀ u)ᵀ z`, where `B₀ = Σ^{1/2} A₀ᵀ`. -/
noncomputable def ext (B₀ : (V n) →L[ℝ] (V m)) (c : V n) : Ell (n + 1) m J (Option L) where
  d := fun j => pair (P.d j) 0
  δ := P.δ
  a := fun o => o.elim (pair c (-1)) fun l => pair (P.a l) 0
  B := fun o => o.elim (B₀.comp (prj n)) fun l => (P.B l).comp (prj n)

/-- The right-hand sides, with zero for the cost constraint `(c + A₀ u)ᵀ z - t ≤ 0`. -/
def extB (b : L → ℝ) : Option L → ℝ := fun o => o.elim 0 b

/-- The cost vector of the extended problem, `⟪costT, (z, t)⟫ = t`. -/
noncomputable def costT (n : ℕ) : V (n + 1) := pair 0 1

lemma inner_costT (x : V (n + 1)) : ⟪costT n, x⟫_ℝ = x 0 := by
  rw [costT, inner_pair]; simp

variable (B₀ : (V n) →L[ℝ] (V m)) (c : V n)

lemma ext_mem_Z {x : V (n + 1)} : x ∈ (P.ext B₀ c).Z ↔ prj n x ∈ P.Z := by
  simp [Z, Feas, ext, inner_pair]

lemma ext_slack_none (b : L → ℝ) (x : V (n + 1)) :
    (P.ext B₀ c).slack (extB b) none x = (x 0 - ⟪c, prj n x⟫_ℝ) / ‖B₀ (prj n x)‖ := by
  simp only [slack, extB, spread, ext, Option.elim, inner_pair]
  congr 1; ring

lemma ext_slack_some (b : L → ℝ) (l : L) (x : V (n + 1)) :
    (P.ext B₀ c).slack (extB b) (some l) x = P.slack b l (prj n x) := by
  simp [slack, extB, spread, ext, inner_pair]

lemma ext_spread_none (x : V (n + 1)) : (P.ext B₀ c).spread none x = ‖B₀ (prj n x)‖ := rfl

lemma ext_spread_some (l : L) (x : V (n + 1)) :
    (P.ext B₀ c).spread (some l) x = P.spread l (prj n x) := rfl

lemma inner_gspread (l : L) (z w : V n) :
    ⟪P.gspread l z, w⟫_ℝ = (P.spread l z)⁻¹ * ⟪P.B l z, P.B l w⟫_ℝ := by
  rw [gspread, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

lemma ext_rowGrad_some (T : ℝ → ℝ) (r : ℝ) (l : L) (x y : V (n + 1)) :
    ⟪(P.ext B₀ c).rowGrad T r (some l) x, y⟫_ℝ = ⟪P.rowGrad T r l (prj n x), prj n y⟫_ℝ := by
  simp only [rowGrad, real_inner_smul_left, inner_add_left, inner_gspread, ext_spread_some]
  simp [ext, inner_pair]

/-- The problem whose only uncertain constraint has the spread `σ₀(z) = ‖B₀ z‖`. -/
def costRow : Ell n m J Unit := ⟨P.d, P.δ, fun _ => 0, fun _ => B₀⟩

lemma ext_rowGrad_none (T : ℝ → ℝ) (r : ℝ) (x y : V (n + 1)) :
    ⟪(P.ext B₀ c).rowGrad T r none x, y⟫_ℝ = -(deriv T r / ‖B₀ (prj n x)‖) *
      (⟪c, prj n y⟫_ℝ - y 0 + r * ⟪(P.costRow B₀).gspread () (prj n x), prj n y⟫_ℝ) := by
  simp only [rowGrad, real_inner_smul_left, inner_add_left, inner_gspread, ext_spread_none]
  simp [ext, inner_pair, costRow, spread]
  ring_nf
  simp

/-- **The core of Theorem 19(b).** The unknowns `t` and `κ` are already eliminated: `t` through the
common slack `s_k`, and `κ = -σ₀ / T'(s_k)` through the entry of the test that belongs to `t`. -/
lemma core_b [Fintype L] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T) (hT' : ∀ x, deriv T x < 0) (ε : ℝ)
    (S : Set J) {A : Finset L} {k : L} (hk : k ∈ A) :
    volume {p : (L → ℝ) × (V n) | ∃ z, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) ∧ 0 < ‖B₀ z‖ ∧
      (∀ i ∈ A, 0 < P.spread i z) ∧ T (P.slack p.1 k z) + P.partRisk A T p.1 z = ε ∧
      p.2 + P.slack p.1 k z • (P.costRow B₀).gspread () z -
        (‖B₀ z‖ / deriv T (P.slack p.1 k z)) • P.partGrad A T (fun i => P.slack p.1 i z) z ∈
        Submodule.span ℝ (P.d '' S)} = 0 := by
  classical
  by_cases hne : ∃ z₁ : V n, ∀ j ∈ S, ⟪P.d j, z₁⟫_ℝ = P.δ j
  swap
  · refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro p ⟨z, hz, _⟩
    exact hne ⟨z, hz⟩
  obtain ⟨z₁, hz₁⟩ := hne
  let β : (L → ℝ) × (V n) → L → ℝ := fun q i =>
    if i ∈ A then ⟪P.a i, q.2⟫_ℝ + q.1 i * P.spread i q.2 else q.1 i
  let γ : (L → ℝ) × (V n) → V n := fun q =>
    (‖B₀ q.2‖ / deriv T (q.1 k)) • P.partGrad A T q.1 q.2 -
      q.1 k • (P.costRow B₀).gspread () q.2
  let G : Set (V n) := {z | 0 < ‖B₀ z‖ ∧ ∀ i ∈ A, 0 < P.spread i z}
  let S₀ : Set (L → ℝ) := {s | T (s k) + ∑ i ∈ A, T (s i) = ε}
  have hanti : StrictAnti T := strictAnti_of_deriv_neg hT'
  have hS : volume S₀ = 0 := by
    have := level_null hT.continuous hanti ε ⟨k, hk⟩ k k T hT.continuous hanti.antitone
    refine Eq.trans (congrArg _ (Set.ext fun s => ?_)) this
    have h : ∀ i, (if i = k then s k else s i) = s i := fun i => by
      split_ifs with h
      · rw [h]
      · rfl
    simp only [S₀, Set.mem_ofPred_eq, h]
  have hβ : ∀ s ∈ S₀, ∀ z ∈ G, DifferentiableAt ℝ β (s, z) := by
    intro s _ z hz
    refine differentiableAt_pi.2 fun i => ?_
    simp only [β]
    by_cases hi : i ∈ A
    · simp only [hi, ite_true]
      have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => P.spread i q.2) (s, z) :=
        P.differentiableAt_spread_comp differentiableAt_snd (hz.2 i hi)
      have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => ⟪P.a i, q.2⟫_ℝ) (s, z) :=
        (differentiableAt_const _).inner ℝ differentiableAt_snd
      have h4 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => q.1 i) (s, z) := by fun_prop
      exact h3.fun_add (h4.fun_mul h2)
    · simp only [hi, ite_false]; fun_prop
  have hγ : ∀ s ∈ S₀, ∀ z ∈ G, DifferentiableAt ℝ γ (s, z) := by
    intro s _ z hz
    have h1 := P.differentiableAt_partGrad (q := (s, z)) (r := fun q : (L → ℝ) × (V n) => q.1)
      hT (A := A) (fun i _ => by fun_prop) differentiableAt_snd hz.2
    have h0 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => q.1 k) (s, z) := by fun_prop
    have h2 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => ‖B₀ q.2‖) (s, z) :=
      (P.costRow B₀).differentiableAt_spread_comp (i := ()) differentiableAt_snd hz.1
    have h3 : DifferentiableAt ℝ (fun q : (L → ℝ) × (V n) => deriv T (q.1 k)) (s, z) :=
      (hT.differentiable_deriv_two _).comp (s, z) h0
    have h4 : DifferentiableAt ℝ
        (fun q : (L → ℝ) × (V n) => (P.costRow B₀).gspread () q.2) (s, z) := by
      have h : DifferentiableAt ℝ ((P.costRow B₀).gspread () ∘ Prod.snd) (s, z) :=
        ((P.costRow B₀).differentiableAt_gspread (l := ()) (z := z) hz.1).comp (s, z)
          differentiableAt_snd
      exact h
    have h5 : DifferentiableAt ℝ
        (fun q : (L → ℝ) × (V n) => ‖B₀ q.2‖ / deriv T (q.1 k)) (s, z) := by
      simp only [div_eq_mul_inv]
      exact h2.fun_mul (h3.fun_inv (hT' _).ne)
    exact (h5.fun_smul h1).fun_sub (h0.fun_smul h4)
  refine measure_mono_null ?_
    (null_core (Submodule.span ℝ (P.d '' S)) z₁ hS G β γ hβ hγ)
  rintro ⟨b, c⟩ ⟨z, hzS, hz0, hzA, hrisk, hmem⟩
  simp only at hrisk hmem
  let s : L → ℝ := fun i => if i ∈ A then P.slack b i z else b i
  have hs : ∀ i ∈ A, s i = P.slack b i z := fun i hi => by simp only [s, hi, ite_true]
  have hgr : P.partGrad A T s z = P.partGrad A T (fun i => P.slack b i z) z :=
    Finset.sum_congr rfl fun i hi => by rw [hs i hi]
  refine ⟨s, ?_, z, ⟨hz0, hzA⟩, P.sub_mem_orth hzS hz₁, ?_, ?_⟩
  · change T (s k) + ∑ i ∈ A, T (s i) = ε
    rw [← hrisk, hs k hk]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [hs i hi])
  · funext i
    by_cases hi : i ∈ A
    · have := (hzA i hi).ne'
      simp only [β, hi, ite_true, hs i hi, slack]
      field_simp; ring
    · simp [β, s, hi]
  · simp only [γ, hgr, hs k hk]
    convert hmem using 1
    abel

lemma ext_partGrad {T : ℝ → ℝ} {b : L → ℝ} {A : Finset L} (x y : V (n + 1)) :
    ⟪(P.ext B₀ c).partGrad (Finset.insertNone A) T
      (fun o => (P.ext B₀ c).slack (extB b) o x) x, y⟫_ℝ =
    ⟪(P.ext B₀ c).rowGrad T ((P.ext B₀ c).slack (extB b) none x) none x, y⟫_ℝ +
      ⟪P.partGrad A T (fun l => P.slack b l (prj n x)) (prj n x), prj n y⟫_ℝ := by
  unfold partGrad
  rw [Finset.sum_insertNone, inner_add_left, sum_inner, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [ext_rowGrad_some, ext_slack_some]

/-- A vector that is orthogonal to the normals is orthogonal to their span. -/
lemma orth_span {S : Set J} {w : V n} (h : ∀ j ∈ S, ⟪P.d j, w⟫_ℝ = 0) :
    ∀ x ∈ Submodule.span ℝ (P.d '' S), ⟪x, w⟫_ℝ = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact h j hj
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]

/-- Eliminating `κ`. If the test vector of the extended problem lies in the span of the normals, the
mean cost satisfies the equation of `core_b`. -/
lemma ext_test {T : ℝ → ℝ} (hT' : ∀ x, deriv T x < 0) {b : L → ℝ} {A : Finset L} {S : Set J}
    {x : V (n + 1)} (h0 : 0 < ‖B₀ (prj n x)‖) {κ : ℝ}
    (h : costT n + κ • (P.ext B₀ c).partGrad (Finset.insertNone A) T
      (fun o => (P.ext B₀ c).slack (extB b) o x) x ∈
      Submodule.span ℝ ((P.ext B₀ c).d '' S)) :
    c + (P.ext B₀ c).slack (extB b) none x • (P.costRow B₀).gspread () (prj n x) -
      (‖B₀ (prj n x)‖ / deriv T ((P.ext B₀ c).slack (extB b) none x)) •
        P.partGrad A T (fun i => P.slack b i (prj n x)) (prj n x) ∈
      Submodule.span ℝ (P.d '' S) := by
  set r := (P.ext B₀ c).slack (extB b) none x with hr
  have hr' := (hT' r).ne
  have key : ∀ y : V (n + 1), (∀ j ∈ S, ⟪P.d j, prj n y⟫_ℝ = 0) →
      y 0 + κ * (-(deriv T r / ‖B₀ (prj n x)‖) * (⟪c, prj n y⟫_ℝ - y 0 +
        r * ⟪(P.costRow B₀).gspread () (prj n x), prj n y⟫_ℝ) +
        ⟪P.partGrad A T (fun l => P.slack b l (prj n x)) (prj n x), prj n y⟫_ℝ) = 0 := by
    intro y hy
    have h1 := (P.ext B₀ c).orth_span (S := S) (w := y) (fun j hj => by
      change ⟪pair (P.d j) 0, y⟫_ℝ = 0
      rw [inner_pair, hy j hj]; simp) _ h
    rwa [inner_add_left, inner_smul_left, inner_costT, ext_partGrad, ← hr, ext_rowGrad_none] at h1
  have hκ := key (costT n) (fun j _ => by simp [costT])
  have hκ' : κ * (deriv T r / ‖B₀ (prj n x)‖) = -1 := by
    simp [costT] at hκ
    linarith
  have hκ2 : κ = -(‖B₀ (prj n x)‖ / deriv T r) := by
    field_simp at hκ' ⊢
    linarith
  refine mem_of_orth fun w hw => ?_
  have h2 := key (pair w 0) (fun j hj => by
    rw [prj_pair]; exact hw _ (Submodule.subset_span ⟨j, hj, rfl⟩))
  rw [prj_pair, pair_zero] at h2
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination h2 + (⟪c, w⟫_ℝ + r * ⟪(P.costRow B₀).gspread () (prj n x), w⟫_ℝ) * hκ' -
    ⟪P.partGrad A T (fun l => P.slack b l (prj n x)) (prj n x), w⟫_ℝ * hκ2

/-- **Core of Theorem 19(b), all sets at once.** `A` is the set of the uncertain constraints that count
next to the cost constraint. The multiplier `κ` may be any real number. -/
lemma ae_core_b [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ (S : Set J) (A : Finset L) (x : V (n + 1)),
      (∀ j ∈ S, ⟪P.d j, prj n x⟫_ℝ = P.δ j) →
      (∀ o ∈ Finset.insertNone A, 0 < (P.ext B₀ p.2).spread o x) →
      (∃ k ∈ A, (P.ext B₀ p.2).slack (extB p.1) none x =
        (P.ext B₀ p.2).slack (extB p.1) (some k) x) →
      (P.ext B₀ p.2).partRisk (Finset.insertNone A) T (extB p.1) x = ε → ∀ κ : ℝ,
      costT n + κ • (P.ext B₀ p.2).partGrad (Finset.insertNone A) T
        (fun o => (P.ext B₀ p.2).slack (extB p.1) o x) x ∉
        Submodule.span ℝ ((P.ext B₀ p.2).d '' S) := by
  have key : ∀ (S : Set J) (A : Finset L) (k : L), ∀ᵐ p : (L → ℝ) × (V n), k ∈ A →
      ∀ z, (∀ j ∈ S, ⟪P.d j, z⟫_ℝ = P.δ j) → 0 < ‖B₀ z‖ →
      (∀ i ∈ A, 0 < P.spread i z) → T (P.slack p.1 k z) + P.partRisk A T p.1 z = ε →
      p.2 + P.slack p.1 k z • (P.costRow B₀).gspread () z -
        (‖B₀ z‖ / deriv T (P.slack p.1 k z)) • P.partGrad A T (fun i => P.slack p.1 i z) z ∉
        Submodule.span ℝ (P.d '' S) := by
    intro S A k
    by_cases h : k ∈ A
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P.core_b B₀ hT hT' ε S h)]
        with p hp _ z h1 h2 h3 h4 h5
      exact hp ⟨z, h1, h2, h3, h4, h5⟩
    · exact ae_of_all _ fun p h1 => absurd h1 h
  filter_upwards [ae_all_iff.2 fun S => ae_all_iff.2 fun A => ae_all_iff.2 fun k => key S A k]
    with p hp S A x h1 h2 ⟨k, hk, h3⟩ h4 κ h5
  have h0 : 0 < ‖B₀ (prj n x)‖ := h2 none (Finset.none_mem_insertNone)
  have h6 := P.ext_test B₀ p.2 hT' h0 h5
  rw [h3, ext_slack_some] at h6
  refine hp S A k hk (prj n x) h1 h0 (fun i hi => h2 (some i) (Finset.some_mem_insertNone.2 hi)) ?_ h6
  rw [← h4]
  unfold partRisk
  rw [Finset.sum_insertNone, h3, ext_slack_some]
  simp only [ext_slack_some]

/-- **Theorem 19(b) (`thm:generic`), uncertain cost.** The problem is the extended one, in the variables
`x = (z, t)` with the cost `t`. For almost every `(b, c)` the test fails at every `(z, t)` with `z ∈ Z`
that has total risk `ε`, positive spreads and the same slack in the cost constraint and in one further
uncertain constraint. The spread `σ₀(z) = ‖B₀ z‖` of the cost and the matrix behind it are fixed. -/
theorem generic_uncertain [Fintype L] [Finite J] {T : ℝ → ℝ} (hT : ContDiff ℝ 2 T)
    (hT' : ∀ x, deriv T x < 0) (ε : ℝ) :
    ∀ᵐ p : (L → ℝ) × (V n), ∀ x ∈ (P.ext B₀ p.2).Z, (∀ o, 0 < (P.ext B₀ p.2).spread o x) →
      (P.ext B₀ p.2).risk T (extB p.1) x = ε →
      (∃ k, (P.ext B₀ p.2).slack (extB p.1) none x = (P.ext B₀ p.2).slack (extB p.1) (some k) x) →
      ¬ (P.ext B₀ p.2).Passes T (extB p.1) (costT n) x := by
  filter_upwards [P.ae_core_b B₀ hT hT' ε] with p hp x hx hσ hr ⟨k, hk⟩ ⟨κ, _, hκ⟩
  have huniv : (Finset.insertNone Finset.univ : Finset (Option L)) = Finset.univ := by
    ext o; simp
  have hS : ∀ j ∈ tightSet (P.ext B₀ p.2).d (P.ext B₀ p.2).δ x, ⟪P.d j, prj n x⟫_ℝ = P.δ j := by
    intro j hj
    have hj : ⟪pair (P.d j) 0, x⟫_ℝ = P.δ j := hj
    rwa [inner_pair, zero_mul, add_zero] at hj
  refine hp _ Finset.univ x hS (fun o _ => hσ o) ⟨k, Finset.mem_univ _, hk⟩ ?_ κ ?_
  · rw [huniv, ← hr]
    exact Finset.sum_congr rfl fun o _ => ((P.ext B₀ p.2).rowRisk_of_pos (hσ o)).symm
  · have h1 := (P.ext B₀ p.2).normalCone_subset hx hκ
    rw [(P.ext B₀ p.2).gradient_risk (hT.differentiable (by norm_num)) hσ] at h1
    have h2 := neg_mem h1
    rw [huniv]
    convert h2 using 1
    abel

end Ell
end SL

#print axioms SL.Ell.generic_uncertain
