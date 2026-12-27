import SingleLevel.MultiplyFailed

/-! Theorem 17 (`thm:shares`), Corollary 18 (`cor:equal`) and the proposition on constraints with
slack (`prop:slackrows`). Gradients come from `MultiplyBasics`, none is assumed. -/

open scoped InnerProductSpace
open Finset

namespace SL

local notation "V" n => EuclideanSpace ℝ (Fin n)

namespace Mult
variable {n m : ℕ} {J L : Type*} (P : Ell n m J L)

/-- `eq:kktrobust`: `y` are dual prices of `RC(ρ 1)` at `z₀`, with the
vector `ζ` of the normal cone. -/
structure Dual [Fintype L] (b : L → ℝ) (ρ : ℝ) (c z₀ : V n) (y : L → ℝ) (ζ : V n) : Prop where
  nonneg : ∀ l, 0 ≤ y l
  slack : ∀ l, ¬ P.Tight ρ b l z₀ → y l = 0
  mem : ζ ∈ P.normalCone z₀
  eq : -c = ∑ l, y l • (P.a l + ρ • gradient (P.spread l) z₀) + ζ

/-- `g_l = y_l σ_l(z₀)` -/
noncomputable def price (y : L → ℝ) (z₀ : V n) (l : L) : ℝ := y l * P.spread l z₀
/-- `p_l = T(s_l(z₀))` -/
noncomputable def prob (T : ℝ → ℝ) (b : L → ℝ) (z₀ : V n) (l : L) : ℝ := T (P.slack b l z₀)
/-- `λ_l = -T'(s_l(z₀)) / T(s_l(z₀))` -/
noncomputable def haz (T : ℝ → ℝ) (b : L → ℝ) (z₀ : V n) (l : L) : ℝ :=
  -deriv T (P.slack b l z₀) / T (P.slack b l z₀)
/-- `w_l = g_l / λ_l` -/
noncomputable def wt (T : ℝ → ℝ) (b y : L → ℝ) (z₀ : V n) (l : L) : ℝ :=
  price P y z₀ l / haz P T b z₀ l
/-- the scale `W` -/
noncomputable def bigW [Fintype L] (T : ℝ → ℝ) (b y : L → ℝ) (z₀ : V n) : ℝ :=
  ∑ l, wt P T b y z₀ l
/-- the total risk `P` of `z₀`, as a sum of tails -/
noncomputable def bigP [Fintype L] (T : ℝ → ℝ) (b : L → ℝ) (z₀ : V n) : ℝ := ∑ l, prob P T b z₀ l
/-- the price share `q` -/
noncomputable def qShare [Fintype L] (T : ℝ → ℝ) (b y : L → ℝ) (z₀ : V n) (l : L) : ℝ :=
  wt P T b y z₀ l / bigW P T b y z₀
/-- the risk share `π` -/
noncomputable def piShare [Fintype L] (T : ℝ → ℝ) (b : L → ℝ) (z₀ : V n) (l : L) : ℝ :=
  prob P T b z₀ l / bigP P T b z₀

/-- The conditions of Theorem 17 on the tail and the spreads at `z₀`. -/
structure Good (T : ℝ → ℝ) (b : L → ℝ) (z₀ : V n) : Prop where
  spread : ∀ l, 0 < P.spread l z₀
  diff : ∀ l, DifferentiableAt ℝ T (P.slack b l z₀)
  pos : ∀ l, 0 < T (P.slack b l z₀)
  neg : ∀ l, deriv T (P.slack b l z₀) < 0

/-- No nontrivial linear combination of `ã_1, …, ã_L` lies in the linear span of `N_Z(z₀)`. -/
def Indep [Fintype L] (b : L → ℝ) (z₀ : V n) : Prop := ∀ β : L → ℝ,
  ∑ l, β l • atilde P b l z₀ ∈ Submodule.span ℝ (P.normalCone z₀) → ∀ l, β l = 0

variable {P}

lemma Good.haz_pos {T : ℝ → ℝ} {b : L → ℝ} {z₀ : V n} (h : Good P T b z₀) (l : L) :
    0 < haz P T b z₀ l := div_pos (neg_pos.2 (h.neg l)) (h.pos l)

lemma Good.bigP_pos [Fintype L] [Nonempty L] {T : ℝ → ℝ} {b : L → ℝ} {z₀ : V n}
    (h : Good P T b z₀) : 0 < bigP P T b z₀ := Finset.sum_pos (fun l _ => h.pos l) univ_nonempty

lemma Good.risk_eq [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {z₀ : V n} (h : Good P T b z₀) :
    P.risk T b z₀ = bigP P T b z₀ :=
  Finset.sum_congr rfl fun l _ => rowRisk_pos_spread P T b (h.spread l)

lemma nonempty_of_bigW [Fintype L] {T : ℝ → ℝ} {b y : L → ℝ} {z₀ : V n}
    (h : 0 < bigW P T b y z₀) : Nonempty L := by
  by_contra hL
  rw [not_nonempty_iff] at hL
  simp [bigW] at h

/-- `∇R(z₀) = ∑ (λ_l p_l / σ_l) ã_l`. -/
lemma Good.gradient_risk [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {z₀ : V n} (h : Good P T b z₀) :
    gradient (P.risk T b) z₀ =
      ∑ l, (haz P T b z₀ l * prob P T b z₀ l / P.spread l z₀) • atilde P b l z₀ := by
  rw [(hasGradientAt_risk P b h.spread h.diff).gradient]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [haz, prob, div_mul_cancel₀ _ (h.pos l).ne']

/-- On a tight constraint the slack is `ρ`. -/
lemma slack_eq_of_tight {b : L → ℝ} {ρ : ℝ} {l : L} {z₀ : V n} (hσ : 0 < P.spread l z₀)
    (h : P.Tight ρ b l z₀) : P.slack b l z₀ = ρ := by
  have h : ⟪P.a l, z₀⟫_ℝ + ρ * P.spread l z₀ = b l := h
  rw [Ell.slack, div_eq_iff hσ.ne']; linarith

/-- `eq:kktrobust` in terms of the vectors `ã_l`: `-c = ∑ y_l ã_l + ζ`. -/
lemma Dual.eq' [Fintype L] {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ} {ζ : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (h : Dual P b ρ c z₀ y ζ) :
    -c = ∑ l, y l • atilde P b l z₀ + ζ := by
  rw [h.eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases ht : P.Tight ρ b l z₀
  · rw [atilde, slack_eq_of_tight (hσ l) ht]
  · rw [h.slack l ht, zero_smul, zero_smul]

/-- **Theorem 17 (`thm:shares`), the identity `eq:sharesid`.** It holds for every real `κ`. -/
theorem shares_identity [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (κ : ℝ) :
    -c - κ • gradient (P.risk T b) z₀ = ζ + ∑ l, (haz P T b z₀ l / P.spread l z₀ *
      (wt P T b y z₀ l - κ * prob P T b z₀ l)) • atilde P b l z₀ := by
  rw [hy.eq' h.spread, h.gradient_risk, Finset.smul_sum, add_sub_right_comm,
    ← Finset.sum_sub_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, ← sub_smul]
  congr 1
  have h1 := (h.haz_pos l).ne'
  have h2 := (h.spread l).ne'
  rw [wt, price]
  field_simp

/-- **Theorem 17(a).** If the shares agree, the test holds with `κ = W / P`. -/
theorem shares_pass [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hq : qShare P T b y z₀ = piShare P T b z₀) :
    0 ≤ bigW P T b y z₀ / bigP P T b z₀ ∧
      -c - (bigW P T b y z₀ / bigP P T b z₀) • gradient (P.risk T b) z₀ ∈ P.normalCone z₀ := by
  have := nonempty_of_bigW hW
  refine ⟨(div_pos hW h.bigP_pos).le, ?_⟩
  rw [shares_identity h hy, Finset.sum_eq_zero, add_zero]
  · exact hy.mem
  intro l _
  have h1 := congrFun hq l
  rw [qShare, piShare, div_eq_div_iff hW.ne' h.bigP_pos.ne'] at h1
  have h2 : wt P T b y z₀ l - bigW P T b y z₀ / bigP P T b z₀ * prob P T b z₀ l = 0 := by
    have := h.bigP_pos.ne'
    field_simp
    linarith
  rw [h2, mul_zero, zero_smul]

/-- **Theorem 17(b), uniqueness.** Under the independence condition the dual prices are unique. -/
theorem dual_unique [Fintype L] {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y y' : L → ℝ} {ζ ζ' : V n}
    (hσ : ∀ l, 0 < P.spread l z₀) (hind : Indep P b z₀) (hy : Dual P b ρ c z₀ y ζ)
    (hy' : Dual P b ρ c z₀ y' ζ') : y = y' ∧ ζ = ζ' := by
  have h1 := (hy.eq' hσ).symm.trans (hy'.eq' hσ)
  have h2 : ∑ l, (y l - y' l) • atilde P b l z₀ = ζ' - ζ := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_sub_iff_add_eq_add, h1, add_comm]
  have h3 : y = y' := funext fun l => sub_eq_zero.1 (hind _ (by
    rw [h2]
    exact Submodule.sub_mem _ (Submodule.subset_span hy'.mem) (Submodule.subset_span hy.mem)) l)
  subst h3
  exact ⟨rfl, add_left_cancel h1⟩

/-- If the test holds with `κ` under the independence condition, then `w = κ p`. -/
lemma wt_eq_of_test [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (hind : Indep P b z₀) {κ : ℝ}
    (ht : -c - κ • gradient (P.risk T b) z₀ ∈ P.normalCone z₀) (l : L) :
    wt P T b y z₀ l = κ * prob P T b z₀ l := by
  have h1 := shares_identity h hy κ
  have h2 : ∑ l, (haz P T b z₀ l / P.spread l z₀ * (wt P T b y z₀ l - κ * prob P T b z₀ l)) •
      atilde P b l z₀ ∈ Submodule.span ℝ (P.normalCone z₀) := by
    rw [eq_sub_of_add_eq' h1.symm]
    exact Submodule.sub_mem _ (Submodule.subset_span ht) (Submodule.subset_span hy.mem)
  have h3 := hind _ h2 l
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (div_pos (h.haz_pos l) (h.spread l)).ne'
  · linarith

/-- **Theorem 17(b).** Under the independence condition `z₀` passes the test if and only if price
share and risk share agree. -/
theorem shares_iff [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hind : Indep P b z₀) :
    P.Passes T b c z₀ ↔ qShare P T b y z₀ = piShare P T b z₀ := by
  constructor
  · rintro ⟨κ, _, ht⟩
    have := nonempty_of_bigW hW
    have h1 := wt_eq_of_test h hy hind ht
    have h2 : bigW P T b y z₀ = κ * bigP P T b z₀ := by
      rw [bigW, bigP, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => h1 l
    funext l
    rw [qShare, piShare, div_eq_div_iff hW.ne' h.bigP_pos.ne', h1 l, h2]
    ring
  · intro hq
    exact ⟨_, shares_pass h hy hW hq⟩

/-- **Corollary 18 (`cor:equal`).** If all uncertain constraints are tight, one size passes the test if
and only if dual price times spread is the same for all constraints. -/
theorem equal_iff [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) (hW : 0 < bigW P T b y z₀)
    (hind : Indep P b z₀) (hall : ∀ l, P.Tight ρ b l z₀) :
    P.Passes T b c z₀ ↔ ∀ l k, y l * P.spread l z₀ = y k * P.spread k z₀ := by
  have hs : ∀ l, P.slack b l z₀ = ρ := fun l => slack_eq_of_tight (h.spread l) (hall l)
  have hp : ∀ l, prob P T b z₀ l = T ρ := fun l => by rw [prob, hs]
  have hh : ∀ l, haz P T b z₀ l = -deriv T ρ / T ρ := fun l => by rw [haz, hs]
  have hne := nonempty_of_bigW hW
  obtain ⟨l₀⟩ := hne
  have hh0 : -deriv T ρ / T ρ ≠ 0 := by rw [← hh l₀]; exact (h.haz_pos l₀).ne'
  have hT : T ρ ≠ 0 := by rw [← hs l₀]; exact (h.pos l₀).ne'
  constructor
  · rintro ⟨κ, _, ht⟩ l k
    have h1 : ∀ l, y l * P.spread l z₀ = κ * T ρ * (-deriv T ρ / T ρ) := fun l => by
      have := wt_eq_of_test h hy hind ht l
      rwa [wt, price, hp, hh, div_eq_iff hh0] at this
    rw [h1 l, h1 k]
  · intro heq
    refine (shares_iff h hy hW hind).2 (funext fun l => ?_)
    have h1 : ∀ k, wt P T b y z₀ k = wt P T b y z₀ l := fun k => by
      rw [wt, wt, price, price, hh, hh, heq k l]
    have hc : (Fintype.card L : ℝ) ≠ 0 := by
      have : Nonempty L := ⟨l₀⟩
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h2 : bigW P T b y z₀ = Fintype.card L * wt P T b y z₀ l := by
      rw [bigW, Finset.sum_congr rfl fun k _ => h1 k]; simp
    have h3 : bigP P T b z₀ = Fintype.card L * T ρ := by
      rw [bigP, Finset.sum_congr rfl fun k _ => hp k]; simp
    have h4 : wt P T b y z₀ l ≠ 0 := by
      intro h0; rw [h2, h0, mul_zero] at hW; exact lt_irrefl _ hW
    rw [qShare, piShare, h2, h3, hp]
    field_simp

open Classical in
/-- **`prop:slackrows`, constraints with slack.** The vectors `ã_m` of the tight constraints are
independent modulo the span of `N_Z(z₀)` (`hind`), and those of the others are combinations of them up
to a vector of that span (`hrep`). Then the test holds with `κ` only if
`y_m = κ (ω_m + ∑_{l not tight} ω_l β_{lm})` for every tight `m`, where `ω_l = λ_l p_l / σ_l(z₀)`. -/
theorem slack_rows [Fintype L] {T : ℝ → ℝ} {b : L → ℝ} {ρ : ℝ} {c z₀ : V n} {y : L → ℝ}
    {ζ : V n} (h : Good P T b z₀) (hy : Dual P b ρ c z₀ y ζ) {β : L → L → ℝ} {ν : L → V n}
    (hind : ∀ γ : L → ℝ, ∑ m ∈ univ.filter (fun m => P.Tight ρ b m z₀), γ m • atilde P b m z₀ ∈
      Submodule.span ℝ (P.normalCone z₀) → ∀ m, P.Tight ρ b m z₀ → γ m = 0)
    (hν : ∀ l, ¬ P.Tight ρ b l z₀ → ν l ∈ Submodule.span ℝ (P.normalCone z₀))
    (hrep : ∀ l, ¬ P.Tight ρ b l z₀ → atilde P b l z₀ =
      ∑ m ∈ univ.filter (fun m => P.Tight ρ b m z₀), β l m • atilde P b m z₀ + ν l) {κ : ℝ}
    (ht : -c - κ • gradient (P.risk T b) z₀ ∈ P.normalCone z₀) :
    let ω := fun l => haz P T b z₀ l * prob P T b z₀ l / P.spread l z₀
    ∀ m, P.Tight ρ b m z₀ →
      y m = κ * (ω m + ∑ l ∈ univ.filter (fun l => ¬ P.Tight ρ b l z₀), ω l * β l m) := by
  intro ω m hm
  set K := univ.filter (fun m => P.Tight ρ b m z₀) with hK
  set K' := univ.filter (fun m => ¬ P.Tight ρ b m z₀) with hK'
  have hsplit : ∀ f : L → V n, ∑ l, f l = ∑ l ∈ K, f l + ∑ l ∈ K', f l := fun f =>
    (Finset.sum_filter_add_sum_filter_not univ _ f).symm
  have h1 : -c - κ • gradient (P.risk T b) z₀ =
      ζ + ∑ m ∈ K, (y m - κ * (ω m + ∑ l ∈ K', ω l * β l m)) • atilde P b m z₀ -
        κ • ∑ l ∈ K', ω l • ν l := by
    have e1 : ∑ l, y l • atilde P b l z₀ = ∑ m ∈ K, y m • atilde P b m z₀ := by
      rw [hsplit, add_eq_left]
      exact Finset.sum_eq_zero fun l hl => by rw [hy.slack l (Finset.mem_filter.1 hl).2, zero_smul]
    have e2 : ∑ l ∈ K', ω l • atilde P b l z₀ =
        ∑ m ∈ K, (∑ l ∈ K', ω l * β l m) • atilde P b m z₀ + ∑ l ∈ K', ω l • ν l := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      conv_lhs => rw [hrep l (Finset.mem_filter.1 hl).2]
      rw [smul_add, Finset.smul_sum]
      simp only [smul_smul]
    rw [hy.eq' h.spread, h.gradient_risk, e1, hsplit (fun l =>
      (haz P T b z₀ l * prob P T b z₀ l / P.spread l z₀) • atilde P b l z₀)]
    change _ - κ • (∑ l ∈ K, ω l • atilde P b l z₀ + ∑ l ∈ K', ω l • atilde P b l z₀) = _
    rw [e2]
    simp only [sub_smul, mul_smul, add_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_add_distrib]
    module
  have h2 : ∑ m ∈ K, (y m - κ * (ω m + ∑ l ∈ K', ω l * β l m)) • atilde P b m z₀ ∈
      Submodule.span ℝ (P.normalCone z₀) := by
    have : ∑ m ∈ K, (y m - κ * (ω m + ∑ l ∈ K', ω l * β l m)) • atilde P b m z₀ =
        (-c - κ • gradient (P.risk T b) z₀) - ζ + κ • ∑ l ∈ K', ω l • ν l := by rw [h1]; module
    rw [this]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span ht)
      (Submodule.subset_span hy.mem)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl =>
        Submodule.smul_mem _ _ (hν l (Finset.mem_filter.1 hl).2)))
  have := hind _ h2 m hm
  linarith

end Mult
end SL

#print axioms SL.Mult.shares_identity
#print axioms SL.Mult.shares_pass
#print axioms SL.Mult.dual_unique
#print axioms SL.Mult.shares_iff
#print axioms SL.Mult.equal_iff
#print axioms SL.Mult.slack_rows
