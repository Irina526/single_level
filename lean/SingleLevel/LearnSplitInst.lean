import SingleLevel.LearnSplitExist
import SingleLevel.LearnSplitCor
import SingleLevel.LearnSplitGamma

/-! Instances that satisfy all hypotheses of `Learn*.lean`. The problem is
`min z_1 + z_2` subject to `z_l (1 - ⟪v, f_l⟫ / 2) ≥ 1` for `l = 1, 2`, with unit vectors `f_1, f_2`. Here
`z_l(s) = 2 / (2 - s_l)` and `C(s) = 2 / (2 - s_1) + 2 / (2 - s_2)`, and `s⋆ = (1, 1)`. The law of `v` is any
spherical law with a tail `T` that is `C²` near `1` with `T'(1) < 0 ≤ T''(1)`. -/

open scoped InnerProductSpace Matrix
open Filter Topology MeasureTheory ProbabilityTheory

namespace SL
namespace Learn

local notation "V" n => EuclideanSpace ℝ (Fin n)

/-- The value function of one constraint. -/
noncomputable def vf (t : ℝ) : ℝ := 2 / (2 - t)

lemma vf_deriv {t : ℝ} (ht : t < 2) : HasDerivAt vf (2 / (2 - t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 2
  exact ((hasDerivAt_const t (2 : ℝ)).div h1 (by linarith)).congr_deriv (by ring)

lemma vf_deriv₂ : HasDerivAt (fun t : ℝ => 2 / (2 - t) ^ 2) 4 1 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 - t) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_sub 2
  exact ((hasDerivAt_const (1 : ℝ) (2 : ℝ)).div (h1.pow 2) (by norm_num)).congr_deriv (by norm_num)

/-- The problem. -/
noncomputable def inst {m : ℕ} (f : Fin 2 → V m) (μ : Measure (V m)) (T : ℝ → ℝ) :
    Setup 2 m (Fin 0) (Fin 2) 1 where
  P := { d := Fin.elim0
         δ := Fin.elim0
         a := fun l => -EuclideanSpace.single l 1
         B := fun l => (1 / 2 : ℝ) • (innerSL ℝ (EuclideanSpace.single l (1 : ℝ))).smulRight (f l) }
  b := fun _ => -1
  c := WithLp.toLp 2 fun _ => 1
  μ := μ
  T := T
  s₀ := fun _ => 1
  z := fun s => WithLp.toLp 2 fun l => vf (s l)
  κ := -2 / deriv T 1
  B := !![1; -1]

variable {m : ℕ} {f : Fin 2 → V m} {μ : Measure (V m)} {T : ℝ → ℝ}

lemma inner_e (l : Fin 2) (z : V 2) : ⟪EuclideanSpace.single l (1 : ℝ), z⟫_ℝ = z l := by
  rw [EuclideanSpace.inner_single_left]; simp

lemma inst_spread (hf : ∀ l, ‖f l‖ = 1) (l : Fin 2) (z : V 2) :
    (inst f μ T).P.spread l z = |z l| / 2 := by
  simp [Ell.spread, inst, norm_smul, hf, inner_e]
  ring

lemma inst_feas (hf : ∀ l, ‖f l‖ = 1) {s : Fin 2 → ℝ} (hs : ∀ l, 0 < s l ∧ s l < 2) (z : V 2) :
    (inst f μ T).P.RCFeas s (inst f μ T).b z ↔ ∀ l, vf (s l) ≤ z l := by
  have h1 : (inst f μ T).P.RCFeas s (inst f μ T).b z ↔ ∀ l, -z l + s l * (|z l| / 2) ≤ -1 := by
    refine ⟨fun h l => ?_, fun h => ⟨fun i => i.elim0, fun l => ?_⟩⟩
    · have := h.2 l
      rw [inst_spread hf] at this
      simpa [inst, inner_e] using this
    · rw [inst_spread hf]
      simpa [inst, inner_e] using h l
  rw [h1]
  refine forall_congr' fun l => ?_
  obtain ⟨h2, h3⟩ := hs l
  rw [vf, div_le_iff₀ (by linarith)]
  rcases le_or_gt 0 (z l) with h4 | h4
  · rw [abs_of_nonneg h4]; constructor <;> intro h <;> nlinarith
  · rw [abs_of_neg h4]; constructor <;> intro h <;> nlinarith

lemma inst_near : ∀ᶠ s in 𝓝 (fun _ : Fin 2 => (1 : ℝ)), ∀ l, 0 < s l ∧ s l < 2 :=
  eventually_all.2 fun l => ((continuous_apply l).tendsto _).eventually
    (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma inst_obj (z : V 2) : ⟪(inst f μ T).c, z⟫_ℝ = ∑ l, z l := by
  simp [inst, PiLp.inner_apply]

lemma inst_sol (hf : ∀ l, ‖f l‖ = 1) {s : Fin 2 → ℝ} (hs : ∀ l, 0 < s l ∧ s l < 2) :
    (inst f μ T).P.RCSol s (inst f μ T).b (inst f μ T).c ((inst f μ T).z s) := by
  refine ⟨(inst_feas hf hs _).2 fun l => le_rfl, fun z' hz' => ?_⟩
  rw [inst_obj, inst_obj]
  exact Finset.sum_le_sum fun l _ => (inst_feas hf hs z').1 hz' l

lemma inst_cost (hf : ∀ l, ‖f l‖ = 1) {s : Fin 2 → ℝ} (hs : ∀ l, 0 < s l ∧ s l < 2) :
    (inst f μ T).cost s = ∑ l, vf (s l) := by
  rw [Setup.cost, Mult.val_eq _ (inst_sol hf hs), inst_obj]; rfl

/-- The coordinate maps. -/
noncomputable def pr₂ (l : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) l

lemma inst_fderiv (hf : ∀ l, ‖f l‖ = 1) {s : Fin 2 → ℝ} (hs : ∀ l, 0 < s l ∧ s l < 2) :
    fderiv ℝ (inst f μ T).cost s = ∑ l, (2 / (2 - s l) ^ 2) • pr₂ l := by
  have h1 : (inst f μ T).cost =ᶠ[𝓝 s] fun s => ∑ l, vf (s l) := by
    have : ∀ᶠ s' in 𝓝 s, ∀ l, 0 < s' l ∧ s' l < 2 := eventually_all.2 fun l =>
      ((continuous_apply l).tendsto _).eventually (Ioo_mem_nhds (hs l).1 (hs l).2)
    filter_upwards [this] with s' hs' using inst_cost hf hs'
  rw [h1.fderiv_eq]
  exact (HasFDerivAt.fun_sum fun l _ =>
    (vf_deriv (hs l).2).comp_hasFDerivAt s (pr₂ l).hasFDerivAt).fderiv

lemma inst_g (hf : ∀ l, ‖f l‖ = 1) (l : Fin 2) : (inst f μ T).g l = 2 := by
  rw [Setup.g, Setup.dcost, inst_fderiv hf fun l => by simp [inst]]
  fin_cases l <;> simp [pr₂, inst] <;> norm_num

lemma inst_hess (hf : ∀ l, ‖f l‖ = 1) :
    hess (inst f μ T).cost (inst f μ T).s₀ = Matrix.diagonal fun _ => 4 := by
  have h1 : fderiv ℝ (inst f μ T).cost =ᶠ[𝓝 (inst f μ T).s₀]
      fun s => ∑ l, (2 / (2 - s l) ^ 2) • pr₂ l := by
    filter_upwards [inst_near] with s hs using inst_fderiv hf hs
  have h2 : HasFDerivAt (fun s : Fin 2 → ℝ => ∑ l, (2 / (2 - s l) ^ 2) • pr₂ l)
      (∑ l, ((4 : ℝ) • pr₂ l).smulRight (pr₂ l)) (inst f μ T).s₀ := by
    refine HasFDerivAt.fun_sum fun l _ => ?_
    exact (vf_deriv₂.comp_hasFDerivAt (inst f μ T).s₀ (pr₂ l).hasFDerivAt).smul_const (pr₂ l)
  ext l k
  rw [hess, Matrix.of_apply, h1.fderiv_eq, h2.fderiv]
  fin_cases l <;> fin_cases k <;> simp [pr₂]

lemma contDiffAt_vf : ContDiffAt ℝ 2 vf 1 :=
  contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) (by norm_num)

lemma contDiffAt_comp_vf (l : Fin 2) :
    ContDiffAt ℝ 2 (fun s : Fin 2 → ℝ => vf (s l)) fun _ => 1 :=
  ContDiffAt.comp (g := vf) (f := fun s : Fin 2 → ℝ => s l) (fun _ => 1) contDiffAt_vf
    (contDiffAt_apply ℝ (fun _ => ℝ) l _)

/-- `M_B` is a `1 × 1` matrix, and it is positive for diagonal matrices `M` with positive entries. -/
lemma restr_diag_posDef (S : Setup 2 m (Fin 0) (Fin 2) 1) (hB : S.B = !![1; -1]) {x : Fin 2 → ℝ}
    (hx : ∀ l, 0 < x l) : (S.restr (Matrix.diagonal x)).PosDef := by
  have hinj : Function.Injective S.B.mulVec := by
    intro y y' h
    have := congrFun h 0
    simp [hB, Matrix.mulVec, dotProduct] at this
    funext i; fin_cases i; exact this
  have := (Matrix.PosDef.diagonal hx).conjTranspose_mul_mul_same hinj
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- **Assumption 1 holds.** -/
theorem inst_assumption1 (hf : ∀ l, ‖f l‖ = 1) (hT : ContDiffAt ℝ 2 T 1) (hT1 : deriv T 1 < 0)
    (hT2 : 0 ≤ deriv (deriv T) 1) (hp : 0 < T 1) : (inst f μ T).Assumption1 := by
  have hκ : 0 < -2 / deriv T 1 := div_pos_of_neg_of_neg (by norm_num) hT1
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => hT, fun _ => hT1, fun l => ?_, hκ, fun l => ?_, fun η => ?_, ?_,
    ?_, ?_⟩
  · filter_upwards [inst_near] with s hs using inst_sol hf hs
  · filter_upwards [inst_near] with s hs y hy
    have h1 := (inst_feas hf hs y).1 hy.1
    have h2 := hy.2 _ (inst_sol (μ := μ) (T := T) hf hs).1
    rw [inst_obj, inst_obj] at h2
    have h3 : ∀ l ∈ Finset.univ, vf (s l) = y l :=
      (Finset.sum_eq_sum_iff_of_le fun l _ => h1 l).1 (le_antisymm
        (Finset.sum_le_sum fun l _ => h1 l) h2)
    ext l
    exact (h3 l (Finset.mem_univ l)).symm
  · filter_upwards [inst_near] with s hs l
    rw [inst_spread hf]
    have h1 : 0 < vf (s l) := div_pos (by norm_num) (by linarith [(hs l).2])
    exact div_pos (abs_pos.2 h1.ne') (by norm_num)
  · have h1 : ContDiffAt ℝ 1 (fun s : Fin 2 → ℝ => fun l => vf (s l)) (inst f μ T).s₀ :=
      contDiffAt_pi.2 fun l => (contDiffAt_comp_vf l).of_le (by norm_num)
    exact (PiLp.contDiff_toLp (𝕜 := ℝ) (n := 1) (p := 2) (E := fun _ : Fin 2 => ℝ)).contDiffAt.comp
      (inst f μ T).s₀ h1
  · have h1 : ContDiffAt ℝ 2 (fun s : Fin 2 → ℝ => ∑ l, vf (s l)) (inst f μ T).s₀ :=
      ContDiffAt.sum fun l _ => contDiffAt_comp_vf l
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [inst_near] with s hs using inst_cost hf hs
  · rw [inst_g hf]; norm_num
  · rw [inst_g hf]
    change 2 = -(-2 / deriv T 1) * deriv T 1
    field_simp [hT1.ne]
  · have hg : (inst f μ T).g = fun _ => 2 := funext (inst_g hf)
    rw [hg]
    constructor
    · intro h
      simp [dotProduct] at h
      refine ⟨fun _ => η 0, funext fun l => ?_⟩
      fin_cases l
      · simp [inst, Matrix.mulVec, dotProduct]
      · simp [inst, Matrix.mulVec, dotProduct]; linarith
    · rintro ⟨x, rfl⟩
      simp [inst, Matrix.mulVec, dotProduct]
  · intro y y' h
    have := congrFun h 0
    simp [inst, Matrix.mulVec, dotProduct] at this
    funext i; fin_cases i; exact this
  · have h1 : (inst f μ T).H = Matrix.diagonal fun _ => 4 + -2 / deriv T 1 * deriv (deriv T) 1 := by
      rw [Setup.H, inst_hess hf, ← Matrix.diagonal_smul, Matrix.diagonal_add]; rfl
    rw [h1]
    exact restr_diag_posDef _ rfl fun _ => by positivity
  · have h1 : (inst f μ T).A = Matrix.diagonal fun _ => 4 + 2 * (-deriv T 1 / T 1) := by
      rw [Setup.A, inst_hess hf, Matrix.diagonal_add]
      congr 1; funext l; rw [inst_g hf]; rfl
    rw [h1]
    exact restr_diag_posDef _ rfl fun _ => by
      have : 0 < -deriv T 1 / T 1 := div_pos (by linarith) hp
      positivity

/-- The two constraints are uncorrelated if `f_1` and `f_2` are orthogonal. -/
lemma inst_uncorr (h : ⟪f 0, f 1⟫_ℝ = 0) : (inst f μ T).Uncorr := by
  have h' : ⟪f 1, f 0⟫_ℝ = 0 := by rw [real_inner_comm, h]
  intro l k hlk x y
  fin_cases l <;> fin_cases k <;>
    simp_all [inst, real_inner_smul_left, real_inner_smul_right]

end Learn
end SL

