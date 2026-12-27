# Lean, role `trained` (part (b), part (c) for trained sets, part (d), Theorem 1(a) to (c) in one statement)

**Status, 27 December.** Everything in the table is proved and built (`lake build SingleLevel.LearnTrainOther SingleLevel.LearnTrainOrder`), without `sorry`, with the axioms propext, Classical.choice and Quot.sound only. No formula of part (b) or (d) is wrong. Checked by an AI agent. A person still has to compare the Lean statements with the note.

Files are `lean/SingleLevel/LearnTrain*.lean`, names in `SL.Learn.Setup`. "Base" means Assumption 1, `v` spherical without mass on hyperplanes with a finite second moment, `T` its tail, independent data, L ≥ 1. The neighborhood is a closed ball in the maximum norm.

| Note (version 2) | Lean name | File | Assumed | Difference from the note |
|---|---|---|---|---|
| Theorem 1(a), (b), (c), one compact neighborhood | `Assumption1.theorem1abc` | Other | base | uses `theorem1a` and `price_split_other` of role `split`. `C(ŝ)` measurable for the limits |
| Theorem 1(b), limit law and existence | `Assumption1.theorem1b` | Exist | base | every small closed ball, `ŝ` in the existence part is measurable |
| Expansion of ŝ and of the loss in (b) | `Assumption1.trained_expansion` | Exist | base | `ŝ` need not be measurable |
| Existence, budget c_N | `Assumption1.trained_exists` | Exist | base | one `ŝ_N` serves every ρ_N ≥ ρ⁰_N |
| Part (c), trained sets | `Assumption1.trained_other` | Other | base | ball does not depend on ω, c does. ω need not be positive |
| Part (d), order of the limit laws and means | `Assumption1.theorem1d_rv` | Order | base, A_lΣA_kᵀ = 0, an orthonormal pair (exists for L ≥ 2) | same content as `theorem1d` of role `split`, for random variables |
| Part (d), normal data, τ_l = 1 | `Assumption1.theorem1d_normal` | Order | normal data, L ≥ 2 | none |
| Display (D) | `exists_stoch` (fields `inn`, `out`, `lin`) | Main | base | **first bound replaced**, see 1 |
| ∇Q = 0, ∇²Q = 𝒜, E ψ^tr = g | `Hm_taylor`, `cost_taylor`, `mean_psiTr` | Psi | base | as Taylor expansions at s⋆ |
| Stochastic order for covariances S ⪯ S′, means | `quad_order`, `compare_laws` (in `SL.Train`) | Weyl, Mean | matrices only | proof by monotone eigenvalues |

The hypotheses can hold. `instN_ok` of role `split` gives Assumption 1, the law, the moments and A_lΣA_kᵀ = 0 for normal data with two constraints.

**Gaps and changes of wording**
1. **First bound in (D).** It is a correct citation, but Lean does not have the theorem, and a finite grid with Chebyshev does not prove it. The proof needs less. Lean proves that for every η > 0 there is a radius r such that, for large M, with probability close to one, |D(s) − ζ_Nᵀ(s − s⋆)| ≤ η max{|s − s⋆|, M N^(-1/2)}² for all |s − s⋆| ≤ r. The second bound in (D) is proved as stated. Optional text for the note. "Only a weaker form of the first bound is needed. For every $\eta>0$ there is a radius $r$ such that $|D(s)-\zeta_N^\top(s-s^\star)|\le\eta\max\{|s-s^\star|,MN^{-1/2}\}^2$ for all $|s-s^\star|\le r$ with probability close to one for large $M$ and $N$."
2. **Measurability in (b).** Replace "and (a) holds for trained sets" by "and (a) holds for trained sets for which $C(\hat s)$ is measurable". The trained set of the existence proof can be chosen measurable, which Lean proves.
3. **Part (c).** The constant c depends on ω, and for trained sets also on the neighborhood. The neighborhood does not depend on ω. Role `split` gives the text.
4. **Version 2 is right about both corrections.** The rate step has the factor M^(-1), and the lower bound for the minimal value is needed for |R(ŝ) − P| = o_p(1/N).
5. **Not needed in (b) and (c):** mean zero and the value of the covariance. Lean uses only that the second moment is finite.

**Not done:** the last sentence of (d) on correlated constraints (negative eigenvalues, smaller mean), an instance with Γ′_B ≠ 0, and the first bound of (D) as stated.

**Technical note.** The trace files of `lake build` double in size with each level of imports. A longer version of my chain gave traces above 1 GB and a stack overflow in `lake` (not in Lean), so I merged files. Two of them have 413 and 427 lines. New files should not build a long chain on top of `LearnTrainOther`, whose trace has 125 MB.
