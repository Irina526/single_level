# Lean, role `split` (part (a), Γ in part (d), Corollary 2, part (c) for the price split)

**Status, 27 December.** Everything in the table is proved, built, without `sorry`, with the three standard axioms only. No formula of the note is wrong in these parts. Two statements need a change of wording (1, 2) and one claim has no proof (3). Checked by an AI agent. A person still has to compare the Lean statements with the note.

Files are `lean/SingleLevel/LearnSplit*.lean`, names in `SL.Learn.Setup`. "Base" means Assumption 1, `v` spherical without mass on hyperplanes, `T` its tail, independent data. Base has no moments.

| Note | Lean name | File | Assumed | Difference from the note |
|---|---|---|---|---|
| Theorem 1(a), limit law and existence | `Assumption1.theorem1a` | Exist | base, L ≥ 1 | any neighborhood inside a fixed one, compact or not. `C(ŝ)` measurable for the limit law |
| Equation (2) | `Assumption1.loss_taylor` | Det | Assumption 1 | also for R(s) ≠ P |
| Equation (6), expansion of the loss | `Assumption1.price_split_expansion` | Limit | base, L ≥ 1 | `ŝ` need not be measurable |
| Lemma 2 | `Assumption1.emp_local` | Proc | base | **replaced**, see 4 |
| Part (c), price split | `Assumption1.price_split_other` | Other | base | neighborhood does not depend on ω, see 1 |
| Part (d), Γ^tr = Γ + Γ', Γ' ⪰ 0, order, means | `Assumption1.theorem1d` | Order | Assumption 1, law, second moment, A_lΣA_kᵀ = 0, k ≥ 2 | uses `compare_laws` of role `trained` |
| Part (d), τ_l = 1 for normal data | `Assumption1.gamTr_eq_normal` | Gamma | normal data, L ≥ 2 | none |
| Corollary 2 | `Assumption1.corollary2`, `Assumption1.exists_chi` | Cor | Assumption 1, law, exponential tail near all s⋆_l | χ defined by a basis with 𝒜_B u_j = χ_j D_B u_j |
| Hypotheses of (a), (d) can hold | `instN_ok`, `instN_limit` (in `SL.Learn`) | InstLaw | nothing | normal data, two constraints, n = 2. Here Γ' = 0 |
| Hypotheses of Corollary 2 can hold | `instE_ok`, `instE_eps` (in `SL.Learn`) | InstLaw | nothing | two-sided exponential law, k = 1, ε = 0 |

**Errors and gaps in the note**
1. **Part (c) can be empty as written, for price splits.** The theorem says "there is a compact neighborhood" after ω is fixed. For ω not proportional to λ no price split lies close to s⋆, so a small neighborhood satisfies (c) for a trivial reason. The proof gives more. Replace the first sentence by "There is a compact neighborhood $\cN$ of $s^\star$, which does not depend on the numbers $\omega_l$, such that the following holds as $N\to\infty$." In (c) write "for some $c>0$ that depends on $\omega$".
2. **Part (a), measurability.** Convergence in law needs a random variable. Replace "for every choice of price splits" by "for every choice of price splits for which $C(\hat s)$ is measurable". The same holds in (b).
3. **Part (d), last sentence** (negative eigenvalues and a smaller mean for correlated constraints) has no proof in the note, and Lean does not cover it. It needs an example with numbers.
4. **Lemma 2 is stronger than needed.** Its proof cites empirical process theory, which is not in Lean, so (i) and (ii) as stated are not checked. Lean proves by Chebyshev, for every spherical law, a statement that is enough for (a) and (c). "For every $\eta>0$, with probability tending to one, $|E_l(s)-E_l(s^\star)|\le\eta\,(|s-s^\star|+N^{-1/2})$ for all $s\in\cN$ and all $l$."
5. **Not needed in (a):** the mean and covariance of the data, and $\cH_B\succ0$. Positive prices follow from (ii) and κ > 0.

**Not done:** part (c) for trained sets, an instance with Γ'_B ≠ 0, the remarks after Assumption 1 (when (iii) holds, 𝒜_B ⪰ ℋ_B), and the paragraph "What the theorem compares".
