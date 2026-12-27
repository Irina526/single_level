# Lean report, Theorem 19 and Corollary 20 (`generic`, 26 December 2026)

**Theorem 19(a), (b), (c) and Corollary 20 with certain and with uncertain cost are proved, for normal data without any assumption about the law. I found no error in the statements or in the proofs of `app:generic`.** No `sorry`, and only the three standard axioms (checked for all names below in one file that imports them together with the `Multiply` and `Loss` files). Text checked is `main_20261226_rewrite_v4.tex`.

## What is proved

| Paper | Lean name (`SL.`) | File | Assumed, not proved | Different from the printed text |
|---|---|---|---|---|
| Theorem 19(a) | `Ell.generic_certain` | GenericA | nothing | `T` need not be a tail, every real `ε` |
| 19(a), "in particular it fails at the decision of one size" | `Ell.generic_certain_one_size` | GenericA | nothing | every real `ρ` |
| 19(a), "then `q ≠ π` for every choice of its dual prices" | `Ell.generic_certain_shares` | GenericShares | `T > 0`, true for every tail with `T' < 0` | Also gives `W > 0`, so `q` is defined. Uses Theorem 17(a) from MultiplyShares |
| Theorem 19(b) | `Ell.generic_uncertain` | GenericB | nothing | Encoding below |
| Theorem 19(c) | `Ell.generic_given_rhs` | GenericC | nothing | every real `ρ` |
| Corollary 20, certain cost, and the sentence on compact `Z` | `Ell.one_size_suboptimal` | GenericCor | `NiceTail T` | `C(s') ≤ cᵀz'` is written as "`z'` is feasible for `RC(s')`" |
| Corollary 20, uncertain cost, same with compact `Z` | `Ell.one_size_suboptimal_uncertain` | GenericCorB | `NiceTail T` | Encoding below |
| Corollary 20, certain cost, normal data | `Ell.one_size_suboptimal_normal` | GenericNormal | nothing | none |
| `NiceTail` for the normal tail | `niceTail_normal` | GenericNormal | nothing | |
| `NiceTail` is no extra assumption | `niceTail_of_law` | GenericNormal | mean 0, variance 1, `T` twice continuously differentiable, `T' < 0` | Chebyshev's inequality is proved |
| Second exception of `app:generic` | `exception_kink` | GenericKink | `NiceTail T`, `ρ > 0` | Cost `-k` with any `k₁ > 0`, so the set is open in all of `(b, c)` |

**Encoding of the uncertain cost.** `Ell.ext` is the problem of the text, "minimize `t` subject to `(c + A₀u)ᵀz ≤ t`", as an instance of the same structure `Ell` in the `n + 1` variables `(z, t)`. The cost constraint is one more uncertain constraint (`none`), `t` is not restricted by `Z`, the cost vector picks `t`, and "for almost every" is over `b` and the mean cost `c`. Test, total risk and `RC(s)` are the definitions of `Ell.lean`, which needs no correction.

**Where the Lean proof differs, not because a step is wrong.** Theorem 19(a), (b) use no submanifolds. Slacks replace `b` as coordinates, so the bad pairs are the image of a null set under a differentiable map of `R^(L+n)` into itself. In the corollary the value function is an infimum over a countable dense set of decisions, which makes it measurable at once. The lemma of Farkas and Lemma 16 are not needed.

## Suggested changes (none is a correction of an error)

1. **`main.tex` is older than v4 here.** It still has the earlier corollary ("infinitely differentiable", all spreads positive, `s(z')`), while `parts/06_mult.tex` has the text that was checked. Rebuild it.
2. **A shorter second case in the proof of the corollary.** The argument for total risk below `ε` that `c` is outside `E_T` never uses the total risk. Replace the three sentences from "If $c\in E_{\mathcal T}$, then again" to "Let now $c\notin E_{\mathcal T}$." by
   > The argument above that excludes $c\in E_{\mathcal T}$ does not use the total risk, so $c\notin E_{\mathcal T}$ outside a null set.
3. **The corollary is stronger than stated** (optional). The proof uses only that $z_0$ is feasible for $\RC(\rho\ones)$. One can add after the corollary
   > The proof does not use that $z_0$ is optimal for $\RC(\rho\ones)$, so the same improvement exists at every feasible decision with these properties.

## Not done
- The first exception of `app:generic` is not in Lean. I checked it by hand and it is right (the test passes exactly if $k_2/k_1\ge1/(1+\rho\tau)$).
- That decisions of one size with two tight constraints and positive spreads occur on a set of pairs `(b, c)` of positive measure is not in Lean. The paper supports it with the random problems of `app:check`, which I did not check.
- Part (c) of the proposition on the joint violation (`prop:joint`, `V` in place of `R`, which cites these proofs) was not on the list and is not checked.

**For `SingleLevel.lean`**, which I did not edit, add `GenericShares, GenericNormal, GenericKink`. They import the other nine `Generic` files (`Basic, A, B, C, Local, Descent, Value, Cor, CorB`).
