# Referee report on theory_general.md (Theorems 10-14, Corollaries 1-3, newsvendor lemma, Proposition 15)

17 December 2026. Written by an AI agent. No person has checked it. Full corrected statements and proofs: repaired.md. My view of Theorems 12 and 14(a) from before I opened T5: notes_before_T5.txt.

## Verdict

The structure holds. No main theorem is wrong at its core. One statement is false as written (14(a), and Corollary 2(a) with it), one formula rests on a citation that does not cover it (formula (1) in Section 3, now proved), and several sentences about the three examples do not follow from the theorems.

| Result | Verdict | What must change |
|---|---|---|
| 10(a), (b), (d) | Correct | (a): cap < 1; a minimizer may not exist |
| 10(c) | Correct for the infimum only | The cut set can miss the target slightly |
| 11 | Correct as stated | Proof: Rockafellar-Wets 14.60 does not apply directly. Direct proof given |
| Formula (1), joint count | **Gap**, repaired | The cited 2014 theorem is for one row. Lemma A proves (1) for rows linear in u |
| 12(a) | Correct with added hypotheses | Cap inactive at z0; which normal cone if Z(x) is not convex; a constraint qualification per context |
| 12(b) | Correct identity | Not unique. A term can also be absorbed by the normal cone |
| 13(a) | Correct as stated | Analytic is essential, "smooth" is not enough. New (a') needs continuity only and gives an open set |
| 13(b) | Correct | - |
| 14(a) | **False as stated**, repaired | Needs s_0 > 0 almost surely. t free and in no other row |
| 14(b) | Correct | - |
| Cor. 1, 2(b), 3 | Correct | - |
| Cor. 2(a) | **False as stated**, repaired | "Only if" needs s_0 > 0 almost surely |
| Newsvendor lemma, Prop. 15 | Correct | - |

T5 lists 14(a) as confirmed. I disagree. On Theorem 12, T5 says only "confirmed". It also says that the cited theorems were checked from memory, and that is where the gap is.

## Evidence

| Claim | Status | Evidence |
|---|---|---|
| 11: loss = smallest average gap | VERIFIED | 7 exact integer programs (Gurobi), both sides by separate routes, equal to 6 digits. Unbounded goal with infinite variance: equal. checks/a11.txt |
| 11 fails as "=" with finitely many contexts | VERIFIED | Same runs: 0.0167 < 0.0191 in the first. a11.txt |
| Formula (1), three rows, normal and t(4) | VERIFIED | Finite differences agree to 4e-11. a12.txt |
| Four terms add up, signs | VERIFIED | Derived, and to 1e-10. a12.txt |
| A failed test gives a gain | VERIFIED in 4 cases | Step along the residual improves the goal at the same violation. a12.txt |
| 14(a), s_0 = 0 possible | REFUTED | Claimed gain 0.347, true gain 0. a14a.txt |
| 14(a), nondecreasing hazard, eta q below the cap | VERIFIED | 12 of 12 cases, equality for exponential tails. a14a.txt |
| 14(a) without its hazard condition | Fails, as expected | t(3): bound 0.255, best promise 0.228. t(5) passed all cases tried. a14a.txt |
| 14(a) if eta q exceeds 1 (wide spreads) | Does not apply | Corrected bound with r = min(cq, cap/eta) holds in 12 of 12 cases with nondecreasing hazard. a14a.txt |
| 13(a) for smooth data ("Proved for smooth problems" in the outline) | REFUTED | Smooth prices, zero gain on half the contexts. smooth.txt |
| 13(a) across a change of active set | Fails, as the statement allows | misc.txt, part F |
| Lemma, Cor. 1, 2, 3(portfolio part by derivation), 10(d), 14(b), Prop. 15 | VERIFIED | misc.txt. Corollary 3 by derivation only |

## Do the hypotheses hold for the three examples?

| | Newsvendor | Portfolio | Inventory |
|---|---|---|---|
| No atoms in the contexts | yes | yes | yes |
| One size below the cap | yes, at most 0.25 of 0.3 | yes, 0.132 of 0.3 | NOT CHECKED |
| V differentiable at one size, (1) | yes, if t >= -c'z is a certain constraint | yes by Lemma A (not tested on these data) | **no** |
| Independence needed for 13(a) | NOT CHECKED (the price test fails clearly) | yes, 40 of 40 contexts | NOT CHECKED |
| Real-analytic z0 and V | not shown | moments yes; z0 and V not shown; active set changes | not shown |
| 14(a) | does not apply | does not apply (14 rows) | does not apply (s_0 = 0) |

**Most serious: the inventory.** The file treats only the promise row as certain. In my 30 contexts 0 to 10 of the 20 other rows are also tight with no uncertainty left, and they carry a median of 61% of the dual price of those rows (examples.txt). V jumps there. So test (2) and the 0.8% formula compare one size only with rules that keep all these rows certain. So "0.8% predicted, 0.6% found" cannot be read as a check of the theorem: the search was free to make these rows uncertain, the formula gives them weight zero.

**Portfolio: "Contexts matter little" is not supported.** The number 0.03 comes from the sum of single risks, but the target is the joint count. With the joint count P(budgets hold | cost at its limit) runs from 0.07 to 0.72 (10% and 90% quantile) over the file's 40 contexts. Moving only the promises between contexts, with all decisions fixed, gains 0.0070 (examples_seed77.txt). That is about a fifth of the 0.032 the file found in total. The formula gives 0.0018 for this part.

**Newsvendor: "true mean and covariance" is not accurate.** The script uses the mean and spread before demand is cut at 0. For 40% of the products this matters. With the true moments of the demand the promise of one size is -1.363 instead of -1.393, so the gain is 0.330 instead of 0.299 (my contexts). The conclusion stays.

**Theorem 10(d), "three quarters of 40 contexts":** true at the one-size decision (30 of 40). At the best rule, which the theorem is about, it is 40 of 40 (cmp_portfolio_copy.txt).

**What rests on a theorem:** every set is a choice of orders (newsvendor); one size is not optimal there for the promise (12(a) and the failed price test); zero fourth source in the newsvendor; the portfolio gain is possible in every context tested (13(a'), numerical independence check). **What rests only on numbers:** all sizes of gains, the ranking of sources, everything about the inventory, "best rule" in portfolio and inventory (local search).

## Significance

- **One line from known facts:** 10(a) (a definition), 12(a) (first-order condition of 11), 12(b) (algebra), 14(a) (a tangent line; it is Theorem 4 with contexts as rows), 14(b), 15, Corollaries 1 and 3.
- **Known tools, useful combination:** 11.
- **Some content:** Lemma A for joint rows, 13(a), Corollary 2(b), the newsvendor lemma.
- The four-term decomposition should be sold as a diagnostic, not as "where the gain comes from". It does not split the gain.

## Open

1. A person should read repaired.md, first the five steps listed at its top.
2. Real-analyticity of z0 and V for any example. 13(a') avoids the question.
3. A first-order test for the inventory that allows certain rows to become uncertain.
4. Books quoted from memory: Rockafellar-Wets (6.12, 6.14, Chapter 14), Lyapunov, Uryasev 1994. The van Ackooij-Henrion papers were seen only through the author's slides.
5. The portfolio and inventory searches of the file were not repeated, except goal A of the portfolio.

Run: `checks/run.sh name.py` writes name.txt. One core, about 1 minute at most.
