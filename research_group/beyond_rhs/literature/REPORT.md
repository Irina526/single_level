# Literature for "beyond the right-hand side" (member: literature)

*Written by an AI agent on 25 December 2026. No person has checked it. Nothing outside this folder was changed.*

**Tags.** VERIFIED: I (or one of my three forks, named in the table) opened the source and the statement is at the
locator given. Page numbers are those of the copy read, which is named. ABSTRACT ONLY / METADATA ONLY: only the
abstract or the bibliographic record was seen. NOT OPENED. SECONDARY: what another opened paper says about the source.
"from memory, not read": recollection, to be checked. OWN: my own reasoning or calculation, in no source.
"Not found" means not found by the searches listed in Section 6. It does not prove that a result is new.

**Words used.** A *row* is one uncertain constraint. The *spread* of a row is its standard deviation at the decision.
The *slack* of a row is the number of spreads by which it holds on average. A *size* is the number of spreads against
which a set protects a row. *One size* is the ellipsoid of the true mean and covariance with one size for all rows.
*Total risk* is the sum of the violation probabilities of the rows. *Joint violation* is the probability that some
row fails. `eps` is the allowed risk. `Phi` is the standard normal distribution function. `eta` is the squared ratio
of the mean of the uncertain coefficients to their spread (`mu' Sigma^{-1} mu` for mean `mu` and covariance `Sigma`).
Our claims: **(1)** several uncertain rows, one size is suboptimal for almost every cost, the loss is `W x KL(price
share || risk share)`. **(2)** Data that multiply the decision, elliptical data: for a total-risk target the best set
is one size for each row, the first-order test is price share = risk share with price = dual price x spread at the
decision, the cost is not convex in the sizes, far gains exist. **(3)** Rows nonlinear in the data: nothing yet.

---

## 1. Verdict

### 1.1 Linear case (data multiply the decision, claims (1) and (2))

**Known, must be cited, do not present as a result.**
- *Proposition `prop:reduction` (one size for each row is enough for the total risk) is a known reformulation.* One
  elliptical row is a second-order cone constraint "mean + quantile x spread <= 0" (Calafiore and El Ghaoui 2006,
  Theorem 2.1; Henrion 2007, Lemma 2.2; normal case: Kataoka 1963 and van de Panne and Popp 1963, by secondary
  sources). With one risk level for each row under a sum constraint it is the *optimized Bonferroni approximation*,
  stated with uncertain coefficients (Xie, Ahmed, Jiang 2022, Lemma 1 and form (19)). For independent normal rows
  the same form with a product in place of the sum is *exact for the joint violation* (Cheng and Lisser 2012, by a
  secondary source; Cheng, Houda, Lisser 2014 preprint, Theorems 1 and 3, also for rows coupled by an Archimedean
  copula). Control: Vitus and Tomlin 2011, program P4.1. All VERIFIED except where marked.
- *One row: the calibrated ellipsoid is exact.* Calafiore and El Ghaoui 2006, Theorem 2.1 with Remark 2.4 ("a
  complete equivalence between these two paradigms, at least for the simple ellipsoidal model"), is the right
  citation for topic (f). Also Henrion 2007, Lemma 2.2; the book "Robust Optimization" (2009), Example 2.4.5; the
  group's own paper (arXiv 2305.19225 v7, Proposition 2.1) for the conditional-value-at-risk form; and, in the
  language of structural reliability, arXiv 1409.8593 v4, eq. (28) to (30) (row G5). VERIFIED.
- *The ingredients of the price.* "Gradient of the cost in the risk of a row = dual price / density" is Ono and
  Williams 2008, eq. (24), (25), (30), for right-hand sides. With uncertain coefficients, the e-companion of
  "Data-driven robust optimization" (arXiv 1401.0212 v2, EC.3, eq. (EC.15)) weighs each row by "the shadow price
  of the j-th constraint" times the derivative of the support function in the level, which contains the spread at
  the current decision. It is a heuristic step with a trust region. VERIFIED.
- *The rule in words.* "At the optimum the marginal cost of risk is equal across the pieces, not the risk itself"
  is in the group's own paper (arXiv 2305.19225 v7, Section 2.4, p. 11), with Example 2.1 = Example `ex:two`.
- *One price of risk* (Theorem `thm:price`): a single multiplier on the sum of stage risks, found by root finding,
  with the remark "a duality gap exists in general unless Problem 2 is a convex optimization problem", is Ono,
  Pavone, Kuwata, Balaram 2015. Cite next to Everett. VERIFIED.
- *The gradient of the joint violation* (Lemma `lem:gradV`) is a special case of surface-integral formulas known
  since about 1990 (Uryasev, IIASA WP-91-38, VERIFIED; journal papers of 1994, 1995 and Kibzun and Uryasev 1998 NOT
  OPENED). For linear rows and normal data: van Ackooij and Henrion 2017, Theorem 5.1, and for a normal coefficient
  matrix van Ackooij, Henrion, Möller, Zorgati 2011, eq. (6), which also is the source for "the dependence between
  the rows changes with the decision". VERIFIED. The lemma can stay as a self-contained proof under weaker
  conditions (no compactness, rows may be parallel). It must not be called new.

**Not found (appears new).**
- "One size is suboptimal for almost every cost." The literature says "conservative", "can be", "non-negligible".
- Any formula or bound for the gain of an optimized split over the equal one (no divergence, no shares, no bound in
  dual prices). Gains are reported by experiment only (8 to 12 %, up to 25 %, 26 %, 100 of 100 runs).
- The first-order test "price share = risk share" as a statement of optimality that is read off the one-size
  solution, with price = dual price x spread at the decision.
- "Far gains" (a decision that collapses the spread of a row). Nearest: nonconvexity examples and the remark that
  two-stage schemes can stop at non-optimal points (Vitus and Tomlin; Xie et al., Example 5).
- The no-gap statement of Theorem `thm:price` for contexts without atoms, in this literature. (Aumann and Perles
  1965 NOT OPENED, so I cannot say what is there.)

**What threatens novelty.**
1. Xie, Ahmed, Jiang 2022: formulation, exactness, hardness and convexity for uncertain coefficients.
2. Cheng and Lisser 2012 and the 2014 elliptical extension: one quantile for each elliptical coefficient row.
3. arXiv 1401.0212, Section 3.2, Theorem 13 and EC.3: levels as decision variables with uncertain coefficients,
   bi-convexity, first-order step with shadow prices.
4. The group's own paper, Section 2.4: one-row result, three of the four sources, the rule in words, the example.
5. A limit that a referee can raise: as `eps -> 0` with light tails, every row sits at the same number of spreads to
   first order, and the Bonferroni split with *fixed* shares has the same limit as the exact problem (Deo and Murthy,
   arXiv 2504.07728, Theorem 3.1, Example 5 and Theorem 5.2; Blanchet, Jorritsma, Zwart, arXiv 2407.11825, Theorem 1).
   So the gain of a learned set over one size is an effect of fixed `eps`, and its relative size vanishes as
   `eps -> 0` for light tails. With heavy tails the limit depends on the shares. VERIFIED (statements); the reading
   in terms of sets is OWN. This agrees with the draft's own formula (loss relative to the cost of protection falls
   with the size) and should be said in the paper before a referee says it.

### 1.2 Nonlinear case (claim (3))

- **No theorem found** that compares one calibrated ellipsoid with the best set for a row nonlinear in the data.
- **The effect is published in one example, without the reading.** Lubin, Bienstock, Vielma (arXiv 1507.01995 v2,
  Lemma 18 and example (80), pp. 19 to 21): for one row quadratic in two normal data the smallest safe ball gives a
  box that "touches the boundary of the exact feasible set at the corners", and "we are not aware of any theoretical
  guidance on choosing a smaller value of Gamma". So one size with a fixed shape is exact for one cost direction
  only. Our fork's calculation on this example (OWN, script in Section 5) gives a loss of 0 / 3.9 / 11.3 / 30.5 % at
  `eps` = 10 % for four costs, and 0 / 1.5 / 5.1 / 17.8 % at 1 %. What gains is the shape, not a size for each row.
- **The classical name for "one ellipsoid of the linear size with a nonlinear row" is the first-order reliability
  method of structural engineering.** In that literature the *design point* is the failure point nearest to the
  mean in standard normal space, its distance `beta` is the *reliability index*, and the failure probability is
  taken as `Phi(-beta)`, which is exact if the row is linear in normal data (VERIFIED in two opened secondary
  sources, rows G5 and G6). A robust constraint over the ball of radius `beta` says exactly "reliability index at
  least `beta`"; for linear rows this identity between the ellipsoidal robust constraint and the chance constraint
  at level `Phi(beta)` is written out in the language of structural reliability in arXiv 1409.8593 v4, eq. (28) to
  (30). The second-order method corrects `Phi(-beta)` by a factor built from the curvatures of the failure surface
  at the design point and is exact as `beta -> infinity` (formula of Breitung 1984 as stated in the documentation
  of an open reliability library, row G6; the 1984 paper itself NOT OPENED). In optimization the same two steps are
  proved in Tong, Subramanyam, Rao 2022: the ellipsoid of size `Phi^{-1}(1 - eps)` is safe for a row concave in
  the data (Proposition 3.1; also arXiv 1401.0212 v2, Theorem 1(a)), the first-order form is exact in the limit
  `eps -> 0` (Theorem 3.4; Deo and Murthy, Theorem 3.1), and the correction is a curvature factor at the most
  likely failure point (Theorem 4.1), which depends on the decision. So "the calibrated ellipsoid is not exact
  for a nonlinear row, and the error is curvature" is classical. What I did not find in either literature is a
  statement about the *best set*, or about the cost of using one size.
- **Calibrating one size at the decision for a nonlinear row is a published heuristic** (Yanıkoğlu and den Hertog
  2013, Algorithm 1 and Section 3.3.2; Rao, Yang, Zhong, Zhou 2024, Section 5, where the coverage size is 8.67 and
  the decision-calibrated size 0.57). No optimality statement in either.
- **The set that any decision induces** covers nonlinear rows: Hong, Huang, Lam 2021, Section 2.4.1. VERIFIED. The
  draft's citation "This construction is known" is correct.
- **Gradient.** For a row convex in the data and normal data the gradient of the probability is an integral of the
  gradient of the row over the boundary of the failure set (van Ackooij and Henrion 2014, Theorem 2.2). There is no
  single critical scenario unless the row is linear in the data. So the "fourth source" of Theorem `thm:test`(c) is
  generically present for nonlinear rows, also with one row. (The last sentence is OWN.)
- **New in our claims:** nothing is claimed yet. A theorem that names the best set for a nonlinear row, or the cost
  of one size, would be new as far as I can see.
- **Must cite if the paper says anything on nonlinear rows:** Lubin, Bienstock, Vielma (the example); Yanıkoğlu
  and den Hertog 2013 and Rao et al. 2024 (one size calibrated at the decision); arXiv 1401.0212, Theorem 1 (concave
  rows); Tong, Subramanyam, Rao 2022 with one structural-reliability reference (first-order and second-order
  estimates); van Ackooij and Malick 2019 (convexity for a quadratic row); Hong, Huang, Lam 2021, Section 2.4.1.
- **Threat:** a referee can say "known in an example" (Lubin et al.) and "this is first-order against second-order
  reliability".

### 1.3 Convexity

- **"Not convex" must say in which variables.** Four different statements are in the literature.
  (i) *In the pair (decision, risk levels):* not convex in general, said many times (Nemirovski and Shapiro 2006,
  Remark 2.1: "destroys the convexity"; Chen, Sim, Sun, Teo 2010; Zymler, Kuhn, Rustem 2013; Xie et al., Lemma 1
  "bi-convex" and Theorem 4 "strongly NP-hard"; arXiv 1401.0212, Theorem 13 "bi-convex"; Hanasusanto et al. 2017;
  arXiv 2604.04602: the product of spread and normal quantile "remains nonconvex even for" risks below 0.5).
  (ii) *In the risk levels, right-hand side only:* convex for normal data and total risk <= 0.5 (Ono and Williams
  2008, Theorem 1; Xie et al., Theorems 6 and 10).
  (iii) *In the decision, one row:* convex for every elliptical law and risk < 1/2 (Henrion 2007, Proposition 2.1,
  with nonconvex cases in Proposition 2.2).
  (iv) *In the decision, several rows with uncertain coefficients:* convex only above a probability threshold
  ("eventual convexity"). Independent normal rows: joint probability above `Phi(max{sqrt 3, u*})`, `u*` growing with
  the mean-to-spread ratio (Henrion and Strugarek 2008, Theorem 5.1), improved to
  `Phi((r + sqrt(r^2 + 8))/2)` with `r = max_k ||mu_k||/sqrt(lambda_min(Sigma_k))` (Cheng, Houda, Lisser preprint,
  Corollary 3: 0.921 at mean zero). Any
  covariance, centered normal `m x n` matrix: above `Phi(sqrt(mn + 1))` (van Ackooij and Malick 2019, Proposition
  5.1). Total risk with normal coefficients and a constant right-hand side: convex for small `eps` (Xie et al.,
  Theorems 5 and 9). All VERIFIED in the copies named in the table.
- **Consequence for the draft.** The example `C(s) = -b/(a + s sigma)` is concave in the size, but the same cost is
  convex in the *risk level* of the row for all sizes `s >= (-(a/sigma) + sqrt((a/sigma)^2 + 8))/2`, and the set of
  decisions with risk at most `P` is an interval (OWN, checked numerically, Section 5). More generally the risk of a
  normal row with a constant right-hand side is a convex function of the decision wherever its slack is at least
  `kstar = (sqrt(eta) + sqrt(eta + 8))/2`, and this bound cannot be lowered in general (OWN, checked numerically in
  dimensions 2, 3, 5, Section 5). So for normal data, coefficients affine in the decision, constant right-hand
  sides and a convex set `Z`: if the total-risk level is at most `Phi(-kstar)` (7.9 % at `eta = 0`, 2.3 % at
  `eta = 1`, 0.3 % at `eta = 4`, 4e-8 at `eta = 25`) the problem is convex in the decision, a passed first-order test
  is sufficient, and there are no far gains *when the test passes*. (Rows whose right-hand side depends on the
  decision: NOT CHECKED.) Far gains can live where the mean of the
  coefficients is large against their spread, or `eps` is large. The draft's sentence "A passed test proves that one
  size is optimal only in the convex case" can now name the convex case.
- **Possible slip in a source, NOT CHECKED against the journal.** The threshold printed in Theorem 9 of the 2018
  preprint of Xie et al. (`eps <= 1/2 - 1/2 erf(sqrt(eta) + sqrt(eta + 0.75))`, 0.110 at `eta = 0`) is not what its
  proof gives. The proof step needs `Phi^{-1}(1 - eps) >= 2 sqrt(eta) + sqrt(4 eta + 3)`, that is `eps <= 0.0416` at
  `eta = 0` (the Henrion and Strugarek level). In the one-row case the lifted set in (decision, risk level) is
  convex exactly up to 0.0786, so the proof route cannot reach 0.110. The conclusion "the set of decisions is
  convex" is not contradicted by a two-row test up to 0.157. Do not quote 0.11.
- **Nonlinear rows.** The chance constraint of a row quadratic in normal data is not convex at probability 0.545
  (Lubin et al., Section 6.1) and convex above `Phi(sqrt(m + 2))` (0.977 for `m = 2`; van Ackooij and Malick 2019,
  Proposition 5.2). Any convexity statement for claim (3) needs such a threshold.
- **New in our claims on convexity:** nothing as a fact. The concave one-row example and "far gains" are new
  illustrations. The numbers of the far-gain trial should be placed against the thresholds above (open item).
- **Must cite:** Nemirovski and Shapiro 2006, Remark 2.1; Xie, Ahmed, Jiang 2022; Henrion 2007; Henrion and
  Strugarek 2008; van Ackooij and Malick 2019; Ono and Williams 2008 (right-hand side).
- **Threat:** the sentence "the cost is not convex in the sizes" reads as a finding. It is a known fact in other
  variables, and a referee who knows eventual convexity will ask why the problem is not simply solved as a convex
  program in the decision when `eps` is small.

### 1.4 Bibliography check in one paragraph

All seven entries written from memory have **correct bibliographic data** (Crossref, Section 3). **One is cited for
something it does not contain:** Rockafellar and Uryasev 2000 prove differentiability of the excess in the threshold
only, not the gradient in the decision. Everett 1963 and Aumann and Perles 1965 could **not be opened** (publishers
refused), so their content is NOT CHECKED. The two van Ackooij and Henrion papers, Rockafellar and Wets (Theorem 6.12
and Chapter 14) and Hong, Huang, Lam (Section 2.4.1) say what the draft cites them for. The internal note "the four
sources are the four conditions of the LRO paper" is **refuted as exact**: three match, the fourth differs.
Corrected and new entries: `refs_checked.bib`.

---

## 2. Table of sources

One table. Groups: A risk split among rows, B convexity, C gradients, D rows nonlinear in the data, E learned sets,
F one row exact, G limits for rare events and structural reliability. "Read" names who read it: me (M) or a fork
(a, d, e). Longer quotes for groups A, D, E are in `notes_a.md`, `notes_d.md`, `notes_e.md` (same folder).

| # | Source (copy read) | Exact statement and locator | Read from source | Relevance to claims (1), (2), (3) |
|---|---|---|---|---|
| A1 | Xie, Ahmed, Jiang, "Optimized Bonferroni approximations of distributionally robust joint chance constraints", Math. Programming 191(1):79-112, 2022. Preprint of 23 May 2018 (optimization-online 2017/02/5860). Journal refused (Springer, HTTP 503) | Rows `a_i(x)' xi_i <= b_i(x)`, `a_i(x) = A^i x + a^i`: uncertain coefficients included (p. 2). Set `Z_B` (5): individual constraints with risks `s_i`, `sum s_i <= eps`, the `s_i` "design variables". Thm 1 (p. 7): `Z_O ⊇ Z ⊇ Z_B ⊇ Z_I` (`Z_I` = equal split). Thm 3: `Z = Z_B` if the ambiguity set is separable over rows. Lemma 1 (p. 11): "a bi-convex program. This confirms the statement in [26] that ... 'destroys the convexity.'" Thm 4: "It is strongly NP-hard to optimize over set Z_B." Thm 5 (p. 13): moments, constant right-hand side, `eps <= 1/(1+(2 sqrt(eta)+sqrt(4 eta+3))^2)`: "set Z_B is convex". Thm 6: right-hand side only, `eps <= 0.75`. Thm 9 (p. 17): normal coefficients, constant right-hand side, `eps <= 1/2 - 1/2 erf(sqrt(eta)+sqrt(eta+0.75))`: "the set Z_B is convex" with form (19); "≈ 0.11" at `eta = 0`. Example 5: `Z_B` "non-convex when eps = 0.50, 0.75". p. 3: "Much less is known about the case A^i != 0" | VERIFIED (preprint; a, Thm 5 and 9 with proofs re-read by M) | **Anticipates the formulation of (2)** and qualifies "not convex". No statement that the equal split is generically suboptimal, no gain formula, no optimality condition in dual prices. Thm 9 threshold: see 1.3 |
| A2 | Nemirovski, Shapiro, "Convex approximations of chance constrained programs", SIAM J. Optim. 17(4):969-996, 2006. Authors' copy of the article | Remark 2.1, p. 977: "It would be very attractive to treat these quantities in (2.15) as design variables ... Unfortunately, such an attempt destroys the convexity of (2.15) and thus makes the approximation seemingly intractable. The simplest way ... is to set (2.16) alpha_i := alpha/m". About the approximation (2.15), constraints general in the data | VERIFIED (a, re-verified by M) | Origin of "equal split, because optimizing destroys convexity". Supports nonconvexity in (2). Nothing on how much the equal split loses |
| A3 | Chen, Sim, Sun, Teo, "From CVaR to uncertainty set: implications in joint chance-constrained optimization", Oper. Res. 58(2):470-485, 2010. Preprint optimization-online 2007/01/1562 | p. 3: "we do not know of any systematic approach for selecting better allocation of the safety factors". p. 16: "the problem becomes non-convex and possibly intractable if eps_i are made variables"; for fully correlated rows "the least conservative choice ... is eps_i = eps/m". Abstract: "more than 8-12% improvement" | VERIFIED (preprint; a) | Supports nonconvexity. In the fully correlated example the equal split is the best Bonferroni split: claim (1) needs its nondegeneracy conditions. No formula |
| A4 | Zymler, Kuhn, Rustem, "Distributionally robust joint chance constraints with second-order moment information", Math. Programming 137(1-2):167-198, 2013. Preprint optimization-online 2010/08/2707 | Sec. 3.1: finding the best split "is nonconvex and believed to be intractable"; "The Bonferroni approximation can be overly conservative even if eps is chosen optimally." Thm 3.6: the worst-case CVaR approximation "is essentially exact if alpha is treated as a decision variable". Sec. 3.7: "merely biconvex". Gain "up to 25%" | VERIFIED (preprint; a) | Supports nonconvexity for uncertain coefficients (moment ambiguity). Exactness needs one scaling for each row. No generic statement, no formula |
| A5 | Ono, Williams, "Iterative risk allocation: a new approach to robust model predictive control with a joint chance constraint", Proc. 47th IEEE CDC, 2008, pp. 3427-3432 | Theorem 1: the problem over the risk allocation "is a convex optimization if the objective function of Problem 3 ... is convex and Delta <= 0.5". Normal data on the right-hand side only. Eq. (24), (25), (30): `dJ*/d delta = (dJ*/dm)(dm/d delta)`, `dm/d delta = -1/p(m)` with `p` the density, `dJ*/dm` from the dual of the lower-stage program. Uniform allocation has "non-negligible conservatism". "The weakness of IRA is the lack of the theoretical guarantee" | VERIFIED (a) | Right-hand-side ancestor of the price share (dual price / density). Never states the rule, a share or a loss. Not about uncertain coefficients |
| A6 | Ono, Williams, Blackmore, "Probabilistic planning for continuous dynamic systems under bounded risk", J. Artif. Intell. Res. 46:511-577, 2013 (arXiv 1402.0579) | Lemma 4 (p. 536): convex for risks <= 0.5. Sec. 7: optimized allocation "results in less cost than the fixed risk allocation approach in all the 100 runs" | VERIFIED (a) | Experiment only. No theorem that uniform is worse |
| A7 | Vitus, Tomlin, "On feedback design and risk allocation in chance constrained control", Proc. 50th IEEE CDC-ECC, 2011, pp. 734-739 | Program P4.1: rows `a_i'X + beta_i nu_i <= b_i`, `beta_i = Phi^{-1}(1 - delta_i)`, `nu_i` the standard deviation of the row as a function of the controller. "beta_i and nu_i being involved in a multiplicative constraint". "there is no guarantee that this risk allocation is the optimal risk allocation for the original problem". "a 26% relative improvement" | VERIFIED (a) | **Closest structural precedent for (2)**: normal data, total risk, one quantile for each row, spread changed by the decision. No first-order rule, no shares, no far-gain example |
| A8 | Barbosa, Löfberg, "Stochastic model predictive control with online risk allocation and feedback gain selection", arXiv 2604.04602 v1 (2026) | Sec. III-C: "the product ||c(M)|| Phi^{-1}(1 - gamma) ... remains nonconvex even for gamma in [0, 0.5]". Two-stage methods offer "no guarantee of convergence, even to a local optimum" | VERIFIED (a) | Direct statement of the nonconvexity in (2). Supports |
| A9 | Pilipovsky, Tsiotras, arXiv 2009.09554 v2; Priore, Oishi, arXiv 2302.01863 v2; Paulson et al., arXiv 1506.08471 v1 | "the constraints are bilinear"; a random control matrix with risk allocation "elicits a biconvex constraint"; "nonlinear dependence on Sigma_x, implying that they are nonconvex" | VERIFIED (passages only; a) | Same structure in control. Supports nonconvexity |
| A10 | Ono, Pavone, Kuwata, Balaram, "Chance-constrained dynamic programming with application to risk-aware robotic space exploration", Autonomous Robots 39(4):555-571, 2015. Author copy | One dual variable `lambda` for all stages and states on the constraint "expected number of stage failures <= Delta", found by root finding. Sec. 4.3: "a duality gap exists in general unless Problem 2 is a convex optimization problem". Theorem 2: bounds on primal and dual errors | VERIFIED (a) | **Precedent for Theorem `thm:price`**. No no-gap result for atomless contexts. Cite next to Everett |
| A11 | Cheng, Houda, Lisser, "Second-order cone programming approach for elliptically distributed joint probabilistic constraints with dependent rows", preprint optimization-online 2014/05/4363. Journal of final publication NOT CHECKED | Proposition 4 (p. 9, "a special case of Lemma 2.2 in [Henrion 2007]"). Theorems 1, 3: elliptical rows coupled by an Archimedean copula that does not depend on `x`: the joint constraint "can be equivalently written as" `mu_k'x + Psi_k^{-1}(psi^{-1}(y_k psi(p))) sqrt(x'Sigma_k x) <= h_k`, `sum y_k = 1`. Example 1, independent normal rows: `Phi^{-1}(p^{y_k})`, "given for example in [Cheng and Lisser 2012]". Corollary 3 (p. 18): convex if `p > Phi((1/2) max_k(||mu_k||/sqrt(lambda_min) + sqrt(8 + ||mu_k||^2/lambda_min)))`, 0.921 at mean zero. "generally nonconvex" | VERIFIED (preprint; a) | **Anticipates `prop:reduction` and goes further** (exact for the joint violation in these cases). The draft's "protection vectors are no longer enough in general" stays true for general dependence, but this exact case must be cited. No rule in dual prices, no gain formula |
| A12 | Cheng, Lisser, "A second-order cone programming approach for linear programs with joint probabilistic constraints", Oper. Res. Letters 40(5):325-328, 2012 | Content only through A11 | NOT OPENED (SECONDARY: A11; metadata from Crossref) | Original of "one quantile for each normal coefficient row". Cite with A11 |
| A13 | Jagannathan, "Chance-constrained programming with joint constraints", Oper. Res. 22(2):358-372, 1974; Miller, Wagner, same title, Oper. Res. 13(6):930-945, 1965 | A11, p. 3: Jagannathan "considered also the case of random constraint matrix with normally distributed independent rows" | NOT OPENED (SECONDARY: A11) | Possibly the earliest source of the split variables. A person should check |
| A14 | Chen, Kuhn, Wiesemann, "On approximations of data-driven chance constrained programs over Wasserstein balls", Oper. Res. Letters 51(3):226-233, 2023 (arXiv 2206.00231 v2) | Sec. 3: "Optimizing over all admissible choices of {eps_m} is impractical because eta_m generically displays a non-convex dependence on eps_m." Right-hand side only | VERIFIED (a) | "generically" refers to nonconvexity, not to suboptimality of the equal split |
| A15 | Hanasusanto, Roitch, Kuhn, Wiesemann, "Ambiguous joint chance constraints under mean and dispersion information", Oper. Res. 65(3):751-767, 2017. Submitted manuscript (Imperial repository) | pp. 29-30: Bonferroni with the individual risk tolerances as decision variables: "This problem fails to be convex, and we solve it approximately using a sequential convex optimization scheme" | VERIFIED (manuscript; M) | Supports nonconvexity |
| A16 | Bertsimas, Gupta, Kallus, "Data-driven robust optimization", Math. Programming 167(2):235-292, 2018. arXiv 1401.0212 v2 | Eq. (9), p. 11: "The choice eps_j = eps/m is somewhat arbitrary. We would prefer to treat the eps_j as decision variables and optimize over them". Theorem 13 (p. 29): "The constraint delta*(v \| U_eps) <= t is bi-convex in (v, t) and eps". EC.3, eq. (EC.15): "The coefficient of eps_j in the objective function is lambda_j times the derivative in eps_j of delta*(v0 \| U^{eps_j}) which is intuitively a first-order approximation to the improvement", `lambda_j` "the shadow price of the j-th constraint", coefficient contains `sqrt(v0'(Sigma + Gamma2 I)v0)`; trust region; "The upper bound ensures that we remain in a region where delta* is convex in eps_j" | VERIFIED (arXiv v2; d, e, re-verified by M) | **Nearest prior statement to "price = dual price x spread at the decision"**, with uncertain coefficients. A heuristic step. No optimality condition, no loss formula, no genericity. The draft cites the paper in Section 4 only. Repeat in Section 6 |
| A17 | Hong, Huang, Lam, "Learning-based robust optimization", arXiv 1704.04342 v2, Proposition EC.1 and Appendix EC.4.3 | Per-row ellipsoids of ONE common size against one joint ellipsoid: "f(x_joint) >= f(x_individual)". Per-row scale `k_j` = standard deviation of the row at the first-stage decision, compared numerically | VERIFIED (arXiv v2; d) | Their better baseline is exactly the draft's "one size" for uncertain coefficients. They do not let the sizes differ for the cost |
| A18 | Yuan, Li, Huang, "Robust optimization approximation for joint chance constrained optimization problem", J. Global Optim. 67(4):805-827, 2017 | Abstract by search: robust counterparts for a joint chance constraint and "a two-layer algorithm" | NOT OPENED | May optimize per-row set sizes with uncertain coefficients. Open item |
| A19 | Earlier report (not redone): SSRN 7371978 (2026), Zhang, Xu, He 2026, Switzky 1965, Hilton and Feigen 1960, arXiv 2510.16376 | See `../../literature/REPORT.md` | see there | Agree with the findings here: optimized never worse than equal, no strict or generic statement |
| B1 | Henrion, "Structural properties of linear probabilistic constraints", Optimization 56(4):425-440, 2007. Author-hosted journal version | Lemma 2.2 (p. 431): elliptically symmetric data with parameters `mu`, `Sigma`: `{x : P(<q(x), xi> <= alpha) >= p} = {x : F^{-1}(p) ||q(x)||_Sigma + <mu, q(x)> <= alpha}`. Proposition 2.1 (p. 432): `q` affine linear: convex for all `alpha` and `p > 0.5`; "recovers the classical convexity result of" Kataoka 1963 and van de Panne and Popp 1963; first statement "was shown in" Kan 2002. Proposition 2.2 (p. 433): nonconvex cases for `p < 0.5` | VERIFIED (M) | Citation for one elliptical row (convexity and second-order cone form). Supports `prop:one`, `prop:reduction` |
| B2 | Henrion, Strugarek, "Convexity of chance constraints with independent random variables", Comput. Optim. Appl. 41(2):263-276, 2008. Journal version | Theorem 3.1: `r`-concave constraint functions, independent components with `(r+1)`-decreasing densities: convex for `p > p*`. Theorem 5.1 (p. 273): `P(Xi x <= a)`, rows of `Xi` pairwise independent normal: convex for `p > Phi(max{sqrt 3, u*})`, `u* = max_i 4 lambda_max^(i) [lambda_min^(i)]^{-3/2} ||mu_i||`. Remark 5.1: `Phi(sqrt 3) ≈ 0.958`. "convexity in the general case remains an open question". Proposition 5.1: star-shaped for `a >= 0` | VERIFIED (M) | Exact threshold for (iv) of Section 1.3. `u*` is large when coefficient means are large against spreads |
| B3 | van Ackooij, Malick, "Eventual convexity of probability constraints with elliptical distributions", Math. Programming 175(1-2):1-27, 2019. HAL author version hal-02015783 | Theorem 4.1 (rows convex in `x`, elliptical data, general condition). Corollary 4.3 (normal). Proposition 5.1: `P[Xi x <= beta]`, `beta > 0`, centered normal `m x n` matrix with arbitrary covariance: convex for `p >= Phi(sqrt(mn + 1))`. Proposition 5.2: `P[(a'xi)^2 + (c'xi)^2 <= k] >= p` is convex for `p >= Phi(sqrt(m + 2))`. Introduction: before it "none of the existing results cover the simple case of uncertain affine constraints under Gaussian noise ... with general covariance". Thresholds not tight (conclusion) | VERIFIED (M) | Convexity with dependent rows and for a quadratic row. Needed for (2) and (3) |
| B4 | Laguel, van Ackooij, Malick, Ramalho, "On the convexity of level-sets of probability functions", J. Convex Anal. 29(2):411-442, 2022 (arXiv 2102.04052) | Theorem 11 ("Eventual convexity of elliptical chance constraints"), Proposition 16. Abstract and theorem list only | VERIFIED (abstract, statements of Thm 11 and Prop 16; M) | Later general form of B3. For the convexity member |
| B5 | Zhang, Lisser, arXiv 2503.24153 (2025); Nguyen, Lisser, Liu, Results in Control and Optimization 12:100285, 2023 | "improve probability thresholds of the eventual convexity" (abstract); second: title only | ABSTRACT ONLY / METADATA ONLY | Possibly sharper thresholds. Open item |
| B6 | Prékopa, "Programming under probabilistic constraints with a random technology matrix", Math. Operationsforschung und Statistik 5(2):109-116, 1974 | B2 and B3: convexity when the covariance matrices of rows (or columns) are proportional | NOT OPENED (SECONDARY: B2, B3; metadata Crossref) | Oldest convexity result for random coefficients |
| B7 | Lubin, Bienstock, Vielma, "Two-sided linear chance constraints and extensions", arXiv 1507.01995 v2 | Theorem 1 / Lemma 5: for normal data and `eps <= 1/2` the set `{(a, b, x) : P(a <= x'xi <= b) >= 1 - eps}` "is convex". Sec. 6.1: quadratic row not convex at `eps = 0.455` | VERIFIED (a, d) | See D7 |
| C1 | van Ackooij, Henrion, "Gradient formulae for nonlinear probabilistic constraints with Gaussian and Gaussian-like distributions", SIAM J. Optim. 24(4):1864-1889, 2014. WIAS Preprint 1799 | Theorem 2.2 (pp. 8-9): `g` continuously differentiable, convex in the data, `xi ~ N(0,R)`, `g(x̄,0) < 0`, growth condition: `phi(x) = P(g(x,xi) <= 0)` is continuously differentiable near `x̄`, gradient = integral over directions `v` of the unit sphere of `-chi(rho)/<grad_z g(x, rho L v), L v> grad_x g(x, rho L v)` at the boundary radius `rho(x, v)` (eq. 17). Proposition 2.1: a Slater point and `phi(x̄) > 1/2` give `g(x̄,0) < 0`. Theorem 3.2: Student version. One scalar row | VERIFIED (preprint; M) | Supports the draft's "known for one row". "Critical scenario = conditional mean" is the draft's rewriting, valid for a row linear in the data. For nonlinear rows: no single critical scenario |
| C2 | van Ackooij, Henrion, "(Sub-)Gradient formulae for probability functions of random inequality systems under Gaussian distribution", SIAM/ASA J. Uncertain. Quantif. 5(1):63-87, 2017. WIAS Preprint 2230 | Theorem 5.1 (p. 17): `phi(x) = P(A(x) xi <= b(x))`, `A`, `b` continuously differentiable, normal data, `b_j(x̄) > 0` for all `j`, any two rows of `A(x̄)` linearly independent: `phi` continuously differentiable at `x̄`, formula (40). Example 1.1: a Slater point is not enough with several rows. Introduction lists the earlier formulas (C4, C5) | VERIFIED (preprint; M) | Supports "several linear rows with normal data". Its conditions are stronger than those of Lemma `lem:gradV` (which allows parallel rows and other densities, and proves differentiability at a point only) |
| C3 | van Ackooij, Henrion, Möller, Zorgati, "On joint probabilistic constraints with Gaussian coefficient matrix", Oper. Res. Letters 39(2):99-102, 2011. Author copy | `P(Xi x <= a) = Phi^{R(x)}(beta(x))`, `beta` the vector of slacks, `R(x)` the correlation of the rows; gradient = `sum_i dPhi/dz_i grad beta_i + sum_{i<j} dPhi/dR_ij grad R_ij(x)` (eq. 6) | VERIFIED (M) | Source for the draft's sentence "for the joint violation the dependence between the rows changes with the decision". Must be cited there |
| C4 | Uryasev, "Differentiation formula for integrals over sets given by inequalities", IIASA Working Paper WP-91-38, 1991 | Gradient of an integral over a set given by `k >= 1` inequalities as a sum of volume and surface integrals; Theorem 2.1 assumes a bounded set; credits Raik and Roenko (one inequality), Simon (several), Pflug (conditional expectation form) | VERIFIED (poor text layer; M) | Lemma `lem:gradV` is a special case of this family (linear rows, no bounded set) |
| C5 | Uryasev, J. Comput. Appl. Math. 56(1-2):197-223, 1994; Uryasev, Ann. Oper. Res. 56:287-311, 1995; Kibzun, Uryasev, Stoch. Anal. Appl. 16(6):1101-1128, 1998 | Bibliographic data from Crossref and from the reference list of C2 | NOT OPENED | The journal citations for the surface-integral formula |
| C6 | Henrion, Möller, "A gradient formula for linear chance constraints under Gaussian distribution", Math. Oper. Res. 37(3):475-488, 2012 | Theorem 3.3: gradient of `P(A xi <= z)` for fixed `A` | VERIFIED (statement; M) | Right-hand side case. Minor |
| C7 | van Ackooij, Aleksovska, Munoz-Zuniga, Set-Valued Var. Anal. 26(4):887-910, 2018; Hantoute, Henrion, Pérez-Aros, Math. Programming 174(1-2):167-194, 2019 | Titles: differentiability with elliptical distributions; subdifferential under normal distribution | METADATA ONLY | Would be the citation for elliptical data in Lemma `lem:gradV`. Open item |
| C8 | Rockafellar, Uryasev, "Optimization of conditional value-at-risk", J. Risk 2(3):21-41, 2000. Author copy of 5 September 1999 | Theorem 1: convexity and continuous differentiability **in the threshold alpha**. Appendix lemma: `G'(alpha) = Psi(x, alpha) - 1`, "follows from Proposition 2.1 in Shapiro and Wardi (1994)". On the decision `x` only: "Often it is also differentiable in these variables; see Kan and Kibzun (1996), Uryasev (1995)" | VERIFIED (M) | **Does not contain the gradient of the excess in the decision that the draft cites it for.** See Section 4, change P1 |
| D1 | Ben-Tal, den Hertog, Vial, "Deriving robust counterparts of nonlinear uncertain inequalities", Math. Programming 149(1-2):265-299, 2015. CentER DP 2012-053 | Theorem 2 (p. 4): for a row concave in the data and a convex compact set, robust feasibility iff one inequality with the support function of the set and the partial concave conjugate of the row. Section 4.3: for `f(a)'g(x)`, lift `b = f(a)` and "replace U-bar by conv(U-bar)" | VERIFIED (working paper; d) | Tool for (3). No probability statement |
| D2 | Ben-Tal, Nemirovski, "Robust convex optimization", Math. Oper. Res. 23(4):769-805, 1998 | Theorem 3.2 (p. 785): a convex quadratic row with ellipsoidal uncertainty has a semidefinite robust counterpart; an intersection of ellipsoids is NP-hard (Sec. 3.2.2) | VERIFIED (d) | Tool for (3): the calibrated ellipsoid is computable for quadratic rows |
| D3 | Ben-Tal, Nemirovski, Roos, SIAM J. Optim. 13(2):535-560, 2002; Pólik, Terlaky, "A survey of the S-lemma", SIAM Review 49(3):371-418, 2007; Goldfarb, Iyengar, CORC TR-2002-04; Bertsimas, den Hertog, Pauphilet, Zhen, Math. Programming 200(2):877-918, 2023 | Theorems 2.1, 2.4 (`sqrt(2 log(6 sum rank Q_k))`), 2.5 (`pi/2`); S-lemma Theorem 2.2; rows convex in the data: "a tractable equivalent reformulation ... is out of reach in general", Proposition 5 (probability bound through the recession function) | VERIFIED (d) | Tools for (3). Convex rows: safe approximations only |
| D4 | Bertsimas, Gupta, Kallus, arXiv 1401.0212 v2, Section 3.1 and Theorem 1 | p. 9: "One might intuit that a set U implies a probabilistic guarantee at level eps only if P*(u in U) >= 1 - eps ... this intuition is false." Theorem 1 (p. 10): (a) if the support function of `U` is at least the value at risk in every direction, `U` gives the guarantee "for every f(u, x) concave in u"; (b) otherwise "there exists bi-affine functions" for which it fails | VERIFIED (arXiv v2; d, e) | **Key for (3):** the linear calibration is sufficient for concave rows, necessary only through bi-affine rows. Nothing on tightness for a given nonlinear row |
| D5 | Bertsimas, den Hertog, Pauphilet, "Probabilistic guarantees in robust optimization", SIAM J. Optim. 31(4):2893-2920, 2021. Author manuscript of 9 January 2021 | Theorem 2 (Sec. 3.3): for a row concave in the data the bound of the linear case holds, because the violation region "is contained within a half-space". Rows convex in the data excluded (p. 4). Coverage-calibrated sets "can be prohibitively large" (p. 3) | VERIFIED (manuscript; d) | Supports calibration at the decision. Bounds, not exact probabilities |
| D6 | Ben-Tal, El Ghaoui, Nemirovski, "Robust Optimization", Princeton University Press, 2009. Authors' full text | Section 1.4 (pp. 23-24): "the case of nonlinearly perturbed data can be immediately reduced to the one where the data are affinely perturbed" by lifting; Lemma 14.3.7. Section 2.3 (pp. 32-33): a ball much smaller than the support gives the guarantee. Section 4.5.5: quadratically perturbed chance constraints, safe approximations only. Example 2.4.5 (Sec. 2.4.2): independent normal perturbations and `eps <= 1/2`: the chance constraint "needs no approximation" and is "exactly equivalent to the convex constraint (2.4.25)" | VERIFIED (sections named; d, M) | Citation for the lifting, and for one linear normal row |
| D7 | Lubin, Bienstock, Vielma, arXiv 1507.01995 v2, Section 6 | Sec. 6.1: "We are unaware of any existing results on the convexity of the set H_eps ... a proof of nonconvexity for the case of eps = 0.455." Lemma 18 (p. 19): the ball with the chi-quantile radius gives "a conservative, convex approximation"; "we are not aware of any theoretical guidance on choosing a smaller value of Gamma". Example (80), p. 21: the box "touches the boundary of the exact feasible set at the corners of the box. This observation eliminates the possibility of relaxing the overconservatism ... by decreasing the size of the uncertainty set" | VERIFIED (arXiv v2; d) | **Closest prior art for (3).** One fixed shape is exact for one cost direction only. The authors do not read it as "another shape gains" and give no loss. Convexity of this row: B3, Proposition 5.2 |
| D8 | Yanıkoğlu, den Hertog, "Safe approximations of ambiguous chance constraints using historical data", INFORMS J. Comput. 25(4):666-681, 2013. Authors' version | Algorithm 1 (pp. 10-13): increase the size until the probability of the decision's own safe region reaches the target ("using I instead of BB_Omega provides a better probability bound"). Section 3.3.2: extension to rows nonlinear in the data | VERIFIED (d) | Earliest source found for "one size calibrated at the decision", also for nonlinear rows. No optimality statement |
| D9 | Rao, Yang, Zhong, Zhou, "Robust approximation of chance constrained optimization with polynomial perturbation", Comput. Optim. Appl. 89(3):977-1003, 2024. arXiv 2211.13395 v3 | Section 5, Algorithm 5.2: bisection on the size of the mean-covariance ellipsoid until the violation of the robust decision equals `eps`. Table 3: coverage size 8.6725 (violation 3.06e-4), final size 0.5703 (violation 0.0500) | VERIFIED (arXiv v3; d) | Exactly our "calibrated size" baseline for a nonlinear row. Heuristic. Must be cited as the baseline |
| D10 | Lubin, Dvorkin, Roald, arXiv 1803.08754; Dokania, Nakka, arXiv 2603.19454 v1 (2026) | "For the quadratic constraint ... no directly tractable reformulation is known. It is known to be convex only when eps_I is very small"; 2026: quadratic chance constraints through the coverage ellipsoid as a conservative approximation | VERIFIED (these sentences; d) | Evidence that no exact treatment of a quadratic row is standard |
| E1 | "Learning decision-focused uncertainty sets in robust optimization", arXiv 2305.19225 v7 (1 November 2026), Section 2.4, pp. 11-12 (the group's own paper) | Proposition 2.1: one piece, coefficients that depend on the decision, normal data, CVaR target: the feasible region "coincides with" that of the ellipsoid with the true moments and radius `phi(Phi^{-1}(1 - eta))/eta`; "no reshaping of A and no shift of b can enlarge the feasible region". Four conditions: "the conditional distribution is non-Gaussian ...; there are multiple uncertain constraints ...; the objective weighs both average and worst-case performance (gamma != 0) ...; or the guarantee is joint instead of conditional". "at the optimum the marginal cost of risk is equal across the pieces, not the risk itself". Example 2.1 (1.63, (2.13, 1.37), 6.6 %) | VERIFIED (e, quotes re-verified by M) | Anticipates the one-row statement (CVaR form, normal), three of the four sources, the rule in words, and Example `ex:two`. New in the draft against it: "almost every cost", the loss formula, price = dual price x spread, nonconvexity, far gains |
| E2 | Gupta, "Near-optimal Bayesian ambiguity sets for distributionally robust optimization", Management Science 65(9):4242-4260, 2019. Preprint optimization-online 2015/07/4983 | Theorem 2 (p. 12): an optimal set "exists if, and only if, VaR(v) is convex ... When it exists, this set is unique". Theorem 10 (p. 19): credible regions are larger by the factor `sqrt(chi2_{r,1-eps})/z_{1-eps}` | VERIFIED (preprint; e) | Smallest set for one concave row, and the loss of calibrating on coverage. One row at a time. Supports `prop:one` |
| E3 | "Optimal model selection for conformalized robust optimization", arXiv 2507.04716 v2, Proposition A.1; "Predict-then-calibrate", arXiv 2305.15686 v4, Proposition 3 | "the coverage is sufficient but not a necessary condition for the robustness"; a set with exact coverage whose robust decision is suboptimal | VERIFIED (e) | One row, uncertain objective. Same content as `prop:one` |
| E4 | Conditional robust optimization (NeurIPS 2022), arXiv 2403.04670, 2409.20534, 2310.10003, COPA 2021 (PMLR 152), arXiv 2011.09769, 2503.02173, 2402.07407 | Uncertain data in the objective only (first five), or one uncertain row. Theorems: coverage implies a bound, tractability, convergence. COPA p. 13: uncertainty in the constraints "is a natural extension" | VERIFIED (passages; e) | No theorem on when a learned set beats a calibrated one. No threat |
| E5 | "A survey of contextual optimization methods", arXiv 2306.10374 v2, Section 6 | "Most studies on contextual optimization assume that there is no uncertainty in the constraints." "A challenging problem is to learn the uncertainty set to minimize the downstream cost function." | VERIFIED (e) | Citable for the gap |
| E6 | arXiv 2304.06833 v4, Section 5; "Fast rates for contextual linear optimization", arXiv 2011.03030 v3 | "known constraint functions"; known polytope | VERIFIED (e) | Do not cover uncertain constraints. No contradiction |
| E7 | arXiv 2612.37981 v1 (22 December 2026); arXiv 2612.30058 v1 (18 December 2026) | Chance-constrained contextual optimization: coverage-based contextual sets are "conservative", one number of a decision rule is calibrated on the violation. Second: "We further characterize when the calibrated set improves worst-case regret", uncertain linear objective only | VERIFIED (pp. 1-3, theorem lists; e) | New this month. To watch. No theorem on sets, shares or several rows |
| E8 | Bertsimas, Brown, Oper. Res. 57(6):1483-1495, 2009; Natarajan, Pachamanova, Sim, Oper. Res. 57(5):1129-1141, 2009 | Coherent risk measure on a linear row = robust constraint over a set fixed by the risk measure. Read in the survey arXiv 1010.5445, p. 19 | ABSTRACT ONLY (INFORMS refused, HTTP 403); survey VERIFIED (e) | General form of "one row: the set is fixed by the risk measure" for the excess form |
| F1 | Calafiore, El Ghaoui, "On distributionally robust chance-constrained linear programs", J. Optim. Theory Appl. 130(1):1-22, 2006. Author-hosted journal version | Theorem 2.1 (pp. 6-7): for `eps in (0, 0.5]` and radial data the chance constraint is equivalent to `kappa sigma(x) + phi-hat(x) <= 0`, `kappa = nu Psi^{-1}(1 - eps)`. Section 2.1, normal data: "we recover a classical result (see [Prékopa 1995], Theorem 10.4.1)". Remark 2.4: "There exist however a complete equivalence between these two paradigms, at least for the simple ellipsoidal model". Theorem 3.1: mean and covariance only, `kappa = sqrt((1 - eps)/eps)` | VERIFIED (M) | **The citation for "one linear row with elliptical data: the calibrated ellipsoid is exact"** |
| F2 | Kataoka, "A stochastic programming model", Econometrica 31(1/2):181-196, 1963; van de Panne, Popp, "Minimum-cost cattle feed under probabilistic protein constraints", Management Science 9(3):405-430, 1963; Lagoa, Li, Sznaier, SIAM J. Optim. 15(3):938-951, 2005; Prékopa, "Stochastic Programming", 1995, Theorem 10.4.1 | As cited in B1, F1 and A1: the normal row is a second-order cone constraint and convex for `p >= 1/2`; log-concave symmetric laws | NOT OPENED (SECONDARY: B1, F1, A1; metadata Crossref) | Historical citations for the normal case |
| G1 | Deo, Murthy, "The scaling behaviors in achieving high reliability via chance-constrained optimization", arXiv 2504.07728 (10 April 2025) | Theorem 3.1: as the risk level goes to zero the optimal value and solution scale like those of a limit problem "min c(x) s.t. I(x) <= 1". Example 5 (elliptical data, uncertain coefficients): the limit problem is `x'B_k Sigma B_k'x <= const` for all `k` (eq. 12). Theorem 5.2: the Bonferroni approximation with fixed shares has the same limit for light tails ("the conservativeness ... vanishes if the distribution of xi is light-tailed"); for heavy tails the limit depends on the shares | VERIFIED (M) | **Limits claims (1), (2) to fixed eps.** In the limit every row sits at the same number of spreads (reading OWN). Must be discussed |
| G2 | Blanchet, Jorritsma, Zwart, "Optimization under rare events: scaling laws for linear chance-constrained programs", arXiv 2407.11825 (Oper. Res., in press 2026 by Crossref) | Joint constraint with random nonnegative coefficients. Theorem 1 (light tails): value scales like that of a limit problem in which every row is at the same rate level. Theorem 2: the CVaR approximation has the same limit. Theorems 4, 5 (heavy tails): ratio `1 - 1/alpha` | VERIFIED (M) | Same message as G1 for linear rows |
| G3 | Tong, Subramanyam, Rao, "Optimization under rare chance constraints", SIAM J. Optim. 32(2):930-958, 2022. arXiv 2011.06052 | Rows nonlinear in normal (or normal-mixture) data. Proposition 3.1: for a row concave in the data the half-space probability at the most likely failure point is an upper bound. Theorems 3.2, 3.3: `log P / I(xi*) -> -1`. Theorem 3.4: the first-order problem is a conservative approximation for concave rows and asymptotically exact under two more conditions. Theorem 4.1: second-order estimate = first-order probability times a factor from the curvature of the row at the most likely failure point | VERIFIED (arXiv; M) | **For (3):** the ellipsoid of the linear size is the first-order approximation, and the correction is a curvature factor that depends on the decision |
| G4 | Choi, Deo, Lagoa, Subramanyam, "Decision scaling for rare chance-constrained programs", arXiv 2603.17344 v2 | Theorem 3.1 (a decision feasible at a larger risk level, scaled, is feasible at a small one). Abstract and theorem list only | VERIFIED (abstract, theorem list; M) | No statement on sets or on splitting risk |
| G5 | Mínguez, Casero-Alonso, "Robust solutions of uncertain mixed-integer linear programs using decomposition techniques", arXiv 1409.8593 v4 (14 February 2017). Journal NOT CHECKED | Section 1: "apply concepts originating from structural reliability to robust optimization". Section 4, eq. (28): the reliability index `beta_i` of a constraint is the distance from the origin to "the closest point ... located on the limit of constraint violation in the standard and independent normal random space", and that point is "the point of maximum likelihood". Eq. (29): `Prob(violation) = Phi(-beta_i)`. "This method provides the exact probability if the limit-state equation is linear in the standard normal random space". Eq. (30): with normal coefficients the robust constraints over the ellipsoid "can be equivalently formulated as probabilistic or chance constraints" at level `Phi(beta_i)` | VERIFIED (passages named; M) | **The bridge between the ellipsoidal robust constraint and the first-order reliability method, stated for linear rows.** Also a citation for topic (f). Nothing on nonlinear rows or on the best set |
| G6 | Documentation of the open reliability library OpenTURNS, version 1.23, theory pages "FORM" and "SORM" (not a paper) | FORM: the design point "is the point on the limit state boundary that is closest to the origin of the standard space"; "approximate the limit state surface by a linear surface at the design point"; the probability is then `E(-beta)` with "beta ... the Hasofer-Lind reliability index" and `E` the marginal distribution function of the spherical law (`Phi` for normal data). SORM: "approximates it by a quadratic surface that has the same main curvatures at the design point"; "Breitung's formula is an asymptotic result": `Phi(-beta) prod_i (1 + kappa_i^0)^{-1/2}` as `beta -> infinity`, generalized there to spherical laws. References given there: Ditlevsen and Madsen, "Structural reliability methods"; Breitung 1984 | VERIFIED (documentation; M). The papers it cites NOT OPENED | Opened statement of the classical first-order and second-order formulas, including spherical (elliptical) laws. Confirms that "linear size + curvature correction" is textbook material in that field |
| G7 | Tong, Subramanyam, Rao (G3), Section 2.2 "Reliability-based methods" | "These methods ... compute the so-called most probable point ... over the failure region ... The distance of the most probable point from the origin is referred to as the reliability index, which is not only used for estimating probabilities, but also explicitly constrained as part of the optimal design problem"; first- and second-order Taylor expansions of the limit-state function give "the so-called first- and second-order reliability methods (FORM and SORM)"; "reliability-based methods use the reliability index as a surrogate for the probability to enforce constraints". Cites Der Kiureghian, Zhang, Li 1994; Du and Chen 2001; Schuëller and Stix 1987; Valdebenito and Schuëller 2010 | VERIFIED (arXiv; M) | States in an optimization journal that design under a constraint on the reliability index is the engineering counterpart of the chance constraint. "Constraint on the reliability index" = robust constraint over the ball of that radius (the last equality is OWN, immediate from the definitions) |
| G8 | Hasofer, Lind, "Exact and invariant second-moment code format", J. Eng. Mech. Div. ASCE 100(1):111-121, 1974; Rackwitz, Fiessler, "Structural reliability under combined random load sequences", Computers and Structures 9(5):489-494, 1978; Breitung, "Asymptotic approximations for multinormal integrals", J. Eng. Mech. 110(3):357-366, 1984; Der Kiureghian, Lin, Hwang, "Second-order reliability approximations", J. Eng. Mech. 113(8):1208-1225, 1987; Valdebenito, Schuëller, "A survey on approaches for reliability-based optimization", Struct. Multidiscip. Optim. 42(5):645-663, 2010 | Known to me through G5, G6, G7 and a search-tool summary of the abstract of Breitung 1984 ("applying a quadratic Taylor expansion, an asymptotic approximation for multinormal integrals can be obtained, whereas using linear approximations large relative errors may occur") | NOT OPENED (metadata from Crossref, `downloads/bib/crossref_reliability.out`; SECONDARY: G5, G6, G7) | The original citations. A person must open them before they go into the paper |
| G9 | Tu, Choi, Park, "A new study on reliability-based design optimization", J. Mech. Design 121(4):557-564, 1999; Du, Chen, "Sequential optimization and reliability assessment method for efficient probabilistic design", J. Mech. Design 126(2):225-233, 2004 | What I recall: the "performance measure approach" imposes the row at its worst point on the sphere of the target radius in standard normal space, which is the robust constraint over that ball; the second paper shifts constraints step by step | **from memory, not read** (metadata from Crossref) | If confirmed, the robust problem with one ellipsoid of the linear size *is* a standard method of design optimization for nonlinear rows. Still no statement there on the best set, as far as I know |

---

## 3. Bibliography check (the seven entries written from memory)

Metadata from Crossref (`downloads/bib/crossref_bib.out`). Content from the copies named. Corrected and extended
entries are in `refs_checked.bib`.

| Key | Metadata in `paper/refs.bib` | Content read? | Does it say what the draft cites it for? |
|---|---|---|---|
| `everett1963` | CONFIRMED: H. Everett III, Oper. Res. 11(3):399-417, 1963, doi 10.1287/opre.11.3.399 | NOT OPENED (INFORMS, HTTP 403). Abstract by a search snippet only: the method "does not guarantee a solution for every problem, but any solution it finds is a true solution" | Consistent with the draft's use (a minimizer of cost + price x risk is optimal for its own level). NOT CHECKED in the paper itself |
| `aumann1965` | CONFIRMED: R. J. Aumann, M. Perles, J. Math. Anal. Appl. 11:488-503, 1965 (no issue number), doi 10.1016/0022-247X(65)90100-9 | NOT OPENED (ScienceDirect, HTTP 403; no open copy found) | NOT CHECKED. The draft says "follows from the convexity theorem of Lyapunov, as in" this paper. Its own proof (Appendix, Step 1) uses Lyapunov's theorem directly, so the claim does not rest on the citation. A person should confirm the "as in" |
| `vanackooij2014` | CONFIRMED: SIAM J. Optim. 24(4):1864-1889, 2014, doi 10.1137/130922689 | VERIFIED (WIAS Preprint 1799): Theorem 2.2, Theorem 3.2 | Yes for "one row" (normal and Student data, row convex in the data). The form with a critical scenario is the draft's rewriting |
| `vanackooij2017` | CONFIRMED: SIAM/ASA J. Uncertain. Quantif. 5(1):63-87, 2017, doi 10.1137/16M1061308 | VERIFIED (WIAS Preprint 2230): Theorem 5.1 | Yes for "several linear rows with normal data", under stronger conditions than Lemma `lem:gradV` |
| `rockafellar2000` | CONFIRMED: J. Risk 2(3):21-41, 2000, doi 10.21314/JOR.2000.038 | VERIFIED (author copy): Theorem 1 and appendix | **No.** Differentiability in the threshold only. The gradient in the decision is not stated. Change P1 |
| `rockafellar1998` | CONFIRMED: Springer, Berlin, 1998, Grundlehren der mathematischen Wissenschaften 317, doi 10.1007/978-3-642-02431-3 | VERIFIED (authors' PDF, 3rd printing 2009): Theorem 6.12; Definition 14.27, Corollary 14.34, Theorem 14.37, Theorem 14.60 | Yes. Theorem 6.12 is the first-order condition used. Chapter 14 has the facts used in Step 3 of the proof of `thm:price`; Theorem 14.60 is the interchange of minimization and integration, which Step 3 proves again by hand |
| `hong2021learning` | CONFIRMED: Management Science 67(6):3447-3467, 2021, doi 10.1287/mnsc.2020.3640 | VERIFIED (arXiv 1704.04342 v2): Section 2.4.1, p. 12 | Yes. "the uncertainty set U = {xi : g(x*; xi) in A} ... satisfies both properties" |

Internal note of the draft, "the four sources of Theorem `thm:test`(c) are the four conditions listed in" the LRO
paper: **REFUTED as exact** (three match; the paper's fourth is "the conditional distribution is non-Gaussian", the
draft's is "the set looks at the wrong scenarios"). Table and wording in `notes_e.md`, Section 4.

---

## 4. Proposed changes to the draft (not applied; the draft was not edited)

- **P1, sentence after eq. `eq:gradV` in Section `sec:test`.** Replace "Formula (eq:gradV) is known for one row and
  for several linear rows with normal data [vanackooij2014, vanackooij2017], and for the excess [rockafellar2000].
  Lemma lem:gradV ... proves it for the joint violation, linear rows and every density that decays." by: "Formulas
  of this kind are classical. The gradient of the probability of a set given by inequalities is a sum of integrals
  over the pieces of its boundary [Uryasev 1994, 1995; Kibzun and Uryasev 1998]. For one row and normal data see
  [vanackooij2014, Theorem 2.2], and for several linear rows with normal data [vanackooij2017, Theorem 5.1] and
  [van Ackooij et al. 2011]. For the excess the formula follows by differentiating under the expectation, since
  almost surely one row is the largest; [rockafellar2000] treat the derivative in the threshold. Lemma lem:gradV
  gives a self-contained proof for the joint violation and linear rows under a decay condition on the density." A
  citation for the differentiation step is still needed (candidate, from memory, not read: Hong and Liu 2009,
  "Simulating sensitivities of conditional value at risk", Management Science 55(2):281-293).
- **P2, Proposition `prop:reduction` and the paragraph after it.** Add before the proposition: "The next
  proposition restates known reformulations in our notation. For one row it is the classical second-order cone
  form of a chance constraint with elliptical data [Calafiore and El Ghaoui 2006, Theorem 2.1; Henrion 2007, Lemma
  2.2]. With one risk level for each row it is the optimized Bonferroni approximation of [Xie, Ahmed, Jiang 2022]."
  Replace "For the joint violation the dependence between the rows changes with the decision, and protection
  vectors are no longer enough in general." by: "For the joint violation the dependence between the rows changes
  with the decision [van Ackooij et al. 2011], and protection vectors are no longer enough in general. They are
  enough, with a product in place of the sum, if the rows are independent [Cheng and Lisser 2012]."
- **P3, paragraph after Theorem `thm:price`.** After the sentence on Everett add: "In chance-constrained control
  the same single multiplier on a sum of risks is used by [Ono, Pavone, Kuwata, Balaram 2015], who note that a gap
  remains unless the problem is convex."
- **P4, paragraph after Theorem `thm:shares` ("With spreads that depend on the decision C need not be convex in
  the sizes...").** Add: "That the product of a quantile and a spread that depends on the decision destroys
  convexity in the pair of decision and risk levels is well known [Nemirovski and Shapiro 2006, Remark 2.1; Xie,
  Ahmed, Jiang 2022, Lemma 1 and Theorem 4; Vitus and Tomlin 2011]. It does not make the problem nonconvex in the
  decision. For normal coefficients, a constant right-hand side and a small total risk, the decisions with total
  risk at most P form a convex set [Xie, Ahmed, Jiang 2022, Theorem 9], as they do for the joint violation
  [Henrion and Strugarek 2008; van Ackooij and Malick 2019]. In this range a passed test proves that one size is
  optimal. The range shrinks quickly as the mean of the coefficients grows against their spread." (Do not quote
  the number 0.11, see 1.3.)
- **P5, "A numerical check", last two sentences.** After "so the comparison of shares is a local statement when
  the data multiply the decision" add: "In the convex range named above a passed test excludes such gains."
  First check where the extreme trial lies against the thresholds (open item 1).
- **P6, Section `sec:conseq`, first statement (one uncertain row).** Add: "For normal data this is classical
  [Kataoka 1963; van de Panne and Popp 1963], for elliptical data see [Calafiore and El Ghaoui 2006, Theorem 2.1
  and Remark 2.4; Henrion 2007, Lemma 2.2], and for the conditional value at risk [wang2023lro, Proposition 2.1]."
- **P7, the internal note on the four sources.** Wording for the text: "Three of the four sources are listed in
  [wang2023lro, Section 2.4], which names non-normal data as the fourth. Our fourth source is the difference
  between the worst-case point of the set and the scenarios in which a row starts to fail, which non-normal data
  is one way to produce."
- **P8, Section `sec:related` (now a stub).** Must contain: (i) risk split among rows: A1 to A8, A10 to A12, A16;
  the sentence "none of these states a condition of optimality in dual prices or a size of the loss"; (ii) per-row
  ellipsoids of one size: A17; (iii) the limit of rare events: "As eps tends to zero with light tails the loss of
  any fixed split vanishes relative to the cost [Deo and Murthy 2025, Theorem 5.2]. Our statements are for fixed
  eps, where the loss is of the size measured in Section sec:examples."; (iv) nonlinear rows as a limit of the
  paper: D4, D7, D8, D9, B3, G3.
- **P9, proof of Theorem `thm:price`, Step 3.** Replace "[Chapter 14]" by "[Corollary 14.34, Theorem 14.37]" for
  the normal integrand and the measurability of `m_kappa`, and add "Step 3 is a direct proof of the interchange of
  minimization and integration [Theorem 14.60]". For the measurable `z_delta` the natural numbers are Proposition
  14.33 (measurability of level-set mappings), Corollary 14.6 (measurable selections) and Example 14.32 (indicator
  integrands, for the set `Z(x)`). For these three I verified number and title only, not the full statement.
- **P10, Definition `def:pv`.** After "protects row l by the ellipsoid U_{s_l}" a pointer to [Hong, Huang, Lam
  2021, Proposition EC.1] (per-row ellipsoids of one common size against one joint ellipsoid).

---

## 5. Own checks (script and output behind every number of mine)

All in `scripts/`, run with the group's Python, one process, load checked before each run. Criteria are written in
each script's header and were fixed before the run.

| Check | Script, output | Criterion | Outcome |
|---|---|---|---|
| Threshold of Theorem 9 (A1) as printed against what its proof needs; convexity of the two-row set at `eta = 0` | `check_optbonf_threshold.py`, `.out` (fork a) | Not convex if a midpoint of two boundary points has total risk > `eps` + 1e-9 | Printed 0.110, 0.017, 5.1e-4, 1.7e-9 for `eta` = 0, 0.25, 1, 4; proof step 0.0416, 1.4e-3, 1.7e-6, 3.2e-17. No violation of convexity up to `eps` = 0.157, violation at 0.20 |
| Quadratic row `(x xi_1)^2 + (y xi_2)^2 <= 1`, loss of the calibrated ball | `d_quadratic_row_example.py`, `.out` (fork d) | Exact optimum by a global search on 401 angles | Loss 0.00 / 3.87 / 11.29 / 30.47 % at 10 %; 0.00 / 2.68 / 8.32 / 24.89 % at 5 %; 0.00 / 1.54 / 5.08 / 17.82 % at 1 %, for costs x+y, x+0.5y, x+0.25y, x. The linear size is not safe here |
| Independent spot check of the previous row | `spotcheck_quadratic_row.py`, `.out` (M) | Probability at the reported optimum within 1e-4 of the target, objective within 1e-4 | PASS: 0.89997, 0.89997, 0.94998 against 0.9, 0.9, 0.95; objectives 0.7261, 0.6483, 0.6293 against 0.7260, 0.6482, 0.6292 |
| Claim A: the draft's one-row example is convex in the risk level for `s^2 + (a/sigma) s >= 2` | `own_row_risk_convexity.py`, `.out` (M) | Sign of a numerical second derivative equals the sign of `s^2 + (a/sigma)s - 2` at all grid points more than 0.05 away from zero | PASS, 0 mismatches of 347 points. Convex for row risk <= 0.079, 0.118, 0.159, 0.232, 0.355 at `a/sigma` = 0, 0.5, 1, 2, 5 |
| Claim B: the risk of a normal row with constant right-hand side is convex in the decision where its slack is at least `(sqrt(eta) + sqrt(eta + 8))/2`, and not below | same script | Exact Hessian (automatic differentiation) positive semidefinite at 2700 random points for each of four values of `eta`; negative curvature at the threshold minus 0.05 | PASS and PASS. Thresholds 1.414, 1.686, 2.000, 2.732 (risk 7.9e-2, 4.6e-2, 2.3e-2, 3.1e-3). Not a proof: a numerical check in dimensions 2, 3, 5 |

Claims A and B are OWN. They are consistent with the joint-constraint threshold of A11, Corollary 3, which has the
same expression with `||mu||^2/lambda_min(Sigma)` in place of `eta` (the two agree when the covariance is a multiple
of the identity). I did not find them stated for the total risk in a source.

---

## 6. Open items

1. **For the theory members.** Compute `eta` and the total risk of the far-gain trial of Section `sec:shares0` and
   of the three examples, and place them against the thresholds of Section 1.3. If a far gain occurs inside the
   convex range with a passed test, something is wrong; if outside, the paper can say so.
2. **NOT OPENED, content to be checked by a person:** Everett 1963 and Aumann and Perles 1965 (publishers refused);
   Kataoka 1963, van de Panne and Popp 1963, Lagoa, Li, Sznaier 2005, Prékopa 1974 and 1995 (Theorem 10.4.1);
   Cheng and Lisser 2012; Jagannathan 1974; Blackmore and Ono 2009; Uryasev 1994, 1995; Kibzun and Uryasev 1998; van
   Ackooij, Aleksovska, Munoz-Zuniga 2018; Yuan, Li, Huang 2017; Bertsimas and Brown 2009; the book of Shapiro,
   Dentcheva, Ruszczyński (HTTP 404 at the address tried), which is the likely citation for the gradient of the
   excess in the decision.
3. **Structural reliability.** The statements are VERIFIED only in secondary sources that I could open (rows G5,
   G6, G7). The original papers (rows G8, G9) were NOT OPENED; their bibliographic data are from Crossref. The
   performance measure approach (row G9) is from memory, not read. Crossref spells the second author of the 1978
   paper "Flessler"; the reference list of G5 has "Fiessler". The sign and scaling of the curvature factor differ
   between sources (`(1 + kappa_i^0)^{-1/2}` in G6, with curvatures of the failure domain scaled to distance 1), so
   take the formula from the original before printing it. Not searched: the literature on reliability-based design
   optimization for a statement on the best shape of the safe region.
4. **Preprints read in place of journal versions:** A1, A3, A4, A11, A15, A16, C1, C2, D1, D5, D9, E2, G1, G2, G3.
   Theorem numbers and pages are those of the copies named. Check against the journal before a locator is printed.
   In particular the threshold of Theorem 9 of A1.
5. **Searches not done:** papers that cite Ono and Williams 2008 (several hundred) and Xie et al. (about 150), where
   a gain formula could be; the engineering literature on back-off sizing in nonlinear chance-constrained control.
6. **Not a literature finding, NOT CHECKED** (from fork e): whether a vector of sizes can always be realized by one
   common convex set when rows share data. The LRO paper uses one set for all rows, Definition `def:pv` one
   ellipsoid for each row.
7. Deo and Murthy: Crossref shows an SSRN paper of 2024 by the same authors with another title ("Characterizing the
   minimum cost to achieve high reliability via asymptotic analysis of chance constrained programs"). Whether it
   is an earlier version: NOT CHECKED.

**Sites that refused automated access, not worked around:** INFORMS (HTTP 403), ScienceDirect (403), Springer (503),
MIT DSpace (405), core.ac.uk (403), one university report server (certificate mismatch). Crossref answered HTTP 429
when two lookups ran at once; the lookups were repeated one at a time.

**Searches that found nothing** (queries in `notes_a.md`, `notes_d.md` Section 5, `notes_e.md` Section 5): equal split
suboptimal for almost every cost; a formula for the gain; price share = risk share for uncertain coefficients; far
gains; a theorem comparing a calibrated ellipsoid with the best set for a nonlinear row; a theorem on when a learned
set beats a calibrated one with uncertain constraints; shape against size.

**What was sent to outside services:** paper titles, arXiv numbers, DOIs and generic mathematical terms, with the
client name "literature-check/1.0". No name, file path, project name or text of the draft.

## 7. Files (all under this folder)

- `REPORT.md` (this file), `refs_checked.bib`.
- Working notes of the three forks, with the long quotes: `notes_a.md` (risk split), `notes_d.md` (nonlinear rows),
  `notes_e.md` (learned sets and the check of the four conditions).
- `scripts/` with the outputs named in Section 5, and the lookup helpers `crossref_lookup.py`, `oa_lookup.py`,
  `arxiv_titles.py`, `arxiv_abs.py`, `page_of_line.py`.
- `downloads/` (untrusted data): `a/`, `b/`, `c/`, `d/`, `e/`, `g/`, `rare/`, `bib/` with PDFs, their text layers and
  the Crossref answers (`bib/crossref_bib.out`, `crossref_extra1.out`, `crossref_extra2.out`, `crossref_extra3.out`,
  `crossref_reliability.out`).
