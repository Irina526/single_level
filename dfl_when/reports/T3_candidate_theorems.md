# T3. Are candidate theorems A-F already known?

Web reading, 16 December 2026. READ = I saw the statement. "Not found" = this search did not find it.

| | Verdict | Closest earlier statement |
|---|---|---|
| A, each context | TAKEN | Boyd and Vandenberghe 2004, sec. 4.4.2 |
| A, on average | CLOSE VARIANT | Kiyani et al. 2025, Theorem 3.2 |
| B | CLOSE VARIANT | Mitchell 1982, Theorems 1 and 2 |
| C | CLOSE VARIANT | Chen and Li 2016, sec. 4 |
| D | TAKEN, by papers you know | arXiv 2504.07728, Theorem 5.2; arXiv 2604.25202, eq. (6) |
| E | CLOSE VARIANT | Chen et al. 2023, Theorem 8 |
| F | NOT FOUND as stated | Vujanic et al., Theorem 2.3 |

## A

**Each context.** Boyd and Vandenberghe (READ): the Gaussian chance constraint "is a second-order cone constraint", the same as their ellipsoid constraint. The two problems are identical, so no set that meets the target does better. Difference: none.

**On average.** Kiyani et al., arXiv 2502.02561 (READ): the best coverage level per context is "t*(x) = g(x, β*)", with one multiplier for all contexts. Sadinle et al., arXiv 1609.00451, Theorem 1 (READ), had this earlier for set size. For Gaussian errors, arXiv 2209.03589, Proposition 1 (READ), solves the swapped problem: least error for a fixed mean length. The radius is common only if the spread is constant. Difference: no source I saw writes "price times spread is constant".

**Flaw.** The "if" half needs a convex tail. Mandelbaum and Zeltyn 2009 (PARTLY: supplement only) split a daily staffing target over hours. In their Example 5.3, with a loose target, the equal split is "a local maximum".

## B

This is the KKT condition.

- Inventory: Mitchell 1982 (DTIC ADA111165, READ on archive.org) minimizes cost under a limit on the weighted average stockout probability. Theorem 1: marginal cost divided by marginal risk is the same for all items. Theorem 2: this suffices if the density is "positive and nonincreasing". B follows in one line; he does not write it. He asks "for what system parameters, if any", uneven service pays.
- Reliability: Davison 1972 (DTIC AD0768585, READ), p. 7: equal allocation "is only economically suitable when ... the cost of reliability increase among them is nearly equal".
- Same rule (both READ): portfolios, Bruder and Roncalli 2012, sec. 2.3.5; multiple testing, Wasserman and Roeder, arXiv math/0604172, Theorem 3.1.

The nearest "if and only if" is in a paper you know, arXiv 2604.25202, Theorem 4(a) (READ). For two power-law tails, common and context-specific splits tie "if and only if aL(X)/aU(X) is almost surely constant".

Difference: none of these uses LP dual prices. B also needs a unique dual.

Useful number: in Voortman's 2003 flood-defence thesis, sec. 8.3 (READ), equal failure probabilities for 11 dike sections cost at most 1.5% more than optimized ones.

## C

Chen and Li, arXiv 1605.08481 (READ), minimize Σ H_r ln(1/δ_r) subject to Σ δ_r ≤ δ. They reach "the entropy bound" with δ_r = δH_r/ΣH_i. This is our exponential case: best risk share equals price share. Mitchell's eq. (27) gives the percent loss of equal service for two items with exponential demand. Thonemann et al. 2002 (ABSTRACT ONLY) relate the loss to how skewed unit costs are. Difference: the two I read do not write the loss as W times KL. That identity is the loss from wrong bets in Kelly gambling (arXiv 1907.00208, appendix, READ). Not found: the hazard-rate price share and the log-concave bound (two-line proof).

**Flaw (my derivation, not tested).** If the LP is solved again, the lower bound can fail with prices from the current split. It holds with prices from the best split. For exponential tails, current prices give an upper bound.

## D

arXiv 2504.07728 (READ) covers every fixed split, equal included: "negligible relative loss" for light tails, "more expensive by a constant factor" for heavy tails. arXiv 2604.25202 (READ) gives the constant for two parts, from the scale ratio and tail index only. Difference: the formula for many constraints is missing. Older, for exponential tails: Glasserman 1996, eq. (15) (READ).

## E

Chen et al., arXiv 2103.01901 (READ): separate learning beats pooling only if the squared spread exceeds about d/n, "sharp up to a constant". Lan et al., arXiv 2510.18215, Theorems 4 and 6 (READ): decision-focused fitting beats two-stage fitting when misspecification is well above n^(-1/2), and loses when well below. Elliott and Liao 2025, eq. (2) (READ): estimated weights beat equal ones only if the relative gain exceeds (m-1)/T. Difference: none concerns a violation budget. "Only if" needs a matching lower bound.

## F

Vujanic et al., arXiv 1411.1973 (READ): the gap "vanishes, in relative terms" with many subsystems. The first half is one line of arithmetic. Difference: it does not mention the gain from uneven protection. The number of shared constraints must stay fixed.

## Textbook to a referee

A (each context), B, C for exponential tails, the threshold in E, and F. The light-tail half of D is folklore.

## Not opened

- Check first: Hilton and Feigen 1960, Switzky 1965 (lightest structure for a given failure probability). They may contain B or C.
- ABSTRACT ONLY: Mitchell 1988, DeMiguel et al. 2009, Ono and Williams 2010.
- Not seen: Silver-Pyke-Peterson.
- Power reserves: nothing found.
