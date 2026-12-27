# Beyond the right-hand side: what the second research group found (25 December 2026)

Six AI members and three AI referees. No person has read any of it. "Refereed" below means that a second agent
rechecked the proofs step by step and recomputed the numbers with its own code. Reports: one folder each, REPORT.md.
Rules and questions: BRIEF.md.

## Answers to the three questions

**1. Constraints linear in the data, data multiply the decision** (linear_theory, linear_numeric, referee_linear_theory)
- One size is still almost never right, in a weaker sense than for the right-hand side. For almost every cost, with
  all other data fixed, one size fails the first-order test at every decision with positive spreads at which two
  tight uncertain constraints are in general position (refereed, proof stands). It is a statement about the test,
  not about optimality, and it does not cover decisions at which a tight constraint has no uncertainty left.
- Passing the test is not optimality. Equal price and risk shares can make one size a strict local maximum
  (closed-form hedge example: formula 0, gain 6.6 % of the cost of protection, refereed).
- The KL formula is neither an upper nor a lower limit here. An exact identity for the gain of any decision in the
  dual prices of one size exists (refereed).
- Size of the effect in random problems (not refereed): best gain at equal total risk, median 1 to 2 % of the cost of
  protection, 90th percentile 6 to 13 %. The formula is within a factor two in 40 % of cases at size 1 and 93 % at
  size 3. Gains that the formula misses become rare as the size grows.
- Joint violation: sizes per constraint are no longer enough in general (counterexample loses 3.7 %, refereed). In
  456 random problems with two constraints they reach the best decision in 62 %, a free-shape ellipsoid in 94 %.
- Maximum of linear pieces: one constraint per piece gives the same robust problem. Counting the risk once per piece
  overstates the violation, and at equal true violation that treatment is worse than one size in 6 to 49 % of
  problems. Counted once, sizes per piece recover almost all of the gain.

**2. Constraints not linear in the data** (nonlinear_theory, nonlinear_numeric, referee_nonlinear_theory)
- One uncertain constraint is enough for a gain (refereed). Reason: one size prices the constraint at the nearest
  point at which it fails, the risk reacts to the whole boundary of the failures. Smallest example loses 4.7 %.
- Three structures still behave like a linear constraint (refereed): an increasing function of a linear row, a row
  that sees the data through one number the decision does not change (with a quantile condition), radial rows.
- Size in small problems (numerics, control passes): indefinite quadratic row up to 11 % of the cost of protection,
  concave up to 3.4 %, convex up to 0.3 %, product of two factors practically nothing, norm row up to 17 %.
  For a small quadratic term the loss grows with its square (formal expansion, confirmed numerically twice).
- What replaces "one size per constraint": the set built from the best decision always works. For a convex
  quadratic row an ellipsoid with free center and shape is exact. For a row concave in the data no convex set
  reaches the optimum in general (example 1.000 against 0.764, refereed).

**3. Convexity** (convexity, referee_convexity, literature)
- Right-hand side: the cost is convex in the sizes. Multiplying data: nondecreasing and nothing more.
- Exact condition for the risk of one normal constraint to be convex in the decision (refereed, and found
  independently by the literature member). Above a threshold of the slack the total-risk problem is convex
  (slack sqrt 2, total risk 7.9 %, for mean-zero coefficients; 2.3 % and 0.3 % as the mean grows). If a constraint
  has a direction that moves its mean and not its spread, its risk is convex nowhere.
- Where the feasible set is convex, a passed test proves that one size is optimal, and the gain is at most
  W (max q/pi - 1) (refereed, 584 certified problems, no exception).
- None of the convexity facts is new in the literature. They are needed to state our results correctly.

## Errors found in the draft, and applied to paper/main.tex (backup paper/old/main_20261225_before_group.tex)
| Place | Error | Repair |
|---|---|---|
| prop:reduction | assumes positive spreads on all of Z, false in our own test class (z = 0) | sizes in [0, infinity] |
| thm:shares | missing tail assumptions. "Not optimal" claimed globally. Says nothing when a row has slack at a corner | assumptions added, (b) local, new part (c) |
| thm:test(a), converse | proof argued on the set without the cap, where convexity is not available | two-line repair |
| after thm:test | "a failed test proves a gain" without its conditions. "Convex case" never named | conditions stated, convex cases named |
| after thm:shares | "an estimate whose error Section 4 bounds" not justified | removed. Hedge example added |
| numerical check | "where the formula is too small the decision changes the spreads" not general (2 of 12 far cases) | rewritten with the refereed counts |
| rem:recipe | partial move advised for uncertain coefficients, guarantee needs convexity | caveat added |
| portfolio example | called the comparison "the test of thm:shares" (data not elliptical, joint violation) | "an indication" |
| eq:gradV citation | Rockafellar and Uryasev 2000 does not contain that gradient | sentence changed |
| Section 6 | silent about rows not linear in the data | one paragraph of limits added |

## Added to the draft after the user's go-ahead (all five, with the referees' repairs)
The condensed wording has had no second reader. In the draft: thm:generic, prop:gain, Sections 6.5 (convexity), 6.6 (joint
violation) and 6.8 (rows not linear in the data), and a paragraph on the fixed target in Section 8. The original questions were:
1. Put the genericity theorem in as the multiplying-data version of Result 1? Honest title: "one size almost never
   passes the test". Needs compact Z for the "strictly beaten" part.
2. Add the exact gain identity and the joint-violation statement with its counterexample?
3. Add the convexity threshold and the "test is sufficient below it" theorem? They are what makes price share =
   risk share an equivalence somewhere.
4. A subsection on rows not linear in the data, or only the paragraph of limits that is there now?
5. The paper must say early that its claims are for a fixed target. For light tails the loss of every fixed split
   vanishes relative to the cost as the target goes to zero (Deo and Murthy 2025, read by the literature member).

## Prior work that must be cited (literature/REPORT.md, entries in literature/refs_checked.bib)
Optimized Bonferroni (Xie, Ahmed, Jiang 2022), Cheng and Lisser 2012, Calafiore and El Ghaoui 2006, Henrion 2007,
Henrion and Strugarek 2008, van Ackooij and Malick 2019, Nemirovski and Shapiro 2006, Ono and Williams 2008, the
first-order and second-order reliability methods for nonlinear rows, Lubin, Bienstock and Vielma for the nonlinear
example. Not found anywhere: "almost every cost", a formula for the gain over the equal split, price share = risk
share as a test read off the one-size solution.

## Corrections that referees made to members (do not quote the member's version)
- "Sizes per piece are 3.4 % worse than one size": compares a total-risk target with a joint one. At equal joint
  violation they recover 0.55 of 0.57 %.
- "Beaten by up to 6.3 %" (problems with equal shares): that case makes a constraint certain and exactly tight.
  Regular cases: up to 1.2 %.
- "Far gains need a direction that lowers a spread": 2 of 12 far cases.
- "Example S is beaten at every level of risk": a different problem at each level.
- "Under the excess one size fails with one uncertain row": can fail, and does in most random problems, not always.
- The threshold 0.11 printed in Theorem 9 of the Xie, Ahmed, Jiang preprint does not follow from its proof (two
  members, independently). Do not quote it before a person has checked the journal version.

## Not checked by anyone
Non-normal elliptical data in the linear case. Three or more constraints under the joint violation. Three or more
pieces of a maximum. An ellipsoid with a free center in the linear case. The linear and nonlinear numerical reports
have no referee. The content of Everett 1963 and Aumann and Perles 1965 (access refused). The original
reliability papers. Whether the best decisions reported are global optima (grids and many starts, no certificates,
except where stated).

## Record
The first six members started at 17:11, were stopped at about 18:15 by a usage limit, and resumed at 20:55.
Slurm jobs, all completed: 20715791, 20716136 (linear_numeric), 20728919, 20731064, 20730196, 20732500
(nonlinear_numeric, which cancelled 11 of its own tasks at their time limit). Nothing was committed.
