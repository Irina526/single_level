# nonlinear_numeric: one uncertain row that is not linear in the data

Status: COMPLETE. All Slurm arrays have ended; cells that were not reached are listed in Section 11 (built 25 December 2026, 22:53 by `build_report.py` from `summary.json`; the campaign numbers are not typed by hand).

Folder: `/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/beyond_rhs/nonlinear_numeric`

Words used throughout. u is the uncertain data (Gaussian unless said). z is the decision. A row g(z, u) <= 1 is
"violated" when g - 1 > 1e-5. eps is the target violation probability (10 %, 5 %, 1 %). "One size" is the ellipsoid
{rho Sigma^{1/2} v : |v| <= 1} with ONE number rho calibrated so that the robust decision violates with probability
eps. PoR, the price of robustness, is the cost of the one-size decision minus the cost of the decision with rho = 0.
A "gain" is how much cheaper another decision with the SAME violation is, in % of PoR or in % of |cost|.
The four decisions: (1) one size, (2) free ellipsoid, (3) one size per piece, (4) best possible.

## Verdict

1. **CONTROL PASSES.** Linear row, Gaussian data: the free ellipsoid (2) and the best possible decision (4) gain
   0.00000 % of PoR over one size in 7 control instances at all three eps, and the calibrated rho equals the normal
   quantile to 2e-6 (Section 2). VERIFIED. It did NOT pass with my first pipeline (plain counting of violations
   "gained" 0.05 to 0.08 % of PoR on the control). The fix is in Section 1.
2. **Question 1. One nonlinear row gains, and the size of the gain spans four orders of magnitude.** VERIFIED.
   - Smallest example (one scalar datum, row (u - c)^2 <= R^2): one size loses **4.720 %** at 10 %, exactly the
     number of the theory member; 3.347 % at 5 %, 1.952 % at 1 % (Section 3).
   - Quadratic row, 3 decisions, 3 data dimensions, eta = strength of the quadratic term (its standard deviation
     relative to a coefficient of size 1). Gain of (4) at 10 %, in % of PoR, from eta = 0.01 to eta = 0.32:
     Q indefinite 0.015 to **11.4**;
     Q negative semidefinite (row concave in u) 0.0017 to 3.37;
     Q positive semidefinite (row convex in u) 0.0013 to 0.26.
     In % of cost the gain at eta = 0.32 with indefinite Q is 4.63 to 5.64 % over the three
     targets (Section 4).
   - **Growth with eta: the eta^2 law of the theory member is CONFIRMED numerically for all three types of Q.**
     For eta between 0.00125 and 0.005 the growth exponent is 1.99 (indefinite), 2.03 to 2.05 (negative
     semidefinite), 1.95 to 1.97 (positive semidefinite). At 10 % the gain is about 150 eta^2 % of PoR for
     indefinite Q and about 15 eta^2 for the other two. The law holds only for small eta: from eta = 0.02 on, the
     concave row grows faster (exponent 2.2 to 2.8) and the convex row slower and not monotonically, because the
     one-size decision drops an item (Section 4).
   - A stricter target (10 % -> 5 % -> 1 %) lowers the gain in % of PoR for the quadratic rows with n = 3, d = 3
     and indefinite or negative semidefinite Q, at every eta. It is NOT a general rule: over all families the gain
     falls in
     17 of 26 instances (those with results at all three eps and a gain above 0.05 % of PoR at some eps); exceptions, with the gains at 10 %, 5 %, 1 %: A32_nsd_eta0.08 (0.031, 0.312, 0.023); C33_K3_s1 (0.853, 1.635, 0.445); D32_exp_g1 (0.046, 0.072, 0.053); D32_sat_m2 (0.056, 0.126, 0.571); D33_exp_g0.5 (0.062, 0.072, 0.054); D33_exp_g1 (0.039, 0.053, 0.048); D33_sat_m1 (0.097, 0.486, 0.004); D33_sat_m2 (0.036, 0.054, 0.347); E33_tau0.2 (0.000, 0.000, 1.187).
   - It is not automatic: with 2 decisions and 2 data dimensions the indefinite and the convex row gain 0.0000 at
     every eta, because every decision buys a single item and then the row is one-dimensional in z.
3. **Question 2. Is a free ellipsoid enough? In every instance of the campaign yes. In general no.**
   - In all cells of the campaign some ellipsoid reproduces the best possible decision. In most cells the local
     search found it. In the cells where the local search stalled, an explicit ball does (Section 7). VERIFIED.
   - **My local search for (2) was wrong in those cells**, although all 13 starts agreed to 9 digits. The numbers
     of (2) in those cells are upper limits only and are flagged. Stated plainly: agreement of many starts is not
     a certificate.
   - A real gap was found for a row concave in u when the data have fewer dimensions than the best decision has
     active items. One scalar datum, 3 decisions, concave row: the best interval gains 0.0000 and the best possible
     decision gains **1.93 % of PoR** at 10 % (0.49 % at 5 %). VERIFIED by brute force over 45,451 intervals.
   - Reason, with a short argument that a person should check (Section 7): a concave row lets a convex set touch
     the failure surface at ONE scenario only, so the set can only price the row at one scenario. A convex row lets
     the set touch at several scenarios. No gap was found for any convex row.
4. **Question 3. Max of affine pieces as one row.** Gain of (4): 0.00 to 3.54 % of PoR over 6 instances
   and 3 targets. One size gives every tight piece the same slack and the same risk; the best decision moves risk
   between pieces (for example from 0.074 / 0.074 to 0.096 / 0.037). Ranking found: one size <= one size per piece
   <= free ellipsoid = best possible. In numbers (Section 5): one size per piece reaches (4) within 0.005 % of PoR in 13 of 18 cells (6 instances x 3 eps); it falls short in: C33_K2_s2 at 10 % (0.953 of 1.309); C33_K2_s2 at 5 % (0.170 of 0.374); C33_K2_s2 at 1 % (0.028 of 0.100); C33_K2_s3 at 1 % (0.002 of 0.031); C33_K3_s1 at 1 % (0.427 of 0.445). The free ellipsoid (local search) equals (4) in 18 of 18 cells. VERIFIED.
5. **Question 4. The calibrated set does not look at an unlikely scenario. It looks at ONE scenario, the most likely
   failure, while the risk reacts to the AVERAGE over all failure scenarios.** In the example (indefinite Q,
   eta = 0.16, 5 %) the two directions differ by 3.5 degrees at one size and by 0.002 degrees at the best decision,
   and 17 % of the violating draws are not beyond the tangent plane of the set (Section 8). VERIFIED.
6. **Question 5. Two nonlinear rows: the price-share against risk-share rule of Section 6 predicts the direction of
   the best change in 12 of 12 instances**, even in its naive form. The size formula W KL(q || pi) is only a rough
   guide (within a factor 2 in 7 of 11). Two tight nonlinear rows do NOT have equal risks at one size (the risk
   share of row 1 ranges from 0.20 to 0.74), which a pair of linear rows always has (Section 9). VERIFIED on this
   class of 12 instances.
7. **Other families** (Section 6). Product of two uncertain factors: 0.0001 to 0.0013 % of PoR over all
   cells, practically nothing. Concave rows of family D (saturating and exponential): 0.004 to 0.571 % of
   PoR. Norm row: 0.0000 to 0.0001 % for the smallest uncertainty, 0.000 to 1.187 % for
   the middle one (the gain appears only at 1 %), and **17.1 % of PoR
   (4.9 % of cost)** at 10 % for the largest (the largest gain in this study).
8. **Heavy tails** (Student t with 5 degrees of freedom, Section 10): the linear control passes again, as the
   draft's proposition for elliptical data says it must. Gains for the quadratic rows: indefinite Q, eta = 0.16: 4.23 % of PoR at 5 % and 5.53 % at 1 % (Gaussian: 2.39 and 0.79). Convex row: 0.23 and 0.00 (Gaussian 0.03 and 0.02). Concave row: 0.25 and 0.04 (Gaussian 0.31 and 0.02). Heavy tails do not remove the gain.

What gap may remain behind each "best" is said in Sections 1, 7 and 11. Items that were not reached are listed in
Section 11.

## 1. Design, and the pipeline fix

Problem class (all families): minimize c'z over 0 <= z <= 5 subject to ONE row g(z, u) <= 1, with c < 0,
u ~ N(0, Sigma), n <= 3 decisions, d <= 3 data dimensions, and g positively homogeneous of degree 1 in z.
Whether the box is ever active is checked in every run (count in Section 7.1). Instances are built by name in `instances.py`:

- A: quadratic in u, g = sum_i z_i (abar_i + p_i'u) + eta (u'Qu)(q'z), Q scaled so that u'Qu has standard deviation 1.
  `A33` has n = 3, d = 3; `A32` n = 3, d = 2; `A22` n = 2, d = 2. `ind` / `psd` / `nsd` = Q indefinite / positive /
  negative semidefinite.
- B: every coefficient is a product of two uncertain factors, abar_i (1 + tau s_j u_j)(1 + tau s_k u_k), n = 3,
  d = 3; `eta0` drops the cross term (linear control).
- C: maximum of K affine pieces (a_k + P_k u)'z, as one row, n = 3, d = 3.
- D: concave in u, coefficient abar_i + kap_i psi(p_i'u) with p_i'u of standard deviation 1 and
  kap = (0.15, 0.25, 0.40): `exp` has psi(x) = (1 - exp(-gam x)) / gam (gam = 0 is linear), `sat` has
  psi(x) = min(x, m) (a minimum of two affine pieces).
- E: norm row |(A_0 + tau sum_j u_j G_j) z| <= 1 with two outputs, n = 3, d = 3, G_j with standard normal entries.

The four decisions, the gain units and all criteria are fixed in the header of `run_main.py`, written before the
campaign.

- (1) ONE SIZE: rho calibrated by root finding.
- (2) FREE ELLIPSOID: centre and shape free (4 parameters for d = 2, 8 for d = 3), scale calibrated. Many-start
  local search (11 to 13 starts on the first replicate, 5 on the others). **It is a local search, so it is an upper
  limit on the cost of the best ellipsoid.** It is certified only where its cost equals that of (4), or by the
  explicit construction of Section 7. Known weakness, found during this study: the scale is set at the first
  crossing of the target found from a starting scale; for rows concave in u the violation is not monotone in the
  scale and the search can stall.
- (3) ONE SIZE PER PIECE (max-of-affine rows): robust rows a_k'z + s_k |Sigma^{1/2} P_k'z| <= 1. One size is
  calibrated, the others run over a grid in [0, 2.5 rho] (41 points for K = 2, 11 x 11 for K = 3), for each choice
  of the calibrated piece; then Nelder-Mead from the 3 best grid points and from one size. Global up to the grid.
- (4) BEST POSSIBLE: direct search over the decision. Every decision lies on a ray {t w}; the violation is
  nondecreasing in t, so the best point of each ray is found exactly by root finding, and the search is over rays
  only: a grid on the unit simplex (1,711 interior rays for n = 3, 239 per edge), on each face separately, then
  Nelder-Mead from the 8 best grid points, then again on the large sample. **What gap may remain:** a local optimum
  whose basin is narrower than the grid step 1/60 could be missed. The counts of distinct local optima and of the
  runs where the ellipsoid search found a cheaper decision than (4) (flag `bp_missed`) are in Section 7.1.
- Gains: % of |cost of one size| and % of PoR.

**Worst case over the ellipsoid.** Exact conic form for every family (S-lemma for quadratic rows, one cone per piece
for max-of-affine, Fenchel dual for concave rows, a matrix inequality for the norm row). Verified in `verify_wc.py`
-> `verify_wc.txt`: 16 instances x 8 ellipsoids (random centre and shape, and one size). (a) worst case at the
robust decision by the exact routine against an independent dense search (6,000 surface points for d = 3 on 5
shells including the interior, then local refinement): largest difference 6e-10, row tight in 128 of 128, never
above the bound. (b) the same at random decisions: largest difference 1.3e-13. (c) independent robust solve by
cutting planes with the dense-search worst case: largest cost difference 8e-8. ALL PASS. VERIFIED.
For family D the "exact routine" is itself a search (the maximum of a concave function, unique), so for D the
independent evidence is (c) and the tightness.

**The pipeline fix (the brief asks to say so).** My first pipeline counted violations on a fixed sample of 262,144
draws, as the brief describes. On the linear control it FAILED: decision (4) "gained" 0.048 % of PoR at 5 % and
0.077 % at 1 % over one size (4 samples each, every one positive, `dev/count_noise.py` -> `dev/count_noise.txt`).
The cause is not the size of the sample but the counting: a count is a rough function of the decision, and a search
over decisions fits the roughness. Scrambled Sobol draws reduce the error of rho sixfold but not this effect (0.042 %
and 0.069 %). Fix: **conditional Monte Carlo.** Write u = Sigma^{1/2}(e t + E w) with a direction e fixed in advance
per instance. The fixed sample consists of N = 262,144 draws of w (d - 1 coordinates, scrambled Sobol); the
coordinate t is integrated exactly for every draw (the row is quadratic, piecewise linear or monotone in t, so the
violation set in t is known in closed form or by a monotone Newton iteration). The estimate is unbiased for every
decision and smooth in the decision. With it the control gives 0.00000 %, and the calibrated rho equals the normal
quantile to 2e-6. The standard error of a violation estimate is 1e-8 to 3e-6 (against 1.2e-4 for 4,000,000 counted
draws). All numbers below use this estimator on the fixed sample, the same sample for all four decisions
(65,536 draws for the exponential rows of D, which are slower).
CONFIRMATION by plain counting: every decision is re-measured on an independent sample of 2,000,000 pseudo-random
draws ("test" columns): its counted violation, and its gain after each decision is rescaled on its ray to exactly
eps counted violations ("matched on test"). Sampling error: standard error (SE) over 3 independent replicates of
the whole pipeline (2 where the time limit cut a run; the number of replicates is in every table).
Consequence for the paper: any numerical "best rule" found by a search on counted violations overstates its gain by
roughly 0.05 to 0.1 % of PoR at this sample size, more with smaller samples. NOT CHECKED: whether this matters for
the numbers of Section 6.5 of the draft.

Thresholds fixed in advance (header of `run_main.py`): a gain or a gap is DETECTED iff its mean exceeds
max(3 SE, 0.05 % of PoR). With the smooth estimator the SE is about 1e-5 %, so gains far below 0.05 % are resolved
numerically. They are reported with their value, and called "below the threshold" where they are.

## 2. CONTROL: linear row, Gaussian data (must pass first)

Criterion (fixed in advance): PASS iff |mean gain| of (2) and of (4) <= max(3 SE, 0.02 % of PoR) for every eps, and
the calibrated rho equals the normal quantile minus 1e-5/spread (the violation tolerance) within 1e-4.
`summary.md`, section CONTROL; `results/<instance>.json`.

| instance | eps | rho calibrated | normal quantile - TOL/spread | gain (2) % PoR (SE) | gain (4) % PoR (SE) | (2) matched on test | (4) matched on test | counted test violation of (1) | verdict |
|---|---|---|---|---|---|---|---|---|---|
| A22_ind_eta0 | 0.10 | 1.281476 | 1.281476 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00026 | +0.00026 | 0.10019 | PASS |
| A22_ind_eta0 | 0.05 | 1.644774 | 1.644774 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00004 | -0.00004 | 0.04997 | PASS |
| A22_ind_eta0 | 0.01 | 2.326262 | 2.326261 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00005 | -0.00005 | 0.01003 | PASS |
| A32_ind_eta0 | 0.10 | 1.281477 | 1.281476 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00018 | -0.00019 | 0.10018 | PASS |
| A32_ind_eta0 | 0.05 | 1.644774 | 1.644774 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00003 | +0.00003 | 0.05011 | PASS |
| A32_ind_eta0 | 0.01 | 2.326261 | 2.326261 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00005 | -0.00005 | 0.01008 | PASS |
| A33_ind_eta0 | 0.10 | 1.281476 | 1.281476 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00018 | +0.00018 | 0.10020 | PASS |
| A33_ind_eta0 | 0.05 | 1.644774 | 1.644774 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00016 | +0.00016 | 0.04988 | PASS |
| A33_ind_eta0 | 0.01 | 2.326259 | 2.326261 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00009 | +0.00009 | 0.01000 | PASS |
| B33_tau0.1_eta0 | 0.10 | 1.281463 | 1.281463 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00055 | -0.00054 | 0.10029 | PASS |
| B33_tau0.1_eta0 | 0.05 | 1.644758 | 1.644759 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00044 | -0.00044 | 0.05010 | PASS |
| B33_tau0.1_eta0 | 0.01 | 2.326243 | 2.326244 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00011 | +0.00011 | 0.00997 | PASS |
| B33_tau0.2_eta0 | 0.10 | 1.281498 | 1.281498 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00031 | +0.00031 | 0.10028 | PASS |
| B33_tau0.2_eta0 | 0.05 | 1.644796 | 1.644796 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00008 | +0.00007 | 0.05009 | PASS |
| B33_tau0.2_eta0 | 0.01 | 2.326282 | 2.326283 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00021 | -0.00021 | 0.00997 | PASS |
| B33_tau0.3_eta0 | 0.10 | 1.281511 | 1.281511 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00008 | +0.00008 | 0.10027 | PASS |
| B33_tau0.3_eta0 | 0.05 | 1.644809 | 1.644810 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00019 | +0.00019 | 0.05010 | PASS |
| B33_tau0.3_eta0 | 0.01 | 2.326295 | 2.326297 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00002 | +0.00002 | 0.00996 | PASS |
| D33_exp_g0 | 0.10 | 1.281472 | 1.281472 | +0.00000 (0.00000) | +0.00000 (0.00000) | -0.00017 | -0.00017 | 0.10024 | PASS |
| D33_exp_g0 | 0.05 | 1.644770 | 1.644770 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00004 | +0.00004 | 0.04984 | PASS |
| D33_exp_g0 | 0.01 | 2.326256 | 2.326257 | +0.00000 (0.00000) | +0.00000 (0.00000) | +0.00009 | +0.00009 | 0.01000 | PASS |

CONTROL OVERALL: PASS (7 instances)

Binomial standard error of a counted test violation: 0.0002 at 10 %, 0.00015 at 5 %, 0.00007 at 1 %. The
matched-on-test gains are counted, so they carry the counting noise (about 0.0005 % of PoR). **CONTROL: PASS.**
VERIFIED.

## 3. The smallest example of the theory member (tested, not assumed)

`scalar_example.py` -> `scalar_example.txt`. u ~ N(0,1), decision (c, R), row (u - c)^2 <= R^2, cost R - 0.5 c.
Exact normal probabilities; one free variable c on a grid of step 1e-4 (global up to the grid), then refinement.

| violation | one size (c = 0, R = rho) | best decision | gain | counted gain, 8 samples of 400,000 (SE) |
|---|---|---|---|---|
| 10 % | R = 1.644854, cost 1.644854 | c = 0.318196, R = 1.726312, cost 1.567214 | **4.720 %** | 4.80 % (0.05) |
| 5 % | R = 1.959964 | c = 0.270637, R = 2.029682, cost 1.894364 | 3.347 % | 3.37 % (0.05) |
| 1 % | R = 2.575829 | c = 0.208862, R = 2.629991, cost 2.525560 | 1.952 % | 1.87 % (0.05) |

- The claim "4.72 % at violation 0.10" is VERIFIED (exact gain 4.720 %, same decision to six digits, one local
  minimum on the grid, counted violation of the best decision on 2,000,000 independent draws 0.10025).
- The nominal cost is 0 here, so the gain is the same in % of cost and in % of PoR.
- The free ellipsoid (an interval [l, h] in one dimension) reaches the best decision exactly: its robust decision is
  its own midpoint and half-length. So here (2) = (4). VERIFIED (two-line argument in the script).
- The gain FALLS as the target gets stricter (4.7, 3.3, 2.0 %).
- At the best decision the two ends of the interval fail with probabilities 0.0795 and 0.0205. One size forces
  0.05 and 0.05. This is a risk split between two pieces, as in Sections 3 and 4 of the draft.

## 4. Family A (quadratic in u): gain against eta (Question 1)

`run_main.py` -> `results/A33_*.json` -> `summarize.py` -> `summary.md`, `fig_gain_vs_eta.png`.
n = 3 decisions, d = 3 data dimensions. The linear part of the three coefficients has standard deviation 0.16,
0.27, 0.42. The quadratic part has standard deviation eta x (0.4, 1.0, 0.7). So eta = 0.16 to 0.32 is a quadratic
part about as large as the linear part, and eta = 0.01 is a correction of a few percent of it.
Gain of the best possible decision (4) over one size, in % of PoR. The last columns give the growth exponent
between consecutive values of eta and a fit on eta <= 0.08.

| Q | eps | eta 0.01 | eta 0.02 | eta 0.04 | eta 0.08 | eta 0.16 | eta 0.32 | local exponent between consecutive eta | fitted exponent, eta <= 0.08 |
|---|---|---|---|---|---|---|---|---|---|
| ind | 0.10 | 0.01470 | 0.05714 | 0.21688 | 0.82705 | 4.77536 | 11.44555 | 1.96, 1.92, 1.93, 2.53, 1.26 | 1.94 |
| ind | 0.05 | 0.00793 | 0.03012 | 0.10939 | 0.38861 | 2.39088 | 10.37032 | 1.93, 1.86, 1.83, 2.62, 2.12 | 1.87 |
| ind | 0.01 | 0.00325 | 0.01181 | 0.03964 | 0.12569 | 0.78747 | 5.71333 | 1.86, 1.75, 1.66, 2.65, 2.86 | 1.76 |
| psd | 0.10 | 0.00129 | 0.00440 | 0.01283 | 0.00637 | 0.03156 | 0.26209 | 1.77, 1.54, -1.01, 2.31, 3.05 | 0.85 |
| psd | 0.05 | 0.00080 | 0.00268 | 0.00176 | 0.00725 | 0.03094 | 0.00980 | 1.73, -0.61, 2.04, 2.09, -1.66 | 0.89 |
| psd | 0.01 | 0.00040 | 0.00127 | 0.00143 | 0.00545 | 0.02067 | 0.00000 | 1.66, 0.16, 1.93, 1.92, -27.02 | 1.14 |
| nsd | 0.10 | 0.00174 | 0.00810 | 0.04327 | 0.29775 | 0.82996 | 3.36730 | 2.21, 2.42, 2.78, 1.48, 2.02 | 2.47 |
| nsd | 0.05 | 0.00115 | 0.00547 | 0.03015 | 0.20076 | 0.30921 | 0.93471 | 2.25, 2.46, 2.74, 0.62, 1.60 | 2.48 |
| nsd | 0.01 | 0.00064 | 0.00318 | 0.01836 | 0.09676 | 0.01886 | 0.13103 | 2.31, 2.53, 2.40, -2.36, 2.80 | 2.42 |

The same gains in % of |cost|:

| Q | eps | eta 0.01 | eta 0.02 | eta 0.04 | eta 0.08 | eta 0.16 | eta 0.32 | PoR at eta 0.32, % of cost |
|---|---|---|---|---|---|---|---|---|
| ind | 0.10 | 0.00412 | 0.01610 | 0.06166 | 0.23992 | 1.51025 | 4.62947 | 40.4 |
| ind | 0.05 | 0.00272 | 0.01041 | 0.03833 | 0.14035 | 0.94872 | 5.64116 | 54.4 |
| ind | 0.01 | 0.00150 | 0.00551 | 0.01899 | 0.06359 | 0.45094 | 4.70459 | 82.3 |
| psd | 0.10 | 0.00037 | 0.00129 | 0.00393 | 0.00211 | 0.01209 | 0.12877 | 49.1 |
| psd | 0.05 | 0.00028 | 0.00097 | 0.00067 | 0.00303 | 0.01527 | 0.00630 | 64.3 |
| psd | 0.01 | 0.00019 | 0.00063 | 0.00075 | 0.00324 | 0.01506 | 0.00000 | 99.0 |
| nsd | 0.10 | 0.00048 | 0.00215 | 0.01086 | 0.06606 | 0.13641 | 0.34747 | 10.3 |
| nsd | 0.05 | 0.00038 | 0.00175 | 0.00900 | 0.05128 | 0.05536 | 0.10650 | 11.4 |
| nsd | 0.01 | 0.00028 | 0.00133 | 0.00694 | 0.02902 | 0.00360 | 0.01603 | 12.2 |

![gain against eta](fig_gain_vs_eta.png)

Figure: the first table, on logarithmic axes. Dashed line: slope 2, for reference. Hollow marker labelled 0: the
gain is exactly zero (the decision buys one item only).

Small eta, to see the limit of the growth law (`eta_small.py` -> `eta_small_<kind>.txt`; decisions (1) and (4) only,
eps = 10 %, the samples of replicate 0 of the campaign; eta = 0.01 and 0.02 repeat the campaign as a check):

| Q | eta | gain of (4), % of PoR | gain / eta^2 | exponent from the previous eta |
|---|---|---|---|---|
| ind | 0.00125 | 0.0002371 | 151.7 |  |
| ind | 0.0025 | 0.0009413 | 150.6 | 1.989 |
| ind | 0.005 | 0.0037304 | 149.2 | 1.987 |
| ind | 0.01 | 0.0146956 | 147.0 | 1.978 |
| ind | 0.02 | 0.0571356 | 142.8 | 1.959 |
| psd | 0.00125 | 0.0000229 | 14.7 |  |
| psd | 0.0025 | 0.0000900 | 14.4 | 1.974 |
| psd | 0.005 | 0.0003471 | 13.9 | 1.947 |
| psd | 0.01 | 0.0012852 | 12.9 | 1.889 |
| psd | 0.02 | 0.0043992 | 11.0 | 1.775 |
| nsd | 0.00125 | 0.0000239 | 15.3 |  |
| nsd | 0.0025 | 0.0000976 | 15.6 | 2.026 |
| nsd | 0.005 | 0.0004048 | 16.2 | 2.053 |
| nsd | 0.01 | 0.0017452 | 17.5 | 2.108 |
| nsd | 0.02 | 0.0080976 | 20.2 | 2.214 |

- **The eta^2 law.** In the small-eta table the exponent tends to 2 for all three types of Q and gain / eta^2
  tends to a constant (about 150 for indefinite Q, about 15 for the other two, in % of PoR at 10 %). The claim of
  the theory member, "the gain for a small quadratic term grows like eta squared", is CONFIRMED numerically on
  this instance at 10 %. It is not a proof, and the constant was not compared with a formula. NOT CHECKED: small eta
  at 5 % and 1 %.
- **Gain against eta, indefinite Q.** Exponent close to 2 up to eta = 0.08. Beyond that the decisions change by
  large amounts (at eta = 0.32 the one-size decision and the best decision both drop item 2) and the growth is no
  longer a power law. The fitted exponent on 0.01 to 0.08 falls a little as the target gets stricter.
- **Negative semidefinite Q (row concave in u).** Gains 3 to 8 times smaller than for indefinite Q at the same
  eta, at 10 %. Exponent 2 in the limit, then 2.2 to 2.8 between eta = 0.01 and 0.08: the eta^2 law UNDERSTATES the gain of
  a concave row once eta is not small.
- **Positive semidefinite Q (row convex in u).** Gains below 0.05 % of PoR except at eta = 0.32 and 10 %. Not
  monotone in eta: as eta grows the one-size decision drops item 2 (from eta = 0.08 at 10 %, from 0.04 at 5 % and
  1 %) and moves towards item 1 alone (reached at eta = 0.32 for 5 % and 1 %). With a single item every decision
  lies on the same ray, so nothing can be gained.
- **Threshold fixed in advance** (mean > max(3 SE, 0.05 % of PoR)). DETECTED: ind at 10 %: eta = 0.02, 0.04, 0.08, 0.16, 0.32; ind at 5 %: eta = 0.04, 0.08, 0.16, 0.32; ind at 1 %: eta = 0.08, 0.16, 0.32; psd at 10 %: eta = 0.32; psd at 5 %: none; psd at 1 %: none; nsd at 10 %: eta = 0.08, 0.16, 0.32; nsd at 5 %: eta = 0.08, 0.16, 0.32; nsd at 1 %: eta = 0.08, 0.32.
  All other cells are positive and stable across replicates but below 0.05 % of PoR.
- **Stricter target, smaller gain** in % of PoR for indefinite and negative semidefinite Q at every eta. Not so
  in % of cost (indefinite Q, eta = 0.32: the gain is largest at 5 %), and not always for the tiny gains of the
  convex row. Over all families: it falls in 17 of 26 instances (those with results at all three eps and a gain above 0.05 % of PoR at some eps); exceptions, with the gains at 10 %, 5 %, 1 %: A32_nsd_eta0.08 (0.031, 0.312, 0.023); C33_K3_s1 (0.853, 1.635, 0.445); D32_exp_g1 (0.046, 0.072, 0.053); D32_sat_m2 (0.056, 0.126, 0.571); D33_exp_g0.5 (0.062, 0.072, 0.054); D33_exp_g1 (0.039, 0.053, 0.048); D33_sat_m1 (0.097, 0.486, 0.004); D33_sat_m2 (0.036, 0.054, 0.347); E33_tau0.2 (0.000, 0.000, 1.187).
- The gain is not monotone in eta for the concave row at 1 % (0.097 at eta = 0.08, 0.019 at 0.16, 0.131 at 0.32;
  each confirmed by the counted test sample, and (2) = (4) in each): at eta = 0.16 the one-size decision happens
  to lie close to the best one.
- Confirmation on the independent counted sample: see the columns "matched on test" and "test viol" of
  `summary.md`, Family A. The matched gains agree with the table within 0.03 % of PoR (counting noise).

Smaller instances (n = 2 or d = 2). "gain (2)" is the local search; notes flag where it stalled.

| instance | eps | reps | rho | PoR, % of cost | gain (4), % PoR (SE) | gain (4), % cost | gain (2) local search, % PoR | (4) matched on test, % PoR | counted test violation (1) / (4) | one size z1 | best z4 | notes |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A22_ind_eta0.08 | 0.10 | 3 | 1.2362 | 27.2 | 0.0000 (0.0000) | 0.0000 | 0.0000 | -0.000 | 0.10022 / 0.10022 | [0.82, 0.0] | [0.82, 0.0] |  |
| A22_ind_eta0.08 | 0.05 | 3 | 1.6014 | 35.0 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.04999 / 0.04999 | [0.773, 0.0] | [0.773, 0.0] |  |
| A22_ind_eta0.08 | 0.01 | 3 | 2.2866 | 51.1 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01008 / 0.01008 | [0.691, 0.0] | [0.691, 0.0] |  |
| A22_ind_eta0.32 | 0.10 | 3 | 1.1764 | 33.9 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.10030 / 0.10030 | [0.78, 0.0] | [0.78, 0.0] |  |
| A22_ind_eta0.32 | 0.05 | 3 | 1.5521 | 47.9 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.05002 / 0.05002 | [0.706, 0.0] | [0.706, 0.0] |  |
| A22_ind_eta0.32 | 0.01 | 3 | 2.2517 | 80.1 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01004 / 0.01004 | [0.58, 0.0] | [0.58, 0.0] |  |
| A22_nsd_eta0.08 | 0.10 | 3 | 1.2444 | 20.6 | 0.0217 (0.0000) | 0.0045 | 0.0217 | 0.035 | 0.10034 / 0.10030 | [0.724, 0.118] | [0.736, 0.108] |  |
| A22_nsd_eta0.08 | 0.05 | 3 | 1.5993 | 23.9 | 0.0137 (0.0000) | 0.0033 | 0.0137 | 0.009 | 0.04995 / 0.04998 | [0.698, 0.12] | [0.706, 0.114] |  |
| A22_nsd_eta0.08 | 0.01 | 3 | 2.2438 | 28.1 | 0.0014 (0.0000) | 0.0004 | 0.0014 | -0.011 | 0.01005 / 0.01007 | [0.658, 0.13] | [0.66, 0.128] |  |
| A22_nsd_eta0.32 | 0.10 | 3 | 0.4474 | 8.9 | 0.9195 (0.0000) | 0.0816 | 0.9195 | 0.952 | 0.10027 / 0.10005 | [0.694, 0.221] | [0.731, 0.19] |  |
| A22_nsd_eta0.32 | 0.05 | 3 | 0.5466 | 9.5 | 0.4347 (0.0000) | 0.0413 | 0.4347 | 0.441 | 0.05001 / 0.04996 | [0.714, 0.2] | [0.736, 0.181] |  |
| A22_nsd_eta0.32 | 0.01 | 3 | 0.6701 | 9.9 | 0.0958 (0.0000) | 0.0095 | 0.0958 | 0.098 | 0.00998 / 0.00996 | [0.728, 0.184] | [0.738, 0.176] |  |
| A22_psd_eta0.08 | 0.10 | 3 | 1.3018 | 29.4 | 0.0000 (0.0000) | 0.0000 | 0.0000 | -0.000 | 0.10014 / 0.10014 | [0.806, 0.0] | [0.806, 0.0] |  |
| A22_psd_eta0.08 | 0.05 | 3 | 1.6631 | 37.7 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.04994 / 0.04994 | [0.758, 0.0] | [0.758, 0.0] |  |
| A22_psd_eta0.08 | 0.01 | 3 | 2.3416 | 54.8 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01006 / 0.01006 | [0.674, 0.0] | [0.674, 0.0] |  |
| A22_psd_eta0.32 | 0.10 | 3 | 1.3289 | 42.0 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.10038 / 0.10038 | [0.735, 0.0] | [0.735, 0.0] |  |
| A22_psd_eta0.32 | 0.05 | 3 | 1.6806 | 57.4 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.05001 / 0.05001 | [0.663, 0.0] | [0.663, 0.0] |  |
| A22_psd_eta0.32 | 0.01 | 3 | 2.3510 | 93.2 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01007 / 0.01007 | [0.54, 0.0] | [0.54, 0.0] |  |
| A32_ind_eta0.08 | 0.10 | 3 | 1.2265 | 30.9 | 0.0002 (0.0000) | 0.0001 | 0.0002 | 0.004 | 0.10023 / 0.10023 | [0.663, 0.0, 0.126] | [0.662, 0.0, 0.128] |  |
| A32_ind_eta0.08 | 0.05 | 3 | 1.5947 | 39.4 | 0.0035 (0.0000) | 0.0014 | 0.0035 | -0.001 | 0.05005 / 0.05006 | [0.666, 0.0, 0.086] | [0.66, 0.0, 0.09] |  |
| A32_ind_eta0.08 | 0.01 | 3 | 2.2841 | 56.6 | 0.0046 (0.0000) | 0.0026 | 0.0046 | -0.010 | 0.01005 / 0.01006 | [0.647, 0.0, 0.034] | [0.64, 0.0, 0.04] |  |
| A32_ind_eta0.32 | 0.10 | 3 | 1.1739 | 38.8 | 0.0259 (0.0000) | 0.0100 | 0.0259 | 0.021 | 0.10029 / 0.10029 | [0.723, 0.0, 0.044] | [0.7, 0.0, 0.062] |  |
| A32_ind_eta0.32 | 0.05 | 3 | 1.5521 | 53.5 | 0.0000 (0.0000) | 0.0000 | 0.0000 | -0.000 | 0.05002 / 0.05002 | [0.706, 0.0, 0.0] | [0.706, 0.0, 0.0] |  |
| A32_ind_eta0.32 | 0.01 | 3 | 2.2517 | 86.9 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01004 / 0.01004 | [0.58, 0.0, 0.0] | [0.58, 0.0, 0.0] |  |
| A32_nsd_eta0.08 | 0.10 | 3 | 1.2475 | 23.9 | 0.0307 (0.0000) | 0.0073 | 0.0307 | 0.031 | 0.10015 / 0.10015 | [0.684, 0.0, 0.146] | [0.671, 0.0, 0.157] |  |
| A32_nsd_eta0.08 | 0.05 | 3 | 1.6057 | 27.3 | 0.3119 (0.0000) | 0.0852 | 0.0092 | 0.314 | 0.05015 / 0.05016 | [0.681, 0.0, 0.13] | [0.501, 0.305, 0.0] | local search of (2) stalled, see Section 7 |
| A32_nsd_eta0.08 | 0.01 | 3 | 2.1556 | 30.4 | 0.0231 (0.0000) | 0.0070 | 0.0231 | 0.034 | 0.01007 / 0.01002 | [0.524, 0.267, 0.0] | [0.513, 0.276, 0.0] |  |
| A32_nsd_eta0.32 | 0.10 | 3 | 0.4465 | 11.6 | 3.6683 (0.0000) | 0.4270 | 3.0242 | 3.776 | 0.10058 / 0.10022 | [0.307, 0.577, 0.0] | [0.504, 0.409, 0.0] | local search of (2) stalled, see Section 7 |
| A32_nsd_eta0.32 | 0.05 | 3 | 0.5431 | 12.3 | 1.9934 (0.0000) | 0.2451 | 1.9934 | 2.034 | 0.05040 / 0.05017 | [0.437, 0.458, 0.0] | [0.546, 0.366, 0.0] |  |
| A32_nsd_eta0.32 | 0.01 | 3 | 0.6515 | 12.7 | 0.4266 (0.0000) | 0.0541 | 0.4266 | 0.424 | 0.01004 / 0.01008 | [0.521, 0.383, 0.0] | [0.564, 0.346, 0.0] |  |
| A32_psd_eta0.08 | 0.10 | 3 | 1.2962 | 33.1 | 0.0006 (0.0000) | 0.0002 | 0.0006 | -0.005 | 0.10026 / 0.10025 | [0.652, 0.0, 0.124] | [0.655, 0.0, 0.123] |  |
| A32_psd_eta0.08 | 0.05 | 3 | 1.6584 | 42.0 | 0.0002 (0.0000) | 0.0001 | 0.0002 | -0.013 | 0.04999 / 0.05002 | [0.644, 0.0, 0.092] | [0.642, 0.0, 0.093] |  |
| A32_psd_eta0.08 | 0.01 | 3 | 2.3389 | 60.2 | 0.0013 (0.0000) | 0.0008 | 0.0013 | -0.008 | 0.01010 / 0.01010 | [0.61, 0.0, 0.051] | [0.607, 0.0, 0.053] |  |
| A32_psd_eta0.32 | 0.10 | 3 | 1.3254 | 47.2 | 0.0319 (0.0000) | 0.0151 | 0.0319 | 0.035 | 0.10030 / 0.10031 | [0.685, 0.0, 0.04] | [0.663, 0.0, 0.056] |  |
| A32_psd_eta0.32 | 0.05 | 3 | 1.6806 | 63.4 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.05001 / 0.05001 | [0.663, 0.0, 0.0] | [0.663, 0.0, 0.0] |  |
| A32_psd_eta0.32 | 0.01 | 3 | 2.3510 | 100.6 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.01007 / 0.01007 | [0.54, 0.0, 0.0] | [0.54, 0.0, 0.0] |  |

- A22 (2 decisions, 2 data dimensions), indefinite and positive semidefinite Q: gain 0.0000 at every eta and eps.
  The one-size decision buys one item only, and so does the best decision. VERIFIED. A nonlinear row alone does not
  create a gain; the decision must be able to trade the items against each other.
- A32 with negative semidefinite Q and eta = 0.32 gains 3.67 % of PoR at 10 %: as
  much as the 3-dimensional case.

## 5. Family C (max of affine pieces as one row) (Question 3)

`results/C33_*.json`. K = 2 or 3 pieces, n = 3, d = 3. `s0` is hand-built, `s1` to `s3` are random draws.

| instance | eps | reps | rho | PoR, % of cost | gain (4), % PoR (SE) | gain (4), % cost | gain (3), % PoR | gain (2) local search, % PoR | (4) matched on test, % PoR | counted test violation (1) / (4) | one size z1 | best z4 | notes |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| C33_K2_s0 | 0.10 | 3 | 1.4462 | 32.4 | 3.5351 (0.0000) | 1.1448 | 3.5304 | 3.5351 | 3.562 | 0.10027 / 0.10015 | [0.333, 0.248, 0.154] | [0.24, 0.312, 0.176] |  |
| C33_K2_s0 | 0.05 | 3 | 1.8040 | 39.2 | 2.1926 (0.0000) | 0.8601 | 2.1894 | 2.1926 | 2.154 | 0.04991 / 0.05003 | [0.316, 0.242, 0.141] | [0.25, 0.289, 0.156] |  |
| C33_K2_s0 | 0.01 | 3 | 2.4751 | 52.1 | 1.0769 (0.0000) | 0.5605 | 1.0754 | 1.0769 | 1.090 | 0.01005 / 0.01004 | [0.29, 0.229, 0.123] | [0.251, 0.256, 0.132] |  |
| C33_K2_s1 | 0.10 | 3 | 1.2815 | 32.4 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.0000 | -0.000 | 0.10006 / 0.10006 | [0.0, 0.256, 0.425] | [0.0, 0.256, 0.425] |  |
| C33_K2_s1 | 0.05 | 3 | 1.6448 | 40.2 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.0000 | 0.000 | 0.05002 / 0.05003 | [0.262, 0.156, 0.275] | [0.262, 0.156, 0.275] |  |
| C33_K2_s1 | 0.01 | 3 | 2.3351 | 49.7 | 0.0424 (0.0000) | 0.0211 | 0.0422 | 0.0424 | 0.037 | 0.01002 / 0.01003 | [0.403, 0.096, 0.181] | [0.39, 0.097, 0.19] |  |
| C33_K2_s2 | 0.10 | 3 | 1.4221 | 21.1 | 1.3088 (0.0000) | 0.2765 | 0.9526 | 1.3088 | 1.277 | 0.10024 / 0.10032 | [0.134, 0.225, 0.393] | [0.161, 0.148, 0.441] |  |
| C33_K2_s2 | 0.05 | 3 | 1.7758 | 26.3 | 0.3740 (0.0000) | 0.0982 | 0.1698 | 0.3740 | 0.349 | 0.04999 / 0.05005 | [0.121, 0.199, 0.397] | [0.147, 0.156, 0.416] |  |
| C33_K2_s2 | 0.01 | 3 | 2.4439 | 36.3 | 0.1002 (0.0000) | 0.0364 | 0.0278 | 0.1002 | 0.085 | 0.01006 / 0.01006 | [0.101, 0.166, 0.393] | [0.124, 0.154, 0.386] |  |
| C33_K2_s3 | 0.10 | 3 | 1.4077 | 43.4 | 0.9819 (0.0000) | 0.4260 | 0.9819 | 0.9819 | 0.995 | 0.10025 / 0.10017 | [0.0, 0.141, 0.599] | [0.0, 0.073, 0.662] |  |
| C33_K2_s3 | 0.05 | 3 | 1.7676 | 53.7 | 0.3806 (0.0000) | 0.2042 | 0.3806 | 0.3806 | 0.330 | 0.04996 / 0.05011 | [0.0, 0.138, 0.553] | [0.0, 0.1, 0.589] |  |
| C33_K2_s3 | 0.01 | 3 | 2.4359 | 72.3 | 0.0310 (0.0000) | 0.0224 | 0.0021 | 0.0310 | 0.047 | 0.01008 / 0.01006 | [0.057, 0.092, 0.476] | [0.076, 0.077, 0.476] |  |
| C33_K3_s0 | 0.10 | 3 | 1.4509 | 32.5 | 3.2269 (0.0000) | 1.0479 | 3.2269 | 3.2269 | 3.234 | 0.10030 / 0.10026 | [0.333, 0.248, 0.154] | [0.256, 0.254, 0.214] |  |
| C33_K3_s0 | 0.05 | 2 | 1.8084 | 39.3 | 2.0217 (0.0000) | 0.7948 | 2.0217 | 2.0217 | 1.971 | 0.04993 / 0.05007 | [0.316, 0.242, 0.141] | [0.261, 0.246, 0.184] |  |
| C33_K3_s0 | 0.01 | 2 | 2.4785 | 52.1 | 1.0106 (0.0000) | 0.5267 | 1.0106 | 1.0106 | 1.048 | 0.01007 / 0.01002 | [0.29, 0.228, 0.123] | [0.257, 0.231, 0.149] |  |
| C33_K3_s1 | 0.10 | 3 | 1.3863 | 34.8 | 0.8530 (0.0000) | 0.2968 | 0.8530 | 0.8530 | 0.892 | 0.10012 / 0.09998 | [0.0, 0.25, 0.417] | [0.0, 0.317, 0.36] |  |
| C33_K3_s1 | 0.05 | 2 | 1.7725 | 43.9 | 1.6354 (0.0000) | 0.7182 | 1.6354 | 1.6354 | 1.598 | 0.04988 / 0.05000 | [0.036, 0.238, 0.36] | [0.0, 0.282, 0.353] |  |
| C33_K3_s1 | 0.01 | 2 | 2.4551 | 59.3 | 0.4451 (0.0000) | 0.2642 | 0.4268 | 0.4451 | 0.467 | 0.01011 / 0.01008 | [0.052, 0.222, 0.304] | [0.013, 0.235, 0.324] |  |

What the pieces do (slack of a piece = distance of its bound from its mean in its own standard deviations; risk of
a piece = probability that this piece is above the bound, counted on the test sample):

| instance | eps | slack of each piece at (1), in its own standard deviations | the same at (4) | sizes of (3) | risk of each piece at (1) | at (3) | at (4) |
|---|---|---|---|---|---|---|---|
| C33_K2_s0 | 0.10 | [1.4462, 1.4462] | [1.3047, 1.7865] | [1.3048, 1.7877] | [0.0743, 0.0741] | [0.0961, 0.0368] | [0.0962, 0.0369] |
| C33_K2_s0 | 0.05 | [1.804, 1.804] | [1.6761, 2.0862] | [1.6762, 2.087] | [0.0355, 0.0355] | [0.0468, 0.0184] | [0.0468, 0.0184] |
| C33_K2_s0 | 0.01 | [2.4751, 2.4751] | [2.3672, 2.6891] | [2.3672, 2.6895] | [0.0067, 0.0067] | [0.009, 0.0036] | [0.009, 0.0036] |
| C33_K2_s1 | 0.10 | [1.2815, 3.0172] | [1.2815, 3.0172] | [1.2815, 1.3744] | [0.1001, 0.0013] | [0.1001, 0.0013] | [0.1001, 0.0013] |
| C33_K2_s1 | 0.05 | [1.6448, 3.046] | [1.6448, 3.0463] | [1.6448, 2.599] | [0.05, 0.0012] | [0.05, 0.0012] | [0.05, 0.0012] |
| C33_K2_s1 | 0.01 | [2.3351, 2.867] | [2.3309, 2.9714] | [2.3309, 2.9716] | [0.0098, 0.0021] | [0.0099, 0.0015] | [0.0099, 0.0015] |
| C33_K2_s2 | 0.10 | [1.4221, 1.4221] | [1.3415, 1.4768] | [1.3497, 1.4958] | [0.0776, 0.0777] | [0.0888, 0.0675] | [0.0901, 0.0701] |
| C33_K2_s2 | 0.05 | [1.7758, 1.7758] | [1.7318, 1.7977] | [1.7396, 1.8086] | [0.0379, 0.0379] | [0.041, 0.0353] | [0.0417, 0.0361] |
| C33_K2_s2 | 0.01 | [2.4439, 2.4439] | [2.457, 2.4256] | [2.4629, 2.4298] | [0.0073, 0.0073] | [0.0069, 0.0076] | [0.007, 0.0077] |
| C33_K2_s3 | 0.10 | [1.4077, 1.4077] | [1.3476, 1.5001] | [1.3476, 1.5001] | [0.0798, 0.0797] | [0.0891, 0.0669] | [0.0891, 0.0669] |
| C33_K2_s3 | 0.05 | [1.7676, 1.7676] | [1.7223, 1.8294] | [1.7223, 1.8294] | [0.0387, 0.0385] | [0.0427, 0.0337] | [0.0427, 0.0337] |
| C33_K2_s3 | 0.01 | [2.4359, 2.4359] | [2.4297, 2.4375] | [2.4314, 2.4413] | [0.0075, 0.0075] | [0.0076, 0.0073] | [0.0076, 0.0074] |
| C33_K3_s0 | 0.10 | [1.4509, 1.4509, 1.619] | [1.315, 1.7441, 1.7403] | [1.315, 1.7441, 1.7403] | [0.0736, 0.0735, 0.0527] | [0.0945, 0.0405, 0.0408] | [0.0945, 0.0405, 0.0408] |
| C33_K3_s0 | 0.05 | [1.8084, 1.8084, 1.9834] | [1.6857, 2.0544, 2.0772] | [1.6857, 2.0544, 2.0772] | [0.0352, 0.0352, 0.0236] | [0.0459, 0.0199, 0.0188] | [0.0459, 0.0199, 0.0188] |
| C33_K3_s0 | 0.01 | [2.4785, 2.4785, 2.678] | [2.3746, 2.6702, 2.739] | [2.3746, 2.6702, 2.739] | [0.0066, 0.0066, 0.0037] | [0.0088, 0.0038, 0.003] | [0.0088, 0.0038, 0.003] |
| C33_K3_s1 | 0.10 | [1.3863, 3.2791, 1.405] | [1.3543, 3.2136, 1.433] | [1.3543, 1.3851, 1.433] | [0.0828, 0.0005, 0.0801] | [0.0877, 0.0007, 0.076] | [0.0877, 0.0007, 0.076] |
| C33_K3_s1 | 0.05 | [1.7725, 4.224, 1.7725] | [1.7032, 4.0907, 1.8181] | [0.2187, 4.0907, 1.8181] | [0.0381, 0.0, 0.0381] | [0.0443, 0.0, 0.0345] | [0.0443, 0.0, 0.0345] |
| C33_K3_s1 | 0.01 | [2.4551, 5.7854, 2.4551] | [2.3769, 5.7503, 2.5276] | [2.3791, 4.3815, 2.5278] | [0.0071, 0.0, 0.0071] | [0.0088, 0.0, 0.0058] | [0.0088, 0.0, 0.0058] |

- **One size** gives every tight piece the SAME slack rho, hence the same risk. The **best decision** gives them
  different slacks: in `C33_K2_s0` at 10 % the slacks go from (1.446, 1.446) to (1.305, 1.787) and the risks from
  (0.074, 0.074) to (0.096, 0.037). This is the risk split of Sections 3 and 4 of the draft, inside one row.
  VERIFIED.
- **No gain when only one piece is tight** (`C33_K2_s1` at 10 % and 5 %: slacks 1.28 and 3.02, gain 0.0000). Then
  the row is a linear row in effect. At 1 % the second piece starts to carry risk (0.002 of 0.010) and a gain of
  0.042 % appears. VERIFIED.
- **One size per piece (3) against the best possible (4):** one size per piece reaches (4) within 0.005 % of PoR in 13 of 18 cells (6 instances x 3 eps); it falls short in: C33_K2_s2 at 10 % (0.953 of 1.309); C33_K2_s2 at 5 % (0.170 of 0.374); C33_K2_s2 at 1 % (0.028 of 0.100); C33_K2_s3 at 1 % (0.002 of 0.031); C33_K3_s1 at 1 % (0.427 of 0.445). The free ellipsoid (local search) equals (4) in 18 of 18 cells.
  So sizes per piece are often but not always enough: the best decision can also need another direction inside a
  piece. VERIFIED for these 6 instances.
- The sizes of (3) are not unique when a piece is not tight (`C33_K3_s1` at 5 %: the reported sizes price piece 2
  instead of piece 1 and give the same decision as (4)).
- **The free ellipsoid (2)** reaches (4) in every cell (7 to 13 of the 11 to 13 starts of the first replicate end
  at the best). VERIFIED for these instances. Here the row is convex in u: the safe region is a convex cone-like
  set and the ellipsoid touches one face per tight piece.
- The gain is not monotone in the target (`C33_K3_s1`: 0.85,
  1.64, 0.45 % at 10 %, 5 %, 1 %; the one-size decision
  changes the items it buys).
- Ranking found: one size <= one size per piece <= free ellipsoid = best possible.

## 6. Families B, D, E (one example each, and a few more)

B, product of two uncertain factors (`results/B33_*.json`; the three `eta0` variants are controls, Section 2):

| instance | eps | reps | rho | PoR, % of cost | gain (4), % PoR (SE) | gain (4), % cost | gain (2) local search, % PoR | (4) matched on test, % PoR | counted test violation (1) / (4) | one size z1 | best z4 | notes |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| B33_tau0.1_eta1 | 0.10 | 3 | 1.2646 | 21.3 | 0.0002 (0.0000) | 0.0000 | 0.0002 | -0.003 | 0.10028 / 0.10026 | [0.37, 0.0, 0.402] | [0.368, 0.0, 0.404] |  |
| B33_tau0.1_eta1 | 0.05 | 3 | 1.6285 | 26.5 | 0.0001 (0.0000) | 0.0000 | 0.0001 | 0.000 | 0.05007 / 0.05007 | [0.418, 0.0, 0.337] | [0.416, 0.0, 0.338] |  |
| B33_tau0.1_eta1 | 0.01 | 3 | 2.3108 | 36.4 | 0.0001 (0.0000) | 0.0000 | 0.0001 | 0.001 | 0.00996 / 0.00996 | [0.443, 0.0, 0.27] | [0.442, 0.0, 0.271] |  |
| B33_tau0.2_eta1 | 0.10 | 3 | 1.2511 | 39.2 | 0.0008 (0.0000) | 0.0003 | 0.0008 | 0.012 | 0.10026 / 0.10023 | [0.443, 0.0, 0.258] | [0.44, 0.0, 0.26] |  |
| B33_tau0.2_eta1 | 0.05 | 3 | 1.6158 | 50.0 | 0.0004 (0.0000) | 0.0002 | 0.0004 | 0.000 | 0.05012 / 0.05012 | [0.435, 0.0, 0.221] | [0.433, 0.0, 0.223] |  |
| B33_tau0.2_eta1 | 0.01 | 3 | 2.2994 | 71.1 | 0.0001 (0.0000) | 0.0001 | 0.0001 | 0.001 | 0.00995 / 0.00994 | [0.402, 0.0, 0.178] | [0.401, 0.0, 0.179] |  |
| B33_tau0.3_eta1 | 0.10 | 3 | 1.2395 | 57.3 | 0.0013 (0.0000) | 0.0007 | 0.0013 | -0.013 | 0.10031 / 0.10035 | [0.425, 0.0, 0.203] | [0.421, 0.0, 0.206] |  |
| B33_tau0.3_eta1 | 0.05 | 3 | 1.6052 | 74.5 | 0.0006 (0.0000) | 0.0004 | 0.0006 | -0.005 | 0.05012 / 0.05014 | [0.396, 0.0, 0.173] | [0.394, 0.0, 0.174] |  |
| B33_tau0.3_eta1 | 0.01 | 3 | 2.2904 | 109.0 | 0.0002 (0.0000) | 0.0002 | 0.0002 | -0.003 | 0.00998 / 0.00998 | [0.342, 0.0, 0.136] | [0.341, 0.0, 0.136] |  |

D, concave in u (`results/D3*.json`; `D33_exp_g0` is a control, Section 2):

| instance | eps | reps | rho | PoR, % of cost | gain (4), % PoR (SE) | gain (4), % cost | gain (2) local search, % PoR | (4) matched on test, % PoR | counted test violation (1) / (4) | one size z1 | best z4 | notes |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| D32_exp_g0.5 | 0.10 | 3 | 1.1983 | 22.0 | 0.0904 (0.0000) | 0.0199 | 0.0904 | 0.080 | 0.10019 / 0.10025 | [0.718, 0.0, 0.131] | [0.691, 0.0, 0.152] |  |
| D32_exp_g0.5 | 0.05 | 3 | 1.5726 | 25.3 | 0.0885 (0.0000) | 0.0224 | 0.0885 | 0.076 | 0.05004 / 0.05009 | [0.743, 0.0, 0.093] | [0.718, 0.0, 0.113] |  |
| D32_exp_g0.5 | 0.01 | 2 | 2.2711 | 30.0 | 0.0570 (0.0000) | 0.0171 | 0.0570 | 0.066 | 0.01006 / 0.01004 | [0.766, 0.0, 0.052] | [0.748, 0.0, 0.065] |  |
| D32_exp_g1 | 0.10 | 3 | 1.1287 | 18.5 | 0.0463 (0.0000) | 0.0086 | 0.0463 | 0.045 | 0.10029 / 0.10028 | [0.712, 0.0, 0.156] | [0.687, 0.0, 0.175] |  |
| D32_exp_g1 | 0.05 | 3 | 1.5118 | 20.6 | 0.0720 (0.0000) | 0.0148 | 0.0720 | 0.071 | 0.05008 / 0.05009 | [0.778, 0.0, 0.092] | [0.75, 0.0, 0.115] |  |
| D32_exp_g1 | 0.01 | 2 | 2.2315 | 22.7 | 0.0525 (0.0000) | 0.0119 | 0.0525 | 0.063 | 0.01005 / 0.01002 | [0.842, 0.0, 0.031] | [0.824, 0.0, 0.045] |  |
| D32_sat_m1 | 0.10 | 3 | 0.9962 | 22.8 | 0.0255 (0.0000) | 0.0058 | 0.0255 | 0.016 | 0.10018 / 0.10023 | [0.68, 0.0, 0.156] | [0.694, 0.0, 0.145] |  |
| D32_sat_m1 | 0.05 | 3 | 1.1022 | 24.6 | 0.0041 (0.0000) | 0.0010 | 0.0041 | 0.002 | 0.01667 / 0.00000 | [0.87, 0.0, 0.0] | [0.87, 0.0, 0.0] |  |
| D32_sat_m1 | 0.01 | 2 | 1.1022 | 24.6 | 0.0041 (0.0000) | 0.0010 | 0.0041 | 0.003 | 0.00000 / 0.00000 | [0.87, 0.0, 0.0] | [0.87, 0.0, 0.0] |  |
| D32_sat_m2 | 0.10 | 3 | 1.2678 | 27.3 | 0.0556 (0.0000) | 0.0152 | 0.0556 | 0.074 | 0.10028 / 0.10019 | [0.681, 0.0, 0.131] | [0.663, 0.0, 0.145] |  |
| D32_sat_m2 | 0.05 | 3 | 1.6068 | 32.8 | 0.1257 (0.0000) | 0.0412 | 0.1257 | 0.115 | 0.05004 / 0.05008 | [0.67, 0.0, 0.112] | [0.647, 0.0, 0.13] |  |
| D32_sat_m2 | 0.01 | 3 | 2.0972 | 40.7 | 0.5706 (0.0000) | 0.2320 | 0.5706 | 0.570 | 0.01001 / 0.01001 | [0.647, 0.0, 0.094] | [0.707, 0.0, 0.05] |  |
| D33_exp_g0.5 | 0.10 | 3 | 1.1698 | 21.1 | 0.0621 (0.0000) | 0.0131 | 0.0621 | 0.055 | 0.10024 / 0.10024 | [0.587, 0.128, 0.123] | [0.564, 0.131, 0.139] |  |
| D33_exp_g0.5 | 0.05 | 3 | 1.5433 | 24.5 | 0.0723 (0.0000) | 0.0177 | 0.0723 | 0.089 | 0.04997 / 0.04990 | [0.641, 0.092, 0.095] | [0.61, 0.102, 0.109] |  |
| D33_exp_g0.5 | 0.01 | 2 | 2.2429 | 29.4 | 0.0545 (0.0000) | 0.0160 | 0.0545 | 0.062 | 0.00999 / 0.00997 | [0.702, 0.047, 0.062] | [0.674, 0.061, 0.071] |  |
| D33_exp_g1 | 0.10 | 3 | 1.0789 | 17.7 | 0.0387 (0.0000) | 0.0068 | 0.0387 | 0.029 | 0.10015 / 0.10020 | [0.501, 0.208, 0.139] | [0.502, 0.19, 0.154] |  |
| D33_exp_g1 | 0.05 | 2 | 1.4570 | 19.9 | 0.0527 (0.0000) | 0.0105 | 0.0527 | 0.039 | 0.05001 / 0.05008 | [0.607, 0.154, 0.092] | [0.581, 0.157, 0.109] |  |
| D33_exp_g1 | 0.01 | 2 | 2.1753 | 22.4 | 0.0480 (0.0000) | 0.0108 | 0.0480 | 0.053 | 0.00994 / 0.00993 | [0.755, 0.068, 0.04] | [0.72, 0.086, 0.051] |  |
| D33_sat_m1 | 0.10 | 3 | 0.9804 | 21.7 | 0.0968 (0.0000) | 0.0211 | 0.0968 | 0.102 | 0.10026 / 0.10023 | [0.566, 0.12, 0.143] | [0.537, 0.156, 0.134] |  |
| D33_sat_m1 | 0.05 | 3 | 1.1567 | 24.6 | 0.4860 (0.0000) | 0.1195 | 0.4860 | 0.330 | 0.04840 / 0.05011 | [0.746, 0.044, 0.056] | [0.718, 0.08, 0.046] |  |
| D33_sat_m1 | 0.01 | 2 | 1.1567 | 24.6 | 0.0041 (0.0000) | 0.0010 | 0.0041 | 0.001 | 0.00000 / 0.00000 | [0.87, 0.0, 0.0] | [0.87, 0.0, 0.0] |  |
| D33_sat_m2 | 0.10 | 3 | 1.2617 | 26.3 | 0.0364 (0.0000) | 0.0096 | 0.0364 | 0.037 | 0.10024 / 0.10023 | [0.587, 0.094, 0.125] | [0.574, 0.094, 0.136] |  |
| D33_sat_m2 | 0.05 | 3 | 1.5969 | 31.6 | 0.0540 (0.0000) | 0.0171 | 0.0540 | 0.052 | 0.04989 / 0.04990 | [0.591, 0.076, 0.112] | [0.575, 0.077, 0.123] |  |
| D33_sat_m2 | 0.01 | 2 | 2.1157 | 39.7 | 0.3470 (0.0000) | 0.1379 | 0.3470 | 0.344 | 0.00992 / 0.00989 | [0.58, 0.059, 0.098] | [0.637, 0.044, 0.068] |  |

E, norm row (`results/E33_*.json`):

| instance | eps | reps | rho | PoR, % of cost | gain (4), % PoR (SE) | gain (4), % cost | gain (2) local search, % PoR | (4) matched on test, % PoR | counted test violation (1) / (4) | one size z1 | best z4 | notes |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| E33_tau0.1 | 0.10 | 3 | 1.2950 | 4.3 | 0.0000 (0.0000) | 0.0000 | 0.0000 | -0.000 | 0.09988 / 0.09988 | [0.0, 0.23, 0.588] | [0.0, 0.23, 0.588] |  |
| E33_tau0.1 | 0.05 | 3 | 1.6558 | 5.7 | 0.0001 (0.0000) | 0.0000 | 0.0001 | 0.007 | 0.04988 / 0.04989 | [0.0, 0.229, 0.578] | [0.0, 0.229, 0.579] |  |
| E33_tau0.1 | 0.01 | 3 | 2.3340 | 8.6 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.001 | 0.00995 / 0.00994 | [0.0, 0.225, 0.562] | [0.0, 0.224, 0.562] |  |
| E33_tau0.2 | 0.10 | 3 | 1.2960 | 9.7 | 0.0004 (0.0000) | 0.0000 | 0.0004 | -0.009 | 0.09978 / 0.09979 | [0.0, 0.222, 0.556] | [0.0, 0.222, 0.556] |  |
| E33_tau0.2 | 0.05 | 3 | 1.6554 | 13.2 | 0.0000 (0.0000) | 0.0000 | 0.0000 | 0.000 | 0.04984 / 0.04984 | [0.0, 0.215, 0.539] | [0.0, 0.215, 0.54] |  |
| E33_tau0.2 | 0.01 | 3 | 2.3975 | 20.2 | 1.1869 (0.0007) | 0.2396 | 1.1869 | 1.266 | 0.00990 / 0.00987 | [0.329, 0.204, 0.254] | [0.221, 0.195, 0.346] |  |
| E33_tau0.4 | 0.10 | 3 | 1.7695 | 28.9 | 17.0660 (0.0000) | 4.9285 | 17.0660 | 17.070 | 0.09980 / 0.09986 | [0.431, 0.206, 0.127] | [0.181, 0.178, 0.376] |  |
| E33_tau0.4 | 0.05 | 3 | 2.0914 | 34.4 | 10.5243 (0.0005) | 3.6198 | 10.5243 | 10.503 | 0.04991 / 0.04998 | [0.4, 0.202, 0.128] | [0.257, 0.173, 0.286] |  |
| E33_tau0.4 | 0.01 | 3 | 2.6875 | 46.0 | 4.6962 (0.0010) | 2.1583 | 4.6962 | 4.797 | 0.01001 / 0.00992 | [0.351, 0.192, 0.126] | [0.298, 0.17, 0.199] | (4) taken from (2) |

- **B: practically no gain** (0.0001 to 0.0013 % of PoR over all cells). The cross term of two factors with
  relative noise tau is of order tau^2, so the row stays almost linear. VERIFIED for these 3 instances.
- **D: small gains**, 0.004 to 0.571 % of PoR over all cells (exponential rows 0.046 to 0.090 and
  0.039 to 0.072; saturating rows 0.004 to 0.571 and 0.004 to 0.486). The gain
  does not fall with a stricter target here. For the `sat` rows the row is bounded above, so a decision can be
  completely safe, and the violation of a decision can jump from 0 to a positive value as the decision is scaled
  up. Where the notes column or a counted test violation of 0.00000 shows it, the calibrated decision is the
  completely safe one and the target is not attained. VERIFIED for these instances.
- **E: from nothing to the largest gain of the study.** With tau = 0.1 the norm row acts as a linear row (rho =
  1.295 at 10 %, close to the normal quantile 1.2816) and the gain is
  0.0000 to 0.0001 %. With tau = 0.2 the gain is 0.0004 % at 10 %,
  0.0000 % at 5 % and 1.187 % at 1 %. With tau = 0.4 one
  size needs rho = 1.770 at 10 % and the best decision is a different mix of items
  (z1 = [0.431, 0.2059, 0.1273], z4 = [0.1812, 0.178, 0.3757]): gain
  17.07 % of PoR at 10 %, 10.52 % at 5 %,
  4.70 % at 1 %. The counted matched-on-test gain at 10 % agrees
  (17.07 %). VERIFIED for these 3 instances. How the gain grows between
  tau = 0.2 and 0.4 is NOT CHECKED.

## 7. Is a free ellipsoid enough? (Question 2)

**7.1 What the campaign shows.** 57 instances, 171 (instance, eps) cells, 495 replicate runs. The local search (2) equals (4) within 1e-4 % of PoR in 169 cells; it is above (4) in 2 cells (A32_nsd_eta0.08 at 0.05: 0.303 %, A32_nsd_eta0.32 at 0.10: 0.644 %). Checks on (4) over all cells: the ellipsoid search found a cheaper decision than the ray search in 1 cells (flag `bp_missed`; largest miss 0.00010 % of PoR, an unfinished local refinement at the same decision; (4) is then taken from (2)); distinct local optima of the ray search on the full face: 1 or 2 or 3; the box 0 <= z <= 5 was active in 0 cells.

**7.2 The local search stalled, and an explicit ellipsoid closes the gap.** In `A32_nsd` (n = 3, d = 2, row concave
in u) all starts of the local search ended at the same cost above (4), to 9 digits. This looked like a real gap. It
is not. `q2_concave_gap.py` -> `q2_concave_gap_A32_nsd_eta0.32_e10.txt` and `q2_certify.py` -> `q2_certify.txt`:

- Construction, for rows that are affine in z, g(z, u) = a(u)'z (families A, B, D). Let z4 be the best possible
  decision, kappa4 = c'z4 its cost (negative), S the set of items it buys, and a(u) the coefficients of the row at
  the scenario u. Find a scenario u0 with a_i(u0) = c_i / kappa4 for
  i in S and a_k(u0) >= c_k / kappa4 for the other items. Then g(z4, u0) = 1: u0 lies on the failure surface of z4.
  Take a ball that touches the failure surface at u0 from the safe side.
- Why it works (short, to be checked by a person): every decision that is robust for the ball satisfies
  a(u0)'z <= 1, and by linear-programming duality with the multiplier -kappa4 every such z >= 0 costs at least
  kappa4. The decision z4 is robust for the ball and costs kappa4. So z4 is a robust decision of the ball.
- Result: (`q2_certify.txt`, run on all 495 replicate records of the campaign) 8 of 8 positive controls REACHED. All 6 replicate runs where the local search was above (4) (`A32_nsd_eta0.08` at 5 %, `A32_nsd_eta0.32` at 10 %, 3 replicates each): REACHED, cost above (4) by 0.000000 % of PoR, target met on the replicate's own sample. All 339 other records of families A and B: REACHED, none with no touching scenario, none not reached, no error. So in every one of the 345 records of the quadratic families the best possible decision (4) is the exact robust decision of an explicit ball. VERIFIED. For families C, D and E the construction was not run (C and E are not affine in z); there the local search equals (4) in every cell.
- In `A32_nsd_eta0.32` at 10 % the touching scenario is u0 = (0.621, 1.091) (standardized radius 1.13). A ball of
  radius 0.1, 0.5 or 2 that touches there gives z4, cost -0.9745242 against -0.9745242 for (4) (last lines of
  `q2_concave_gap_A32_nsd_eta0.32_e10.txt`; the radius does not matter, as the argument says). The same file
  finds, by a scan over all scenarios, that the best cost of any convex set equals the cost of (4): gain 3.6683 %
  of PoR for both, gap 0.0000. Its last lines read DISAGREE and NOT CONFIRMED: the exact best convex set disagrees
  with the local search of the campaign, and the supposed gap is not confirmed. The local search had stalled at -0.9737967, which is the cost of the scenario where all three items tie
  (u0 = (0.196, 0.398)): a point-like set there meets the target with a face of equally cheap decisions.
- So the entries "gain (2)" of those cells are wrong as estimates of the best ellipsoid. They stay in the tables,
  flagged. REFUTED: "the free ellipsoid falls short of the best possible in A32_nsd".
- The scenario that the right set must touch can be far from the likely data: in `A32_nsd_eta0.08` at 5 % it is
  u0 = (2.82, 3.48), at 3.9 standard deviations. An ellipsoid around the mean that is small enough to be useful
  does not contain it. For a concave row the useful set is not a neighbourhood of the likely data.

**7.3 A real gap: concave row, fewer data dimensions than active items.** `q2_d1.py` -> `q2_d1.txt` and
`q2_d1_global.py` -> `q2_d1_global.txt`. One scalar datum u ~ N(0,1), 3 decisions, exact normal probabilities (no
sample), coefficients a_i(u) = h_i + s_i (u - m_i)^2 (convex) or h_i - s_i (u - m_i)^2 (concave), or linear.

| row | eps | gain of the best interval (2), % PoR | gain of the best possible (4), % PoR (% cost) | gap |
|---|---|---|---|---|
| linear (control) | 10 %, 5 % | 0.0000 | 0.0000 | none |
| convex | 10 % | 0.2892 | 0.2892 (0.2235) | none; the interval [-1.561, 1.741] is tight at BOTH ends |
| convex | 5 % | 0.1509 | 0.1509 (0.1528) | none; [-1.888, 2.044], tight at both ends |
| concave | 10 % | 0.0000 | 1.9300 (0.1398) | **1.93 % of PoR** |
| concave | 5 % | 0.0000 | 0.4859 (0.0352) | **0.49 % of PoR** |
| the same concave design with TWO data dimensions (`X32_concave`, see below) | 10 % | 14.73 | 14.73 (1.05) | none |

- For the concave row the best interval is found in two independent ways that agree to 6 digits at both eps: brute
  force over all 45,451 intervals with ends on a grid of step 0.03 (robust decision by the exact conic form, exact
  probability), and the scenario argument below. Best cost of any interval -0.943491, best possible -0.944810 at
  10 %. The gap is REAL. VERIFIED. (The search of `q2_d1.py` itself had the first-crossing weakness of Section 1;
  the brute force does not.)
- For the convex row the best interval reaches (4). VERIFIED for this example (centre on a grid of 801 points,
  refined; the result equals the ray search (4), which is a lower limit for any set).
- The gain in % of cost is small here (0.14 %). The point of the example is the gap, not its size.
- `X32_concave` (`q2_concave_gap.py X32_concave 0.10` -> `q2_concave_gap_X32_concave_e10.txt`): the same concave
  coefficients h_i - s_i |u - m_i|^2 with three centres m_i in the plane, u ~ N(0, I) in two dimensions (sample of
  262,144 draws, smooth estimator). The best decision buys two items. One size (rho = 0.5495) gives
  z1 = (0, 0.046, 0.698); the best possible decision is (0, 0.250, 0.525) and gains **14.73 % of PoR** (1.05 % of
  cost). The scenario argument gives the same cost for the best convex set, and a ball that touches at
  u0 = (0.372, -0.265) returns that decision exactly for radius 0.1, 0.5 and 2. So with two data dimensions and two
  active items there is no gap, as the count of 7.4 says. VERIFIED for this instance.

**7.4 Why (argument, not a proof checked by a person).** For a row that is affine in z, the risk reacts to the
average cut over the failure surface (Section 8). A convex set acts on the decision only through the scenarios
where it touches the failure surface.
- Row strictly concave in u: the failure region {u : g(z, u) > 1} is convex, so a convex set outside it touches it
  at ONE scenario u0. The robust decision then solves the one-scenario problem min c'z, a(u0)'z <= 1, z >= 0.
  A decision with the items S can come out only if a_i(u0) = c_i / kappa for all i in S: |S| equations in d
  unknowns. With d >= |S| there is room (every campaign instance; the construction of 7.2 finds u0). With
  d < |S| there is none in general (7.3: d = 1, |S| = 2), and the gap holds for EVERY convex set, not only for
  ellipsoids.
- Row convex in u: the safe region is convex, the set sits inside it and can touch at several scenarios (two ends
  of the interval in 7.3), so it can mix several cuts.
- Rows that are neither (indefinite Q, products, norm row): no gap seen; for the quadratic and product rows one
  touching scenario was enough in all 345 records of `q2_certify.txt`.
- NOT CHECKED: a concave row with d = 2 and three active items (the expected next case of a gap; I looked at
  `A32_nsd` for eta = 0.12, 0.16, 0.20 and at `X32_concave`, and the best decision always bought two items,
  `dev/find_full_support.txt`), and whether an
  ellipsoid (as opposed to a general convex set) can always realize the several touching scenarios that a convex
  row needs when n is large.

## 8. Where the worst-case point is, against where the row fails (Question 4)

`q4_scenarios.py` -> `q4_scenarios.txt`. Main example: A33, Q indefinite, eta = 0.16, violation 5 %, gain 2.39 % of
PoR. For a row that is affine in z, g = a(u)'z, the gradient of the violation is (density of g at the bound) x
E[a(u) | g = bound]: the risk reacts to the AVERAGE cut a(u) over the failure surface. Checked: the gradient of the
smooth estimator and the mean cut over 20,000 draws next to the surface agree within 0.05 degrees. VERIFIED.

| at one size (z1 = 0.298, 0.075, 0.301) | value |
|---|---|
| worst-case point, standardized | (1.480, 0.378, 0.680), radius 1.672 = rho. It is unique. |
| most likely draw near the failure surface | (1.469, 0.385, 0.651), radius 1.652: the SAME place |
| mean draw near the failure surface | (1.018, 0.296, 1.112): another place |
| cut at the worst-case point, normalized | (0.4992, 0.5741, 0.6490) = -c exactly (robust optimality) |
| mean cut over the failure surface = direction of the gradient of the violation | (0.4678, 0.5469, 0.6943) |
| angle between the two | **3.5 degrees**: the first-order test of Theorem thm:test fails |
| violating draws NOT beyond the tangent plane at the worst-case point | 17.2 % (4.72 % beyond the plane, 4.99 % violate) |
| violating draws within 30 / 60 / 90 degrees of the worst-case direction | 47.5 % / 90.0 % / 95.7 % |

At the best possible decision z4 = (0.403, 0.080, 0.221) the angle between -c and the gradient of the violation is
0.002 degrees: the first-order test passes there.

The other examples of the script (all at 5 %):

| instance | gain of (4), % PoR | rho | angle at one size, degrees | angle at the best decision | P(beyond the tangent plane of the set) | violating draws NOT beyond that plane |
|---|---|---|---|---|---|---|
| A33_ind_eta0 (linear control) | 0.0000 | 1.645 | 0.000 | 0.000 | 0.0500 | 0 % |
| A33_ind_eta0.16 | 2.39 | 1.672 | 3.525 | 0.002 | 0.0472 | 17.2 % |
| A33_ind_eta0.32 | 10.37 | 1.898 | 6.042 | 0.024 | 0.0289 | 53.1 % |
| A33_nsd_eta0.32 (concave) | 0.93 | 0.515 | 1.675 | 0.021 | 0.3031 | 0 % |
| A33_psd_eta0.32 (convex) | 0.010 | 1.755 | 0.000 on the item bought (one item only) | 0.002 | 0.0396 | 20.9 % |
| B33_tau0.2_eta1 | 0.0004 | 1.616 | 0.040 | 0.000 | 0.0531 | 0 % |

"Angle" = angle between -c and the gradient of the violation on the items bought. "P(beyond the tangent plane)" =
Phi(-rho), the probability of the half-space that the set cuts off at its worst-case point; the violation is 0.05.

- The larger the angle at one size, the larger the gain; the angle is 0 at the best decision in every example.
  VERIFIED for these 6 examples. This is the first-order test of Theorem thm:test, seen in numbers.
- The convex example shows that many draws on the wrong side of the tangent plane (20.9 %) do not by themselves
  give a gain: there the decision buys one item and has no direction to move in.
- The concave example shows the opposite error of the set: the half-space it cuts off has probability 0.303, six
  times the violation 0.05, and rho = 0.515 is far below the normal quantile 1.645. For a nonlinear row the size
  of the calibrated set no longer says what the risk is.
- In words: the set does not look at an unlikely scenario. It looks at the single most likely failure scenario and
  prices the row there. The risk is priced by the average over all failure scenarios. For a linear row with
  Gaussian data the two prices have the same direction. For a nonlinear row they differ.

## 9. Two nonlinear rows (Question 5)

`q5_two_rows.py` (three parts) and `q5_summary.py` -> `q5_two_rows.txt`. 12 random instances: n = 3, d = 3, two rows
quadratic in the same u (eta = 0.15, Q indefinite in general), total risk P(row 1 fails) + P(row 2 fails) = 0.10.
Both rows are tight at one size in all 12 (the instance generator rescales a slack row so that it binds; this was
fixed before any gain was computed). Sample: 32,768 draws with the smooth estimator (8,192 to search).
Decisions: (1) one size for both rows, (3) one size per row (global one-dimensional search), (4) best possible (ray
search). Predictions, all computed at the one-size decision only:
(N) price share against risk share with equal hazards (Section 6 read naively: give more risk to the row whose price
share exceeds its risk share); (H) the same with the hazard of a linear row of the same risk; (X) exact first
order in the two sizes.
Criterion fixed before the run: a prediction works if it has the right sign in at least 90 % of the instances where
the best sizes gain more than 0.01 % of PoR (12 of 12 here).

| quantity | result |
|---|---|
| direction predicted by (N), (H), (X) | right in 12 of 12, each: all three WORK |
| truth: row 1 gets less risk / more risk | 9 instances / 3 instances |
| (4) moves the risk share the same way as (3) | 12 of 12 |
| gain of one size per row (3), % of PoR | median 2.59, largest 13.19 |
| gain of the best possible (4), % of PoR | median 2.87, largest 13.19 |
| (3) reaches at least 90 % of (4) | 9 of 11 instances where (4) gains more than 0.05 % |
| formula W KL(q \|\| pi) against the gain of (3) | median ratio 1.11, within a factor 2 in 7 of 11 |
| risk share of row 1 at one size | from 0.197 to 0.743 (two tight linear rows have exactly 0.5) |

- The DIRECTION rule of Section 6 survives two nonlinear rows. VERIFIED on this class (12 instances, one eta, one
  risk level). 9 of the 12 truths have the same sign, so the test is less sharp than 12 of 12 suggests; the 3
  instances of the other sign are all predicted correctly.
- The SIZE formula is only a rough guide here (off by more than a factor 2 in 4 of 11).
- New relative to the linear case: at one size the two rows do NOT carry equal risks, although both are tight with
  the same rho. So "equal size" no longer means "equal risk", and one size per row does not always reach the best
  possible (2 of 11 instances fall short by more than 10 % of the gain).
- NOT CHECKED: other eta, other risk levels, and a class where the two predictions (N) and (X) disagree.

## 10. Heavy tails (one variant)

`heavy_tail.py` -> `heavy_tail_<instance>.txt`, `results_t/`. Data u = r Sigma^{1/2} v with v standard normal and
r = sqrt(5 / chi-square with 5 degrees of freedom): a multivariate Student t with 5 degrees of freedom and scale
matrix Sigma (elliptical, heavy tails; the covariance is (5/3) Sigma, the same shape as before). One size is still
{rho Sigma^{1/2} v}. The mixing variable r gets its own Sobol coordinate; one normal coordinate is still integrated
exactly. eps = 5 % and 1 %, 2 replicates, same code and criteria as the main study. Family A, n = 3, d = 3.

| instance | eps | reps | rho | PoR, % of cost | gain (2), % PoR | gain (4), % PoR (difference between replicates) | gain (4), % cost | (4) matched on test, % PoR | counted test violation (1) / (4) | note |
|---|---|---|---|---|---|---|---|---|---|---|
| A33_ind_eta0.16 | 0.05 | 2 | 2.119999 | 51.4 | 4.2329 | 4.2329 (0.0043) | 2.1773 | 4.148 | 0.04969 / 0.04987 |  |
| A33_ind_eta0.16 | 0.01 | 2 | 3.683863 | 102.8 | 5.5315 | 5.5315 (0.0070) | 5.6863 | 5.629 | 0.01003 / 0.00997 |  |
| A33_ind_eta0 | 0.05 | 2 | 2.014970 | 40.3 | 0.0000 | 0.0000 (0.0000) | 0.0000 | 0.000 | 0.04989 / 0.04989 | linear control: Student quantile 2.014965; PASS |
| A33_ind_eta0 | 0.01 | 2 | 3.364814 | 62.9 | 0.0000 | 0.0000 (0.0000) | 0.0000 | -0.000 | 0.00998 / 0.00998 | linear control: Student quantile 3.364833; PASS |
| A33_nsd_eta0.16 | 0.05 | 2 | 1.039792 | 17.7 | 0.2456 | 0.2456 (0.0023) | 0.0434 | 0.252 | 0.05013 / 0.05008 |  |
| A33_nsd_eta0.16 | 0.01 | 2 | 1.364127 | 19.0 | 0.0395 | 0.0395 (0.0009) | 0.0075 | 0.036 | 0.01010 / 0.01013 |  |
| A33_psd_eta0.16 | 0.05 | 2 | 2.220527 | 66.6 | 0.2306 | 0.2306 (0.0097) | 0.1537 | 0.197 | 0.04978 / 0.04986 |  |
| A33_psd_eta0.16 | 0.01 | 2 | 3.669921 | 127.9 | 0.0000 | 0.0000 (0.0000) | 0.0000 | -0.000 | 0.01000 / 0.01000 |  |

- **Control (linear row): PASS.** Gains 0.0000 at both targets, and rho equals the Student quantile (2.01497
  against 2.01497; 3.36481 against 3.36483). This is what the draft's proposition for elliptical data says.
  VERIFIED.
- **Gains with heavy tails against the Gaussian gains of the same instance** (eta = 0.16, in % of PoR, at 5 % and
  1 %). Indefinite Q: Gaussian 2.39 and 0.79.
  Convex row: Gaussian 0.031 and 0.021.
  Concave row: Gaussian 0.309 and 0.019.
  The Student values are in the table. Heavy tails do not remove the gain. For indefinite Q they raise it (4.23 and 5.53 against 2.39 and 0.79), and it no longer falls with a stricter target. For the convex and the concave row the gains stay small and move both ways. VERIFIED for this instance.
- The free ellipsoid (local search) equals (4) in every heavy-tailed cell that ran.
- One variant only. NOT CHECKED: skewed data, other degrees of freedom, other families.

## 11. What may remain, and what was not reached

- **(4) best possible.** Global up to the ray grid (step 1/60 on every face of the simplex) plus local refinement.
  A basin narrower than the grid could be missed. Evidence against that: the counts of Section 7.1 (1 to 3 local
  optima; the independent ellipsoid search found a cheaper decision in one cell only, by 0.0001 % of PoR); the
  first-order test (angle 0.002 to
  0.02 degrees, Section 8) holds at (4) where it was checked; the explicit balls of Section 7.2 reproduce (4) as
  the exact solution of a convex problem in every cell of families A and B that was tried.
- **(2) free ellipsoid.** A local search. Certified where it equals (4) and by the explicit ball of Section 7.2
  where it stalled. In a cell where (2) is above (4) and no explicit ball was built, the value would be an upper
  limit only; there is no such cell.
- **(3) one size per piece.** Global up to its grid (41 points for K = 2, 11 x 11 for K = 3) plus local
  refinement. Where (3) equals (4) it is certified; where it is below (4) (Section 5) a finer grid could close a
  part of the difference. NOT CHECKED.
- **Sampling error.** Standard error of the gain of (4) over the replicates: at most 0.0041 % of PoR (A33_ind_eta0.16 at 1 %), below 0.0003 % in 164 of 171 cells. Counted confirmation on 2,000,000 draws ("matched on test" against the table value): median absolute difference 0.005 % of PoR, largest 0.156 % (D33_sat_m1 at 5 %), next 0.108 % (A32_nsd_eta0.32 at 10 %). These differences are the counting noise of the test sample (binomial standard error of a violation 0.0002 at 10 %), which weighs more where the PoR is small, and, for the saturating rows of family D, jumps of the violation along a ray, which make an exact match of the counted violation ill defined.
- **Cells not reached or thin** (time limit of the array jobs): none: every instance has at least two replicates at every eps.
- NOT CHECKED: a simplex instead of a box as the domain; skewed data; more than 3 decisions or data dimensions;
  the norm row between tau = 0.2 and 0.4; family B with large tau; the items listed at the end of Sections 7 and 9.

## 12. For the draft (suggestions only; the draft was not edited)

- "One uncertain row cannot gain from a learned set" is true for a row that is LINEAR in the data (control,
  Section 2). It is false as soon as the row is nonlinear in the data: 4.72 % in the smallest example, growing like
  eta^2 for a small quadratic term.
- A sentence for Theorem thm:test: "the calibrated set prices the row at its single most likely failure scenario;
  the risk prices it by the average over all failure scenarios" (Section 8, with numbers).
- A caution for any numerical section: a search over decisions on counted violations overstates the gain
  (0.05 to 0.08 % of PoR at 262,144 draws on a problem where the true gain is zero).
- A possible remark: a free ellipsoid, or any convex set, is not always enough for a row that is concave in the
  data (Section 7.3 and 7.4). The argument there needs a person's check before it is used.

## Compute record

- Slurm array **20728919** (`campaign.slurm`, 56 tasks, one instance each, all eps, 3 replicates, 1 core, 800 MB,
  1:30:00, account bstellato, partition cpu, no --nice). Memory sized from a test: 441 MB peak with the
  2,000,000-draw test sample of the largest family. Code frozen in `snap1/`. Task list `campaign_names.txt`.
- Slurm array **20731064** (`campaign_b.slurm`, 37 tasks, same resources): one (instance, eps) per task, 2
  replicates, for the instances that were too slow to reach eps = 1 % (or 5 %) inside 1:30:00. Same code and seeds,
  so a replicate here is the same computation as in the main array. Results in `results_b/`; `summarize.py` merges
  them and never counts a replicate twice.
- Slurm array **20730196** (`heavy_tail.slurm`, 4 tasks, same resources).
- Final states of the arrays: 20728919: 45 tasks COMPLETED, 11 cancelled by me when they ran past the 1:30:00 limit (A33_ind_eta0.16, A33_ind_eta0.32, C33_K3_s0, C33_K3_s1, D33_exp_g0.5, D33_exp_g1, D32_exp_g0.5, D32_exp_g1, D33_sat_m1, D33_sat_m2, D32_sat_m1; their finished replicates are saved and used, and their missing cells come from 20731064). Two tasks with state COMPLETED had in fact stopped with an uncaught Clarabel SolverError after eps = 10 % (A33_nsd_eta0.16, A33_nsd_eta0.32); so did 2 tasks of 20731064 (the same instances at 1 %) and 1 task of 20730196 (heavy-tailed A33_nsd_eta0.16). The tracebacks are inside the local search of (2). All five were rerun in array **20732500** (`campaign_c.slurm`, 5 tasks, same resources, code `snap2/` = `snap1/` plus one change: a failed conic solve is retried at tolerance 1e-9, and if it fails again that set is skipped as if it gave no decision). Solver errors met in the reruns, per task (at 1e-11 / also at 1e-9): 50 / 0, 2 / 2, 569 / 163, 102 / 7 for A33_nsd eta 0.16 and 0.32 at 5 % and 1 %, and 8 / 0 for the heavy-tailed task. In all these cells (2) still equals (4), and the counted test violations of (1) and (4) are on target. 20731064: 37 COMPLETED. 20730196: 4 COMPLETED. 20732500: 5 COMPLETED. No TIMEOUT and no OUT_OF_MEMORY state; largest memory 490 MB of the 800 MB requested.
- Local (della-stellato): at most 4 single-threaded processes at a time, each run below 30 minutes (the small scripts
  of Sections 3, 7, 8, 9 and `eta_small.py`).
- Nothing outside this folder was written. No job of another user or member was touched.

## Files

| file | what |
|---|---|
| `nlrow.py`, `instances.py` | families, exact robust counterparts, estimators, the searches |
| `run_main.py`, `campaign.slurm`, `campaign_b.slurm`, `campaign_c.slurm`, `snap1/`, `snap2/` | the campaign; `results/`, `results_b/`, `results_c/`, `slurm_logs/` |
| `eta_small.py` -> `eta_small_<kind>.txt` | small eta, Section 4 |
| `summarize.py` -> `summary.md`, `summary.json`, `fig_gain_vs_eta.png` | all tables, the figure |
| `build_report.py`, `REPORT_template.md`, `report_manual.json` | this report (the json holds the few sentences that are not computed from `summary.json`) |
| `verify_wc.py` -> `verify_wc.txt` | worst case over the ellipsoid, verified |
| `dev/count_noise.py` -> `dev/count_noise.txt` | the failed control with plain counting |
| `scalar_example.py` -> `scalar_example.txt` | Section 3 |
| `q2_d1.py`, `q2_d1_global.py`, `q2_concave_gap.py`, `q2_certify.py` -> `.txt` of the same names | Section 7 |
| `q4_scenarios.py` -> `q4_scenarios.txt` | Section 8 |
| `q5_two_rows.py`, `q5_summary.py` -> `q5_two_rows.txt` | Section 9 |
| `heavy_tail.py`, `heavy_tail.slurm` -> `heavy_tail_*.txt`, `results_t/` | Section 10 |
| `dev/` | early logs and a first uninformative design; not used for any number above except `count_noise` |
