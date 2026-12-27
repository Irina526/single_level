# linear_numeric: numerical study of the linear case (the data multiply the decision)

Member `linear_numeric`, group `beyond_rhs`. Written 25 December 2026. All paths are relative to this folder,
`single_level/research_group/beyond_rhs/linear_numeric/`. Nothing outside this folder was changed.

Words used below. A *row* is an uncertain constraint (abar_l + P_l u)'z <= b_l with normal data u. Its *spread* at a decision
z is the standard deviation of the row, sigma_l(z). A *size* s_l protects row l against s_l of its standard deviations.
*One size* gives every row the same size rho. *prot* is the price of robustness of one size, cost(one size) - cost(rho = 0).
*F* is the first-order formula W KL(q || pi) of Theorem `thm:shares` / `thm:cost` (q = price shares, pi = risk shares at the
one-size decision). *G* is the gain of the best vector of sizes at the same total risk. *Total risk* is the sum of the
violation probabilities of the rows. *Joint violation* is the probability that some row fails.

## 1. Verdict

1. **The far gain vanishes as the size grows. VERIFIED** on 2,100 random problems, each solved at five sizes (7,862 cases
   with at least two tight uncertain rows; "problem" below means such a case). A case is "far" if G > 2 F and G > 1 % of prot.
   With few data (data dimension d = 3) far cases are 42 % of the problems at rho = 1, 27 % at 1.5, 9 % at 2, 2.4 % at 2.5,
   0.9 % at 3. With as many data as decisions (d = n) they are 12 %, 5 %, 0.6 %, 0.1 %, 0 %. Of 231 instances that are far
   at rho = 1, only 4 are still far at rho = 3. The gain itself falls as well: median G is 10.5 % of prot at rho = 1 and
   0.6 % at rho = 3 (d = 3), 4.3 % and 0.4 % (d = n).
2. **The spread-to-zero mechanism of trial 11 needs fewer data than decisions. VERIFIED.** A best decision that takes some
   row's spread below a fifth occurs in 11 % of the problems with d = 3 (22 % at rho = 1, 5 % at rho = 3; 1 % for n = 4,
   24 % for n = 16) and in 1 of 4,113 problems with d = n. It explains about a third of the far cases with d = 3 and none
   with d = n. Among all far cases the cost is concave along an equal-risk exchange at one size in 49 % (d = 3) and 36 %
   (d = n): there the price of a row falls when its size is raised. The mechanism of the remaining far cases was not
   separated (NOT CHECKED).
3. **Trial 11 at size 1.5 is not a second basin. VERIFIED.** On its equal-risk curve the cost falls monotonically from one
   size to the best vector. One size is there nearly stationary (price shares 0.48 and 0.52) and the cost is concave
   along the curve, so one size is not a local minimum. A second basin does exist in the same problem at sizes 1 and 1.25:
   a descent from one size stops at a gain of 1.49 % and 0.21 % of prot, the best is 2.25 % and 4.21 %. Over all problems
   with two rows the curve has one local minimum in 96 %. A descent from one size misses the best by more than 10 % of G
   in 3 % of the problems (d = 3; 9 % at rho = 1, 1 % at rho >= 2) and in 0.1 % (d = n).
4. **The shares predict the side. VERIFIED.** The best vector lies on the side of one size that the shares name in 98.3 %
   (d = 3) and 99.8 % (d = n) of the problems with a gain.
5. **The formula is a fair estimate at sizes of 2 and more, a poor one at size 1.** It is within a factor two of G in 40 % of
   the noticeable cases at rho = 1 and in 93 % at rho = 3 (d = 3). It errs low when the decision can shrink a spread
   (d < n, two rows). It errs high when prices move (d = n, five rows: above twice G in 45 %).
6. **Joint violation: sizes per row are usually enough, and fail where the rows are positively correlated. VERIFIED, with
   the limits of section 4.** On 456 (problem, target) pairs the best sizes per row reach the best decision in 62 %, close
   87 % of the gap between one size and the best decision on average, and close less than half of it in 13 %. Where the
   two rows have correlation above 0.95 at the best decision they fall short in 75 % of the cases, below -0.5 in none.
   What stays above the best decision is small in cost: 90th percentile 0.5 % of prot, largest 6.4 %.
7. **One ellipsoid of free shape, centered at the mean, reaches the best decision in 94 %** (100 % with d = 3, 89 % with
   d = 2), in 70 % with an exact certificate. It is NOT a superset of sizes per row: with rows correlated below -0.5 at the
   best decision it falls short in 12 % of the cases (14 of 114), where sizes per row never do. Reason, exact at correlation
   -1: a set that is symmetric about the mean protects two rows with opposite uncertain parts by the same number of
   standard deviations, so it cannot give them different sizes. The search behind these numbers is local where no
   certificate holds: a heavier search improved 6 of the 32 pairs in which the ellipsoid stayed above the best decision.
8. **Max-of-affine. Treatment A of the draft (one row per piece, total risk) is conservative and can lose to one size.
   VERIFIED.** At the same true violation of the maximum, A costs a median of 0.00 to 0.06 % of prot more than counting the
   violation once with two pieces, but 0.1 to 2 % at the 90th percentile (largest 9 %), and it is worse than one size
   calibrated on the true violation in 6 to 24 % of the problems. In the sum-of-maxima example (four combination rows, one shared factor) A costs a
   median of 0.8 to 1.9 % of the promise and is worse than one size in 23 to 49 % of 100 instances. With the violation
   counted once, sizes per combination row reach the best possible decision in 100 of 100 instances at each target.
9. **Contexts, one uncertain row. The closed form is a lower estimate. VERIFIED.** With multiplying data the best size by
   context gains 1.3 to 2.2 times the formula at the median (540 cases), and at least the formula in 97 to 100 %. Under a
   target in every context one size is optimal, as Proposition `prop:one` says.

Negative results, stated plainly. (i) The shares test of Theorem `thm:shares` is not a test of optimality at low sizes: of 40
problems (d = 3, rho = 1) whose price shares are within 0.03 of the risk shares, 19 have a gain above 1 % of prot, up to
28 %. At rho >= 2 none of 107 such problems has. (ii) The claim "protection vectors are no longer enough" for the joint
violation is true but small in cost in these problems. (iii) A free ellipsoid does not dominate sizes per row. (iv) The
total-risk treatment of a sum of maxima is not safe to recommend without recalibration on the true violation.

## 2. Setup and control (step 0)

| Check | Result | Script -> output |
|---|---|---|
| `coeff_shares.py 80` rerun here | identical to `dfl_when/checks/coeff_shares.txt` (diff) | `control/coeff_shares.py` -> `control/coeff_shares.txt` |
| same 80 problems through this study's code | 44 kept as in the reference, q_1 and F agree to the printed digits, best gain never lower, higher in 9 problems (finer grid, both ends) | `task0_control.py` -> `task0_control.txt` |
| exact joint violation of two rows | against scipy 1e-12, against Monte Carlo with the rule "row - bound > 1e-5" within 1.9 standard errors (20 problems, 2 million draws), gradient against central differences 1e-7 | `jv_check.py` -> `jv_check.txt` |

Tag: VERIFIED. The robust problems are solved by Clarabel called directly (`lib.py`), tolerances 1e-11 as in the control.
A row whose spread is below 1e-7 is treated as certain. The problem class is the one of `coeff_shares.py`:
minimize c'z over 0 <= z <= 3, c < 0, L rows with abar in [0.5, 1.5], P with entries N(0, 0.25^2), b in [3, 5].
Every criterion is written at the top of the script that uses it and was fixed before the script was run on the grid.

Slurm (account bstellato, partition cpu, no --nice, 1 CPU per task, sized from a local test):

| Job id | What | Script | State |
|---|---|---|---|
| 20715791 | Task 1, array 0-17, one task per (family, n, L), 300 MB, 1:10:00 | `slurm/task1.sbatch` | all 18 COMPLETED, longest 30 min |
| 20716136 | Tasks 2 and 3, array 1-21, one task per line of `slurm/task23.list`, 600 MB, 1:10:00 | `slurm/task23.sbatch` | all 21 COMPLETED, longest 35 min, MaxRSS 184 MB |

Everything else ran on della-stellato with at most 4 single-threaded processes, each below 30 minutes.

## 3. Task 1. How large and how common

Script `task1.py` -> `results/task1/*.jsonl` (one line per instance and size). Tables: `task1_summary.py` ->
`task1_summary.txt`. Density check: `task1_gapcheck.py` -> `task1_gapcheck.txt`. Trial 11: `task1_trial11.py` ->
`task1_trial11.txt`.

Design. Two families. "d = 3": data dimension 3 for every n, as in the control. "d = n": as many data as decisions, so
that only z = 0 makes a row certain. For each family, n in {4, 8, 16}, L in {2, 3, 5}: 200, 100, 50 instances for L = 2, 3,
5. Every instance is solved at rho = 1, 1.5, 2, 2.5, 3 (paired over rho). 10,500 (instance, size) pairs. Kept: at least two
uncertain rows tight at one size (rule of the control): 7,862. A "problem" in the tables is one kept pair. The total risk P0 is counted at the one-size decision
(rows with slack carry their own smaller risk). Gains are measured at equal total risk P0.

How the best was sought. L = 2: the whole equal-risk curve on a grid of the risk share (step 0.0025, shares down to 1e-12,
and both ends, where a row is certain), then a bounded Brent search around the four lowest grid minima. L >= 3: a lattice on
the simplex of risk shares (496 points for L = 3, 1001 for L = 5, a zero share tried as "row certain" and as 0.001), then
SLSQP with the exact gradient dC/ds_l = y_l sigma_l from the 12 lowest lattice points, from one size, from the vector that
the formula recommends, and from 12 random shares. What may remain: a dip narrower than the grid for L = 2, a basin that no
start reaches for L >= 3. Measured: a search ten times denser (L = 2), with 4186 lattice points and 100 starts (L = 3),
with 4845 lattice points and 120 starts (L = 5), on 144 kept cases, half of them the hardest ones (two local minima, or
the fewest agreeing starts), improved no stored best by more than 0.0000 % of prot. So the stored best is confirmed on
the subsample. It is still not a certificate. Restriction: sizes are kept >= 0. This binds only where P0 > 1/2, which is
149 kept cases, all with L = 5 and rho = 1.

### Table 1. By size (all n and L pooled). Gains in % of prot unless said otherwise

Family d = 3 (5,250 pairs, 3,749 kept):

| rho | kept | G median | G mean | G 90th | G max | G median, % of abs. cost | F median | F/G median | F within factor 2 | F below G/2 | F above 2G | far | spread below a fifth | side as predicted | descent misses | C concave at one size |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.0 | 736 | 10.47 | 13.52 | 29.80 | 70.2 | 2.36 | 6.24 | 0.57 | 40 % | 46 % | 14 % | 42.3 % | 21.6 % | 94.7 % | 9.1 % | 34.5 % |
| 1.5 | 752 | 3.76 | 5.35 | 12.26 | 45.9 | 1.15 | 2.52 | 0.63 | 56 % | 34 % | 10 % | 26.5 % | 13.8 % | 97.7 % | 3.7 % | 22.5 % |
| 2.0 | 745 | 1.73 | 2.73 | 6.28 | 60.2 | 0.68 | 1.42 | 0.72 | 74 % | 16 % | 10 % | 9.0 % | 9.0 % | 99.7 % | 1.3 % | 14.1 % |
| 2.5 | 754 | 1.02 | 1.54 | 3.62 | 20.7 | 0.47 | 0.90 | 0.78 | 87 % | 7 % | 7 % | 2.4 % | 5.7 % | 99.9 % | 0.9 % | 8.6 % |
| 3.0 | 762 | 0.63 | 1.00 | 2.36 | 9.8 | 0.35 | 0.57 | 0.83 | 93 % | 3 % | 4 % | 0.9 % | 4.7 % | 99.5 % | 1.0 % | 6.8 % |
| all | 3749 | 1.82 | 4.78 | 13.22 | 70.2 | 0.75 | 1.40 | 0.76 | 70 % | 22 % | 9 % | 16.1 % | 10.9 % | 98.3 % | 3.2 % | 17.2 % |

Family d = n (5,250 pairs, 4,113 kept):

| rho | kept | G median | G mean | G 90th | G max | G median, % of abs. cost | F median | F/G median | F within factor 2 | F below G/2 | F above 2G | far | spread below a fifth | side as predicted | descent misses | C concave at one size |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1.0 | 739 | 4.30 | 6.16 | 14.76 | 49.0 | 1.95 | 7.17 | 1.40 | 49 % | 17 % | 35 % | 11.8 % | 0.1 % | 99.2 % | 0.8 % | 13.8 % |
| 1.5 | 796 | 1.76 | 2.86 | 6.93 | 28.5 | 1.18 | 2.70 | 1.11 | 64 % | 10 % | 25 % | 5.2 % | 0 % | 99.9 % | 0 % | 6.2 % |
| 2.0 | 832 | 0.93 | 1.53 | 4.05 | 9.7 | 0.76 | 1.22 | 1.04 | 79 % | 1 % | 20 % | 0.6 % | 0 % | 100 % | 0 % | 2.6 % |
| 2.5 | 862 | 0.59 | 0.93 | 2.32 | 8.4 | 0.56 | 0.70 | 1.00 | 87 % | 0.1 % | 13 % | 0.1 % | 0 % | 100 % | 0 % | 1.3 % |
| 3.0 | 884 | 0.38 | 0.61 | 1.52 | 6.1 | 0.42 | 0.42 | 0.98 | 91 % | 0 % | 9 % | 0 % | 0 % | 99.9 % | 0 % | 0.7 % |
| all | 4113 | 0.92 | 2.30 | 6.14 | 49.0 | 0.77 | 1.16 | 1.05 | 74 % | 6 % | 20 % | 3.3 % | 0 % | 99.8 % | 0.1 % | 4.6 % |

Columns. "F within factor 2", "below", "above": over the noticeable cases (G > 0.05 % of prot: 93 % and 90 % of the kept).
"far": G > 2F and G > 1 % of prot. "spread below a fifth": at the best decision some row's spread is below a fifth of its
spread at one size (the criterion of the control). "side as predicted": the inner product of (best risk shares - pi) and
(q - pi) is positive. "descent misses": the local minimum reached from one size leaves more than 10 % of G (and more than
0.05 % of prot). "C concave at one size": the second difference of C along an equal-risk exchange between two tight rows
(step 0.02) is negative.

### Table 2. By n and by L (all sizes pooled)

| Family | group | kept | G median | G 90th | F/G median | F above 2G | far | spread below a fifth |
|---|---|---|---|---|---|---|---|---|
| d = 3 | n = 4 | 1073 | 1.80 | 12.0 | 0.84 | 13 % | 9.0 % | 1.2 % |
| d = 3 | n = 8 | 1432 | 1.74 | 13.4 | 0.78 | 9 % | 13.9 % | 7.2 % |
| d = 3 | n = 16 | 1244 | 2.03 | 15.1 | 0.66 | 5 % | 24.6 % | 23.6 % |
| d = 3 | L = 2 | 1881 | 1.67 | 12.3 | 0.68 | 2.5 % | 20.9 % | 12.4 % |
| d = 3 | L = 3 | 1211 | 1.77 | 12.9 | 0.80 | 13 % | 13.5 % | 10.4 % |
| d = 3 | L = 5 | 657 | 2.65 | 16.7 | 1.02 | 19 % | 7.0 % | 7.6 % |
| d = n | n = 4 | 1098 | 1.44 | 8.8 | 0.99 | 21 % | 4.8 % | 0.1 % |
| d = n | n = 8 | 1423 | 1.00 | 6.3 | 1.07 | 20 % | 3.3 % | 0 % |
| d = n | n = 16 | 1592 | 0.66 | 4.3 | 1.09 | 19 % | 2.1 % | 0 % |
| d = n | L = 2 | 2164 | 0.57 | 4.9 | 0.87 | 7 % | 5.1 % | 0 % |
| d = n | L = 3 | 1264 | 1.36 | 7.1 | 1.26 | 27 % | 1.7 % | 0 % |
| d = n | L = 5 | 685 | 1.53 | 6.8 | 1.83 | 45 % | 0.1 % | 0 % |

The full cross tables (n by L, L by rho, n by rho) are in `task1_summary.txt`.

### Claims of Task 1

- **T1.1 VERIFIED.** dC/ds_l = y_l sigma_l(z0) and the formula of the control are reproduced (`task0_control.txt`).
- **T1.2 VERIFIED.** The gain is common and usually small. G is above 0.05 % of prot in 93 % (d = 3) and 90 % (d = n) of the
  kept problems. Median 1.8 % and 0.9 % of prot, which is 0.75 % and 0.77 % of the cost. One problem in ten gains more than
  13 % (d = 3) or 6 % (d = n) of prot. Largest 70 % of prot (24 % of the cost).
- **T1.3 VERIFIED. The key question: the far gain vanishes as rho grows.** Tables 1. Paired over rho, on the 570 (d = 3)
  and 684 (d = n) instances kept at all five sizes: far 40.5, 25.4, 8.2, 1.6, 0.7 % and 12.6, 5.1, 0.3, 0, 0 %. Median G in
  cost units 0.131, 0.060, 0.033, 0.020, 0.014 (d = 3). Of the 231 instances far at rho = 1 (d = 3): 104, 23, 4, 4 are
  still far at rho = 1.5, 2, 2.5, 3. Of the 86 with d = n: 22, 0, 0, 0.
  Reason, not a proof: at equal total risk the sizes that differ from rho by more than about log(share ratio)/rho cost
  all the risk budget, so the reachable set of size vectors shrinks around one size like 1/rho, and the second-order
  terms of C that the formula ignores shrink with it. This is consistent with F/G moving to 1 in both families.
- **T1.4 VERIFIED. Spreads before and after.** Recorded for every case (`sig0`, `sig1` in the result files). In the 602 far
  cases with d = 3 the smallest ratio (spread at the best / spread at one size) has median 0.41. It is below 0.2 in 35 %,
  below 0.5 in 57 %, above 0.9 in 8 %. A row is exactly certain at the best decision in 28 %. In the 134 far cases with
  d = n the median ratio is 0.70 and it is never below 0.2. Cases with a spread below a fifth, by rho (d = 3): 159, 104, 67,
  43, 36 cases with median G 15.0, 5.0, 2.9, 1.3, 0.9 % of prot, of which far 70, 56, 45, 16, 14 %. So the hedge itself
  persists as a decision pattern at large sizes (5 % of the problems), but it stops being far: one size has then already
  lowered that spread and its price share shows it.
- **T1.5 VERIFIED. Trial 11 of the control across sizes** (`task1_trial11.txt`). rho = 1, 1.25, 1.5, 1.75, 2, 2.5, 3:
  G = 2.25, 4.21, 5.44, 4.57, 3.43, 1.92, 1.16 % of prot. F = 0.14, 0.04, 0.02, 0.70, 1.18, 1.13, 0.83. Spread of row 1 at one
  size 0.96, 0.88, 0.70, 0.39, 0.27, 0.20, 0.20. The gain persists, but from rho = 1.75 on the formula sees it, because one size
  already hedges and the price shares separate (q_1 falls from 0.48 to 0.21). The two other far problems of the control
  (trials 21 and 46: G = 10.8 and 1.9 % at rho = 1.5) have G = 0.00 and 0.01 % at rho = 2 and 0.00 % beyond. In trial 11
  itself the descent from one size finds the best at rho >= 1.5, but stops short at rho = 1 (1.49 against 2.25 % of prot)
  and at rho = 1.25 (0.21 against 4.21 %). At rho = 1.5 the cost of trial 11 falls
  monotonically along the equal-risk curve from one size to the best vector (risk share of row 1 from 0.5 down to 0.005), and the price g_1 = y_1 sigma_1 falls from
  0.347 to 0.005 on the way. So the gain is reached by descent. It is invisible to the formula because the slope at one
  size is nearly zero while the curvature is negative (second difference -1.6e-5 of the cost).
- **T1.6 VERIFIED. Passing the shares test does not mean optimal at low sizes.** 397 kept problems have |q_l - pi_l| < 0.03
  on every row. With d = 3: at rho = 1, 19 of 40 have G > 1 % of prot (largest 28.5 %), at rho = 1.5, 10 of 36 (largest
  12.3 %), at rho >= 2 none of 107 (largest 0.37 %). With d = n: 1 of 214 (1.4 %).
- **T1.7 VERIFIED. Side.** Table 1. Second measure: the row with the largest q_l - pi_l gets a larger risk share at the
  best vector in 95 to 98 % (d = 3) and 98 to 99.8 % (d = n) of the noticeable cases, for L = 5 to L = 2.
- **T1.8 VERIFIED. One size already makes a row certain.** With d = 3 and n = 16, 32, 74, 104, 120, 129 of 350 pairs at
  rho = 1, ..., 3 are not kept because some row is tight without uncertainty at one size (spread below 1e-7). This is the
  situation of the paragraph "Rows that are tight without uncertainty" of the draft. It never happens with d = n.
- **GAP.** Global optimality of each best is not certified (see "How the best was sought").
- **NOT CHECKED.** Data that are not normal. More than five rows. Problem classes other than this packing class. The joint
  violation in Task 1 (Task 1 uses the total risk throughout).

## 4. Task 2. Total risk against joint violation, sizes per row against a free shape

Script `task2.py` -> `results/task2/*.jsonl`. Tables: `task2_summary.py results/task2` -> `task2_summary.txt`.

Design. Two rows, (n, d) = (4, 3), (4, 2), (3, 2): 120, 90, 60 instances, targets 10 %, 5 %, 1 % joint violation: 810
pairs. Kept: both rows priced at the calibrated one size: 456 pairs. The joint violation of a decision is exact (bivariate
normal, rule "row - bound > 1e-5"). Four decisions at the same joint violation: (a) one size, (b) best sizes per row,
(c) best ellipsoid of free shape centered at the mean, U = {Sigma^(1/2) B v : |v| <= 1}, (d) best decision under the
joint chance constraint. Every reported decision has joint violation at most target + 1e-9 (largest excess 8e-10), and
C_d <= C_b <= C_a and C_d <= C_c <= C_a hold in all 456 pairs. gap = C_a - C_d. Shares are over the 418 pairs with a gap
above 0.05 % of prot.

How each best was sought, and what may remain.
- (b): the size of row 1 on a grid of 218 values of its own risk (step 0.005 of the target, down to 1e-12, and the row
  certain). For each, the smallest size of row 2 that meets the target (first crossing on 6 points inside the bracket that
  the union bound makes safe, then Brent). Then Brent around the 3 lowest grid minima. In 62 % of the pairs (b) equals (d)
  to 1e-6, which settles those. In the others C_b is an upper bound on the best cost of (b), so its share is a lower
  bound. Check (`task2_check.py b` -> `results/check/`, `task2_check_summary.txt`): on the pairs where (b) stays above (d),
  all 44,944 pairs of a 212 by 212 grid of the two sizes were solved. Result in section 8: no feasible pair of the grid is
  below the stored (b).
- (d): SLSQP with the exact gradient of the joint violation from (a), (b), the total-risk decisions, 40 random feasible
  points and the 8 lowest-cost feasible points of a grid on the box (step 0.15 for n = 4, 0.075 for n = 3). Then (c)'s
  decision if better. The local searches agree: median share ending at the best value 1.00, 10th percentile 0.87. But the
  random starts beat the seeded ones in 21 pairs, the grid starts in 17, and the shape search (c) still improved (d) in 5
  of 456 pairs. So a missed optimum in about 1 % of the pairs cannot be excluded. Check (`task2_dcheck.py` ->
  `results/check/task2_d_*.txt`): 300 new random starts on 40 random pairs and on the 40 pairs with the fewest agreeing
  starts lowered no stored (d) by more than 0.01 % of prot (largest 0.0006 %, Table 7). No feasible grid point is below the
  reported best. **GAP**: (d) is a best found, not a certified optimum. If the true (d) is lower, both shares are overstated.
- (c): first an exact certificate. The decision of (d) is the robust decision of an ellipsoid with both rows tight if and
  only if a linear system in the row prices, the touching points and the box multipliers has a solution with a positive
  definite shape matrix (stated at the top of `task2.py`). For a fixed ratio of the two prices it is a linear program. If
  it is solvable the ellipsoid is built, the robust problem is solved with it and its cost is compared with C_d. This
  proves C_c = C_d in 69.5 % of the pairs. Second, always, a direct Nelder-Mead search over the shape (7 starts, each shape
  scaled to the target). On the 294 noticeable pairs where the certificate holds, the direct search alone closes a median
  share of 1.0000 (10th percentile 1.0000, smallest 0.66). Where no certificate holds C_c is an upper bound on the cost
  of (c), and not a tight one: a heavier search (`task2_check.py c`: 30 new random starts with wider spread and twice the
  evaluations) on all 32 pairs where the stored (c) stayed above (d) improved 6 of them by more than 0.01 % of prot
  (largest 2.4 % of prot) and brought 6 of them down to (d). The numbers for (c) below are the STORED ones unless marked
  "after the heavier search". The count of pairs with a share below 0.99 did not change (15 of 418).

### Table 3. Class "rows" (Task 2)

| Target | kept | gap median, mean, 90th, max (% of prot) | (b) share: mean | (b) 10th pct. | (b) below 0.99 | (b) below 0.5 | (b) = (d) | left above (d) after (b): 90th, max (% of prot) | (c) share: mean | (c) below 0.99 | (c) = (d) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 10 % | 144 | 2.45, 3.72, 9.57, 18.3 | 0.859 | 0.36 | 34 % | 15 % | 61 % | 0.89, 6.4 | 0.984 | 2.2 % | 92.4 % |
| 5 % | 147 | 1.92, 2.42, 5.76, 12.2 | 0.859 | 0.28 | 32 % | 13 % | 59 % | 0.68, 4.7 | 0.978 | 4.4 % | 93.2 % |
| 1 % | 165 | 0.92, 1.50, 3.34, 12.6 | 0.882 | 0.39 | 23 % | 12 % | 66 % | 0.19, 1.1 | 0.978 | 4.1 % | 93.3 % |
| all | 456 | 1.62, 2.50, 6.15, 18.3 | 0.867 | 0.33 | 30 % | 13 % | 62 % | 0.49, 6.4 | 0.980 | 3.6 % | 93.0 % |
| all, (c) after the heavier search | 456 | | | | | | | | 0.984 | 3.6 % | 94.3 % |

The median share is 1.000 for (b) and for (c) at every target. The gap is 0.57 % of the cost at the median (90th
percentile 2.5 %, largest 11 %).

By the correlation of the two rows at the best decision (d), noticeable pairs:

| Correlation at (d) | cases | (b) share: median | mean | below 0.99 | (c) share: mean | (c) below 0.99 | left after (b), % of prot: median, max |
|---|---|---|---|---|---|---|---|
| below -0.5 | 114 | 1.000 | 1.000 | 0 % | 0.928 | 12 % | 0.000, 0.000 |
| -0.5 to 0 | 51 | 1.000 | 0.999 | 4 % | 1.000 | 0 % | 0.000, 0.006 |
| 0 to 0.5 | 89 | 1.000 | 0.944 | 25 % | 1.000 | 0 % | 0.000, 0.51 |
| 0.5 to 0.8 | 53 | 0.988 | 0.835 | 51 % | 1.000 | 0 % | 0.014, 0.56 |
| 0.8 to 0.95 | 44 | 0.984 | 0.771 | 52 % | 0.999 | 2 % | 0.032, 2.4 |
| above 0.95 | 67 | 0.486 | 0.527 | 75 % | 1.000 | 0 % | 0.52, 6.4 |

By (n, d): (4, 3), 224 kept: (b) mean 0.883, below 0.99 in 28 %; (c) = (d) in 99.6 % (certificate in 98.7 %), 100 % after
the heavier search. (4, 2), 162 kept: (b) 0.811, 37 %; (c) mean 0.949, (c) = (d) in 86.4 %, 88.9 % after. (3, 2), 70 kept:
(b) 0.935, 18 %; (c) 0.979, (c) = (d) in 87.1 %, 88.6 % after.

After the heavier search the 15 pairs in which (c) closes less than 99 % of the gap are: 14 with a correlation of the two
rows below -0.5 at the best decision (shares 0.004 to 0.94, left above (d) up to 18.3 % of prot; sizes per row close the
whole gap in all 14), and 1 with correlation +0.92 (share 0.977). In the first row of the correlation table the mean share
of (c) rises from 0.928 to 0.941 and the smallest from 0.000 to 0.004. The other rows do not change.

Total risk against joint violation in the same problems (the union bound), targets 10 %, 5 %, 1 %:

| Quantity | 10 % | 5 % | 1 % |
|---|---|---|---|
| one size with total risk = target: true joint violation / target, median | 0.933 | 0.958 | 0.995 |
| its cost above one size calibrated on the joint violation, % of prot: median, 90th | 1.40, 11.4 | 0.63, 6.5 | 0.03, 3.1 |
| best sizes with total risk <= target: true joint violation / target, median (smallest) | 0.978 (0.65) | 0.987 (0.56) | 0.998 (0.58) |
| their cost above (b), % of prot: median, 90th, max | 0.73, 9.1, 40 | 0.24, 5.4, 15 | 0.02, 2.7, 8.6 |
| the same with the budget raised until the joint violation is the target: above (b), median, 90th, max | 0.045, 3.4, 18 | 0.007, 1.9, 7.5 | 0.000, 0.30, 6.5 |
| ... worse than one size (a) in | 17 % | 19 % | 12 % |

### Claims of Task 2

- **T2.1 VERIFIED (with the GAP on (d)).** "With the joint violation sizes per row are no longer enough in general" is
  true: (b) stays above (d) by more than 1e-6 in 38 % of the kept pairs and closes less than 99 % of the gap in 30 % of the
  noticeable ones. Quantified: mean share 0.87, less than half in 13 %, what is left is at most 6.4 % of prot (90th
  percentile 0.5 %).
- **T2.2 VERIFIED.** The shortfall of (b) is the correlation channel. Among decisions with the same two slacks the joint
  violation is lower when the two rows fail together, and the best decision uses this: its correlation is higher than that
  of (b) in 71 % of the pairs. Table by correlation above. A second marker: among the pairs with d = 3, (b) is below 0.99
  in 6 % when the decision (d) has two free entries (not at a bound) and in 38 to 40 % when it has three or four.
- **T2.3 VERIFIED where certified (69.5 % of the pairs), otherwise a bound from a local search.** A free ellipsoid centered
  at the mean reaches (d) in 93.0 % of the kept pairs with the stored search and in 94.3 % after the heavier search. It
  reaches it in every pair with d = 3 and in 89 % with d = 2 ("reaches" after the heavier search: at most 0.0005 % of prot
  above (d)). In 14 pairs it stays more than 0.01 % of prot above (d). All 14 have d = 2 and a decision (d) with three
  free entries, and in 13 of them the two rows are negatively correlated (-0.61 to -1.00). In 12 further pairs it stays
  between 0.0005 % and 0.01 % of prot above (d).
- **T2.3b VERIFIED at correlation -1, GAP between -1 and -0.5.** A centered ellipsoid is not a superset of sizes per row.
  Exact argument: if the uncertain parts of the two rows at a decision are opposite (correlation -1), the worst case of
  each row over a set that is symmetric about the mean is the same multiple of its spread. So if both rows are tight, the
  set acts as one size on them. With correlation -1 the two violations are disjoint events and the best decision gives
  the rows different sizes in general (stored cases: sizes 1.66 and 3.08 at correlation -1.00, where (c) closes 5 % of
  the gap). For correlations between -1 and -0.5 the shortfall of (c) is measured by a local search only, and that search
  was improved by the heavier one in 6 of 32 pairs. So the sizes of the shortfalls there are upper bounds.
- **T2.4 VERIFIED.** Calibrating on the total risk instead of the joint violation costs little at 1 % (median 0.03 % of
  prot for one size) and more at 10 % (median 1.4 %, 90th percentile 11 %). Best sizes under the total risk, recalibrated
  to the true joint violation, equal (b) to 1e-6 in 35 to 52 % of the pairs but are worse than one size in 12 to 19 %.
- **NOT CHECKED.** More than two rows (the exact joint violation was implemented for two rows only). n above 4. A free
  ellipsoid with a free center. Non-normal data.

## 5. Task 3. Max-of-affine

### 5a. Two pieces sharing the data (the code of Task 2 with a common bound)

`task2.py` with classes `maxind` (independent piece matrices P_k) and `maxsim` (similar pieces: entrywise correlation
0.8 between P_1 and P_2) -> `results/task3/*.jsonl`; `task2_summary.py results/task3` -> `task3_summary.txt`.
(n, d) = (4, 3) and (3, 2), 60 instances each per class, three targets: 720 pairs, 381 kept (196 and 185).
Treatment A: one row per piece, total risk summed over the pieces. Treatment B: the violation of the maximum counted
once (this is (b) of Task 2). The searches and their limits are those of Task 2.

### Table 4. Targets 10 %, 5 %, 1 % true violation of the maximum. Costs in % of prot

| Quantity | maxind 10 % | 5 % | 1 % | maxsim 10 % | 5 % | 1 % |
|---|---|---|---|---|---|---|
| kept | 59 | 62 | 75 | 55 | 62 | 68 |
| A, one size at total risk = target: true violation / target, median | 0.973 | 0.989 | 0.998 | 0.878 | 0.913 | 0.972 |
| ... cost above one size calibrated on the truth: median, 90th | 0.57, 6.4 | 0.17, 2.7 | 0.01, 2.4 | 2.24, 8.7 | 0.78, 6.5 | 0.13, 1.8 |
| A, best sizes at total risk = target: cost above B: median, 90th, max | 0.21, 3.8, 13 | 0.05, 2.3, 8.2 | 0.01, 1.6, 4.4 | 1.25, 9.3, 17 | 0.57, 5.4, 11 | 0.10, 1.5, 6.1 |
| **A at the same true violation as B**: cost above B: median, 90th, max | 0.002, 1.06, 2.8 | 0.001, 0.54, 1.6 | 0.000, 0.08, 1.1 | 0.064, 1.95, 9.3 | 0.007, 1.02, 5.1 | 0.000, 0.27, 2.2 |
| ... A worse than one size calibrated on the truth in | 7 % | 8 % | 12 % | 24 % | 15 % | 6 % |
| sizes per piece B against one size: gain median, 90th, max | 2.39, 9.3, 26 | 1.52, 6.1, 17 | 0.75, 4.6, 17 | 2.07, 7.0, 13 | 1.47, 4.9, 10 | 0.76, 3.6, 9.0 |
| ... gain above 0.05 % of prot in | 95 % | 92 % | 88 % | 89 % | 90 % | 96 % |

Best possible decision, all targets pooled: the gap between one size and the best decision is 1.18 % of prot at the
median for maxind (mean 2.7, largest 26) and 1.45 % for maxsim (mean 2.3, largest 13). Sizes per piece counted once (B)
close a mean share of 0.95 (maxind) and 0.92 (maxsim), reach the best decision in 72 % and 57 %, and close less than 99 %
in 18 % and 27 % of the noticeable pairs. The free ellipsoid reaches it in 99 % in both classes.

### 5b. Sum of maxima

Script `task3b.py` -> `results/task3b/*.jsonl`; `task3b_summary.py` -> `task3b_summary.txt`; `task3b_gapcheck.py` ->
`task3b_gapcheck.txt`. Two products. Sales of product i are z_i (m_i + beta_i u) with one shared factor u ~ N(0, 1) that
multiplies the decision z_i. The cost of a product is max(h_i (q_i - sales), g_i (sales - q_i)). The promise t must cover
the sum of the two maxima: four combination rows. Two fixed examples and 98 random instances, three targets.

Here everything is exact up to a one-dimensional grid. The true violation is the probability that u leaves an interval.
The best possible decision is found by a linear program for each split of the violation between the two ends (801 splits,
then Brent; the promise had one local minimum over the split in all instances). One size is calibrated on the true
violation. Sizes per combination row with the violation counted once (B): a certificate built from the best possible
decision. Treatment A (total risk over the four rows): a lattice of step 1/10 on the four risk shares, then SLSQP from 8 lattice and
8 random starts, as in Task 1: a global search, not a certificate. A search with 2925 lattice points and 100 starts on
36 cases (instances 0 to 11, three targets) improved nothing (`task3b_gapcheck.txt`, largest improvement 0.00000 %).

### Table 5. Promise above the best possible decision, in % of the one-size promise (the nominal promise is 0)

| Decision | 10 %: median, 90th, max | 5 % | 1 % |
|---|---|---|---|
| one size calibrated on the truth | 2.24, 4.0, 6.0 | 2.19, 4.0, 6.2 | 2.11, 3.9, 6.0 |
| B: sizes per combination row, violation counted once | 0, 0, 0 (equal in 100 of 100) | 0 (100 of 100) | 0 (100 of 100) |
| A at the same true violation (budget raised) | 1.95, 4.6, 5.7 | 1.40, 3.3, 4.2 | 0.82, 2.0, 3.9 |
| A, best sizes at total risk = target (true violation / target: median 0.96) | 3.11, 9.9, 11.4 | 2.33, 7.4, 8.7 | 1.27, 4.6, 6.2 |
| A, one size at total risk = target (true violation / target: 0.667) | 11.4, 13.9, 17.7 | 8.7, 11.0, 14.9 | 5.9, 7.9, 10.3 |
| A at the same true violation has a HIGHER promise than one size in | 49 % | 36 % | 23 % |

First fixed example (beta = (0.30, 0.15), h = (1, 2), g = (4, 3), q = (10, 8)), target 5 %: one size 10.7615 (rho = 1.960),
best possible 10.5699 with the safe interval [-1.795, 2.207] of the factor, B 10.5699, A at the same true violation
10.7462, A at total risk 5 % 10.8552 (true violation 4.73 %), A with one size 11.5592 (true violation 3.33 %).

### Claims of Task 3

- **T3.1 VERIFIED.** Sizes per piece still gain over one size (Table 4, last rows; Table 5, row B).
- **T3.2 VERIFIED.** Treatment A overstates the risk of a maximum, because the pieces share the data: in the sum-of-maxima
  example one size has total risk 1.5 times its true violation, and the events of rows on the same side of the factor are
  nested. At the same true violation A costs little at the median with two pieces, 0.1 to 2 % of prot at the 90th
  percentile, and a median of 0.8 to 1.9 % of the promise with four combination rows, where it loses to one size
  calibrated on the truth in 23 to 49 % of the instances.
- **T3.3 VERIFIED (exact up to a 1-D grid).** In the sum-of-maxima example the best possible decision is the robust
  decision of sizes per combination row when the violation is counted once: 100 of 100 instances at each target. The gain
  over one size is an asymmetry: the best decision puts a median of 71 to 79 % of the violation on the low end of the
  factor, where one size puts half. In set language this is an interval that is not centered at the mean.
- **NOT CHECKED.** Three or more pieces of one maximum (needs a trivariate normal). A sum of maxima with more than one
  factor. Whether the nesting argument gives a usable correction of the total risk.

## 6. Task 4. Contexts, one uncertain row

Script `task4.py` -> `results/task4/*.jsonl`; `task4_summary.py` -> `task4_summary.txt`. Three contexts of probability 1/3,
n = 4, d = 3, one uncertain row (abar_x + P u)'z <= b. Variants: `abar` (the mean coefficients of context x are abar times 1 + 0.3 N(0, 1), entry by entry),
`sigma` (the standard deviations are scaled by 0.5, 1, 2 across the contexts), `both`. 60 instances each, three targets, all 540 kept. Cap of 30 %
violation in a context, as in the draft. F = W KL(q_X || pi_X) of Theorem `thm:contexts` (first term). F_lin = the exact
optimum of the linearized cost with normal tails. G = best gain. The problem is separable over contexts, so the best is
found by enumerating all pairs of a table of 1,230 risk levels per context and refining 20 candidates with exact solves:
a global search up to the grid step. A Lagrangian bound from the same tables (Theorem `thm:price`) bounds G from above.

### Table 6. Gains in % of prot, average target

| Variant, target | F median | F_lin median | G median, mean, 90th, max | bound median | G/F median | G >= F in | bound - G: median, 90th, max |
|---|---|---|---|---|---|---|---|
| abar, 10 % | 1.40 | 1.89 | 3.31, 5.31, 12.2, 30.3 | 3.83 | 2.19 | 98 % | 0.06, 0.94, 3.6 |
| abar, 5 % | 0.52 | 0.65 | 1.51, 2.45, 5.6, 16.4 | 1.74 | 1.80 | 98 % | 0.00, 0.65, 6.2 |
| abar, 1 % | 0.11 | 0.12 | 0.20, 0.79, 2.2, 6.1 | 0.26 | 1.33 | 97 % | 0.00, 0.19, 3.6 |
| sigma, 10 % | 0.84 | 1.15 | 1.88, 2.93, 7.7, 15.8 | 1.90 | 2.03 | 100 % | 0.00, 0.39, 2.1 |
| sigma, 5 % | 0.47 | 0.58 | 0.74, 1.48, 5.1, 8.9 | 0.75 | 1.59 | 100 % | 0.00, 0.00, 2.0 |
| sigma, 1 % | 0.17 | 0.20 | 0.24, 0.60, 1.8, 3.9 | 0.24 | 1.29 | 100 % | 0.00, 0.00, 0.93 |
| both, 10 % | 1.46 | 1.97 | 3.77, 5.10, 13.1, 17.3 | 4.41 | 1.99 | 97 % | 0.00, 1.61, 2.6 |
| both, 5 % | 0.82 | 1.00 | 1.29, 2.17, 6.0, 8.4 | 1.63 | 1.67 | 100 % | 0.00, 0.59, 2.1 |
| both, 1 % | 0.41 | 0.47 | 0.54, 0.85, 2.2, 3.9 | 0.54 | 1.34 | 100 % | 0.00, 0.00, 0.09 |

In % of the cost the median gain is 0.1 to 1.2 %, the largest 10.9 %.

### Claims of Task 4

- **T4.1 VERIFIED.** Target in every context: one size is optimal. The value C_x(s) is nondecreasing in the size on the
  whole table in 100 % of the cases, and each context violates exactly the target at one size.
- **T4.2 VERIFIED.** Target on average: the best size by context gains more than the closed form. G/F has median 1.3 (target
  1 %) to 2.2 (target 10 %). G >= F in 97 to 100 % of the cases, G >= F_lin in 88 to 97 %. In the 100 cases where G exceeds
  F_lin by more than 1 % of prot, the spread of some context changes by more than 20 % in 87 %: the decision of the context
  that receives the risk takes on more spread. Reason, checked on the single-row case only: without the box the value is
  C_x(s) = -b / phi_x(s) with phi_x concave, so C_x is concave in the size and its linearization overstates the cost.
- **T4.3 VERIFIED up to the grid.** The Lagrangian bound of Theorem `thm:price` is tight at the median (bound - G = 0.00 to
  0.06 % of prot) and loose by up to 6 % of prot in single cases. With three contexts the rule is not convex and a gap is
  expected ("with finitely many contexts the left side is at most the right side").
- **NOT CHECKED.** More than three contexts, unequal context probabilities, the uncertain-cost form of Proposition
  `prop:theil` (promise row with a simplex), several rows together with contexts.

## 7. Proposed changes to the draft (not applied)

The wording is offered without colons or semicolons. Line numbers refer to `paper/main.tex` as read on 25 December 2026.

1. **Section `sec:shares0`, paragraph "A numerical check"** (line 488). Keep the first three sentences. Replace the rest by:
   "Where it is too small the decision changes the spreads. In the extreme case the price shares at one size are
   $(0.48,0.52)$ and the formula gives $0.02\%$ of the cost of protection, while the best protection vector gains $5.4\%$.
   Its decision lowers the spread of the first row from $0.70$ to $0.02$. The cost falls all the way along the curve of
   equal total risk, because the price of the first row falls as its size is raised. One size is there nearly a
   stationary point of the cost and not a local minimum, which cannot happen for constant spreads. A larger study, with $2{,}100$
   problems, two to five rows and five sizes from $1$ to $3$ ($7{,}862$ cases with two tight uncertain rows), shows when
   this matters. With three uncertain numbers and four to
   sixteen decisions the best protection vector gains more than twice the formula, and more than $1\%$ of the cost of
   protection, in $42\%$ of the problems at size $1$, in $9\%$ at size $2$ and in $1\%$ at size $3$. With as many
   uncertain numbers as decisions the figures are $12\%$, $0.6\%$ and none. The best vector lies on the side of one size
   that the shares name in $98\%$ of the problems or more. So the comparison of shares is a local statement, and it is a
   reliable one at sizes of $2$ and more, that is, for a risk of about $2\%$ or less in each row."
2. **Section `sec:shares0`, after Proposition `prop:reduction`** (line 459). Replace "For the joint violation the dependence
   between the rows changes with the decision, and protection vectors are no longer enough in general. The set $U^\star$
   of Section~\ref{sec:gensetting} still is." by: "For the joint violation the dependence between the rows changes with
   the decision, and protection vectors are no longer enough in general. In $456$ problems with two rows and an exact
   joint violation the best protection vector reached the best decision in $62\%$ and closed $87\%$ of the gap between one
   size and the best decision on average. It fell short where the two rows fail together, in three of four problems in
   which their correlation at the best decision exceeds $0.95$ and in none in which it is below $-0.5$. What it left
   was at most $6\%$ of the cost of protection. One ellipsoid of free shape, centered at the mean, reached the best
   decision in $94\%$. It does not contain the protection vectors, because a set that is symmetric about the mean
   protects two rows with opposite uncertain parts by the same number of standard deviations. It fell short in $12\%$ of
   the problems in which the correlation of the two rows is below $-0.5$. The set $U^\star$ of Section~\ref{sec:gensetting} is an
   intersection of half-spaces, it need not be symmetric, and it is always enough."
3. **Section `sec:gensetting`** (line 343), after "A constraint that is a maximum of pieces, each linear in the data, is
   covered as well, with one row for each piece." add: "The robust problem is then exact, but the total risk counts every
   piece, although the pieces share the data and fail together. In an example with a sum of two maxima and one common
   factor, one size has a total risk of $1.5$ times its true violation, and the best protection vector under the total
   risk, brought back to the same true violation, promised more than one size in a quarter to a half of $100$ instances.
   Counted once, a size for each combination of pieces reached the best possible decision in all of them. For a maximum
   the violation should therefore be counted once."
4. **Section `sec:shares0`, last sentence before "A numerical check"** (line 486). After "The formula is then an estimate"
   add: "It is too low when the decision can lower a spread, which needs fewer uncertain numbers than decisions, and too
   high when many rows share the decision and prices move."
5. **Section `sec:contexts` or `sec:conseq`**, one sentence: "With one uncertain row whose data multiply the decision the
   value is concave in the size where no other constraint binds, and in $540$ random cases the best size by context gained
   $1.3$ to $2.2$ times the formula at the median and at least the formula in $97\%$ or more."
6. **Internal notes**: record that passing the test of Theorem `thm:shares` is far from optimality at size 1 (19 of 40
   near-stationary problems gain more than 1 % of the cost of protection) and close to it from size 2 on (0 of 107).

## 8. Open, and what was not finished

- Certified global optima: none of the "best" values is certified except (i) the sum-of-maxima best possible decision
  (exact up to a 1-D grid), (ii) the pairs in which (b) or (c) equals (d) relative to the (d) found, (iii) the contexts
  problem up to its grid.
- A proof of the 1/rho shrinking argument of T1.3 and of the concavity statement of T4.2 beyond the single row without a
  box belongs to the theory members.
- The heavier checks (`task2_check.py`, `task2_dcheck.py` -> `results/check/*.txt`, merged by `task2_check_summary.py` ->
  `task2_check_summary.txt`) are finished. Table 7 gives their outcome.

### Table 7. Heavier checks of the searches behind each "best" (criterion fixed in advance: confirmed if the heavier search improves by less than 0.01 % of prot)

| Best | Heavier search | Cases checked | Improved by more than 0.01 % of prot | Largest improvement | Output |
|---|---|---|---|---|---|
| Task 1, best sizes at equal total risk | 10 times finer grid (L = 2), 4186 lattice points and 100 starts (L = 3), 4845 and 120 (L = 5) | 144 (72 random, 72 hardest) | 0 | 0.0000 % of prot | `task1_gapcheck.txt` |
| Task 2, (b) sizes per row | all pairs of a 212 by 212 grid of the two sizes | all 173 pairs with (b) above (d) | 0 | none (the grid never beats the stored value) | `results/check/task2_b_*.txt` |
| Task 3, (b) sizes per piece | the same | all 134 pairs with (b) above (d) | 1 | 0.064 % of prot | `results/check/task3_b_*.txt` |
| Task 2, (c) free ellipsoid | 30 new Nelder-Mead starts, wider spread | all 32 pairs with (c) above (d) | 6 | 2.40 % of prot | `results/check/task2_c_*.txt` |
| Task 3, (c) free ellipsoid | the same | all 4 pairs with (c) above (d) | 1 | 0.16 % of prot | `results/check/task3_c_p0of1.txt` |
| Task 2, (d) best decision | 300 new random starts with SLSQP | 40 random pairs | 0 | 0.0006 % of prot | `results/check/task2_d_random.txt` |
| Task 2, (d) best decision | the same | the 40 pairs with the fewest agreeing starts | 0 | 0.0006 % of prot | `results/check/task2_d_hard.txt` |
| Task 3, sum of maxima, treatment A | 2925 lattice points and 100 starts | 36 | 0 | 0.00000 % of the promise | `task3b_gapcheck.txt` |

Reading. The searches for the best sizes (Task 1, (b) in 306 of 307 cases, treatment A) and for the best decision (d)
were confirmed on every case checked. The local search for the free ellipsoid (c) was not: where no certificate holds,
its stored values are upper bounds that a heavier search lowered in about one case in five (7 of 36). All tables of
`task2_check_summary.txt` use the better of the two values. None of this is a certificate of global optimality.

## 9. Files

| File | Content |
|---|---|
| `lib.py`, `jv.py` | robust problem with one size per row (Clarabel), shares; exact joint violation of two rows and its gradient |
| `control/`, `task0_control.py/.txt`, `jv_check.py/.txt` | step 0 |
| `task1.py`, `task1_summary.py/.txt`, `task1_gapcheck.py/.txt`, `task1_trial11.py/.txt`, `results/task1/` | Task 1 |
| `task2.py`, `task2_summary.py`, `task2_summary.txt`, `results/task2/` | Task 2 |
| `task2_check.py`, `task2_dcheck.py`, `results/check/`, `task2_check_summary.py`, `task2_check_summary.txt` | heavier checks of (b) and (c), Tasks 2 and 3 |
| `task3_summary.txt`, `results/task3/`, `task3b.py`, `task3b_summary.py/.txt`, `task3b_gapcheck.py/.txt`, `results/task3b/` | Task 3 |
| `task4.py`, `task4_summary.py/.txt`, `results/task4/` | Task 4 |
| `slurm/task1.sbatch`, `slurm/task23.sbatch`, `slurm/task23.list`, `slurm/logs/` | Slurm jobs 20715791 and 20716136 |
