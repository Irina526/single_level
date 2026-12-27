# Trained sets when the data multiply the decision: results of the main run

26 December 2026. Written by an AI agent. Design and predictions: PREREGISTRATION.md, frozen (hashes in LOG.txt) before the run. Full tables: analysis_main.txt. Checks that were **not** registered: extra_main.txt, outliers_main.txt.

## Answers

1. **The threshold d/(2m) carries over to data that multiply the decision, as long as the prices of protection move little.** Learning a split pays from 0.7 to 1.3 times the threshold with separate and dense rows.
2. **If prices move a lot, it depends on how the split is learned.** The price split keeps the threshold (0.8 to 0.95). A vector trained on the cost of its own decision needs about twice as much (2.0 to 2.3).
3. **Changing the size after the training leaves an error that more data do not remove** when prices move a lot. With 800 violations this vector loses 3.4 times as much as one trained at the size at which it is used, and it no longer beats one size anywhere in the tested range (up to 4 times the threshold).
4. **Most of what a trained vector gains on a wrong model is repair of the model, not a better division.** It also stops at 1.6 to 2.1 % of the cost of protection, however many data there are. Where one size is the right division, estimating the mean and the covariance from the same data brings one size to 0.03 to 0.08 % with 200 violations.

## Setup in short

Linear program with 5 uncertain rows and 10 products, normal coefficients, total risk 5 %. A = d/(2m) with d = 4 free shares and m violations in the data. KL is the loss of one size at fixed prices, in units of W, set exactly to 0 to 4 times A. Every set gets the size at which its true risk is exactly 5 %, so only the division is compared. 3 couplings x 5 values of m x 6 values of KL x 20 instances x 20 data sets = 36,000 data sets. The prices react little with separate and dense rows and strongly with nearly parallel rows (phi = 1.13, 0.91, 0.49, where 1 means fixed prices).

## Registered predictions

Fixed before any code. For P1 and P3 with parallel rows and for R3 the pilots had already suggested a failure.

| | Prediction | Result |
|---|---|---|
| P1 | Trained vector, size changed afterwards, beats one size from about A on | **8 of 12.** Fails in all 4 cells with parallel rows |
| P2 | With e times as many errors, from 0.18 A to A on | 12 of 12, but with parallel rows close to the upper limit (0.92 to 0.99, the bootstrap intervals reach 1.08) |
| P3 | Its learning cost is phi d/(2m) | **2 of 3 couplings.** With parallel rows it is 3.6 to 6.8 times as large |
| P4 | A set that can produce every decision pays more for learning than a vector (at the same level of the CVaR) | 72 of 72 |
| R1 | At KL = 0 trained sets still beat one size on the wrong model | 18 of 18 |
| R2 | Estimating the model repairs it better than training | 24 of 24 |
| R3 | After the repair training pays from 0.18 A to A on | **7 of 12.** The failures are on the low side: training pays earlier, with parallel rows from KL = 0 on, because it also corrects the errors of the estimated model |

Added after pilots 1 and 2, tested here on new instances:

| | Prediction | Result |
|---|---|---|
| P5 | Trained at the size at which it is used, the vector beats one size from about A on | **9 of 12.** Fails for parallel rows with m >= 200 (2.1 to 2.3). This was expected after pilot 2 |
| P6 | Changing the size after the training is harmless with separate rows and costly with parallel rows (m = 400, 800) | 4 of 4 (1.0 and 1.05 against 2.0 and 3.4) |
| P7 | For the price split the threshold stays about A, also when prices move | 12 of 12, with e times as many errors 12 of 12 |
| P8 | Learning costs phi d/(2m) for the split and phi_train d/(2m) for the trained vector | 6 of 6, measured over predicted 0.86 to 0.95 |
| P9 | Training through the decision costs more than the split when prices move | 6 of 6 (parallel rows 2.4 to 2.6 times, separate rows 1.0 to 1.1 times) |
| R4 | After the repair training pays from at most A on | 12 of 12 |

## From which KL on does learning beat one size?

In units of A. Range over m = 100 to 800 of the median over instances.

| Learned set | separate | dense | nearly parallel |
|---|---|---|---|
| Price split | 0.70-0.75 | 0.74-0.83 | 0.80-0.95 |
| Vector trained at the size at which it is used | 0.73-0.78 | 0.95-1.03 | 1.97-2.32 |
| Vector trained first, size changed afterwards | 0.70-0.80 | 0.99-1.28 | 2.81 to never |
| Set that can produce every decision (CVaR at level e x eps) | 0.76-0.82 | 0.96-1.01 | 2.04-2.12 |
| Price split, e times as many errors | 0.35-0.38 | 0.34-0.39 | 0.37-0.42 |
| Trained vector, e times as many errors | 0.36-0.40 | 0.42-0.46 | 0.92-0.99 |

95 % bootstrap intervals over the instances reach about 0.05 to 0.1 to each side for separate and dense rows and 0.1 to 0.6 for parallel rows. They are wider still for the vector whose size is changed afterwards (extra_main.txt).

**Why a factor of two?** If the data multiply the decision, the errors of the rows change with the decision. A set trained on cost sees this in its data and fits it. The price split does not differentiate the errors, so it does not. With this extra noise the predicted thresholds for parallel rows are 2.3 to 2.4 for the trained vector and 0.96 for the split, measured 2.0 to 2.3 and 0.8 to 0.95. The formula is a little too high in almost every cell, by up to about 30 % with separate rows.

**Added on 26 December, after the results (not registered): the formula is too high because it uses the curvature of exponential tails.** With the curvature of the normal risk (curvature.py, curvature_table.txt) the predicted learning costs in units of d/(2m) are 0.97, 0.81, 0.45 for the price split (measured 0.98, 0.78, 0.45) and 1.01, 1.00, 1.14 for the vector trained at its size (measured 1.03, 1.01, 1.13). Taken problem by problem, the median ratio of measured to predicted is 1.00 to 1.03 in all six cases.

**Why does a changed size hurt?** The best division depends on the size if prices move. The training at CVaR level eps uses protections of about 2.65 and the set is then shrunk to about 2.33. The division stays the one for the larger size. The learning cost of the other sets falls like 1/m (slopes -0.97 to -1.09 at KL = 0 with parallel rows), that of this one like m^-0.6.

## Repair against division

Loss in percent of the cost of protection, m = 200, median over instances.

| | KL = 0: separate | dense | parallel | KL = 4 A: separate | dense | parallel |
|---|---|---|---|---|---|---|
| One size, wrong model | 7.18 | 7.29 | 5.73 | 8.08 | 6.92 | 6.17 |
| Trained vector, wrong model | 2.18 | 1.61 | 1.60 | 2.44 | 1.65 | 1.73 |
| Trained without a model | 0.10 | 0.11 | 0.10 | 0.10 | 0.11 | 0.11 |
| One size, estimated model | 0.03 | 0.04 | 0.08 | 0.50 | 0.49 | 0.30 |
| Price split, estimated model | 0.05 | 0.05 | 0.04 | 0.05 | 0.06 | 0.04 |
| Trained vector, estimated model | 0.05 | 0.06 | 0.06 | 0.05 | 0.06 | 0.06 |

- At KL = 0 no division beats one size, so the whole step from row 1 to row 2 is repair.
- Five protections cannot repair missing correlations, so the trained vector on the wrong model stays at 1.6 to 2.1 % even with 800 violations. A set flexible enough to produce every decision repairs everything, and pays the learning cost of a more flexible set.
- A wrong model costs about 15 to 30 times as much here as a wrong division (6 to 8 % against 0.2 to 0.5 % at KL = 4 A). **This ratio is our choice, not a finding**: we chose the wrong model (no correlations, equal relative standard deviations of 0.2, mean off by 0.25 standard deviations per coefficient) and the size of KL.

## Problems and limits

- 11 of 363,600 fits failed (solver errors). They are left out of the means.
- **The iteration of the price split does not always converge.** With parallel rows and the estimated model 90 of 12,000 data sets (0.75 %) failed or had a loss above 10 A, up to 453 A. In 45 of them that were rerun, none had converged. A slower iteration that keeps its best step brings them to a median of 0.6 A and at most 4.4 A. So this is mostly a weakness of our solver. It hardly affects the medians, but it affects means. The price split on the right model has no such data set, and its predictions (P7 to P9) are not affected. The analysis was not changed.
- The size was set with the true distribution. In practice it must be learned too, which costs every method about the same 1/(2m).
- One family of instances, normal data, 5 rows, independent rows, and one way of making prices move (nearly parallel rows). Nothing here is a proof.
- P5 to P9 and R4 were written after pilots with other seeds. They are predictions for this run, but they were not made before the first look at the problem.

## Found by an independent check afterwards (iteration.py, iteration_main.txt)

- **Repeating the price split with full steps does not converge when prices react strongly**: 20, 19 and 0 of 20 problems (separate, dense, parallel) with the true tails. Half steps 20, 20, 5. Steps of one tenth 20, 20, 20. One repetition multiplies the error by 1 - chi_j, where chi_j are the relative curvatures. mt.split uses damped Newton steps.
- **The repair in a typical problem is smaller than the ratio of medians suggests.** Of the loss of one size on the wrong model, 48, 25 and 36 % remain after training in the median problem (KL = 0, m = 200).
- The six KL values use the same samples, so there are 6,000 distinct data sets, each used six times. Six KL values are not six independent tests.

## Deviations from the design

None in the run and in the registered analysis. extra.py, outliers.py, curvature.py, curvature_table.py and iteration.py were written afterwards.
