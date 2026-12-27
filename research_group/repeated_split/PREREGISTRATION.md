# Does the price split work on nested reserve regions if it is repeated in small steps?

Written 26 December 2026, before any test data were scored with the new versions. Written by an AI agent.

## Question
In the reserve study (`../realdata`) a single pass of the price split raised the cost of protection by 6 to 33 % in three cases with nested regions of New York (N8, N9, N10). The paper (Section 4.3, Section 8) advises to repeat the split in small steps when prices move, and says that this was not tested. This is the test.

## What is already known (so it is no prediction)
- Test results of the single pass at 10 / 5 % violation: N8 -14.6 / -8.3, N9 -32.7 / -27.4, N10 -7.6 / -5.7. Direct search on training data: N8 0.5 / 0.8, N9 -0.3 / -0.1, N10 8.6 / 6.6.
- An exploratory relative of version A (exponential tails around one size, true program cost, summed risks) gave on test: N8 -1.6 / -2.9, N9 -4.9 / -4.0, N10 12.2 / 10.2.
- The code was developed on TRAINING data of N8 to N11. Training gains after 80 steps at 10 / 5 %: version A N8 -2.9 / -5.0, N9 -5.6 / -3.3, N10 3.0 / 3.8, N11 -0.1 / -0.2; version B N8 2.7 / 0.0, N9 0.3 / 0.1, N10 9.0 / 7.4, N11 2.4 / 1.3. Two versions were discarded on training data: A with the hazards kept from the one-size solution, and a version that counts only hours in which one constraint alone is violated (protection of a redundant region runs away).
- N8 is a subset of the hours of N9, and N10 has the same errors as N9 with other prices. So this is one system with one set of errors, not three independent tests.

## Versions
Everything is learned on the training period of the study with the study's own model, regression, program, prices and tail estimate. Start: one size. Each of 80 steps: (1) price g_l = increase of the mean hourly cost per standard deviation of protection of constraint l, at the current protections, (2) risk share, (3) hazard lambda_l from the tail at the current violation frequency, (4) s_l <- s_l + 0.1 log(risk share / price share) / lambda_l, with price share proportional to g_l / lambda_l, (5) a common shift so that the joint violation on the training data equals the target.
- **A, all violations** (the paper's steps, repeated): risk share = share of the violations of constraint l.
- **B, joint response**: risk share proportional to r_l / lambda_l, where r_l is the measured fall of the JOINT violation per standard deviation of protection of constraint l (central difference, 0.1 standard deviations each way). For constraints that never fail together A and B agree up to the tail estimate.
- **A-stop, B-stop**: the step with the lowest mean training cost, step 0 (one size) included.
The result of A and B is the last step. Price share floor as in the study (single risk 0.05 %).

## Measurement
As in the study: test period, gain over one size in % of one size's cost of protection at exactly the same joint violation, 95 % interval from 1,000 resamples of test weeks. One size and the single pass are recomputed and must reproduce the published numbers. Secondary: the same on the study's calibration period (July 2023 to December 2024), which was only used there to set sizes.
Cases: N8, N9, N10 at 10 and 5 % (six combinations), N11 as control, and the other 16 cases of the first study to see whether repetition does harm.

## Predictions and criteria
| | Criterion | Expected |
|---|---|---|
| T1 | A loses at most half as much as the single pass in all six combinations | holds |
| T2 | A gains at least -1 % in all six | fails |
| **T3 (main)** | **B gains at least -1 % in all six** | **holds** |
| T4 | B reaches at least half of the gain of the direct search in N10 at both targets (4.3 and 3.3 %) | holds |
| T5 | B is better than A in at least five of the six | holds |
| T6 | A-stop gains at least -1 % in all six | holds |
| T7 | In the 13 cases with one limit per zone (no controls) the mean gain of A and of B is at most 0.5 points below that of the single pass, at both targets | holds |
| T8 | In the 4 controls A and B are at most 1 point below the single pass, at both targets | holds |

## What follows for the paper
- T2 holds: the advice "repeat in small steps" stands as it is.
- T2 fails, T3 holds: the advice changes. If constraints fail together, the risk shares have to be measured by the response of the joint violation.
- T3 fails, T6 holds: use a split only if it lowers the cost on the training data.
- All fail: the paper says that the price split is unsafe for nested regions.
All results are reported, whatever they are.
