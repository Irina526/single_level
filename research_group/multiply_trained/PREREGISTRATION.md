# Trained sets when the data multiply the decision: design and predictions

26 December 2026. Written by an AI agent before any code of this folder was run. The hash of this first version is in LOG.txt.
A pilot with other seeds follows. It may change the design (sizes, number of repetitions, solver), not the predictions. Changes are listed at the end, and the files are hashed again before the main run.

**Experiment 1.** The data multiply the decision, so the prices of protection move with the protection. From which KL on does a set trained on cost beat one size? In the separate problem of ../trained the answer was about A = d/(2m).

**Experiment 2.** The model behind the set (mean and covariance) is wrong. How much of the gain of a trained set is repair of the model, and how much is a better division of the protection?

## Problem

minimize c'z over z >= 0 subject to (abar_l + e_l)'z <= b_l, l = 1..L, with L = 5 rows and n = 10 products. The errors e_l are normal with mean zero and covariance Sigma_l, independent across rows.
- abar: every row has two products of its own, coefficients U(0.8, 1.2). The other coefficients are gamma x U(0.5, 1.5). **Coupling** gamma = 0 (rows separate), 0.3, 1 (dense). The more coupling, the more the prices move.
- Sigma_l: relative standard deviations U(0.1, 0.3) for each coefficient, one common factor in each row with random loadings (correlations between about -0.5 and 0.8).
- Target: total risk (sum of the violation probabilities of the rows) eps = 5 %. It is computed exactly at every decision.
- **KL is set exactly, by inverse design.** Choose z0 > 0 and rho with L T(rho) = eps. Set b_l = abar_l'z0 + rho sigma_l(z0). Choose price shares q = softmax(t a), a drawn once per instance, t such that KL(q || 1/L) has the value asked for. Then y_l = q_l / sigma_l(z0), and c follows from the optimality conditions. So z0 is the decision of one size, all rows are tight, and all risks are equal.
- m = N eps = 50, 100, 200, 400, 800 violations in the data. A = d/(2m), d = L - 1 = 4. KL / A = 0, 1/4, 1/2, 1, 2, 4.
- Several random instances for each coupling, several data sets for each instance.

## Methods

| Name | What it is | Free parameters |
|---|---|---|
| one | one size on the given model | 0 |
| vec | **trained vector:** one size per row. Minimizes the cost of its own decision subject to CVaR of the worst row <= 0 at level eps | 4 |
| vec_e | the same at level e x eps (e = 2.718). It uses e times as many errors | 4 |
| full_e | **trained without a model:** the set is so flexible that it can produce every decision. Minimizes the cost over decisions subject to the same CVaR at level e x eps | up to 9 directions of the decision |

Experiment 2 applies `one` and `vec_e` to three models: **right**, **wrong** (covariance diagonal, every relative standard deviation 0.2, mean off by a random vector of 0.25 standard deviations per coefficient), and **estimated** (mean and covariance of the N observations). `full_e` uses no model.

**Comparison.** The size of every set (a common shift of all protections, or a common margin in `full_e`) is chosen so that its true total risk is exactly 5 %. This removes the error of the size, 1/(2m), from every method alike, so only the shape is compared. Loss = cost minus the cost of the best decision with the same risk, divided by W. We also report it in percent of the cost of protection, cost(one) - cost(no protection).

## Why a prediction is possible

Let D be the curvature of the cost of protection with fixed prices and H the true curvature, both at the best vector and along directions of equal risk. In coordinates where D is the identity, let h_i be the eigenvalues of H and a_i the components of the move from one size to the best vector that fixed prices suggest. To second order
- loss of one size = W x (1/2) sum a_i^2 / h_i, where (1/2) sum a_i^2 = KL,
- loss of a vector trained on m violations = W/(2m) x sum 1 / h_i.

**Moving prices change both by the same kind of average of 1/h.** With d = 1 the factor cancels exactly and the threshold stays 1/(2m). With d > 1 it cancels on average over directions. Let phi = (1/d) sum 1/h_i, computed for each instance by finite differences.

## Predictions and criteria

Experiment 1 (right model). The crossing is the KL at which the median over instances of loss(method) - loss(one) changes sign, interpolated in KL.

| # | Prediction | Passed if |
|---|---|---|
| P1 | vec beats one size from about KL = A on, at every coupling | crossing / A between 1/2 and 2 for every coupling and every m >= 100 (12 cases) |
| P2 | vec_e beats it earlier, from about A/e on | crossing / A between 1/(2e) = 0.18 and 1, same 12 cases |
| P3 | The learning cost is discounted by phi | median over instances of loss(vec) / (phi d / (2m)) between 0.7 and 1.4 for every coupling at m >= 200 |
| P4 | A set that can produce every decision pays more for learning than a vector | median loss(full_e) > median loss(vec_e) in every cell with m >= 100 |

Experiment 2.

| # | Prediction | Passed if |
|---|---|---|
| R1 | At KL = 0 there is nothing to gain from a division, and the trained sets still beat one size on the wrong model. All of this gain is repair | median loss(vec_e, wrong) and loss(full_e) below loss(one, wrong) for every coupling at m >= 200 |
| R2 | Estimating the model repairs it better than training does | median loss(one, estimated) < loss(vec_e, wrong) and < loss(full_e) at KL = 0 for every coupling and m >= 100 |
| R3 | After the repair the old threshold holds | crossing of (vec_e, estimated) against (one, estimated), divided by A, between 1/(2e) and 1, every coupling, m >= 100 |

No prediction: m = 50, the size of the losses in percent of the cost of protection, and vec_e on the wrong model at KL > 0.

All results are reported, whatever they are.

## Changes to the design (the predictions are unchanged)

1. Before any comparison of methods across KL was run: coupling 0.3 is replaced by **nearly parallel rows** (all rows share the mean coefficients U(0.7, 1.3), with relative differences of standard deviation 0.05). Reason: with random coefficients the prices hardly move. phi, which is 1 for fixed prices, is 1.12 with separate rows, 1.10 with coupling 0.3, 0.91 with dense rows, and 0.48 with nearly parallel rows (medians over 12 instances). Only phi was looked at for this choice. The three couplings are now separate, dense, parallel.
2. `full_e` scales the rows by their spreads at one size on the estimated model, since it knows no model.
3. Pilot 1 (seeds 900 to 903, 6 data sets, code pilot/mt_pilot1.py, results pilot/analysis1.txt) showed a solver failure: the search stalls when the price of a row is zero. `train_vec` now restarts such rows at the slack they really have and uses a second start. A random search from the end point improved 1 of 216 fits (pilot/t5_*.txt).
4. New method **vec_at**: like vec, but the margin of the CVaR constraint is chosen so that the trained vector has exactly the target risk, without a shift of the size after the training. Reason: `vec` trains at protections of about 2.65 and is then shrunk to about 2.33. If prices move, the best division at the larger size is not the best at the smaller one, and this error does not vanish with more data (pilot/t4_*.txt).

## Added predictions

These were written after pilot 1 and the solver check (24 cases with parallel rows), so they are informed by both. They are tested only on the new seeds of the main run. **P1 to P4 and R1 to R3 stay as registered. Pilot 1 suggests that P1 and P3 fail for parallel rows, because of change 4, and that R3 fails on the low side, because training also repairs the estimated spreads.**

| # | Prediction | Passed if |
|---|---|---|
| P5 | Trained at the size at which it is used, the vector beats one size from about A on, also when prices move a lot | crossing of vec_at / A between 1/2 and 2 for every coupling and every m >= 100 (12 cases) |
| P6 | A change of the size after the training is harmless with separate rows and costly with parallel rows | median loss(vec) / median loss(vec_at), median over the six KL values: between 0.8 and 1.25 for separate rows and above 1.5 for parallel rows, at m = 400 and at m = 800 |
| R4 | After the model is estimated, training pays from at most A on | crossing of (vec_e, estimated) against (one, estimated) at most A, every coupling, m >= 100 |
5. Pilot 2 (seeds 800 to 803, code pilot/mt_pilot2.py, results pilot/analysis2.txt): P1, P5 and P3 fail for parallel rows also with the repaired solver, P4, R1, R4 and P6 hold. Two causes were found (pilot/t6_*.txt, seeds 900 to 905).
   - The margin of vec_at was measured in fixed spreads. It then rewards a smaller spread, an error that stays with unlimited data. The rows are now divided by their spreads at the current decision.
   - **The formula behind P1 leaves out a source of noise.** When the data multiply the decision, the errors xi_l(z) of the rows change with the decision. A set trained on cost sees this in its data and fits it. With this noise the predicted learning cost is phi_train d/(2m) instead of phi d/(2m). For normal data it is computed exactly from the covariance of d xi / d z given xi. phi_train is about 1.1 to 1.25 at every coupling, phi is about 0.5 for parallel rows.
6. New methods **split** and **split_e**: the price split of the paper. The protection of a row is the quantile of its standardized errors at the level eps x price share (split_e: e x eps x price share), with the prices at the vector itself, solved as a fixed point. The errors are not differentiated through the decision, so the extra noise does not enter. split_e_est uses the estimated model.

## Predictions added after pilot 2

Informed by pilots 1 and 2 and by t6. Tested only on the new seeds of the main run. P1, P3, P5 stay as registered and are expected to fail for parallel rows.

| # | Prediction | Passed if |
|---|---|---|
| P7 | For the price split the threshold stays at A, also when prices move a lot | crossing of split / A between 1/2 and 2, of split_e / A between 0.18 and 1, every coupling, m >= 100 (12 cases each) |
| P8 | Learning costs phi d/(2m) for the split and phi_train d/(2m) for the vector trained on cost | median over instances of loss(split) / (phi d/(2m)) and loss(vec_at) / (phi_train d/(2m)), median over KL and m >= 200, between 0.7 and 1.4 at every coupling |
| P9 | So training through the decision costs more than the split when prices move | median loss(vec_at) / median loss(split), median over KL, between 0.8 and 1.25 for separate rows and above 1.5 for parallel rows, at m = 200, 400, 800 |
7. Pilot 3 (seeds 700 to 703, final code, job 20792852, results pilot/analysis3.txt): no failed fit. The predictions are unchanged after it.

## Main run

3 couplings x 5 values of m x 6 values of KL x 20 new instances (seeds 0 to 19) x 20 data sets = 36,000 data sets, all methods on each. Measured in pilot 3: 2.3 seconds and 88 MB per process. So about 23 CPU hours, 20 tasks of about one hour (main.sbatch). Not submitted before the user agrees.
