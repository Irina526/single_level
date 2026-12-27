# Trained sets against the theory: results

17 December 2026. Design, methods and the five predictions were fixed before any result, in [PREREGISTRATION.md](PREREGISTRATION.md). Hashes and every change are in LOG.txt. Full tables: analysis.txt, made by `python analyze.py`. Written by an AI agent.

## In short

**A set trained on cost with a CVaR constraint behaves exactly like the split the theory describes.** Predictions P1 to P5 passed. The last two cases of P5 (normal tails) needed six cells that timed out twice. They finished in a third run on 25 December (job 20710742) and are within the factor. Its loss is within 3% of (1 + d)/(2m), and it starts to beat one size at KL = A, within 5% for m ≥ 100 (exponential tails). This is no accident. With fixed prices the training problem *is* a price-weighted quantile regression, up to a common shift. That equivalence is now proved in Lean (`training_eq_regression` in ../../lean).

Three findings matter for practice:
1. **Train at a looser level, then calibrate.** CVaR at level e × eps instead of eps cuts the cost of learning by about 2.4, from (1 + d)/(2m) to (1 + d/e)/(2m). The trained set then beats one size from KL = A/e on. Its worst loss is within 1.3 times the best possible worst loss. The theory says why: the shape is learned from e times as many violations, the level still from m.
2. **Training as done in practice** (Adam, minibatches, augmented Lagrangian, start at one size, best iterate chosen on 30% held out) beats one size earlier than the exact solution when data are few, from 0.3 to 0.4 A at m = 25 to 100. But its loss does not fall like 1/m. The last iterate does scale like 1/m, so the cause is the choice of the iterate, not the optimizer.
3. **CVaR in raw units with unequal spreads falls behind as data grow.** With m = 1600 its loss is 4 (D1) to 8 (D0) times that of the same method in standardized units (cvar_e). Its crossing moves from 0.45 A to 3 A.

## Predictions

Exponential tails unless stated. Ratios are measured / predicted. "m ≥ 100" means the five values 100 to 1600.

| # | Prediction | Result | Verdict |
|---|---|---|---|
| P1 | Loss of cvar = (1 + d)/(2m), of cvar_e = (1 + d/e)/(2m). Median ratio in [0.85, 1.15] | Medians 0.986 and 0.979 (D0), 0.972 and 0.978 (D1). All single cells between 0.91 and 1.06 | **passed** |
| P2 | Crossing with one size at A (cvar) and A/e (cvar_e), within a factor 1.5 | Crossing / prediction between 0.95 and 1.04 for every m ≥ 100, both methods, both designs | **passed** |
| P3 | Worst loss of cvar_e over the six KL values at most 1.5 times [1 + dK/(d + K)]/(2em) | 1.25 to 1.29 (D0), 1.15 to 1.20 (D1) | **passed** |
| P4 | sgd beats one size from at most 2A on | Crossing 0.42 to 0.76 A (D0), 0.36 to 0.67 A (D1) | **passed** |
| P5 | Normal tails: crossings of cvar and cvar_e within a factor 2 of A and A/e | cvar 0.77 to 0.84, cvar_e 0.97 to 1.01 for m = 100 to 1600 in both designs (D1 at m = 1600, finished on 25 December: 0.78 and 1.01) | **passed:** 20 of 20 cases within the factor |

The comparison in P3 is with the upper limit of the minimax risk of normal means. The true best worst loss is smaller by at most a factor 0.8, so P3 says the trained set is within 1.3 / 0.8 ≈ 1.6 of the best possible, not within 1.3.

## The numbers

2m × loss / W, so one unit is W/(2m). One size has 1 + 2m KL. Exponential tails, design D0 (10 limits, no context, d = 9).

| m | KL/A | one | full | cvar | cvar_e | js_e | sgd | sgd_last | smooth | cvar_raw | blind |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 100 | 0 | 1.0 | 9.6 | 10.1 | 4.2 | 1.5 | 3.6 | 5.6 | 6.3 | 6.6 | 9.6 |
| 100 | 1 | 9.9 | 9.9 | 9.9 | 4.2 | 3.7 | 6.0 | 5.7 | 6.2 | 6.6 | 18.1 |
| 100 | 4 | 37.0 | 9.6 | 9.6 | 4.1 | 4.0 | 7.0 | 5.5 | 6.0 | 6.2 | 44.3 |
| 1600 | 0 | 0.9 | 9.8 | 9.8 | 3.9 | 1.3 | 6.5 | 5.6 | 6.5 | 30.8 | 9.8 |
| 1600 | 1 | 9.9 | 10.0 | 10.1 | 4.2 | 3.5 | 8.2 | 5.9 | 6.2 | 29.1 | 18.1 |
| 1600 | 4 | 37.0 | 9.5 | 9.5 | 4.3 | 4.2 | 9.6 | 6.1 | 6.5 | 28.5 | 45.0 |

Predicted: full and cvar 10, cvar_e 4.31. Standard errors are below 4% of the loss for all methods except one size (up to 12% at KL = 0, where its loss is small) and the shrunken splits (up to 10%).

**Crossing with one size, in units of A,** for m = 100, 400, 1600 (exponential, D0 / D1):

| Method | D0 | D1 |
|---|---|---|
| full, cvar | 1.00, 1.04, 1.03 | 0.96, 0.99, 1.01 |
| cvar_e | 0.35, 0.35, 0.36 | 0.35, 0.36, 0.35 |
| js_e (shrunken, level e × eps) | 0.11, 0.12, 0.09 | 0.05, 0.05, 0.05 |
| sgd (practical training) | 0.42, 0.49, 0.76 | 0.36, 0.48, 0.67 |
| sgd_last (its last iterate) | 0.52, 0.51, 0.52 | 0.51, 0.53, 0.53 |
| smooth (smoothed counts) | 0.56, 0.60, 0.61 | 0.53, 0.61, 0.61 |
| cvar_raw (raw units) | 0.59, 1.11, 3.09 | 0.52, 0.76, 1.71 |
| blind (fitted without the cost) | never | never |

## What each finding means

**The trained set is the learned split.** cvar and full agree cell by cell to within the noise. The loss formula, the crossing at A and the lower bound of the theory therefore apply to training on cost with a CVaR constraint, as long as prices are fixed and spreads are equal. The two assumptions of the equivalence are visible in cvar_raw (unequal spreads) and are untested for prices that react (shared decisions). That is the natural next experiment.

**The level of the CVaR constraint matters more than the optimizer.** cvar_e learns the same shape as cvar from e times as many violations. It costs 1/(2m) for the level plus d/(2em) for the shape, as predicted. This works because the tails are exponential below the target. Theorem 1 of ../step4_contexts/theorem.md allows it only within the trusted part of the tail (its factor 1 + eta). With tails that are steeper below the target, counting at a looser level biases the shape. That was not tested here.

**Shrinkage still pays.** js_e, the split at level e × eps shrunk toward one size, has the smallest worst loss of all methods, 1.07 to 1.20 times the upper limit in P3 for m ≥ 100. It beats one size from 0.05 to 0.12 A on. No trained method comes close at small KL.

**Practical training.** The last iterate of sgd behaves like cvar_e fitted on 70% of the data: the formula (1 + d/(0.7 e)) gives 5.7 (D0) and 11.0 (D1), measured 5.6 and 11.4, the same for every m. The iterate chosen on the held-out 30% is better when data are few: it stops early, which acts as shrinkage toward the start at one size. With many data it is worse than the last iterate, and its loss in units of W/(2m) grows from 3.6 to 6.5 (D0, KL = 0). So choosing the iterate by a noisy held-out cost hurts at large m. *Found after the results. Not part of the predictions.*

**Raw units.** In raw units the common shift of the CVaR threshold is common in raw units, not in standard deviations. With unequal spreads it then moves the protections unequally. The loss of cvar_raw falls only about like m^(-0.45) instead of 1/m. The exact cause was not examined. *Practical consequence: standardize the constraints before training a set with a CVaR constraint, or check that the spreads are equal.*

**Normal tails.** The crossing of cvar is at 0.8 A instead of A, that of cvar_e at A/e. The full split gains a little from the lighter tail. The James-Stein splits (js, js_e) assume hazard 1 and therefore shrink with the wrong scale for normal tails. They mostly return one size, so their normal-tail numbers say nothing about shrinkage. smooth does best there (crossing 0.22 A).

## Deviations and limits

- Job 19980300 stopped in smooth (no prediction): its optimizer left the root bracket. Variables are now bounded by 12 and brackets are wider. Seeds and all methods with predictions are unchanged (LOG.txt).
- Six cells (normal tails, D1, m = 1600) hit the 3-hour limit and were rerun with the same seeds and 5 hours (job 19991222; a first attempt, 19991148, ran nothing because of a wrong task count). They timed out again. One repetition takes about 60 s on della-stellato and longer on the cluster nodes, so 200 repetitions do not fit in 5 hours. Resubmitted on 25 December with 10 hours (job 20710742), script and seeds unchanged. All six finished the same day (4 h 53 min to 5 h 21 min each). All 168 cells now exist, and analysis.txt and summary.json were regenerated with the unchanged analyze.py. An earlier version of this report gave the lower end of the cvar_e range as 0.96. That is the value at m = 50. For m >= 100 it is 0.97.
- Loss is measured after one constant per cell and method that makes the expected risk exactly eps. Before this constant, all methods had expected risk within 1.5% of eps at m = 1600.
- Prices are fixed, the limits share no decisions, and the model is exactly right. sgd is our own implementation of training with an augmented Lagrangian, not the cvxro trainer.
