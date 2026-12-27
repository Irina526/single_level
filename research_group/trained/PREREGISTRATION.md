# Trained sets against the theory: design and predictions, fixed before any result

17 December 2026. Step 3 of ../../when_decision_focus_helps.md. Written by an AI agent. Only a mechanical smoke test with other seeds may run before the hashes in LOG.txt are taken.

**Questions.** (1) From which KL on does a set that is trained on cost beat one calibrated size, compared with A = d / (2 m)? (2) How far is its worst loss over all KL tested from the best possible worst loss?

## Problem

Separate packing: maximize sum v_l z_l subject to z_l + sigma_l xi_l <= b_l, l = 1..10. So prices are fixed, and a rule is a vector of protections s_l(x) with cost E sum_l g_l(x) s_l(x), g = price x spread.
- Errors independent, standardized: exponential (Exp(1) - 1) or normal. The statistical model is exactly right: all limits have the same error law, so one size has equal risks.
- Prices g_l(x) = exp( t (a_l + b_l x) ), normalized. x uniform on [-1,1]. a, b drawn once. t is set so that KL(price share || risk share) of one size has the value asked for.
- Design D0: no context, d = 9. Design D1: one context feature, every limit has its own intercept and slope, d = 19.
- Target: expected number of violations eps = 5%, on average over contexts.
- m = n eps = 25, 50, 100, 200, 400, 800, 1600 violations in the data. KL / A = 0, 1/4, 1/2, 1, 2, 4.

## Methods

Each method gives a shape. A common shift is then calibrated on the same data so that m violations are counted.

| Name | What it is |
|---|---|
| one | one size |
| full | split from prices: price-weighted quantile regression at level eps |
| full_e | the same at level e x eps (e = 2.718): counts e times as many errors |
| js | full, shrunk toward one size (positive-part James-Stein) |
| blind | fitted without the cost: every limit and context gets the same risk |
| cvar | **trained:** minimizes the average cost of its own decisions subject to CVaR_eta of the worst violation <= 0, eta = eps, solved exactly |
| cvar_e | the same with eta = e x eps. This is the level at which the trained set itself has about eps violations |
| cvar_raw | as cvar_e, but constraints in raw units with unequal spreads sigma_l |
| sgd | **trained as in practice:** as cvar_e, but with Adam, minibatches, an augmented Lagrangian, start at one size, 70% of the data for training, the best iterate chosen on the other 30%. 3,000 steps, batches of 256, step size 0.01, times 0.3 after every quarter |
| smooth | trained with smoothed counted violations (logistic, width 0.25) in place of CVaR |

**Comparison.** Exact expected cost under the true law, after one constant per cell and method that makes the expected risk exactly eps. Loss = cost minus the cost of the best rule, divided by W. This is the comparison used in theorem.md, Section 8.

## Why a prediction is possible

A common shift of all s_l and of the CVaR threshold alpha changes cost and constraint by the same amount. So the CVaR problem is equivalent to

    minimize over shapes s:  average of sum_l g_l s_l  +  (1 / eta) x average of ( max_l (xi_l - s_l) )_+ .

With a sum in place of the maximum this is the price-weighted quantile regression at level eta, the full split of the theory. Two limits rarely fail together, so the maximum changes little. **So training with CVaR at level eta should behave like the full split that counts n eta errors.** One size has loss KL + 1/(2m).

## Predictions and criteria

| # | Prediction | Passed if |
|---|---|---|
| P1 | Exponential tails: loss of cvar is (1 + d)/(2m), of cvar_e it is (1 + d/e)/(2m) | Median ratio measured / predicted over the cells with m >= 100 is between 0.85 and 1.15, for each of the two and each design |
| P2 | Exponential tails: cvar beats one size from KL = A on, cvar_e from A/e on | The crossing, interpolated in KL, is within a factor 1.5 of this, for every m >= 100 in both designs (10 cases for each method) |
| P3 | Exponential tails: the worst loss over the six KL values of cvar_e is close to the best possible worst loss, [1 + r_d]/(2 e m) with r_d replaced by its upper limit dK/(d + K), K = 2 e m KL_max | Ratio at most 1.5 for every m >= 100 |
| P4 | The practical version sgd beats one size from at most 2A on | True for every m >= 100, exponential tails, both designs |
| P5 | Normal tails: the crossings of cvar and cvar_e are within a factor 2 of the same values | Every m >= 100, both designs |

No prediction: cvar_raw, smooth, blind, and everything at m = 25 and 50.

**Smoke test** (job 19980133, seed 999, 20 repetitions per cell, seven cells). It led to three changes before the freeze: a wrong weight in cvar_raw was corrected (a common shift is common in raw units there), sgd got a decaying step size, and the number of steps went from 2,000 to 3,000. The losses of cvar and cvar_e were visible in it and were near P1. P1 to P5 were written before and are unchanged.

All results are reported, whatever they are. Deviations go into REPORT.md.
