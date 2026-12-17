# Preregistration: confirmatory test of the gain formula with one limit per zone

17 December 2026. Written before any risk share, KL value, predicted gain or realized gain was computed on these data. Hash and time are in LOG.txt. Not changed afterwards. Deviations go to DEVIATIONS.md.

**Question.** In realdata/ the formula F1 = W x KL(price share || risk share) failed overall, but looked right in the 16 cases with one limit per zone (found afterwards). Does that hold on systems not used there?

**Seen so far.** Reports of the first study. For the new data only code/audit.py and mean prices by hour block: mean, spread and bias of forecast errors by year (test years included), mean prices. Synthetic tests of the code. I chose the cases from these tables, using zone sizes and mean prices, without computing shares or KL.

## 1. Data (public, no login; none of it used in realdata/)

| System | Uncertain quantity | Forecast | Cost per MW | Train | Test |
|---|---|---|---|---|---|
| NEM, Australia, 5 regions (AEMO archive) | demand minus available wind and solar | pre-dispatch run made about 12:31 on the day before (file time stamps), for 04:00 to 04:00 | regional energy price; regional reserve prices (raise regulation, raise 6 seconds) | 2022-01 to 2024-08 | 2024-09 to 2026-11 |
| MISO, 6 zones | load | report published on the day before; holds no outcome for the forecast day (checked in every file) | day-ahead price of the zone's hub; LRZ3_5: zones MEC and AMMO | 2023-02 to 2025-02-27 | 2025-11-10 to 2026-12-14 |
| Brazil, 4 subsystems (ONS) | load | programmed load of the daily schedule | marginal cost by subsystem | 2023-06 to 2025-03 | 2025-04 to 2026-12-14 |
| Belgium (Elia): 11 solar areas; 3 areas with wind plus solar (offshore, Flanders, Wallonia) | shortfall of production | forecast of 11:00 on the day before | uniform (one price zone) | 2021 to 2023 | 2024-01 to 2026-10-24 |
| Ten European countries (energy-charts, ENTSO-E data) | load | day-ahead forecast | day-ahead energy price | 2021 to 2023 | 2024-01 to 2026-11 |
| California, 3 utility areas (OASIS) | load | day-ahead forecast | day-ahead price of the area | 2023-10-10 to 2025-06 | 2025-07 to 2026-12-14 |
| Western US, 16 balancing areas (OASIS) | load | day-ahead forecast | 15-minute price of the area | as California | as California |
| Denmark, 2 zones (Energinet) | shortfall of onshore wind | day-ahead forecast | day-ahead energy price; price of upward reserve capacity (mFRR) | 2023-07 to 2025-03 | 2025-04 to 2026-12-06 |

**Are the forecasts ex ante?** Error spread grows with lead time in NEM (run 12:31 on the same day against the day before), MISO (six leads), Belgium (latest, day ahead, week ahead), California and the West (one against two days ahead), Denmark (day ahead 284 and 56 MW, intraday 227 and 46, one hour ahead 204 and 40). For Brazil and Europe no other lead time is available: only plausibility (spread 1.5 to 6% of load, errors of neighbouring hours correlated at 0.88 to 0.97, no exact zeros beyond 0.2%).

**Left out because of defects seen in the audit:**
- Switzerland: error spread 0.6% in 2022, against 7 to 16% in the other years, so that forecast is not ex ante. Hungary: the bias changes sign from April to September 2025.
- MISO from 2025-02-28 to 2025-10-06: LRZ1 actuals jump 1,500 MW above, later below the forecast. Brazil before June 2023: the definition of load changed on 29 April 2023.
- California, 6-17h: actual load seems to include battery charging, which the forecast does not (the bias at noon grows from 1.7 to 5.3 GW). Valley Electric: actual load doubles in late July and August 2024.
- Denmark: the offshore forecast and the offshore actual cover different wind parks, so only onshore wind is used, from July 2023, when the bias becomes stable. aFRR prices are complete only from October 2024, too late for training.

## 2. Model, statistical set, methods

As in realdata/PREREGISTRATION.md, Sections 2, 4 and 5, for one limit per zone only: min sum cost_i(r_i) with r_i + e_i >= error_i in every zone, r >= 0. No exchange (e = 0) and constant cost, or "exchange, steep": |e_i| <= 0.5 average spreads, sum e <= 0, reserve in blocks of 0.5 spreads, each 25% of the base price dearer. Negative prices become 0.01. Days with missing data are dropped, and days on which a zone's error is more than 8 training standard deviations from its mean (count reported, headline repeated without this rule).

My own code (code/lib.py). Choices where the first text leaves room: beyond the fifth largest error the tail is exponential with the hazard lambda_l of Section 4. Without exchange a zone fails if its error exceeds max(m + s sigma, 0) by more than 1e-5 MW. With exchange it fails if the error exceeds the guaranteed level m + s sigma. The 28-day means are taken per hour of the day, need 14 known days, and end at day D-2.

Methods, each a protection vector learned on training data plus one common shift:
1. **One size.** 2. **Price split**: risk share = price share q. 3. **Size split (prices ignored)**: the same with every price set to 1, so the risk share is proportional to zone spread / lambda. Also reported: exactly proportional to zone spread. 4. **Halfway**: the mean of one size and the price split.

**Matched comparison (primary and only one):** the shift makes the share of test hours in which any zone fails equal to the target, the same way for every method. There is no calibration year. Targets 10% and 5%. 1% is reported for cases with at least 10,000 test hours (100 hours with a violation), without pass or fail.

## 3. Cases: 28, and 3 controls

| Case | System, zones | Cost | Hours | |
|---|---|---|---|---|
| A1 | NEM, 5 | energy | all | |
| A2 | NEM, 5 | raise regulation | all | |
| A3 | NEM, 5 | raise 6 seconds | all | strong |
| A4 | NEM, 5 | energy | 16-20h | strong |
| A5 | NEM, 5 | energy | all | exchange, steep |
| A6 | NEM: NSW, QLD, VIC | energy | all | similar sizes |
| A7 | NEM, 5 | proportional to 1 / spread | all | control |
| M1 | MISO, 6 | energy | all | |
| M2 | MISO, 6 | energy | Jun-Aug, 12-19h | |
| M3 | MISO, 6 | energy | all | exchange, steep |
| M4 | MISO: LRZ1, LRZ3_5, LRZ6 | energy | all | similar sizes |
| B1 | Brazil, 4 | marginal cost | all | |
| B2 | Brazil, 4 | marginal cost | 8-11h | strong |
| B3 | Brazil, 4 | marginal cost | all | exchange, steep |
| E1 | Belgium, solar, 11 | uniform | 10-15h | |
| E2 | Belgium, wind plus solar, 3 | uniform | all | |
| E3 | Belgium, solar: Antwerp, East Flanders, West Flanders, Limburg | uniform | 10-15h | similar sizes |
| U1 | AT BE CZ ES FI FR NL PL PT RO | energy | all | |
| U2 | AT BE ES PL | energy | all | similar sizes |
| U3 | as U1 | energy | all | exchange, steep |
| U4 | AT BE ES FI PL | energy | 0-5h | strong |
| U5 | as U1 | proportional to 1 / spread | all | control |
| C1 | California, 3 | energy | 18-5h | |
| W1 | Western US, 16 | 15-minute energy | all | |
| W2 | Western US, 16 | 15-minute energy | 9-15h | strong |
| W3 | AZPS BPAT NEVP PACE SRP | 15-minute energy | 9-15h | strong, similar sizes |
| W4 | Western US, 16 | 15-minute energy | all | exchange, steep |
| W5 | Western US, 16 | proportional to 1 / spread | all | control |
| D1 | Denmark, 2 | energy | all | |
| D2 | Denmark, 2 | mFRR capacity | all | strong |
| D3 | Denmark, 2 | mFRR capacity | all | strong; exchange, steep |

"Strong": coefficient of variation over zones of the mean training price in the case's hours of at least 25%. The values, computed from prices alone: 31, 28, 33, 26, 33, 39, 54, 54% in the order above; all others are below 19%.

**Independent cases.** Cases of one system use the same errors. There are 8 systems, so at most 8 independent units, and fewer because California and the Western US share weather and Belgium is also in the European set. 28 is not the sample size. I therefore also report one value per system, leave-one-system-out results and bootstrap intervals.

## 4. Predictors, from training data only

As in the first study: rho, p_l (counted violations at rho), pi = p / sum p, y_l (change of the hourly optimum per MW), lambda_l (1 / mean excess above the level with risk 2 p_l), w_l = mean(y_l sigma_l) / lambda_l, W, q. All in % of the cost of protection [cost at rho minus cost at 0].
- **F1 = W KL(q || pi).** Net = W (KL - 2 A), A = (k - 1) / (2 N) x design effect. Design effect = sum over rows of the variance of weekly violation counts, divided by the sum of their means.
- **F3** = gain of the price split simulated on the training data at matched violation.
- **F_D = W KL(q || q of the size split)**: what knowing prices should add. F3_D: the same, simulated on training data.
- Also reported: F2 (Theorem 8(a), curvature from moves of 0.3), Net with a design effect for shares only (weekly chi-square of the counts given their weekly sum, over its degrees of freedom).

## 5. Criteria

R = matched test cost of one size minus that of the price split, in % of one size's cost of protection on test.

**Primary: the 28 cases without controls.** Same thresholds as the first study.
- **C1, which:** Spearman correlation of F1 and R at least 0.7.
- **C2, sign:** "Net at least 1%" agrees with "R at least 1%" in at least 80%. The share of "always gain" is reported next to it.
- **C3, how much:** R / F1 in [0.5, 2] for at least two thirds of the cases with F1 at least 1%.

The zonal claim is **confirmed only if all three hold at 10% and at 5%.** Secondary: the same with the 3 controls. No criterion will be replaced by another one afterwards.

**(a) F3 against F1.** The same three criteria with F3 (sign: F3 at least 1%). F3 is called better only if the 95% bootstrap interval of the difference of the rank correlations lies above 0 at both targets.

**(b) Do prices matter?** D = R of the price split minus R of the size split. "Knowing prices adds at least 1%" holds if the median of D over the cases with real zonal prices (all but E1 to E3 and the controls) is at least 1% at both targets. The same for the strong cases alone. Also: the number of cases whose interval lies above 1, above 0, below 1, and whether F_D predicts D (rank correlation, sign at 1%).

**(c) Halfway move with few data.** The statistical set stays fixed. Prices, hazards, split and one size are learned from w = 2, 4, 8 random training weeks (also 1, 16, 32, and all), 100 draws, scored on up to 8,000 evenly spaced test hours. With KL the full-data value and A proportional to 1 / w, theory gives: full move gains W (KL - A), halfway move W (3 KL - A) / 4. So halfway breaks even at a third of the data of the full move, and is better than the full move up to three times that amount.
- c1: at 2 weeks halfway beats the full move on average in at least two thirds of the 28 cases.
- c2: median of (break-even weeks of halfway / of full) in [1/6, 2/3], over cases where both lie between 1 and 32 weeks. With fewer than 4 such cases: not testable.
- c3: median of (weeks at which the full move overtakes halfway / break-even weeks of full) in [1.5, 6], same rule.

**Uncertainty.** Bootstrap over test weeks, 1,000 draws, all cases of a system together, shift and costs recomputed in every draw.

## 6. What I expect

Signs mostly right, partly because most cases should gain. C1 is uncertain: without controls the range of F1 is small. Belgium solar is the hardest test, since all areas fail together there, which the theory names as a weak point. Prices should add little where they are nearly equal, and more in A3, D2 and D3. M2 has only 14 test weeks and will be noisy.

## 7. Order of work

Hash this file. Run predict.py on training data, hash predictions.csv, splits.pkl and the code. Then evaluate.py, samples.py and analyze.py. Then, with the frozen code, the replication of cases N3, I1 (zonal) and N9, N10 (nested) from the stored panels of realdata/. Agreement there means: R within 1.5 points of the first study for the zonal cases, and for the nested cases the same sign and within a third.
