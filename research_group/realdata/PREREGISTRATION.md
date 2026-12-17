# Preregistration: does W x KL(price share || risk share) predict real gains?

Written 17 December 2026, about 03:05, before any KL, price share or gain was computed on real data. Not changed afterwards; deviations go to DEVIATIONS.md.
**Seen so far:** data audit only (yearly mean and sd of forecast errors, correlations, yearly mean prices, for all years including test years) and synthetic tests of the code (test_lib.py).

## 1. Data (all real forecast and realization pairs; public, no login)

| System | Uncertain quantity | Forecast | Prices | Train | Calibration | Test |
|---|---|---|---|---|---|---|
| NYISO, 11 load zones | hourly load | NYISO zonal forecast posted about 07:30 on the day before | real day-ahead zonal 10-minute spinning reserve price; real day-ahead zonal energy price | 2019-07 to 2023-06 | 2023-07 to 2024-12 | 2025-01 to 2026-11 |
| Germany, 4 control zones (SMARD) | residual load = load - wind - solar | official day-ahead forecast | none by zone, uniform price assumed | 2019 to 2022 | 2023, 2024 | 2025-01 to 2026-11 |
| Italy, 6 bidding zones (OPSD / ENTSO-E) | hourly load | day-ahead forecast of the operator | real day-ahead zonal energy price | 2015 to 2017 | 2018 | 2019-01 to 2020-09 |
| Sweden, 4 bidding zones (OPSD / ENTSO-E) | hourly load | as Italy | as Italy | 2015 to 2017 | 2018 | 2019-01 to 2020-09 |

Splits are contiguous in time. Days of a clock change and incomplete days are dropped. A day is also dropped if a zone's error exceeds 8 training standard deviations (taken as a reporting error); the number is reported, and the headline is repeated without this rule.

## 2. Model (LP per hour, uncertainty alone on the right-hand side)

The operator buys upward reserve r (MW) a day ahead. Up-reserve must cover the forecast error.

*Zonal:* min sum_i price_i r_i, subject to r_i + e_i >= xi_i for every zone i (uncertain), sum_i e_i <= 0, |e_i| <= X_i (reserve exchange agreed ahead, certain), r >= 0.
*Nested (New York):* min sum_i price_i r_i, subject to sum_{i in R} r_i >= xi_R for R = whole state, East, Southeast, New York City, Long Island. xi_R is the error of the region. r >= 0.

Why realistic: European operators must size reserves per control block so that they cover its imbalances a given share of the time, with limited sharing between blocks; NYISO has exactly these five nested reserve regions, and its zonal reserve prices are sums of their shadow prices.
Stylized: reserve covers forecast errors only, not outages; exchange is fixed ahead; the five regions get no import headroom (the situation when the interfaces are full); the operator is a price taker, except in the "steep" cases; with energy prices, one MW of protection is assumed to cost a fixed fraction of the zonal energy price.
*Steep* supply: reserve in blocks of 0.5 average spreads, each block 25% of the base price dearer than the one before. *Exchange:* X_i = 0.5 average spreads.

## 3. Cases (20)

| Case | Rows | Cost | Hours | Other |
|---|---|---|---|---|
| N1 | zonal 11 | spin price | Jun-Aug, 12-19h | |
| N2 | zonal 11 | spin price | Dec-Feb, 6-21h | |
| N3 | zonal 11 | spin price | all | |
| N4 | zonal 11 | spin price | all | exchange, steep |
| N5 | zonal 11 | energy price | all | |
| N6 | zonal 11 | constant, proportional to 1 / spread | all | control: prices x spreads equal |
| N7 | the 5 western zones | spin price (same in all five) | all | zones of similar size, little expected |
| N8 | nested 5 | spin price | Jun-Aug, 12-19h | |
| N9 | nested 5 | spin price | all | |
| N10 | nested 5 | energy price (cheapest zone of each price area) | all | |
| N11 | nested 5 | constant, chosen so that shadow price x spread is equal on all five rows | all | control |
| G1 | zonal 4 | uniform | 9-16h | sun |
| G2 | zonal 4 | uniform | 18-5h | no sun |
| G3 | zonal 4 | uniform | all | exchange, steep |
| G4 | zonal 4 | proportional to 1 / spread | all | control |
| I1 | zonal 6 | energy price | all | |
| I2 | zonal 6 | energy price | all | exchange, steep |
| I3 | zonal 6 | proportional to 1 / spread | all | control |
| S1 | zonal 4 | energy price | all | |
| S2 | zonal 4 | energy price | all | exchange, steep |

Each case is run at 10% and 5% joint violation (share of hours in which any row fails by more than 1e-5 MW). Negative prices are set to 0.01.

## 4. Statistical set (same for all methods)

Per zone, on training hours of the case: mean error = least squares on constant, two daily harmonics, weekend, forecast level, the zone's mean error at this hour over the last 28 known days, and the last known error at this hour. Known means up to day D-2. Spread = least squares of the absolute residual on the same calendar terms, forecast level and the mean absolute error (around the 28-day mean) over the last 28 known days, floored at 25% of its mean, then scaled so that the standardized training error has variance 1. Regions: variance from these spreads and the training correlation matrix (the ellipsoid's margin).

## 5. Methods (every method is one protection vector plus one common shift t in standard deviations)

1. **One size** s = (rho, ..., rho).
2. **Price split** (static): risk share = price share q; s_l = T_l^{-1}(P q_l) with T_l from training order statistics (exponential beyond the 5th largest error); P gives the target on training.
3. Equal risk: as 2 with q = 1/L. 4. Mix of 1 and 2 (Theorem 6(b)), if at least 4 priced rows.
5. Hourly price split: p_l(t) proportional to y_l(t) sigma_l(t) / lambda_l, (a) same total risk every hour, (b) total risk proportional to W(t). Risks clipped to [0.05%, 40%].
6. Direct search on training: lowest training cost with counted joint violations at the target (pattern search, up to 8,000 evenly spaced hours). 7. The same search on the test set itself: upper reference, optimistic.

*Calibrated comparison:* t from the calibration set, then cost and violation on test. *Matched comparison (primary):* t chosen so that the test violation is exactly the target, the same way for every method.

## 6. Predictors, from training data only

At the one-size decision calibrated on training: p_l = counted violations of row l, pi_l = p_l / sum p, y_l = dual (change of the hourly optimum), lambda_l = exponential hazard fitted to the errors above the level with risk 2 p_l, w_l = mean(y_l sigma_l) / lambda_l, W = sum w, q = w / W, KL = sum q log(q / pi).
- **F1 (the formula, primary): W KL, in % of the cost of protection** [cost at rho minus cost at 0].
- Net: W (KL - 2 A_eff), A_eff = (k - 1) / (2 N) x design effect; k = rows with a price, N = violations summed over rows, design effect from weekly blocks. Also reported with raw N.
- Secondary: F2 = Theorem 8(a) with moving prices; F3 = gain of the price split simulated on the training set; F4 (naive) = coefficient of variation of mean price x spread over rows.

## 7. Criteria (fixed now)

Realized gain R = matched-comparison cost of one size minus price split, in % of one size's cost of protection on test. **No gain = below 1%.**
- **C1, which:** Spearman correlation of F1 and R over the 20 cases at least 0.7, at 10% and at 5%. Also reported without the controls.
- **C2, sign:** "gain" is predicted if Net is at least 1%, and realized if R is at least 1%. Right in at least 80% of the cases, at both levels.
- **C3, how much:** among cases with F1 at least 1%, R / F1 lies in [0.5, 2] for at least two thirds, at both levels.
The formula passes only if C1, C2 and C3 all hold. The cases share data, so they are not independent; confidence intervals come from a bootstrap over test weeks (1,000 draws, all cases of a system together).

**Stop rule.** Contexts = four 6-hour blocks x two half-years. Fit t per context so that every context is at the target on test. If the median gain of the price split over the cases that are not controls is under 1% of the model's objective, the message is "one size is enough".

**Contexts (Theorem 4).** For methods 5a and 5b compare the gain with W KL_within and W (KL_within + KL_between), computed with pi from the one-size set. Reported, no threshold.

**Sample size.** At 10%: draw w = 2, 4, 8, 16, 32, 64 training weeks at random (60 draws, the statistical set stays fixed), learn the split from them, take the mean R. The observed threshold is the w where the mean gain turns positive (interpolated in log w). Predicted: the w at which violations / design effect = (k - 1) / (2 (KL - A_eff)). The rule works if, among cases whose predicted threshold is between 2 and 64 weeks, at least half are within a factor 2, and if cases predicted below 2 weeks gain at 2 weeks in at least 80%.
