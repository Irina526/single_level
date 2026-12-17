# Real data: does W x KL(price share || risk share) predict real gains?

17 December 2026. Model, cases and criteria were fixed in [PREREGISTRATION.md](PREREGISTRATION.md) before any gain was computed (hashes in LOG.txt, deviations in DEVIATIONS.md).

## 1. Verdict

**The preregistered test failed.** Across all 20 cases the formula does not rank the gains.

| Criterion | Needed | 10% violation | 5% violation | |
|---|---|---|---|---|
| C1: rank correlation, predicted and realized | 0.7 | 0.14 | 0.16 | **failed** |
| C2: sign of the net gain right | 80% | 85% (17 of 20) | 85% (17 of 20) | met |
| C3: size within a factor 2, where at least 1% is predicted | two thirds | 10 of 15 | 8 of 15 | **failed** at 5% |
| Sample-size rule within a factor 2 | half | 2 of 15 | not run | **failed** |
| Stop rule: median gain below 1% of the objective | | 6.1% | 5.6% | **not triggered** |

**Why.** Three cases break it: the nested reserve regions of New York. There the formula promises 9 to 19%, and the split it recommends costs 6 to 33% *more* than one size. These limits share decisions and fail together, which the theory itself names as its weak points (Theorem 8; Section 6 of theory_general.md).

**What works.** In the 16 cases with one limit per zone the formula gets all 16 signs right at both levels, with rank correlation 0.84 and 0.78. I made this split after seeing the results, so it is a hypothesis, not a confirmed finding.

**Most of the gain does not come from prices.** A split that pretends all zones cost the same reaches 83 to 106% of the gain (exploratory; the 11 zonal cases with a predicted gain, without N2, which gained nothing). Zones differ in size, and a megawatt costs about the same everywhere, so large zones should get fewer standard deviations.

## 2. Setup

**Problem.** A day ahead, the operator buys upward reserve in each zone to cover the error of the official forecast. One linear program per hour, with the errors alone on the right-hand side.
- *One limit per zone:* 11 zones in New York, 6 in Italy, 4 in Sweden, 4 in Germany.
- *Nested:* five New York regions, each of which must be covered from inside (state > East > Southeast > New York City, Long Island).

**Why realistic.** European rules require reserves that cover each block's imbalances 99% of the time, based on historical records ([Baltic explanatory note](https://ast.lv/sites/default/files/editor/Baltic%20LFC%20block_FRR_dimensioning_explanatory_note.pdf)). NYISO has locational requirements for East, Southeast, New York City and Long Island ([NYISO](https://www.nyiso.com/documents/20142/3694424/Locational-Reserves-Requirements.pdf); I read search excerpts of both, not the full documents).

**What is stylized.** Reserve covers forecast errors only, not outages. Exchange between zones is fixed ahead, and the nested regions get no import room. The operator takes prices as given, except in the "steep" cases. German costs are uniform by assumption. Italian and Swedish costs are energy prices, not reserve prices. The targets of 10% and 5% are looser than the European 1%, which was not tested.

**Comparison.** All gains are in % of one size's cost of protection, at exactly the same joint violation on the test data. Intervals: 1,000 resamples of test weeks.

## 3. Predicted against realized

Predictions use training data only. "Net" subtracts the sample-size penalty. "Trained" is a direct search on training data, which is the better yardstick for what is attainable.

| Case | Predicted 10% | Net | **Realized** (95% interval) | Trained | Predicted 5% | Net | **Realized** (95% interval) | Trained |
|---|---|---|---|---|---|---|---|---|
| N1 New York, summer afternoons | 10.2 | 7.3 | **12.7** (9.8, 17.1) | 13.0 | 7.1 | 2.9 | **11.9** (6.4, 14.3) | 10.8 |
| N2 winter days | 3.0 | 1.0 | **-0.2** (-3.0, 4.6) | 0.6 | 1.9 | -1.5 | **-0.5** (-4.5, 5.2) | -0.2 |
| N3 all hours | 6.8 | 6.1 | **7.0** (4.7, 9.3) | 6.4 | 5.6 | 4.5 | **5.9** (3.9, 8.2) | 5.2 |
| N4 with exchange, steep supply | 8.2 | 7.3 | **7.9** (4.7, 11.6) | 7.9 | 7.1 | 5.6 | **7.2** (4.2, 10.3) | 7.0 |
| N5 energy prices | 7.6 | 7.0 | **4.0** (1.6, 6.2) | 3.8 | 6.2 | 5.1 | **3.7** (1.5, 5.9) | 3.4 |
| N6 control | 0.3 | -0.3 | **-0.4** (-0.8, 0.2) | -0.4 | 0.4 | -0.7 | **-0.4** (-1.3, 0.5) | -0.1 |
| N7 five similar zones | 0.7 | 0.4 | **0.7** (-0.3, 1.6) | 1.0 | 0.4 | 0.0 | **0.8** (-0.1, 1.7) | 1.5 |
| **N8 nested, summer** | 13.3 | 12.1 | **-14.6** (-23.2, -6.3) | 0.5 | 8.8 | 7.1 | **-8.3** (-14.9, -3.0) | 0.8 |
| **N9 nested, all hours** | 12.7 | 12.3 | **-32.7** (-41.3, -23.9) | -0.3 | 8.6 | 8.2 | **-27.4** (-36.6, -19.1) | -0.1 |
| **N10 nested, energy prices** | 19.1 | 18.8 | **-7.6** (-12.8, -3.0) | 8.6 | 15.3 | 14.9 | **-5.7** (-10.9, -0.8) | 6.6 |
| N11 nested, control | 0.1 | -0.2 | **-0.5** (-0.7, 0.1) | -0.4 | 0.0 | -0.4 | **-0.2** (-0.5, 0.3) | -0.2 |
| G1 Germany, 9-16h | 2.6 | 2.1 | **6.7** (4.5, 9.4) | 6.6 | 1.8 | 1.1 | **7.2** (4.4, 10.5) | 7.0 |
| G2 Germany, 18-5h | 3.9 | 3.5 | **4.0** (2.0, 6.4) | 4.3 | 3.6 | 3.0 | **2.7** (0.7, 5.0) | 3.4 |
| G3 exchange, steep | 4.9 | 4.5 | **7.2** (4.5, 9.5) | 7.2 | 4.8 | 4.1 | **5.8** (3.2, 9.0) | 5.7 |
| G4 control | 0.1 | -0.3 | **0.1** (-0.4, 0.6) | -0.2 | 0.2 | -0.4 | **0.1** (-0.4, 0.9) | -0.1 |
| I1 Italy | 6.6 | 6.1 | **8.9** (6.2, 11.7) | 7.8 | 6.6 | 5.8 | **12.5** (6.6, 17.1) | 11.1 |
| I2 exchange, steep | 8.9 | 8.2 | **11.5** (7.9, 15.1) | 10.6 | 9.1 | 8.0 | **16.2** (7.9, 22.3) | 10.6 |
| I3 control | 0.6 | 0.0 | **-1.5** (-3.2, 0.0) | 0.1 | 0.4 | -0.5 | **-2.0** (-3.9, -0.9) | -2.4 |
| S1 Sweden | 3.8 | 3.5 | **5.8** (4.0, 7.6) | 5.2 | 2.7 | 2.1 | **5.7** (4.1, 7.0) | 3.7 |
| S2 exchange, steep | 5.1 | 4.6 | **7.4** (5.0, 9.7) | 7.0 | 3.7 | 2.9 | **7.5** (5.4, 9.3) | 5.5 |

- N2 at 10% counts as right by a hair: its net prediction is 0.997% against the limit of 1%, and its interval covers both answers.
- Keeping the few days dropped as reporting errors changes little: rank correlation 0.15 and 0.26, signs 85% and 80%, size 10 and 11 of 15. C1 still fails.
- The cases come from four systems and overlap, so 20 cases are far fewer than 20 independent tests.

## 4. Why the nested cases fail (exploratory)

- **Cheap inner regions swallow the budget.** In N9 the shadow price of the inner regions is almost zero, so the split protects them with 2.3 to 5.2 standard deviations instead of 1.3. They then need more reserve than the whole state, and reserve is bought where it is expensive. A correction for small price moves (F2) does not see this: it still predicts 11.5%.
- **The limits fail together.** At the 10% target the joint violation is only 40 to 57% of the summed single risks, against 71 to 92% in the zonal cases (58% in N2). With the true LP cost but summed risks, the predicted gain in N9 is still 10%, and the realized gain of that split is -5%.
- **Little was there to gain in N8 and N9.** A direct search finds between -0.3 and 0.8% on test. With New York's own reserve prices and regions, one size is enough. N10 is different: 6.6 to 8.6% was attainable, and the price split missed it.

**A cheap test sees this coming.** Apply the split to the training data and compare its cost with one size at equal joint violation. This preregistered secondary predictor (F3) has rank correlation 0.91 and 0.89 over all 20 cases and gets 18 of 20 signs. It predicted the losses of N8 and N9 closely (-13 and -31% against -15 and -33%) and overstated that of N10.

## 5. Why the size is off in the zonal cases (exploratory)

**Drift, not the formula.** Computed on the test data, the formula ranks the gains with correlation 0.97 and 0.94, and the realized gain is about 0.8 of it (the 12 zonal cases with a predicted gain). The training prediction was too low because risk shares moved. In Sardinia the error spread grew by half, so its share of violations went from 17 to 48%. A split was worth more than the old data said.

## 6. Other results

- **Every context at the target** (four day blocks x two half-years): the gain stays, median 6.1% and 5.6% of the objective. The stop rule does not apply.
- **In money:** 1,200 $/h in N3. That is 6% of the modeled reserve cost, but 0.1% of the energy value of 1.2 million $/h.
- **Prices first beats counting.** In the zonal cases the split from prices is about as good as the direct search, often better. Solving the training problem to proven optimality with Gurobi (up to 4,000 hours, 5% target, ten cases) does not change this: the price split is better on test in six, equal in one, worse in three. The theory predicts this order.
- **Hourly splits** (Theorem 4). With the same risk in every hour the gain is close to the static split in the zonal cases, as predicted (the nested cases lose even more, up to 66%). With an average target the gain is larger than the formula in New York (27% against 18% in N3), but violations move into expensive hours: 32% in the dearest tenth, 5% in the cheaper half. Calibrated on earlier years it also missed its target in New York, with 15.5% violations instead of 10%, because prices rose.
- **Calibration alone is noisy.** With sizes set on the calibration years, test violations range from 8 to 18% at the 10% target for one size. Hence the matched comparison.

## 7. How much data

**The rule failed: 2 of 15 cases within a factor 2.** Observed is the number of training weeks at which the price split starts to win.

| | N1 | N3 | N4 | N5 | N7 | G1 | G2 | G3 | I1 | I2 | S1 | S2 | N2, N8, N9 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Predicted, violations corrected for clustering | 9.5 | 10.6 | 11.9 | 9.4 | 52 | 20 | 10.5 | 8.8 | 5.9 | 6.0 | 7.5 | 7.4 | 28, 2.8, 2.7 |
| Predicted, raw count | 1.6 | 0.9 | 1.0 | 0.8 | 3.8 | 2.8 | 1.2 | 0.6 | 0.6 | 0.6 | 0.7 | 0.7 | 2.6, 0.4, 0.2 |
| Observed | under 2 | 3.1 | 3.9 | 5.7 | 31 | 2.4 | 3.1 | 2.5 | under 2 | under 2 | 2.0 | under 2 | never |

Hourly violations come in clusters, so the raw count is too optimistic. My correction (weekly clusters, factor 5 to 15) is too strong: bad weeks hit all zones at once, and that part cancels in calibration. The learning cost seen in the data fits a factor of roughly 2 to 6 (exploratory). Test gains larger than predicted also move the threshold down.

## 8. Data

| Source | Use | Provenance and defects |
|---|---|---|
| NYISO public archive, 2016 to 2026 | used | Zonal forecast files carry time stamps of about 07:30 on the day before (checked on all files). Actual = hourly integrated load. Persistent bias in some zones, e.g. Mohawk Valley, +43 to +156 MW by year; removed by the fitted mean |
| SMARD, German regulator, 2019 to 2026 | used | Official day-ahead forecast of load minus wind minus solar. Bias changes by year, e.g. 50Hertz +1,737 MW in 2021 and -395 MW in 2023 |
| Open Power System Data (ENTSO-E), 2015 to 2020 | used: Italy, Sweden | Load only. Covers the first Covid months. Norway not used: the bias of its zones jumps in 2018 and 2019 |
| desal CAISO data | not used | Real pairs of wind and solar, but only three hubs; the load forecasts were downloaded without actuals |
| RTS-GMLC (rts_p1, rts_p4) | not used | Test system with one modeled year and three load regions; forecasts partly synthetic according to the task description, not checked here |
| NREL wind errors, wind_load_data | not used | Four modeled sites. Earlier work here found mid-lead forecasts to be blends of forecast and outcome. The load file holds normalized values for August 2018 and no forecast |

## 9. What holds

| Claim | Status |
|---|---|
| The formula predicts which real cases gain | **REFUTED** for nested limits. For one limit per zone: supported, but this subset was chosen afterwards |
| Its size is right | **Partly:** within a factor 2 in 10 (10%) and 8 (5%) of 15 cases |
| KL > parameters / (2 x violations) gives the data threshold | **REFUTED** in this form on clustered data |
| Uneven protection can gain more than 1% on real data | **VERIFIED:** the interval lies entirely above 1% in 11 of 20 cases at 10% and in 10 of 20 at 5% |
| Real price differences drive the gain | **REFUTED** here: zone size does |
| The LP solutions are correct | **VERIFIED** against HiGHS on 750 random synthetic hours, no mismatch |

**Advice for the paper.** State the formula for limits that do not share decisions or fail together. For the rest, simulate the split on the training data first. Compare with a split that only knows zone sizes, because a reviewer will.

**Open.** A fresh test of the zonal result on systems not used here. The 1% target. Nested regions with import room.

## 10. Files

code/: build_panels.py, fetch_*.sh (data), lib.py (model, formula, splits), cases.py, predict.py, evaluate.py, samples.py, samples_an.py, analyze.py; exploratory: explore.py, extras.py, samples_expl.py, gurobi_cc.py.
out/: predictions.csv (frozen before testing), results.csv, analysis.txt (all tables), analysis_keep.txt (no dropped days), samples_summary.csv, explore/, slurm/rd_grb*.out (Gurobi).
