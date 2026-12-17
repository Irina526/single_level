*The agent could not write this file itself, so it was saved from its full text, with the wording unchanged. The summary it delivered at the end follows below. Written by an AI agent. No person has checked it.*

# Confirmatory test: does W x KL(price share || risk share) predict the gain with one limit per zone?

17 December 2026. Model, cases and criteria were fixed in PREREGISTRATION.md before any share, KL value or gain was computed. Predictions were frozen before the test data were scored. Hashes and times are in LOG.txt, deviations in DEVIATIONS.md.

## 1. Verdict

**The zonal claim is not confirmed.** It needed all three criteria at both targets. It met two of six.

| Criterion, 28 cases without controls | Needed | 10% violation | 5% violation |
|---|---|---|---|
| C1: rank correlation of F1 and realized gain (95% interval) | 0.7 | 0.66 (0.52 to 0.73) **failed** | 0.77 (0.58 to 0.80) met |
| C2: sign of the net gain right | 80% | 22 of 28 = 79% **failed** | 20 of 28 = 71% **failed** |
| C3: size within a factor 2, where F1 is at least 1% | two thirds | 14 of 22 = 64% **failed** | 15 of 21 = 71% met |
| *For comparison: always predicting a gain* | | *16 of 28 = 57%* | *18 of 28 = 64%* |

Two of the failures are narrow: one more correct sign, or one more case of the right size, would have met C2 or C3 at 10%. The sign at 5% misses by three cases. The perfect signs of the first study (16 of 16) did not repeat.

**What holds.** The formula carries information. Cases with a larger F1 gained more, in every leave-one-system-out check (0.61 to 0.79 at 10%, 0.72 to 0.86 at 5%).

**What does not.** It cannot be trusted case by case. In Australia it predicted gains in four of six cases at 10%, and none came. Shares learned on 2022 to 2024 were wrong for 2024 to 2026.

**Three further answers.**
- (a) The gain simulated on training data (F3) is clearly worse than F1. Its good showing in the first study did not repeat.
- (b) Knowing prices adds nothing in the typical case (median 0.3 and 0.1 points). Where prices differ strongly it adds 1.9 and 1.6 points at the median, but with losses as large as 9 points.
- (c) The halfway move behaves as the theory says: it breaks even at about a third of the data. This is the one part that is confirmed.

## 2. How many independent cases

There are 28 cases, but only 8 systems, and cases of one system share the same errors. California and the Western US also share weather. So the sample holds **at most 8 independent units, probably 6 or 7**. With one value per system the rank correlation is 0.60 and 0.62 (n = 8), which is not distinguishable from zero at the usual 5% level. The bootstrap intervals above cover test-week noise only, not the choice of systems.

## 3. Predicted against realized

In % of one size's cost of protection, at exactly the same joint violation on test. "Net" subtracts the sample-size penalty and gives the predicted sign (at least 1%). "No prices" is the realized gain of the split that ignores prices.

| Case | F1 10% | Net | **Realized** (95%) | F3 | No prices | F1 5% | Net | **Realized** (95%) | F3 | No prices |
|---|---|---|---|---|---|---|---|---|---|---|
| A1 | 2.8 | 2.5 | **-0.5** (-1.1, 0.1) | 3.0 | -0.4 | 1.7 | 1.3 | **-0.8** (-1.4, 0.0) | 1.9 | -0.5 |
| A2 | 2.3 | 2.0 | **-1.0** (-1.8, -0.2) | 2.4 | -1.2 | 1.4 | 1.0 | **-0.7** (-1.6, 0.1) | 1.5 | -1.0 |
| A3 | 1.1 | 0.8 | **-4.3** (-8.1, -2.5) | 1.3 | -8.9 | 0.5 | 0.1 | **-2.6** (-4.1, -1.7) | 0.7 | -7.0 |
| A4 | 3.1 | 2.4 | **-1.4** (-2.6, 1.4) | 4.2 | -0.9 | 1.7 | 0.6 | **-0.4** (-2.3, 1.0) | 1.3 | 0.2 |
| A5 | 4.1 | 3.6 | **-0.7** (-1.6, 0.1) | 4.1 | -0.4 | 2.6 | 1.9 | **-1.1** (-2.2, -0.2) | 2.6 | -0.5 |
| A6 | 0.2 | 0.0 | **0.5** (0.3, 1.3) | 0.3 | 0.1 | 0.3 | 0.0 | **0.6** (0.0, 1.3) | 0.2 | 0.9 |
| A7 (control) | 0.0 | -0.3 | **0.1** (-0.2, 0.4) | -0.1 | -4.5 | 0.1 | -0.3 | **0.8** (0.3, 1.4) | -0.1 | -3.4 |
| M1 | 3.7 | 2.7 | **4.6** (2.0, 6.8) | -0.1 | 4.1 | 3.7 | 2.2 | **5.3** (1.7, 8.0) | 1.9 | 5.5 |
| M2 | 2.0 | -1.9 | **0.8** (-2.7, 5.3) | 2.3 | 0.3 | 1.8 | -5.5 | **3.3** (-1.0, 9.4) | 0.7 | 1.6 |
| M3 | 4.2 | 2.9 | **5.2** (1.8, 8.3) | -0.9 | 4.6 | 4.7 | 2.4 | **6.7** (1.6, 10.0) | 1.3 | 6.6 |
| M4 | 0.3 | -0.2 | **1.4** (0.1, 2.6) | 0.6 | 0.7 | 0.2 | -0.4 | **1.4** (0.3, 2.2) | -0.6 | 0.9 |
| B1 | 3.3 | 2.8 | **3.5** (1.8, 5.2) | 3.2 | 3.1 | 2.2 | 1.6 | **1.8** (0.2, 3.4) | 2.1 | 1.7 |
| B2 | 2.6 | 1.7 | **3.7** (1.1, 5.9) | 2.5 | 1.9 | 1.7 | 0.1 | **1.3** (-0.8, 3.7) | 2.3 | -0.1 |
| B3 | 4.6 | 4.0 | **4.8** (2.3, 7.2) | 4.3 | 4.2 | 3.3 | 2.3 | **2.4** (0.2, 4.9) | 3.1 | 2.4 |
| E1 | 7.9 | 7.4 | **4.5** (2.3, 6.9) | -1.5 | 4.5 | 6.9 | 6.0 | **4.9** (2.2, 7.7) | 1.6 | 4.9 |
| E2 | 1.7 | 1.6 | **3.0** (1.6, 4.1) | 0.2 | 3.0 | 1.1 | 1.0 | **1.5** (0.5, 2.6) | 0.1 | 1.5 |
| E3 | 0.7 | 0.4 | **0.6** (-0.5, 2.7) | 0.4 | 0.6 | 0.8 | 0.3 | **1.0** (-0.4, 2.6) | 2.3 | 1.0 |
| U1 | 7.1 | 6.1 | **4.6** (2.9, 6.6) | 6.4 | 4.3 | 6.4 | 4.7 | **5.0** (3.0, 6.8) | 5.8 | 4.8 |
| U2 | 0.1 | -0.4 | **-0.4** (-0.9, 0.0) | 0.2 | -0.2 | 0.3 | -0.4 | **-0.4** (-1.4, 0.0) | -0.1 | -0.5 |
| U3 | 9.5 | 8.1 | **5.6** (3.1, 8.2) | 7.7 | 5.5 | 8.8 | 6.4 | **6.2** (3.6, 8.9) | 6.8 | 6.5 |
| U4 | 3.3 | 2.1 | **5.6** (3.3, 8.0) | 0.7 | 3.5 | 4.5 | 2.5 | **4.3** (1.7, 6.8) | 2.6 | 2.4 |
| U5 (control) | 1.0 | -0.1 | **-0.4** (-1.2, 0.3) | 0.4 | -4.1 | 1.0 | -0.8 | **0.1** (-0.8, 0.8) | 0.1 | -3.0 |
| C1 | 4.9 | 4.5 | **6.2** (4.0, 9.4) | 5.3 | 6.3 | 4.3 | 3.8 | **5.5** (2.8, 8.0) | 2.9 | 5.5 |
| W1 | 4.1 | 2.7 | **2.5** (0.7, 4.2) | 2.6 | 3.3 | 4.4 | 2.2 | **2.8** (0.9, 5.0) | 4.1 | 3.3 |
| W2 | 2.8 | 0.5 | **1.5** (-1.4, 3.6) | 2.9 | 3.5 | 3.3 | -0.7 | **1.8** (-1.1, 4.4) | 1.9 | 2.9 |
| W3 | 2.1 | 0.9 | **-7.5** (-10.6, -4.1) | 1.1 | 1.8 | 1.1 | -0.6 | **-4.4** (-6.5, -2.4) | 2.5 | 2.7 |
| W4 | 5.8 | 3.8 | **2.7** (0.3, 5.2) | 3.3 | 4.5 | 6.5 | 3.2 | **3.8** (0.7, 7.0) | 5.5 | 4.9 |
| W5 (control) | 0.8 | -0.7 | **0.5** (-0.3, 1.5) | 0.1 | -2.6 | 1.3 | -0.9 | **-0.6** (-1.4, 0.7) | 0.8 | -2.0 |
| D1 | 9.4 | 9.2 | **5.4** (2.2, 9.5) | 6.8 | 5.2 | 6.7 | 6.3 | **3.3** (-0.6, 5.9) | 5.7 | 3.1 |
| D2 | 0.0 | -0.2 | **0.1** (-0.3, 0.7) | 0.2 | -9.7 | 0.0 | -0.3 | **0.1** (-0.4, 0.4) | -0.2 | -7.2 |
| D3 | 0.2 | -0.2 | **0.6** (-0.5, 1.8) | 0.2 | -13.7 | 0.1 | -0.4 | **-0.2** (-0.9, 0.9) | -0.7 | -9.7 |

A: Australia (A4 afternoon, A2 and A3 reserve prices). M: MISO. B: Brazil. E: Belgium, solar and wind. U: ten European countries. C: California. W: Western US. D: Denmark, wind. Full definitions are in PREREGISTRATION.md, Section 3.

- **Wrong signs at 10%:** A1, A2, A4, A5 (gain predicted, none came), M4, W2 (gain missed). **At 5%:** A1, A5 (none came), M2, M4, B2, E2, E3, W2 (missed).
- **Real losses** (interval below 0): A2, A3, U2, W3 at 10%. A1, A3, A5, W3 at 5%. The formula had predicted no net gain in A3, U2 and W3.
- **Size errors go one way.** Whenever F1 was off by more than a factor 2, it was too high. The median of realized over predicted is 0.58 and 0.71.
- **In money:** the median gain is 1.8 and 1.5% of the whole objective.

**Secondary results.**

| Variant | Target | C1 | C2 | C3 |
|---|---|---|---|---|
| With the 3 controls (31 cases) | 10% | 0.63 failed | 25 of 31 met | 14 of 22 failed |
| | 5% | 0.73 met | 23 of 31 failed | 15 of 22 met |
| Without the outlier rule (28 cases) | 10% | 0.62 failed | 21 of 28 failed | 12 of 22 failed |
| | 5% | 0.64 failed | 22 of 28 failed | 12 of 21 failed |
| 1% target, the 16 cases with at least 10,000 test hours; no pass or fail | 1% | 0.31 | 14 of 16 | 4 of 11 |

The outlier rule (days beyond 8 standard deviations are dropped) removed at most 27 test days per case, 4% in the Western US. Without it the result is worse. At 1% the signs are mostly right, but the sizes are not.

## 4. Why it misses (exploratory, looked at after the results)

**The shares moved between training and test.**
- *Australia:* Tasmania's share of violations fell from 17 to 3%, Queensland's rose from 23 to 33%.
- *W3, the largest loss:* power in the Pacific Northwest (BPAT) cost 1.75 times the zone average in training and 1.30 times on test. The split gave that zone more risk. On test it already held 44% of the violations, against a price share of 26%.
- *MISO:* the share of zone LRZ4 (Illinois) rose from 16 to 37%.

**The formula itself is accurate when the shares are right.** With shares measured on the test data, it matches the gain of a split learned on the same data: rank correlation 0.96 and 0.91, within a factor 2 in 23 of 23 and 20 of 23 cases. That is close to an identity, so it says nothing about prediction. It does locate the problem: old shares, not the algebra.

**A practical point.** The sample-size penalty covers noise within the training period, not drift. It is therefore too small on real data.

## 5. (a) The simulated gain F3 against F1

| 28 cases | Rank correlation | Sign | Within a factor 2 | F3 minus F1, rank correlation (95%) |
|---|---|---|---|---|
| F3, 10% | 0.21 | 15 of 28 | 10 of 17 | -0.60 to -0.29 |
| F3, 5% | 0.42 | 20 of 28 | 11 of 20 | -0.40 to -0.18 |

F3 fails all three criteria at both targets and is worse than F1, beyond the noise of the test weeks. It misses badly where the zones fail together (Belgian solar: -1.5 simulated, 4.5 realized) and in MISO.

## 6. (b) Do prices matter?

D is the gain of the price split minus the gain of the split that ignores prices.

| Cases with real zonal prices | Median D, 10% and 5% | D at least 1% | Interval above 1 | Interval below 1 | Preregistered claim |
|---|---|---|---|---|---|
| All 25 | 0.3 and 0.1 | 5 and 6 | 3 and 3 | 12 and 15 | **fails** |
| 8 with strong price differences | 1.9 and 1.6 | 5 and 5 | 3 and 3 | 2 and 2 | **holds** |
| 17 others | 0.3 and 0.1 | 0 and 1 | 0 and 0 | 10 and 13 | |

- **The strong cases are mixed.** Prices help in D3 (+14.3), D2 (+9.8), A3 (+4.6), U4 (+2.1) and B2 (+1.7). They do not in A4 (-0.5), W2 (-2.0) and W3 (-9.3). Values are for 10%.
- **Mostly prices avoid harm.** In D2 and D3 the price split gains nothing. The split without prices loses 10 and 14%, because it moves risk to the large zone although reserve is dear there.
- **Which cases profit is not predictable.** F_D, the formula for this difference, has rank correlation 0.04 and -0.07 with D.

So "risk in proportion to zone spread" is as good as the price split where prices are within about 20% of each other. It is unsafe where they are not.

## 7. (c) Halfway against the full move with few training weeks

100 draws of random training weeks, scored on test. The statistical set is fixed. Mean over the cases, in %.

| Training weeks | 10%: halfway | full | halfway better in | 5%: halfway | full | halfway better in |
|---|---|---|---|---|---|---|
| 2 | -0.6 | -5.3 | 28 of 28 | -0.9 | -5.7 | 28 of 28 |
| 4 | 0.2 | -2.9 | 27 of 28 | 0.0 | -3.2 | 28 of 28 |
| 8 | 0.9 | -0.9 | 24 of 28 | 0.6 | -1.4 | 27 of 28 |
| 32 | 1.5 | 0.9 | 17 of 27 | 1.4 | 0.8 | 20 of 27 |
| all | 1.8 | 1.5 | 17 of 28 | 1.7 | 1.7 | 12 of 28 |

| Criterion | Needed | 10% | 5% |
|---|---|---|---|
| c1: halfway better than the full move at 2 weeks | two thirds | 28 of 28 met | 28 of 28 met |
| c2: break-even weeks, halfway over full (theory 1/3) | 1/6 to 2/3 | 0.30 (15 cases) met | 0.35 (16 cases) met |
| c3: weeks until full overtakes halfway, over break-even of full (theory 3) | 1.5 to 6 | 2.2 (10 cases) met | 2.1 (8 cases) met |

Limits of this result:
- **At 2 weeks neither beats one size on average.** Halfway is better than one size in only 11 and 5 of 28 cases. At 8 weeks it is in 18 and 17, the full move in 11 and 9.
- **c3 leaves out cases where the full move never overtakes halfway** within 32 weeks, as the rule says. These are 7 of 17 cases at 10%, and 10 of 18 at 5%. If they count as "later", the median is 3.7 at 10%, and beyond the range of the data at 5%. So halfway stays ahead at least as long as the theory says, often longer.
- **With all the data** halfway gains as much as the full move on average, with a smaller worst loss (-2.2 against -7.5% at 10%, on the full test set). I looked at this afterwards.

## 8. Replication of the first study

My frozen code on four stored panels of realdata/. Agreement was defined beforehand: within 1.5 points for zonal cases, same sign and within a third for nested ones.

| Case | 10%: mine / first | 5%: mine / first | |
|---|---|---|---|
| N3, New York zones | 6.9 / 7.0 | 7.3 / 5.9 | agrees |
| I1, Italy | 8.9 / 8.9 | 11.8 / 12.5 | agrees |
| N10, New York nested | -9.4 / -7.6 | -7.3 / -5.7 | agrees |
| N9, New York nested | **-80 / -33** | **-62 / -27** | same sign, **size disagrees** |

F1 agrees in all eight (largest difference 1.1 points, in I1 at 5%).

**Cause of N9.** realdata/code/lib.py keeps every risk of the static split at or above 0.05% (PMIN). Its preregistration names that floor only for the hourly splits. With the floor my code gives -33.5 and -29.7, which agrees. The conclusion of the first study does not change. Its text should mention the floor, because without it the loss in N9 is more than twice as large.

## 9. Are the forecasts ex ante?

- **Supported** for Australia, MISO, Belgium, California, the Western US and Denmark: the error grows with lead time. File time stamps (Australia) or the absence of outcomes in the file (MISO) agree.
- **Only plausible** for Brazil and the ten European countries, where no second lead time is public. These are 7 of the 28 cases.
- **Left out after the audit:** Switzerland in full (its 2022 error is 0.6%, against 7 to 16% in other years), Hungary, parts of MISO and Brazil, California by day, Danish offshore wind. The reasons are in PREREGISTRATION.md, Section 1.

## 10. Status of the claims

| Claim | Status | Script and output |
|---|---|---|
| F1 predicts which zonal cases gain, by how much, and the sign, at the preregistered level | **REFUTED** as a general claim on new systems (2 of 6 criteria met) | code/analyze.py, out/analysis.txt |
| F1 carries some ranking information | VERIFIED on 28 cases. For independent systems (n = 8) NOT established | the same |
| F3 is a better predictor | **REFUTED** | the same |
| Knowing prices adds at least 1% in general | **REFUTED** | the same |
| ... where prices differ by 25% or more | VERIFIED for the median, but not predictable case by case | the same |
| Halfway breaks even at about a third of the data | VERIFIED (c1 and c2). c3 with the limit named above | code/samples.py, analyze.py, out/analysis.txt |
| The misses come from drift | supported, exploratory | code/explore.py, out/slurm/conf_xp_19946543_0.out |
| The first study is reproducible | VERIFIED in three of four cases, N9 explained | code/replicate.py, replicate_floor.py, out/replication.txt, replication_floor.txt |
| 1% target | reported, no verdict | code/one_percent.py, out/one_percent.txt |
| Headline without the outlier rule | worse | out/analysis_keep.txt |

**Checks of the code** (code/test_lib.py): zonal LP against HiGHS, no mismatch in 720 problems. On synthetic data the formula gives 4.85 and the simulation 4.70. Changing errors from the day before on does not change the set. Violations at the matched shift differ from the target by at most 0.0011.

## 11. What is open

- **Drift.** The natural next test is to relearn the shares each month, or weight recent weeks. It needs a new preregistration.
- **More systems.** With 8 units, a true rank correlation of 0.7 cannot be told apart from about 0.
- **What is stylized.** Reserve covers forecast errors only, not outages. Exchange is fixed ahead. Costs are energy prices in most cases, and uniform by assumption in Belgium.

---

# Final summary as delivered

**Verdict: the zonal claim is not confirmed.** It met 2 of 6 preregistered criteria. The harness blocked REPORT.md, so this message is the report.

28 cases without controls, 8 new systems:

| Criterion | Needed | 10% | 5% |
|---|---|---|---|
| Rank correlation | 0.7 | 0.66 **no** | 0.77 yes |
| Sign | 80% | 79% **no** | 71% **no** |
| Size within factor 2 | 67% | 64% **no** | 71% yes |

- With the 3 controls: also 2 of 6. "Always gain" gets 57% and 64% of signs.
- Cases within a system share errors: at most 8 independent units. One value per system: correlation 0.60 and 0.62, not significant.
- Exploratory cause: shares drifted between training and test.

**Predicted F1 → realized** (% of protection cost; * = 95% interval excludes 0)

| Case | 10% | 5% |
|---|---|---|
| **Australia** A1 | 2.8 → -0.5 | 1.7 → -0.8* |
| A2 | 2.3 → -1.0* | 1.4 → -0.7 |
| A3 | 1.1 → -4.3* | 0.5 → -2.6* |
| A4 | 3.1 → -1.4 | 1.7 → -0.4 |
| A5 | 4.1 → -0.7 | 2.6 → -1.1* |
| A6 | 0.2 → 0.5* | 0.3 → 0.6* |
| **MISO** M1 | 3.7 → 4.6* | 3.7 → 5.3* |
| M2 | 2.0 → 0.8 | 1.8 → 3.3 |
| M3 | 4.2 → 5.2* | 4.7 → 6.7* |
| M4 | 0.3 → 1.4* | 0.2 → 1.4* |
| **Brazil** B1 | 3.3 → 3.5* | 2.2 → 1.8* |
| B2 | 2.6 → 3.7* | 1.7 → 1.3 |
| B3 | 4.6 → 4.8* | 3.3 → 2.4* |
| **Belgium** E1 | 7.9 → 4.5* | 6.9 → 4.9* |
| E2 | 1.7 → 3.0* | 1.1 → 1.5* |
| E3 | 0.7 → 0.6 | 0.8 → 1.0 |
| **Europe** U1 | 7.1 → 4.6* | 6.4 → 5.0* |
| U2 | 0.1 → -0.4* | 0.3 → -0.4 |
| U3 | 9.5 → 5.6* | 8.8 → 6.2* |
| U4 | 3.3 → 5.6* | 4.5 → 4.3* |
| **California** C1 | 4.9 → 6.2* | 4.3 → 5.5* |
| **Western US** W1 | 4.1 → 2.5* | 4.4 → 2.8* |
| W2 | 2.8 → 1.5 | 3.3 → 1.8 |
| W3 | 2.1 → -7.5* | 1.1 → -4.4* |
| W4 | 5.8 → 2.7* | 6.5 → 3.8* |
| **Denmark** D1 | 9.4 → 5.4* | 6.7 → 3.3 |
| D2 | 0.0 → 0.1 | 0.0 → 0.1 |
| D3 | 0.2 → 0.6 | 0.1 → -0.2 |

**(a) F3 is worse than F1**: correlation 0.21 and 0.42; the difference's interval is below 0 at both targets.

**(b) Prices add at least 1%: no overall** (25 cases, median 0.3 and 0.1 points). **Yes with strong price differences** (8 cases, 1.9 and 1.6), but mixed: +14.3 (D3) to -9.3 (W3). The formula does not predict which.

**(c) Halfway: confirmed.**
- At 2 weeks it beats the full move in 28 of 28 cases; at 4 weeks 27 and 28; at 8 weeks 24 and 27.
- It breaks even at 0.30 and 0.35 of the full move's data (theory 1/3).
- The full move overtakes at 2.2 and 2.1 times its break-even (theory 3), excluding 7 of 17 and 10 of 18 cases where it never does.
- At 2 weeks, halfway still loses to one size on average.

**Replication:** N3, I1 and N10 agree. N9 has the same sign but not size: mine -80 and -62, theirs -33 and -27. `realdata/code/lib.py:151,157` floors static risks at 0.05%; its preregistration states that only for hourly splits. With the floor I get -33 and -30. Proposed fix: disclose the floor.

**Caveats:**
- Ex-ante forecasts are only plausible, not verified, for Brazil and Europe (7 cases).
- Without the outlier rule, all six criteria fail.
- 1% target (16 cases, no verdict): correlation 0.31.
- I read the main results before the last (c) job finished; nothing changed afterwards.

**Files** in `/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/confirm/`:
- `PREREGISTRATION.md` (case definitions), `LOG.txt`, `DEVIATIONS.md`, `code/`
- `out/analysis.txt`, `out/analysis_keep.txt`, `out/one_percent.txt`
- `out/replication.txt`, `out/replication_floor.txt`
- `out/slurm/conf_xp_19946543_0.out` (drift)
