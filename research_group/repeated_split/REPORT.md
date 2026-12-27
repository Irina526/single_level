# Repeating the price split on nested reserve regions

26 December 2026. Written by an AI agent, not checked by a person. Question, versions and criteria were fixed in [PREREGISTRATION.md](PREREGISTRATION.md) before the new versions were scored on test data (hashes in LOG.txt). All numbers: [analysis.txt](analysis.txt).

## Verdict
**The main prediction held.** The price split no longer loses on nested regions if it is repeated in small steps **and** the risk shares are measured by the response of the joint violation (version B). Small steps alone, as the paper advised so far (version A), shrink the losses but do not remove them.

Gain over one size on the test period, % of the cost of protection of one size, 95 % interval over weeks:

| Case | Target | Single pass (old) | A: repeated, all violations | **B: repeated, joint response** | Direct search |
|---|---|---|---|---|---|
| N8 summer | 10 % | -14.6 (-23.2, -6.3) | -3.4 (-12.1, 2.8) | **0.3** (-2.7, 2.4) | 0.5 |
| | 5 % | -8.3 (-14.9, -3.0) | -4.4 (-9.7, 3.3) | **-0.3** (-1.1, 2.6) | 0.8 |
| N9 all hours | 10 % | -32.7 (-41.3, -23.9) | -8.8 (-13.0, -4.9) | **0.3** (-0.5, 1.2) | -0.3 |
| | 5 % | -27.4 (-36.6, -19.1) | -5.6 (-8.3, -2.9) | **-0.4** (-0.8, 0.3) | -0.1 |
| N10 energy prices | 10 % | -7.6 (-12.8, -3.0) | 11.9 (8.9, 15.4) | **9.8** (7.8, 11.9) | 8.6 |
| | 5 % | -5.7 (-10.9, -0.8) | 10.2 (7.5, 13.1) | **8.4** (6.4, 10.5) | 6.6 |

- **It does no harm elsewhere.** In the 13 cases with one limit per zone the mean gain is 6.4 / 6.7 % for the single pass, 6.3 / 6.7 % for A and 6.0 / 6.4 % for B (10 / 5 % target).
- **All 16 cases without controls:** 1.8 / 2.8 % for the single pass, 5.1 / 5.4 % for A, 5.5 / 5.7 % for B.
- **A second period agrees** (July 2023 to December 2024, used before only to set sizes): B gains -0.1 to 9.2 % in the six combinations, the single pass loses 7 to 23 %.

## Criteria
| | | Expected | Result |
|---|---|---|---|
| T1 | A loses at most half as much as the single pass, all six | holds | **failed** in one (N8 at 5 %: 4.4 against 8.3) |
| T2 | A at least -1 % in all six | fails | failed |
| **T3 (main)** | **B at least -1 % in all six** | **holds** | **held** (worst -0.4) |
| T4 | B at least half of the direct search in N10 | holds | held |
| T5 | B better than A in five of six | holds | **failed**, four of six: A is better in N10 |
| T6 | A stopped at the lowest training cost at least -1 % in all six | holds | **failed** in one (-1.2) |
| T7 | Mean of the 13 zonal cases at most 0.5 points below the single pass | holds | held (A -0.1, B -0.4 at worst) |
| T8 | Controls at most 1 point below the single pass | holds | held |

## Why
The limits of nested regions fail together: at one size the joint violation is only 40 to 57 % of the sum of the single risks. Counting all violations then overstates what more protection of an inner region achieves. Version B asks directly: if this protection rises a little, how much does the joint violation fall? At the best vector for the joint violation these falls are proportional to the prices. That is the first-order condition of the problem, not a new idea.

## Limits
- One power system and one set of errors. N8 is a part of N9, and N10 has the same errors with other prices. So this is **one observation, not three**.
- Three of the six results were partly foreseeable: B had already reached 0.3, 2.7 and 9.0 % on the training data at the 10 % target.
- Two other versions were tried on training data and dropped (hazards kept from one size; counting only the hours in which one constraint alone fails, where the protection of a redundant region runs away).
- In N8 and N9 there is nothing to gain. B is as good as one size there, not better.
- The comparison uses a common shift from the test errors, as in the study.

## Files
rep.py (both versions), run.py, tasks.sh, analyze.py, pilot.py (training data only), results.csv, out/ (paths and weekly sums).
