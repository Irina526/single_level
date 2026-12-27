# Plan: direct search in the second reserve study

26 December 2026. Written before any direct search was run on the data of the second study. Hash and time are in LOG.txt. Not changed afterwards. Deviations go to REPORT.md.

**Question.** The paper compares one size with the price split. A referee can say that the price split is one method among several, and that a protection vector optimized directly for the cost is the natural comparison. The first study (realdata/) had such a search. It gained 6.3% on average in the 13 zonal cases against 6.4% for the price split, and did not lose in the nested cases. The second study (confirm/) had none. This adds it.

**Seen before.** All results of confirm/, that is the realized gains of the price split, of the split without prices and of the half move for all 28 cases. This is therefore a follow-up on known test data and not an independent confirmation. The search itself has not been run on these data.

## Methods

Cases, data, statistical set, training and test periods, violation rule (a zone fails if the error exceeds the level by more than 1e-5 MW) and the matched comparison are those of confirm/, with its frozen code (lib.py, prepare.py, cases.py, splits.pkl).

1. **One size, price split, size split, half move:** the frozen vectors of confirm/.
2. **Search (primary):** one protection vector for all hours that minimizes the mean cost on all training hours, with the joint violation counted on these hours equal to the target. Pattern search of realdata/code/lib.py, unchanged (starts one size, price split, size split; first step 0.4, halved down to 0.02; at most 40 rounds).
3. **Search on 8,000 evenly spaced training hours,** as in the first study.
4. **Half search:** the mean of one size and the search, matched on training data.
5. **Best on test:** the same search on the test hours, from all starts above. It sees the answers, so it is an upper reference and not a method.

R = matched test cost of one size minus that of the method, in % of the cost of protection of one size on test. Targets 10% and 5%. 1% is reported without a verdict. The price split must reproduce the stored R of confirm/ to 1e-6, otherwise the run is invalid.

## Verdict, fixed now

D = mean over the 28 cases without controls of R(search) - R(price split).

- **Search better:** D at least 1 point at both targets, and D stays positive when any one of the 8 systems is left out.
- **Price split better:** the mirror image.
- **Tie:** D between -1 and 1 at both targets.
- **Mixed:** anything else.

Also reported: mean, range and number of cases with R at least 1% and at most -1% for each method, the share of the best-on-test gain that search and price split reach, the rank correlation of the formula F1 with R(search), one value for each system, and bootstrap intervals over test weeks (the draws of confirm/).

## What I expect

A tie. Both learn the same number of free shares from the same violations, and both are hurt by the same drift. The training gain of the search will be larger than its test gain. I do not expect the search to avoid the loss in W3, because a price moved there. I expect the half search to be about as good as the full search on average and to have smaller losses.

## What it changes in the paper

One or two sentences in Section 7.3 and one paragraph in Appendix I, whatever the outcome. If the search is better, Section 7.3 must say that the price split is not the best practical method.
