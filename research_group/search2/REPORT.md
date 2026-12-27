# Direct search in the second reserve study

26 December 2026. Plan and verdict rule in PREREGISTRATION.md, fixed before the first run (hashes in LOG.txt). Follow-up on test data whose other results were known. Written by an AI agent, no person has checked it.

## Verdict: a tie

A protection vector optimized directly on the training hours is no better than the price split. The difference of the mean gains is -0.11 points at 10% and -0.16 at 5% (tie: within 1 point at both). Leaving out any one system keeps it between -0.27 and 0.16. The 95% intervals over test weeks are -0.44 to 0.10 and -0.42 to 0.12.

Gain over one size on the test hours, in % of the cost of protection, 28 cases without controls:

| Method | 10%: mean | worst | at least 1% | 5%: mean | worst | at least 1% | gain on the training hours (10%, 5%) |
|---|---|---|---|---|---|---|---|
| Price split | 1.85 | -7.5 (W3) | 16 | 1.87 | -4.4 (W3) | 18 | 2.3, 2.1 |
| **Direct search, all training hours** | **1.73** | -6.0 (A3) | 17 | **1.71** | -5.4 (W3) | 16 | 3.1, 3.0 |
| Direct search, 8,000 training hours | 2.04 | -4.1 (A3) | 17 | 1.56 | -5.4 (W3) | 16 | 3.0, 2.6 |
| Half move toward the price split | 1.84 | -2.2 (A3) | 15 | 1.71 | -2.5 (W3) | 16 | 2.1, 1.9 |
| Half move toward the search | 1.60 | -2.8 (A3) | 16 | 1.51 | -3.2 (W3) | 14 | 2.1, 1.9 |
| Split without prices | 1.06 | -13.7 (D3) | 16 | 1.32 | -9.7 (D3) | 17 | 0.6, 1.0 |
| *Search on the test hours, hindsight* | *5.55* | *0.5* | *27* | *5.23* | *0.1* | *25* | |

## What it says

- **One size against the best simple alternative.** The gain of about 2% does not depend on the price split. The direct search finds the same.
- **Most of what is possible is lost to the past being different.** In hindsight 5.5 and 5.2% were available. Learned from the past, a third of it is left. The search gains 3.1% on its own training hours.
- **Half moves cut the worst losses** (from about -7 to about -2%) at almost the same mean.
- As expected in the plan: a tie. The search improves W3 at 10% by 3.5 points but still loses there.
- At a 1% target (no verdict) the means are 1.00 (price split), 1.25 (search), 1.47 (half move toward the price split) and 6.6 in hindsight, with a wide interval of the difference (-0.32 to 0.76).
- The formula ranks the gains of the search as well as those of the price split (rank correlation 0.65 and 0.81).

## Validity and limits

- The price split and the half move reproduce the stored gains of confirm/ to 1e-15.
- The search is a pattern search, so "hindsight" is a lower limit of the best protection vector on the test hours, and at the same time optimistic, because it sees them.
- The 28 cases come from 8 systems.
- Deviation: the verdict was first read while the 1% run of W4 and the control W5 were still running. Neither enters the verdict, and the complete run gives the same numbers.

Files: code/run.py, code/analyze.py, out/analysis.txt (bootstrap intervals, 1% target, all cases).
