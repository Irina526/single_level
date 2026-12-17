# Audit of the LRO tables on all draws

*Written by an AI agent on 17 December 2026. No person has checked it. The agent could not write this file itself, so it was saved from the report it delivered, with its wording unchanged. Part 1 covers the main tables, part 2 the ablation, DFL and Wasserstein tables.*

# Part 1

# Summary

**Gate passed.** All 63 rows from the paper's table generator were found verbatim in main_rev.tex. Re-solving reproduces the stored metrics for 140 of 140 inventory picks, 5,191 of 5,191 inventory candidates and 399 of 400 portfolio picks. The one miss is a single context at the edge of solvability.

LRO minus its baseline, mean ± SE over 10 seeds (seeds where LRO is better). Negative is better.

| Table, pair | Average, paper | Average, all draws | CVaR90, paper | CVaR90, all draws |
|---|---|---|---|---|
| Inventory, linear - MSE | -13.3 | **+1.9 ± 2.0 (4)** | -68.1 | -28.9 ± 1.6 (10) |
| Inventory, MLP - MSE | -3.3 | **+8.7 ± 2.1 (1)** | -39.2 | -13.8 ± 1.1 (10) |
| Inventory, from Oracle - Oracle | -9.3 | **+2.7 ± 0.5 (0)** | -43.0 | -9.6 ± 0.3 (10) |
| Portfolio, LRO - MSE (6 pairs) | -0.014 to -0.022 | -0.011 to -0.018 (8-10) | -0.003 to -0.010 | **+0.002 to +0.009 (0-3)** |
| Portfolio n=10, Oracle start - Oracle | -0.012, -0.014 | -0.010, -0.012 (10) | -0.002, -0.003 | +0.0005, +0.0005 (3-4) |
| Portfolio n=30, Oracle start - Oracle | -0.017, -0.014 | -0.014, -0.013 (10) | -0.007, -0.004 | -0.002, -0.002 (8-9) |

Inventory "all draws" cuts impossible sales to what can be sold. Raw model cost gives the same picture.

**Inventory**
- The average gain vanishes. LRO ties MSE in the linear class and is worse in the other two.
- The tail gain is real but shrinks to 42-49% (linear), 31-35% (MLP) and 21-22% (Oracle start) of the reported size.
- The Section 8 mechanism is present and explains the whole distortion. In the 20% least profitable contexts LRO fails in 37%, 27% and 25% of draws, against 3-6% elsewhere. The matching baselines fail in 7-10% there.

**Portfolio**
- The average gain survives at 65-94% of its size.
- The VaR90 gain over MSE disappears in five of six pairs. CVaR90 is worse than MSE in all six.
- The Section 8 mechanism is weak here. About 90% of the distortion arises because the infeasible draws are themselves the large-loss draws.

**Newsvendor**
- The oracle bug is real. No newsvendor oracle number, figure or sentence is in the paper.
- The paper's newsvendor figure already uses all draws.

**Selecting on all draws** picks other inventory probes: c falls from 1 to 0.03 (linear) and to 0.1 (Oracle start). Linear LRO then gains -1.8 ± 1.3 in average and -11.1 ± 1.3 in CVaR90. The other conclusions stay.

**Claims that fail on all draws:** "wins on all three metrics" (main_rev.tex l. 2325, 2464, 2470) and "c > 0 improves average and CVaR in every setting" (l. 2346). The paper does disclose the filter (l. 2135).

**Not checked:** the appendix ablation and DFL tables, portfolio W and W-KNN, the power paper.

---

# REPORT.md (full text)

# Audit: do the LRO tables survive scoring on all draws?

17 December 2026. Nothing outside this folder was changed. All numbers are mean ± standard error over 10 seeds. In brackets: seeds where LRO is better. Lower is better. With 10 seeds, a difference below about 2.3 standard errors is not significant at 5%. No correction for the number of comparisons.

## 1. Verdict

| Table | Average gain on all draws | Tail gain on all draws | Section 8 mechanism |
|---|---|---|---|
| Inventory (`table1`) | **Vanishes.** Linear: tie. MLP and Oracle start: LRO worse | **Survives, shrinks** to 42-49% (linear), 31-35% (MLP), 21-22% (Oracle start) | **Present, and it is the whole distortion** |
| Portfolio (`port_n10`, `port_n30`) | **Survives** at 65-94% of its size | **Mostly vanishes or reverses.** CVaR90 worse than MSE in all six pairs. Oracle start keeps a small gain at n = 30 | Weak, about 10% of the distortion |
| Newsvendor figure | Not affected, already on all draws | Not affected | Not applicable |

## 2. How the paper computes each column (VERIFIED: code read, tables reproduced)

- **Violation:** share of test draws where any uncertain row, including the promise, exceeds its bound by more than 1e-5. Unsolved counts as violated.
- **Infeasible:** the same without the promise row.
- **VaR90, CVaR90, average:** on feasible test draws only (cvxro `trainer.py` l. 1404-1433, `feasibility_stats`). Cells are mean ± half the interquartile range.
- **Rule, per seed:** validation violation at most 0.10, then the 3 lowest validation VaR90, then the lowest validation average, both on feasible draws. The multiplier c is chosen by the same rule on seed means.
- **Picked probe per seed and row:** `out/picks_inventory.csv`, `out/picks_portfolio_traced.csv`.
- **Tables reproduced:** 63 of 63 rows verbatim (`tables/paper_tables_out.tex`). My traced picks equal the paper's selections (`scripts/picks.py`, `out/picks.txt`).

## 3. Reproduction gate (VERIFIED)

| Set | Probes | Reproduced | File |
|---|---|---|---|
| Inventory picks, 14 rows | 140 of 140 | violation exact, costs to 3e-5 | `out/gate_A.txt`, `out/gate_Ag.txt` |
| Inventory candidates | 5,191 of 5,191 | violation exact, costs to 9e-6 | `out/gate_B_summary.txt` |
| Portfolio picks (without W, W-KNN) | 399 of 400 | violation exact, filtered costs to 2e-8 | `out/gate_P_summary.txt` |

- **The miss:** LRO-MLP c = 1, n = 10, N = 2000, seed 13. One context of 1,000 is at the edge of solvability. Metrics move by at most 6e-4.
- **Refits:** no predictor was saved for the inventory MLP plug-ins (MSE, CMV), so I refit them with the stored seed. On other processors the refit differed (average by up to 0.5). On the original node type (genoa) it is exact to 1e-10, and only those runs are used.
- **Old checkpoints:** LRO-oracle checkpoints hold a few buffers that today's class lacks. They are neutral at the stored values. I dropped them after asserting those values.
- **Independent check:** a robust counterpart written by hand from the raw weights gives the same cost per draw (to 5e-6) and the same infeasible draws, for 25 contexts in each of four arms (`scripts/indep_check.py`, `out/indep_check.txt`).

## 4. Inventory (`scripts/inv_analysis.py`, `out/inv_analysis.txt`, `out/inv_per_seed.csv`)

**Scores**
- **Raw:** model cost on all draws. It books revenue for sales that cannot happen.
- **Cut:** all draws, sales cut to min(rule, stock, demand). The physical cost, and the one I would report.
- **Stock only:** all draws, sales = min(stock, demand). The sales rule is dropped.
- **Least profitable contexts:** the 20% with the worst true-model optimum (stock only, 400 new draws), independent of any method. The Oracle's promise gives nearly the same order (rank correlation 0.99) and the same result.

| Row | Violation | In 20% least profitable | Elsewhere | Feasible (paper): avg, VaR90, CVaR90 | Cut, all draws |
|---|---|---|---|---|---|
| LRO linear c=1 | 0.097 | **0.374 ± 0.036** | 0.028 | -430.8, -302.1, -251.3 | -417.0, -266.4, -209.0 |
| LRO linear c=0 | 0.091 | 0.168 ± 0.024 | 0.071 | -423.5, -253.7, -199.4 | -421.9, -244.4, -190.0 |
| MSE linear | 0.094 | 0.104 ± 0.014 | 0.091 | -417.5, -236.5, -183.2 | -418.9, -234.0, -180.0 |
| CMV linear | 0.102 | 0.097 ± 0.014 | 0.103 | -419.2, -234.5, -180.1 | -421.0, -233.4, -178.0 |
| LRO MLP c=1 | 0.099 | **0.269 ± 0.019** | 0.057 | -452.8, -308.2, -239.8 | -441.8, -278.1, -214.3 |
| LRO MLP c=0 | 0.103 | **0.322 ± 0.026** | 0.049 | -449.0, -312.8, -246.6 | -435.7, -277.0, -213.2 |
| MSE MLP | 0.085 | 0.065 ± 0.009 | 0.090 | -449.5, -264.3, -200.6 | -450.5, -264.7, -200.5 |
| CMV MLP | 0.092 | 0.055 ± 0.006 | 0.101 | -448.9, -261.7, -198.2 | -450.6, -265.9, -200.5 |
| LRO from Oracle c=1 | 0.096 | **0.253 ± 0.016** | 0.057 | -466.1, -315.9, -250.1 | -454.6, -285.9, -219.8 |
| Oracle | 0.090 | 0.066 ± 0.007 | 0.096 | -456.8, -275.4, -207.1 | -457.3, -277.5, -210.2 |
| MV | 0.100 | 0.322 ± 0.030 | 0.045 | -170.4, -165.3, -163.6 | -169.3, -164.4, -155.6 |
| W | 0.103 | 0.505 ± 0.038 | 0.003 | -205.0, -197.3, -194.6 | -201.4, -192.8, -167.3 |
| W-KNN | 0.099 | 0.461 ± 0.030 | 0.009 | -340.4, -257.2, -227.0 | -328.2, -232.1, -188.6 |
| LKNN | 0.102 | 0.235 ± 0.023 | 0.069 | -374.3, -195.5, -155.8 | -367.1, -186.5, -147.3 |

| LRO minus baseline | Score | Average | VaR90 | CVaR90 |
|---|---|---|---|---|
| linear c=1 - MSE | feasible | -13.3 ± 2.7 (10) | -65.6 ± 4.7 (10) | -68.1 ± 4.8 (10) |
| | raw | +1.1 ± 2.1 (4) | -36.1 ± 2.4 (10) | -37.0 ± 2.3 (10) |
| | **cut** | **+1.9 ± 2.0 (4)** | **-32.4 ± 2.3 (10)** | **-28.9 ± 1.6 (10)** |
| linear c=0 - MSE | feasible | -6.0 ± 1.8 (10) | -17.1 ± 2.6 (10) | -16.1 ± 2.5 (10) |
| | cut | -3.0 ± 1.1 (8) | -10.4 ± 1.6 (10) | -10.0 ± 1.3 (10) |
| MLP c=1 - MSE | feasible | -3.3 ± 1.7 (7) | -43.9 ± 4.7 (10) | -39.2 ± 3.6 (10) |
| | raw | +8.5 ± 2.1 (2) | -15.0 ± 1.8 (10) | -15.7 ± 1.1 (10) |
| | **cut** | **+8.7 ± 2.1 (1)** | **-13.5 ± 1.8 (10)** | **-13.8 ± 1.1 (10)** |
| MLP c=0 - MSE | feasible | +0.5 ± 2.7 (6) | -48.4 ± 3.8 (10) | -46.0 ± 4.4 (10) |
| | cut | +14.7 ± 2.1 (0) | -12.3 ± 2.3 (9) | -12.7 ± 1.5 (10) |
| Oracle start - Oracle | feasible | -9.3 ± 1.0 (10) | -40.6 ± 2.9 (10) | -43.0 ± 2.9 (10) |
| | raw | +2.7 ± 0.5 (0) | -8.8 ± 0.7 (10) | -10.8 ± 0.3 (10) |
| | **cut** | **+2.7 ± 0.5 (0)** | **-8.4 ± 0.6 (10)** | **-9.6 ± 0.3 (10)** |

- **Promised cost:** equals the raw average for every ellipsoidal set, so the promise differences are the raw ones. LRO promises a lower cost only for linear c = 0 (-3.1 ± 1.1).
- **Stock only, average / CVaR90:** linear c=1 +0.7 ± 1.1 / -8.1 ± 1.0, MLP c=1 +6.3 ± 1.0 / -0.8 ± 0.3, Oracle start +3.0 ± 0.3 / -1.2 ± 0.1. This suggests that most of the surviving tail gain comes from the sales rule, not from better stock.
- **New draws** (100 per context, 50,000 per seed): same picture (second half of the file).
- **Draws feasible for both methods:** the average gain vanishes here too: +3.2 ± 2.0, +10.0 ± 2.3, +3.3 ± 0.5.
- **Prop. 15 term,** -Cov(cost, infeasible)/P(F), LRO minus baseline: -14.3 ± 1.3 (linear c=1), -11.8 ± 1.1 (MLP c=1), -12.0 ± 0.8 (Oracle start). That is at least the whole reported average gain.

**Why it is so clean (VERIFIED in the runs, and proved).** In this model the booked revenue does not depend on demand. The cost of a context is its promise, on every draw. Filtering only removes contexts, and VaR90 and CVaR90 measure the spread across contexts.

*Proof.* Let w(u) = y + Yu be a feasible sales rule on a compact set U, and m the smallest revenue r'w(u) over U. Pick a shop i with r_i > 0 and lower its sales by (r'w(u) - m)/r_i. This is nonnegative on U, so w ≤ s and w ≤ u still hold (the model has no row w ≥ 0), and the rule stays affine. Revenue is now m on U and the promise is unchanged. So some optimal rule has constant revenue. []

In the runs, max |r'Y| is about 1e-6 (0.003 in one LRO-MLP probe), and no draw breaks the promise without being infeasible (`out/inv_cost_constant.txt`). This does not hold for W and W-KNN.

## 5. Portfolio (`scripts/port_analysis.py`, `out/port_analysis.txt`; from stored csv alone: `out/port_csv.txt`)

An infeasible draw is a breached loss budget. The loss is real and nothing is cut, so there is one all-draws score. Contexts without a solution (none at n = 30, at most 2.7% per row at n = 10) are left out. Pairs use contexts both methods solve. N300 and N600 are training points (folders N1000, N2000).

| Block | Pair | Feasible (paper): avg, VaR90, CVaR90 | All: average | All: VaR90 | All: CVaR90 |
|---|---|---|---|---|---|
| n10 N300 | linear c=1 - MSE | -0.016, -0.006, -0.010 | -0.0105 ± 0.0029 (9) | +0.0063 ± 0.0026 (3) | **+0.0088 ± 0.0027 (1)** |
| | MLP c=1 - MSE | -0.017, -0.007, -0.008 | -0.0122 ± 0.0018 (10) | +0.0021 ± 0.0015 (2) | **+0.0053 ± 0.0017 (3)** |
| | Oracle start c=0 - Oracle | -0.012, -0.006, -0.002 | -0.0104 ± 0.0013 (10) | -0.0005 ± 0.0008 (6) | +0.0005 ± 0.0009 (3) |
| n10 N600 | linear c=1 - MSE | -0.020, -0.007, -0.007 | -0.0146 ± 0.0019 (10) | +0.0039 ± 0.0005 (0) | **+0.0075 ± 0.0015 (0)** |
| | MLP c=1 - MSE | -0.016, -0.003, -0.003 | -0.0119 ± 0.0014 (10) | +0.0044 ± 0.0010 (1) | **+0.0068 ± 0.0013 (0)** |
| | Oracle start c=0.03 - Oracle | -0.014, -0.006, -0.003 | -0.0120 ± 0.0011 (10) | -0.0028 ± 0.0009 (9) | +0.0005 ± 0.0006 (4) |
| n30 N300 | linear c=0.1 - MSE | -0.014, -0.006, -0.006 | -0.0106 ± 0.0032 (8) | +0.0020 ± 0.0027 (5) | **+0.0051 ± 0.0019 (2)** |
| | Oracle start c=0 - Oracle | -0.017, -0.009, -0.007 | -0.0138 ± 0.0012 (10) | -0.0058 ± 0.0013 (9) | -0.0023 ± 0.0005 (9) |
| n30 N600 | linear c=0.1 - MSE | -0.022, -0.011, -0.010 | -0.0176 ± 0.0014 (10) | -0.0029 ± 0.0009 (8) | **+0.0020 ± 0.0008 (2)** |
| | Oracle start c=0 - Oracle | -0.014, -0.007, -0.004 | -0.0133 ± 0.0011 (10) | -0.0049 ± 0.0013 (9) | -0.0019 ± 0.0008 (8) |

- **Center-only LRO (c = 0) against MSE:** average gain -0.005 to -0.013 survives. CVaR90 is worse by 0.0005 to 0.0053.
- **Average gains in percent** (l. 2339, linear): 22, 16, 28, 23% in the paper become about 19, 14, 26, 22%.
- **Least profitable contexts** (Oracle's promise): LRO linear at n10 N300 fails in 0.163 of draws there against 0.104 elsewhere, MSE in 0.126 against 0.107. Same direction as inventory, but small.
- **Cause of the distortion** (`scripts/decomp.py`, `out/decomp.txt`): I split the Prop. 15 term into between-context and within-context parts. Inventory: all between. Portfolio: about 90% within, because the draws that breach a budget are the large-loss draws. Filtering removes them for every method, and for LRO by 0.003 to 0.005 more in the average.
- **New draws** (100 per context) confirm the signs. All six CVaR90 differences to MSE stay positive.
- **Promised cost:** LRO above MSE by 0.007 to 0.023 (selected c > 0). Oracle start below Oracle by 0.005 to 0.008.

## 6. Validation scored on all draws (robustness check, not a replacement)

**Inventory** (`scripts/inv_reselect.py`, `out/inv_reselect.txt`; without W, W-KNN). Per row, 30 to 90% of the seeds keep their probe (MV: all). The chosen c changes from 1 to 0.03 (linear) and from 1 to 0.1 (Oracle start), and stays 1 for MLP. With three values of c the rule reduces to the lowest average.

| Selected and scored on all draws (cut) | Average | VaR90 | CVaR90 | Violation difference |
|---|---|---|---|---|
| linear c=0.03 - MSE | -1.8 ± 1.3 (8) | -11.9 ± 1.6 (10) | -11.1 ± 1.3 (10) | -0.010 ± 0.008 |
| MLP c=1 - MSE | +10.2 ± 1.5 (0) | -12.1 ± 1.8 (10) | -11.7 ± 1.5 (10) | -0.001 ± 0.006 |
| Oracle start c=0.1 - Oracle | +2.3 ± 0.4 (1) | -7.6 ± 0.6 (10) | -8.6 ± 0.3 (10) | +0.007 ± 0.007 |

LRO-MLP has a higher violation than MSE in the paper (0.099 against 0.085). Here they match, and the result is the same.

**Portfolio** (`out/port_csv.txt`, second part). Same conclusion: the average gain stays, CVaR90 of the selected LRO is worse than MSE by 0.002 to 0.007. c changes only at n10 N600 (to 0.1).

## 7. Newsvendor

- **Oracle bug VERIFIED** (seeds 0 and 10, `out/news_oracle_check.txt`). The trainer's columns are (p, k). `newsvendor/news_oracle.py` l. 133-142 tries (k, p) first, and its check uses the same swapped columns on both sides (l. 138-139), so the first layout always passes. Center error: RMSE 0.39-0.42, bias +0.31 to +0.34. The true center has standard deviation 1.32-1.42.
- **Proposed patch, not applied:** in that loop, first compare `x[:, k_sl]` and `x[:, p_sl]` with the raw k and p arrays, as `_detect_split` does in `inventory/inve_oracle.py` l. 72-89.
- **No newsvendor oracle number, figure or sentence is in the paper (VERIFIED by reading the sources).** `plot_avg_cvar.py` draws no oracle arm. The sets figure draws LRO, MSE and DFL. `extract_figdata.py` takes only `build` from `news_oracle.py` for them. Side effect: shared axis limits move by at most 0.22 demand units (`out/news_axis_check.txt`). The wrong numbers do appear in `newsvendor/summary_results/RESULTS_FIN.md`.
- **The newsvendor figure uses all draws (VERIFIED in code).** `analyze_news_nl.py` l. 8-11 says filtered columns "would condition away exactly the tail a CVaR measures". The same argument applies to the two tables.
- The paper's figure files (27 October) differ in bytes from the current ones (4 December). Reason NOT CHECKED.

## 8. Sentences in main_rev.tex that change on all draws

| Line | Claim | On all draws |
|---|---|---|
| 2325 | Portfolio: LRO wins on all three metrics in all settings | REFUTED: no CVaR90 gain over MSE in any of six pairs, no VaR90 gain in five. Holds for the average |
| 2346 | c > 0 improves on c = 0 in average and CVaR90 in every setting | REFUTED: CVaR90 is higher in all six pairs (clearly in the four linear ones). Average worse in one, within noise |
| 2464 | Inventory linear: best on all three metrics, best CVaR90 overall | REFUTED: average no better than MSE, worse than CMV and c = 0. LRO from the Oracle has the better CVaR90 |
| 2466 | LRO-MLP beats MSE by 17% and 20% in the tails, matches the average | Tails 5% and 7%. Average worse by 8.7 ± 2.1 |
| 2470 | Oracle start beats the Oracle in all three metrics | REFUTED for the average (0 of 10 seeds). Tails hold at about a fifth of the size |
| 2471 | LRO-oracle beats LRO-MLP | Holds |

## 9. Open

- **NOT CHECKED:** appendix ablation and DFL tables. They use the same filter, so l. 2480 ("every setting improves on MSE in both tail metrics") needs this check.
- **NOT CHECKED:** portfolio W and W-KNN on all draws, W and W-KNN in Section 6, the power paper.
- **To decide:** which score the paper reports. I would print the cut score on all draws next to the filtered one.
- **Small note:** portfolio seeds with no probe at validation violation 0.10 enter at their lowest violation, for example 5 of 10 for LRO-MLP c=1 and 4 of 10 for MSE-MLP at n10 N300. The text gives the general rule (l. 2084), not the counts.

---

# Part 2

Differences are LRO minus plug-in, mean±SE over 10 seeds (seeds better), and negative means LRO is better. "Cut" counts sales as min(rule, stock, demand). Portfolio uses the stored raw columns. Contexts without a solution have no cost and are left out of them.

**Gates: PASS.**
- All 48 ablation rows and 10 DFL rows reproduce verbatim.
- 194 newly solved inventory probes match the stored csv to 1e-9.
- 60 of 60 re-optimized sales rules match production: mean difference ≤ 1e-4, largest single draw 0.06.

## 1. Ablation tables
Line 2480, "every setting improves on MSE in both tail metrics":
- **Portfolio: REFUTED on all draws.** 0 of 12 single settings improve either VaR90 or CVaR90. Over all 22 rows, CVaR90 is worse in 22, 17 of them by more than 2.26 SE. The average is better in 22 of 22.
- **Inventory: VERIFIED in sign.** All 12 settings improve both tails. For the MLP, only the two γ=0.2 settings are significant in CVaR90. The average is worse than MSE in all 12.

Each cell is ΔVaR90 / ΔCVaR90 (seeds better on CVaR90), all draws:

| η, γ | portfolio linear | portfolio MLP | inventory linear | inventory MLP |
|---|---|---|---|---|
| .10, .2 | +.0030 / +.0035 (1) | +.0004 / +.0004 (5) | −31.4 / −28.3 (10) | −13.5 / −14.0 (10) |
| .10, 1 | +.0026 / +.0048 (1) | +.0032 / +.0047 (4) | −29.6 / −27.5 (10) | −7.3 / −4.1 (7) |
| .10, 5 | +.0067 / +.0103 (1) | +.0027 / +.0084 (1) | −30.2 / −27.5 (10) | −4.3 / −3.7 (7) |
| .15, .2 | +.0019 / +.0026 (1) | +.0012 / +.0024 (4) | −33.6 / −29.5 (10) | −13.1 / −12.3 (10) |
| .15, 1 | +.0030 / +.0048 (0) | +.0001 / +.0050 (1) | −31.1 / −27.9 (10) | −6.0 / −3.8 (6) |
| .15, 5 | +.0074 / +.0122 (0) | +.0050 / +.0118 (0) | −33.1 / −27.7 (7 of 7) | −4.3 / −1.3 (8) |

- The inventory linear CVaR90 gains of 37 / 20 / 9 % (c = 1 / 0.1 / 0) become 16 / 11 / 5.5 % on all draws.
- In the portfolio, raising γ does cost tail performance on all draws. This contradicts "without trading off tail performance" (`aux_ablation.tex` l. 77).
- **Side finding:** the inventory linear row (.15, 5) averages 7 seeds, not 10. The selection silently drops seeds with no probe at validation violation ≤ .10.

## 2. Non-robust DFL
**Portfolio:** on all draws DFL has the better average and the worse CVaR90 in every pair compared with MSE or LRO c=0 (n=30 MLP not paired). Against MSE the average changes by −.046 to −.079 and CVaR90 by +.047 to +.058. The apparent tail lead on feasible draws comes from the filter.

**Inventory:** violation is 100 %, so the paper leaves the columns empty.

| cut, all draws | average | VaR90 | CVaR90 |
|---|---|---|---|
| DFL linear | −457.3 | −280.2 | −218.3 |
| DFL MLP | −338.7 | −100.2 | −31.5 |
| MSE linear | −418.9 | −234.0 | −180.0 |
| LRO linear c=1 | −417.0 | −266.4 | −209.0 |

- **DFL linear beats LRO linear in all three metrics, 10 of 10 seeds** (−40.3±1.8, −13.8±1.7, −9.3±1.2).
- DFL's sales rule is not unique. With constant planned sales it scores −459.5 / −277.2 / −215.6, so the ranking holds.
- If only the stock is scored, LRO keeps a CVaR90 lead of 2.9.
- Why DFL MLP is so poor: NOT CHECKED.

## 3. Portfolio W and W-KNN (linear LRO, selected c)

| block | W: avg, VaR90, CVaR90 | W-KNN | LRO − W-KNN, CVaR90 | at matched violation |
|---|---|---|---|---|
| n10 N300 | −.0197, .1282, .1772 | −.0351, .1147, .1656 | −.0129±.0021 (9) | −.0096 (10) |
| n10 N600 | −.0185, .1278, .1785 | −.0361, .1120, .1666 | −.0156±.0019 (10) | −.0148 (10) |
| n30 N300 | −.0174, .1097, .1535 | −.0445, .0885, .1360 | −.0196±.0046 (10) | −.0205 (10) |
| n30 N600 | −.0169, .1051, .1477 | −.0494, .0810, .1289 | −.0189±.0017 (10) | −.0202 (10) |

VERIFIED: LRO beats both in all three metrics, but the CVaR90 lead over W-KNN is less than half of the feasible-only one (about −.042). MSE also beats W-KNN, by −.021 to −.025.

## 4. Matched test violation
The higher violation explains almost none of the portfolio loss. This is a diagnostic, since it uses test data. The plug-in is moved along its stored radius path to LRO's realized violation, seed by seed.

| CVaR90, all draws | as picked | matched |
|---|---|---|
| n10 N300 linear | +.0087±.0022 | +.0079±.0020 (1) |
| n10 N300 MLP | +.0050±.0021 | +.0053±.0018 (2) |
| n10 N600 linear | +.0081±.0016 | +.0078±.0017 (0) |
| n10 N600 MLP | +.0065±.0013 | +.0065±.0012 (0) |
| n30 N300 linear | +.0051±.0019 | +.0048±.0015 (0) |
| n30 N600 linear | +.0020±.0008 | +.0029±.0005 (1) |
| inventory linear (cut) | −28.9±1.6 | −29.7±2.2 (10) |
| inventory MLP (cut) | −13.8±1.1 | −12.8±1.2 (10) |
| inventory oracle start (cut) | −9.6±0.3 | −9.2±0.3 (10) |

- Moving LRO instead, or both to .10, gives the same signs.
- At most 3 of 10 seeds per row had no bracketing probes and used the nearest one.
- About half of the .123 against .114 gap is unsolved contexts, which count as violated (LRO 0.8 %, MSE 0.3 %). On solved contexts it is +.005.

## 5. Stock or sales rule?
**Your reading is CONFIRMED, with one qualification.** Change in cut CVaR90 against the plug-in:

| | linear | MLP | oracle start |
|---|---|---|---|
| total | −28.9 | −13.8 | −9.6 |
| LRO's rule as is, plug-in's stock | −27.2 | −14.4 | −9.7 |
| plug-in's rule as is, LRO's stock | +3.3 | +1.6 | +0.8 |
| rule re-optimized for LRO's set, plug-in's stock | −5.3±2.5 | −1.9±2.3 | −0.2±0.6 |
| stock only, sales = min(stock, demand) | −8.1 | −0.8 | −1.2 |

- **Qualification:** the rule must be the one LRO computed with its own stock. Re-optimized for the plug-in's stock, most of the gain is gone.
- LRO's rule on the plug-in's stock worsens the average by 8 to 20.
- **New:** the plug-in's stock with "sell what stock and demand allow" beats LRO with its robust rule. CVaR90 changes by −7.0±1.5 (9), −9.6±0.9 (10) and −4.1±0.3 (10), and the average by −39, −24 and −12. The gain is therefore about how conservative the affine rule is.

## Proposed text changes (not applied)
- **`main_rev.tex` l. 2480 and `aux_ablation.tex` l. 85, 91:** add "on the feasible test instances", and state that portfolio CVaR90 is worse than MSE on all draws.
- **`aux_ablation.tex` l. 77:** drop "without trading off tail performance".
- **`aux_ablation.tex` l. 89:** give 16 / 11 / 5.5 % next to 37 / 20 / 9 %.
- **`aux_ablation.tex` l. 224:** report DFL on all draws.
- **Inventory linear ablation table:** note the 7 seeds.

**Open:** the power paper is NOT CHECKED.

## Files
All under `/scratch/gpfs/BSTELLATO/iywang/cvxro_testing/single_level/research_group/audit/`. Nothing outside this folder was changed, and all my jobs have finished.

| part | scripts | outputs |
|---|---|---|
| gates | `scripts/repro_appendix.py`, `scripts/gate.py` | `out/repro_appendix.txt`, `out/gate_C.txt`, `logs/S_*.out` |
| 1, 2, 3 portfolio | `scripts/port_more.py` | `out/port_more.txt` |
| 1, 2, 4 inventory | `scripts/abl_picks.py`, `scripts/inv_more.py` | `out/inv_more.txt` |
| 2 DFL rule choice | `scripts/dfl_tie.py` | `out/dfl_tie.txt` |
| 3, 4 portfolio matched | `scripts/matched.py`, `scripts/matched_port2.py` | `out/matched_port.txt`, `out/matched_port2.txt` |
| 5 | `scripts/rule_vs_stock.py`, `scripts/swap_analysis.py` | `out/swap_analysis.txt` |
