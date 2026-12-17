# Tests behind holistic_set_plan.md (16 December 2026)

Synthetic data. Every script has its usage and an exact description of each method in the first lines. Each stops itself before 180 seconds and can be restarted until it prints "done".

| Test in the plan | Run | Then | Results |
|---|---|---|---|
| Portfolio (4.2) | share.py, twosolve.py | ana2.py, ana3.py | ana2_est.txt, ana2_true.txt, ana3.txt |
| Portfolio with whole numbers (4.2) | share.py with G0=0 TAG=_g0, then intset.py | intana.py | intana.txt |
| Packing with contexts, continuous | ctxdial.py | cert2.py | cert2.txt |
| Packing, one problem, continuous | dial2.py | | dial2.txt |
| Packing, one problem, whole numbers | dialint.py | | data/dialint.pkl; running it again prints the table |
| Unit commitment | ucrun.py | ucana.py | ucana.txt |
| Unit commitment, bound at 10 units, 20 units and the limit, same four days | ucsame.py (written by the checking agent) | | theory.md, Section 1b |
| Unit commitment, limit of many units | uclimit.py | | uclimit.txt |
| Ten departments | dept.py, then dept2.py and deptB.py | deptcert.py | dept.txt |
| Calibration rule of theory.md, Section 4c | calrule.py | | calrule.txt |
| When equal protection is exactly right, theory.md, Section 3b | onesize.py | | onesize.txt |
| Knapsack | bound.py, left in the older project folder | kpred.py (needs its output, does not run here) | |

**Reading the portfolio tables.** In ana2_est.txt, part B (every context at 10%) includes a few contexts where a method is above 10% even at its safest level. ana3.txt leaves them out. The plan uses ana3.txt for that column. The line "BGK, 10% budget per context" in part B is distorted by interpolation. With every context at 10% it is the same method as "BGK, one price of risk".

**Departments: an error that was fixed.** The first runs stopped at size 1.25, before violation came down to 10% in three of four worlds. That made one size look 0.3-2.3 points too good. dept.txt holds the corrected runs only.

**Whole-number portfolio.** In intana.txt, "direct" is the earlier chance model (one price of risk for all contexts, local search). Part B leaves out contexts where a method cannot reach 10% at any level that was run. Its column "on ..% of contexts" shows how many remain.

Data files are in data/. Move them next to the scripts to rerun an analysis. The portfolio decisions (share_*.pkl, 25 MB) are not copied. share.py makes them again, at several slow minutes per world.
