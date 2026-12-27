# single_level

When does decision-focused learning of an uncertainty set help, compared with a set fitted to the data and scaled to one calibrated size? Theory, checks, and the earlier tests they build on.

## Where to start

| File | What it is |
|---|---|
| [when_decision_focus_helps.md](when_decision_focus_helps.md) | **The current plan:** the message, what the paper claims and must not claim, next steps |
| [paper/main.tex](paper/main.tex) | **The paper** (27 December), with all proofs. Build: `cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main`. Earlier versions are in paper/old (on the cluster only) |
| [paper/NOTES.md](paper/NOTES.md) | Status of every proof, sources of the numbers, citations to open, changes against the last draft |
| [dfl_when/theory_general.md](dfl_when/theory_general.md) | General case, covers newsvendor, portfolio and inventory (Theorems 10-14) |
| [dfl_when/theory_when.md](dfl_when/theory_when.md) | Simple case with sharper results (Theorems 1-9, 16) |
| [lean/](lean) | Machine-checked proofs: what is proved, what is assumed, what is missing |
| [research_group/trained/](research_group/trained) | Experiment with sets that are really trained on cost |
| [research_group/beyond_rhs/](research_group/beyond_rhs) | Third round, started 25 December: data that multiply the decision (constraints linear in the data), constraints that are not linear in the data, and convexity. Start with [SUMMARY.md](research_group/beyond_rhs/SUMMARY.md), then the REPORT.md of each member and referee |
| [dfl_when/reports/](dfl_when/reports) | Literature and proof reports T1-T5 |
| [dfl_when/checks/](dfl_when/checks) | Numerical checks, each with its saved output (.txt) |
| [research_group/](research_group) | Second round: referees, data theorem with contexts, audit of the LRO tables, real-data tests, literature. Start with [PROPOSED_CHANGES.md](research_group/PROPOSED_CHANGES.md) |
| research_group/paper_check/ (on the cluster only) | Checks of the paper before and after the rewrite (26 December), one report for each reviewer |
| [holistic_set_plan.md](holistic_set_plan.md) | Older plan, replaced: one set for all constraints |
| [holistic_set/](holistic_set) | Its theory (used by theory_when.md), reports and tests; see [pilots/README.md](holistic_set/pilots/README.md) |

The proofs were written and refereed by AI agents. [Lean](lean/README.md) has checked all theorems, propositions, lemmas and corollaries of the paper, except one lemma on the law of dependent errors that rests on Prékopa's theorem. No person has compared the Lean statements with the paper yet.

Result files (`.txt`, `.pkl`, data, logs) are not in git. They stay in the working folder on the cluster, so a fresh clone does not have them.

## Running the checks

```
pip install -r requirements.txt     # needed once: lropt_rev has no ecos, and the script stops without it
sbatch slurm/checks.sh              # all, about 45 minutes on one cluster core
sbatch slurm/checks.sh tight hard   # only these
bash slurm/checks.sh tight          # without slurm
```

Start them from the repo root. New output goes to `out/checks/` (ignored by git). Compare with the saved files:

```
diff out/checks/lro_portfolio.txt dfl_when/checks/lro_portfolio.txt
```

Only the CPU time should differ. On another processor or with other package versions the last digits may change too. The counts in `tight.txt` can also change, because the script drops a problem when its solver fails. `lro_inventory.txt` was saved from four separate runs, so its lines come in a different order.

The script loads `anaconda3/2023.9` and activates `lropt_rev`. For another environment: `CONDA_ENV=name sbatch slurm/checks.sh`. No MOSEK license is needed.

| Check | What it tests |
|---|---|
| tight, hard | When one size is exactly right; the lower bound |
| kl_contexts, prices_move | The gain formula over contexts, and when prices move |
| learncost, learncost_ctx | What learning the split costs in samples |
| training | What training finds, against the formula |
| lro_newsvendor, lro_portfolio, lro_inventory | The three examples: best rule against one size |

`kl_portfolio.py` is not in the script. It needs `share_est_*.pkl` from `holistic_set/pilots/share.py` (25 MB, not kept) and takes their folder as its argument.

These checks use the true distribution. They do not train or load any LRO predictor.
