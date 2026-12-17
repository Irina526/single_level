# Deviations from PREREGISTRATION.md and corrections

The preregistration was not edited after its hash was taken (LOG.txt). No criterion, case, split or target was changed.

1. **Wrong number in Section 1.** The correlation of errors of neighbouring hours in the European set is 0.76 for France, not within the stated 0.88 to 0.97. Found right after hashing, before any prediction.
2. The European spreads of 1.5 to 6% are yearly values. Over all years they are 1.8 to 6.2%.
3. The main results (criteria C1 to C3, parts a and b) were read while the last sampling job of part (c), for the Western US, was still running. No code and no criterion changed after that. The hashes of the frozen files still match LOG.txt.
4. analyze.py prints the 1% target for all 28 cases. The preregistration allows it only for cases with at least 10,000 test hours, so code/one_percent.py repeats it on those 16.
5. code/explore.py, code/extra.py, code/one_percent.py and code/replicate_floor.py were written after results were seen. What they show is exploratory, except the 1% numbers, which follow the preregistration.
