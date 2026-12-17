# Deviations from PREREGISTRATION.md, and choices it left open

The preregistration was not edited (hash in LOG.txt). No criterion was changed.

Choices not spelled out there, fixed in the code before test data were read:
1. Shifts are searched on a grid of 0.05 standard deviations from -2.5 to 3.5 with linear interpolation. No result sits at the edge.
2. The test-set search (upper reference) also uses up to 8,000 evenly spaced hours.
3. The sample-size experiment scores on up to 8,000 evenly spaced test hours. With all training weeks there is one draw, not 60.
4. F2 measures the price response over moves of 0.3 standard deviations.
5. Ties between areas with equal reserve price: reserve goes to the innermost area, shared between New York City and Long Island in proportion to their spreads. Same for every method.


The Gurobi runs on training data at 10% were stopped before most had finished; only the 5% runs are reported.

Added after seeing results, labelled exploratory everywhere: code/explore.py, code/extras.py, code/samples_expl.py, code/gurobi_cc.py (the mixed-integer benchmark), and the split into zonal and nested cases when counting criteria.
