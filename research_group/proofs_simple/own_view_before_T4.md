# My view of Theorems 2 and 6(c), written BEFORE opening reports/T4_math_review.md

## Theorem 2
Holds in substance. Derived independently:
- V(z) = 1 - G(s(z)), G the joint cdf. Log-concave density on R^L is bounded by exp(-a|x|+b), so G is C1 (dominated
  convergence) and log G is concave. grad V = v. v != 0 because log G(s(z)) is concave and not maximal at z0 (Slater).
- Optimality over F n Z <=> -c in cone(v) + cone(d_j) (Slater needed for the sum rule).
- Finiteness: for a basis B, dual feasibility depends on c only, primal feasibility on rho only. Primal unique and
  nondegenerate => multipliers strictly positive => at every other rho in P_B the solution is again z_B(rho) and unique.
  This step is missing in the file: without it "that choice is optimal" does not say the solver returns it.
Points I object to:
 1. "for almost every c" is ambiguous, k and z0 depend on c. Must read: the set of c with k(c) >= 2 and no gain is null.
 2. The bold "Any shape" sentence drops "nondegenerate". Then it is FALSE. Their own example (ii): margins (1.572, 1.7),
    limits z1 <= b - 1.572, z2 <= 1, and z2 <= 1 in Z. Two uncertain limits tight, optimal for every c > 0.80.
 3. (b): the open set of costs needs that the calibrated size for the NEW cost is still rho0. A smaller size could meet
    the target along another path. Not argued. Repair: z0 is the unique optimum over F n Z for that cost, a smaller size
    costs no more, so its decision would be z0, but then the uncertain limit is not tight: contradiction.
 4. Uniqueness is automatic for almost every c. Nondegeneracy + k >= 2 can be replaced by: the tight certain normals have
    rank <= n-2. V = eps exactly is not needed for (a), V <= eps is enough. Log-concavity is needed only for Slater => CQ.
 5. Costs on a subspace (zero costs, epigraph variables) are not covered. Needs: subspace not inside span(v, d_j).

## Theorem 6(c)
Holds in the limit, given a precise class. Derived independently:
- Excess cost = W sum q(-D) >= W sum q(e^D - 1 - D) whenever E sum q e^D <= 1. So the constraint can be dropped.
- Linear minimax risk on the ball = d s2 R2/(d s2 + R2) -> kappa A/(kappa+A). 1.25 from Donoho-Liu-MacGibbon. A simpler
  route: cube inscribed in the ball, then only the one-dimensional bounded normal mean is needed.
- 2.5 = 2 x 1.25, follows. Product prior gives the sum with the level term.
Points to fix:
 1. The class is not defined ("about the levels used here"). Needs a fixed eta > 0 and T_l convex on the allowed range.
 2. A rule may choose s_l < u, where the LINEX formula is not valid. Needs convexity of T_l: loss decreasing up to s*.
 3. Randomized rules and abandoning a limit: covered only through the convexity restriction, not said in the proof.
 4. Loss is LINEX, not quadratic: needs truncation before the local asymptotic minimax theorem.
 5. "kappa goes to 0" is not needed. The order is: eps -> 0 and n eps -> infinity, then level range, truncation, eta.
