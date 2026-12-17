# T4. Mathematical review of theory_when.md

Derived by hand. Examples: standard normal errors, eps = 10%, unless stated.

## Part 1. Theorems 1 to 7, Section 8

**Theorem 1: correct, two conditions.**
- (a) Add "the set uses the true sigma(z), up to a common factor". Counterexample: true spreads 1, 2, assumed 2, 1, slacks 1.3, 2, values 9, 10. Every size admitting the good decision admits the bad one.
- (b) Add "constant spreads" (R7, Section 9).

**Theorem 2: correct,** strictness included. Define the calibrated size as the smallest whose decision meets the target.
- Costs must vary in all n directions. Maximize z1, z1+z2+xi_1<=10, z1-z2+xi_2<=10: k=2, yet one size is best.
- k=1 gives both answers. Maximize z1+c z2, z1+xi_1<=b, z2+xi_2<=2.7, z2<=1: one size is best for c>=0.80, loses 11% of protection cost at c=0.1. Write "simple answer if two limits are tight".

**Theorem 3: (a), (b) correct; (c), (d) need conditions.** The solver's dual is optimal at s0.
- (c) Add "all prices positive"; otherwise the cheapest split is infinite.
- (c), (d) Add "T_l is convex beyond T_l^{-1}(P), some decision has total risk below P, not all prices are zero". Counterexample: z1+z2=-3.29, z_l+xi_l<=0, costs 1, 2: one decision is allowed, no dual has q=pi.
- Wrong models: use the true hazards too.
- 3.4 should be 3.3.

**Universal limit: needs "target in every context".** Average target, theory.md's 20 contexts: gain 8.5%, limit 0. Ten limits: 44%.

**Theorem 4: needs conditions.** Weights and chain rule are right. Add:
- "The target limits the average sum of single risks." (Joint violation: saving 78, cap 20, R7.)
- "The best split respects the floor; otherwise the formula is only an upper bound." 100 contexts, one limit, Laplace errors, one context priced 99-fold, floor 0: formula 3.20/lambda, truth 1.55/lambda.
- "One size is calibrated in each context." With one common size add W sum_x q_X(x) log(eps/P(x)).

**Theorem 5: (a), also lognormal, and (b) correct.**
- Add "the same dual is optimal at both protections for all small eps". Cost max(s1+4s2, 3.9s1+s2), alpha=3: formula 4.9%, truth 1.0%.
- Closing sentence wrong: lognormal tails are heavy. Write "As a share of protection cost the loss fades in (a), slowly for lognormal, and stays for power tails."
- (21), as quoted in R6, is a risk factor F at equal buffer; (b) is 1-F^(-1/2).

**Theorem 6: algebra correct, L-1+v included; needs conditions.**
- *Main gap.* The split is told q, which contains the hazards. Replace "does not know this" by "knows the shares q, not the levels". Estimating hazards from the same violations about doubles the loss. Training directly on cost and counted violations gives order W(n eps)^(-2/3), about four times the formula at 100 violations (two limits, my estimate).
- Add "all prices positive, eps small, n eps q_l large".
- The rule omits v. Equal true risk is fair; at equal expected risk both pay W/(2 n eps) more and v disappears. Use that.
- *Minimax: wrong as written.* Scaling risks instead of margins gives L-1. Shrinking toward one size wins near it (L>=4). With unknown hazards and no tail assumption, order 1/(n eps) is unreachable. Write "For known q we conjecture the bound W(L-1)/(2 n eps)."
- *Normal tails:* s/lambda is right. For small price differences the data needed is (s/lambda)^2 times the rule, 0.64 to 0.76. Take q at the best split.
- *Dependence: wrong for joint violation.* Identical errors, prices 1, 4: one size is best; the split (0.2, 0.8) costs 9% more with unlimited data. Add "for the sum of single risks".
- *Contexts:* add "average target, exponential tails, weights proportional to the hazards" (hazards 1, 3 unweighted: 25% more); d becomes d+v.
- *Prices:* correct if the trusted shape is right and n large.

**Theorem 7.**
- (a) *Wrong with Theorem 3's cap.* Write "cap of P1: s0=(rho,...,rho), budget eps". Values 10, 1, spreads 1/0.35, 1, b=(104.686, 102.6): one size (100,100), best (101,99), gain 9, cap plus gap 2.6. P8(c,d) cover equal protection, not a calibrated size.
- (b) "Every rule" excludes rules that see b_l. Add "fractional part independent of the errors, v_l>0, no other bound on z_l".
- *Reading: wrong for an average target.* A further unit costs T(s)-T(s+1/sigma), depending on slack only. So fixed protections are best even among rules that see b_l. Add "if every single problem must meet the target".

**Section 8: correct.** Last sentence: add "with the floor".

## Part 2. Theorem 8

**(a) Correct, two-sided.** Add "if the maximum for M2 is attained" (true if all prices are positive). Where C is linear near s0, M1=0 is forced: the upper side is the cap.

**(b) Expansion, signs, kappa correct** (prices 1, 1.2: formula 0.00553, truth 0.00552). Needs conditions:
- Write "as q_l/pi_l tends to 1 for every l". With q=(1,0), pi=(1-d,d), exponential tails, M=0, the truth is about W d, the formula W d/2.
- So every uncertain limit must be tight with a positive price. A limit with slack has its kink exactly at s0. Averaging over contexts keeps it, because s0(x) is each context's slack vector. Restrict "on average" to one split for all contexts, s0=(rho,...,rho).
- Linear programs: M=0 or a kink. Add "At a kink the saving is the smallest cap over all optimal duals, until the next kink."
- "Strong response makes the value small" fails if all prices rise together: C=f(g's) changes nothing at this order. Write "response of relative prices".
- The table (linear programs, prices averaged over moves of 0.3) supports a rule of thumb, not (b).

**(c) Correct** under these conditions, for the sum of single risks, if each standardized error keeps its law for every z.

## Part 3. Two additions

**"Any shape": correct.** Put the restriction into the bold sentence: "no set in the space of the right-hand sides". Sets in larger spaces can be exact for every cost. For families that do not grow by a common factor, replace the line argument: "For each choice of tight constraints only one size is the smallest that meets the target, so finitely many z0 occur." This also needs no analyticity.

**Theorem 9: first sentence correct.** 8.80%, 10.84%, 5.05% confirmed; all sizes are covered; the one-size decision is the same in both cases; the encoding is polynomial. Say "weakly": subset sum is hard only for large numbers.
- **"Even if the one-size decision is given" does not follow:** computing q'' is itself subset sum. It is true after this change: "Double all a_i and B, and add one item of size 2B-1 (old B)." That item alone gives q''=2B-1, and no subset containing it sums to 2B.
- Linear programs: write "one more small linear program", which searches for an optimal dual with q=pi.

## Not checked

The cited papers; the minimax proof; my two estimates in Theorem 6 by simulation; the check tables (not rerun).


# Round 2. New statements in Draft 2

By hand. Draft 3 has these corrections, except those marked OPEN.

**1. Theorem 2: correct.**
**"Any shape": wrong order of words.** For every cost, the box with that cost's best margins is optimal, and a box can be written down without the cost. Write: "Fix any set in the space of the right-hand sides, or any family with a calibrated size, before the cost is known. For almost every cost at which it leaves two or more uncertain limits tight, it is not optimal."

**2. Theorem 3(a), (c): correct, three repairs.**
- Optimal duals can contain a ray (Z the line z1+z2=K). Min and max can still be exchanged: the duals form a polyhedron and some decision has total risk below P (Rockafellar 1970, Theorem 31.1).
- (c) must allow "or all prices zero". Maximize z1, z1<=1, z2+xi_1<=b, -z2+xi_2<=b: one size is best, but with unequal slacks no dual has q=pi.
- OPEN, proof of (c): with a zero price the minimizer may not exist. Write "to a split where it is below C(s0)".

**3. Theorem 6(a): correct,** both formulas and the bounds on h. Add "if the exponential form holds for every error that can be chosen" to "exactly", and "for equal hazards and small eps" to the first-order line.

**4. Theorem 6(b): isotropy and min{d, 2+delta} correct; calibration wrong, also in my first repair.**
- Averaging protections averages risks geometrically: the total risk falls by the factor exp(-a(L-3)/(2 n eps)).
- OPEN: when the learned split lies far from one size (a large), its true risk tends to be higher. This adds 2(1-a)f/(n eps) on average, f = share of D from limits with s_l < rho. So Draft 3 leaves the expected risk above eps, by the fraction 0.4/(n eps) for L=6, KL=0 (check E: 1.007, one size 1.002). Write "- t, where t restores expected total risk eps; to first order t = [a(L-3)/2 - 2(1-a)f]/(n eps lambda), t=0 if a=0". Then the bound holds.

**5. Theorem 6(c): correct with conditions.** Sufficiency, loss, ball, linear risk, 1.25 are right. Add:
- "Every rule keeps every protection where T_l is convex." Otherwise dropping limit 1 with small probability makes the expected cost minus infinity.
- "The exponential form is known only up to risk (1+eta) eps q_l; eta goes to 0 last." Known up to 10 eps q_l, counting there cuts the loss tenfold.
- "Equal hazards, one threshold u." Otherwise one size is not best at theta=0.
- "The errors need not have variance exactly 1." With a known body this reveals the level.
- "Small eps", and "in the worst case over KL <= kappa".

**6. Theorem 9: correct.** OPEN: the linear program below it is for the sum of single risks. For the joint violation of independent errors use p_l/(1-p_l).

**7. Section 8: correct** with "closed convex" and "from the distribution and the constraint data, without the cost".

Not checked: cited theorems. No script rerun.
