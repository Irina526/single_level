# Corrected statements and proofs for theory_general.md

17 December 2026. Written by an AI referee. No person has checked it. Numbers of theorems are those of dfl_when/theory_general.md. Scripts are in checks/.

**Later note.** A second agent found four gaps here (G1 to G4 in research_group/crosscheck_general/REPORT.md): Lemma A does not cover rows that are certain and broken, 12(a) must be stated only for contexts where V is differentiable, 12(a') needs an argument that works with V differentiable at one point, and on tight certain rows V must be replaced by the probability that another row fails. They are closed in dfl_when/theory_general.md, Draft 3, which is the version to read.

**Where an error is most likely to hide. Please check these first.**
1. Lemma A, Steps 3 to 5: the two-row term is o(eps), and the limit under the integral.
2. Theorem 11, Step 3: the interchange. The set of rules with finite E h and E V need not be "decomposable", so Rockafellar-Wets 14.60 does not apply as cited. The direct argument replaces it.
3. Theorem 12(a) with a nonconvex Z(x): which normal cone is used, and that the cap is inactive at z0.
4. Theorem 14(a): the hypotheses s_0 > 0 and T(rho) = eta. Without the first the statement is false.
5. Theorem 13(a): constant active set and real-analytic V. Use 13(a') if either is in doubt.

Not opened, quoted from memory: Rockafellar, Wets 1998 (Cor. 14.6, Prop. 14.33, Cor. 14.34, Thms 6.12, 6.14) and Lyapunov's theorem. Opened: Mityagin, arXiv 1512.07276, Prop. 0; a restatement of Rockafellar-Wets 14.60 in arXiv 2107.05903, Thm 10; slides of W. van Ackooij (uq.math.cnrs.fr) that state the gradient theorems of van Ackooij and Henrion.

## 0. Conventions

- (Omega, F, P) is the context space, complete. A *rule* is a measurable z(.) with z(x) in Z(x). *Finite rule:* E|h_x(z(x))| and E V_x(z(x)) finite.
- V_x(z) >= 0. Count: P(max_l g_l > 0 | x), strict inequality. Excess: E[(max_l g_l - alpha)^+ | x].
- The cap V_x <= cap < 1 (count) belongs to Z(x). One size must satisfy it in every context, otherwise z0 is not a rule and gap_x can be negative.
- T(s) = P(xi > s).
- A calibrated one-size rule under a target in every context need **not** have V_x(z0(x)) = eta. V_x jumps when z0 jumps in the size (whole numbers, ties) and is 0 when nothing uncertain is tight. Section 0 of the file claims equality. Only V_x(z0(x)) <= eta is used below.

## 1. Theorem 10

**Statement (a), corrected.** Counted failures, goal = promise, cap < 1. Let z* be a rule with promise t* and U*(x) = { u : g_l(z*(x),u,x) <= 0 for all l }. U*(x) is not empty. Every z in Z(x) that is robust for U*(x) has V_x(z) <= V_x(z*(x)). The robust promise is at most t*(x). So for each target the infimum of E t over rules equals the infimum over decisions returned by sets. If the robust minimum is not attained, or a measurable choice among several minimizers is needed, take z* itself: it is robust feasible.

*Proof.* P(U*(x) | x) = 1 - V_x(z*) >= 1 - cap > 0. If z is robust for U*(x), then {some row of z fails} is contained in the complement of U*(x). []

(b), (d): correct as stated. In (d) equality in Cauchy-Schwarz needs A'y = c A'y* with c >= 0. A is invertible and both vectors sum to one, so y = y*.
(c): the cut set has risk at most V_x(z*) + P(|u| > R | x), which can exceed the target. The claim is then about the infimum. Letting R grow and using continuity of the best value in eta (Theorem 11, Step 2) closes it.

## 2. Theorem 11

**Theorem 11.** Assume
- (A1) P has no atoms; Z(x) is closed with measurable graph; h_x(z) and V_x(z) are real, jointly measurable, and lower semicontinuous in z;
- (A2) some finite rule has E V < eta;
- (A3) phi(eta) > -infinity, where phi(b) = inf { E h : finite rules with E V <= b };
- (A4) z0 is a finite rule with E V_x(z0(x)) = eta.

With m_k(x) = inf { h_x(z) + k V_x(z) : z in Z(x) } and gap_x(k) = h_x(z0) + k V_x(z0) - m_k(x) >= 0,

    E h_x(z0(x)) - phi(eta) = min over k >= 0 of E gap_x(k),

and the minimum is attained. E gap_x(k) may be +infinity for other k.

*Proof.*
**Step 1, phi is convex.** Let z1, z2 be finite rules with E V_i <= b_i and 0 < w < 1. The vector measure A -> ( E[1_A (h(z1) - h(z2))], E[1_A (V(z1) - V(z2))] ) is finite and has no atoms. By Lyapunov its range is convex. So some A has w times its total mass. The rule z1 on A, z2 elsewhere is finite and has exactly the averages w E h(z1) + (1-w) E h(z2) and w E V(z1) + (1-w) E V(z2).

**Step 2, multiplier.** By (A2) phi < infinity on [b0, infinity) for some b0 < eta. If phi(b) = -infinity for some b > eta, then convexity between b0 and b gives phi(eta) = -infinity, against (A3). For b0 < b < eta, phi(b) >= phi(eta). So phi is finite, convex and nonincreasing near eta. It has a subgradient -k* <= 0 there: phi(b) >= phi(eta) - k*(b - eta) for all b. For a finite rule with E V = b this gives E h + k* E V - k* eta >= phi(b) + k*(b - eta) >= phi(eta). Rules with E V <= eta show the reverse for the infimum. Hence

    inf over finite rules of E( h + k* V ) = phi(eta) + k* eta.     (i)

**Step 3, interchange.** For every k >= 0: inf over finite rules of E(h + kV) = E m_k.     (ii)
"At least" is clear. For "at most" fix e > 0 and let c_e = max(m_k, -1/e) + e > m_k. (A1) makes (x,z) -> h + kV + indicator of Z(x) a normal integrand. So m_k is measurable and there is a measurable z_e(x) in Z(x) with (h + kV)(z_e) <= c_e. Let A_N = { |h(z_e)| <= N, V(z_e) <= N }. Since h and V are real, A_N increases to the whole space. Let z_N = z_e on A_N and z0 elsewhere. This is a finite rule and

    E(h + kV)(z_N) <= E[ c_e 1_{A_N} ] + E[ (h + kV)(z0) 1_{not A_N} ].

The second term tends to 0. Since -1/e <= c_e <= ((h + kV)(z0))^+ + 2e, the first tends to E c_e. As e falls to 0, c_e decreases to m_k and is bounded above by an integrable function, so E c_e -> E m_k.

**Step 4.** By (i), (ii) and (A4), E h(z0) - phi(eta) = E[ h(z0) + k* V(z0) ] - E m_{k*} = E gap_x(k*). For any k and any finite rule with E V <= eta, E h >= E(h + kV) - k eta >= E m_k - k eta. So E h(z0) - phi(eta) <= E gap_x(k). []

**Corollary.** z0 is optimal if and only if one k makes z0(x) a minimizer of h_x + k V_x over Z(x) for almost every x. "If" needs neither (A1) without atoms nor (A2).

**Contexts with atoms.** "<=" always holds (Step 4). "=" can fail: checks/a11.txt has seven exact instances with three contexts, loss 0.0167 against 0.0191 in the first. Equality returns if randomized rules are allowed, or if h_x, V_x, Z(x) are convex.

**What it rests on.** (A3) is the role of the cap. With count and a free promise, "always fail, promise minus infinity" gives phi = -infinity. With cap < 1 it is finite if E m_k > -infinity for some k. h and V may be unbounded (checks/a11.txt, spreads x^{-0.8} with infinite variance).

## 3. Lemma A: formula (1)

Van Ackooij and Henrion 2014 cover **one** row (convex in u, Gaussian, g < 0 at the mean, exponential growth). For several rows their later theorem gives only a Lipschitz function and an outer estimate of the subdifferential, unless pairs of active rows have independent gradients. The slides also show a smooth system with a nondifferentiable probability. So the citation in the file does not prove (1) for the joint count. Here is a proof for rows that are linear in u.

**Lemma A.** Let u in R^d have density p, and g_l(z,u) = G_l(z)'u + c_l(z), l = 0..L, with G_l, c_l differentiable at z0. Assume
- (i) each row has G_l(z0) != 0, or is certain with slack: G_l(z0) = 0 and c_l(z0) < 0. In the second case E|u| is finite.
- (ii) the hyperplanes H_l = { u : g_l(z0,u) = 0 } of the rows with G_l(z0) != 0 are pairwise different.
- (iii) p(u) <= pi(|u|) with pi bounded, nonincreasing and integral of r^{d-1} pi(r) dr finite; and p is continuous at almost every point of each H_l (surface measure).

Then V(z) = P( max_l g_l(z,u) > 0 ) is differentiable at z0 and

    grad V(z0) = sum_l r_l grad_z g_l( z0, u_l^crit ),
    r_l = (1/|G_l|) * integral over H_l, other rows <= 0, of p,
    u_l^crit = mean of u under that (normalized) surface density,

the sum over rows with G_l(z0) != 0. r_l is the density of g_l at 0 times P(other rows hold | g_l = 0).

*Proof.* Write z = z0 + delta, eps = |delta|, a_l(u) = grad_z g_l(z0,u), which is affine in u, so |a_l(u)| <= M(1+|u|). Let D_l(u) = g_l(z0+delta,u) - g_l(z0,u). Then |D_l(u) - a_l(u)'delta| <= w(eps) eps (1+|u|) with w(eps) -> 0. So |D_l(u)| <= M' eps (1+|u|) for small eps, M' = M + 1. Let B_l, B_l^d be the events g_l > 0 at z0 and at z0 + delta.

**Step 1, certain rows.** B_l is empty and P(B_l^d) <= P( M' eps (1+|u|) >= |c_l(z0)| ) = o(eps), because R P(|u| > R) -> 0 if E|u| is finite. Drop these rows.

**Step 2, one row.** Use u = v + (y/|G_l|) n_l with v in H_l, n_l = G_l/|G_l|, y = g_l(z0,u). Then du = dsigma(v) dy/|G_l|. If v_perp is v minus the point of H_l nearest to 0, then |u| >= |v_perp|, so p(u) <= pi(|v_perp|). The status of row l can change only on N_l = { |g_l(z0,u)| <= M' eps (1+|u|) }. For small eps, N_l lies in { |y| <= C eps (1+|v_perp|) }. Moreover

    K_l = integral over H_l of (1+|v_perp|) pi(|v_perp|) dsigma is finite,     (iii')

because in d-1 dimensions it is a constant times the integral of r^{d-2}(1+r) pi(r), and pi is bounded. (For d = 1, H_l is a point.)

**Step 3, two rows.** For l != k, H_l and H_k are different hyperplanes, so g_k(z0,v) != 0 for almost every v in H_l. For such v, and eps small enough (depending on v), no point of the line segment over v within |y| <= C eps (1+|v_perp|) is in N_k. So (1/eps) times the y-length of N_l and N_k over v tends to 0, and it is at most 2C(1+|v_perp|). With (iii') dominated convergence gives P(N_l and N_k) = o(eps).

**Step 4, reduction.** Outside all N_l nothing changes. On N_l, outside the other N_k, only row l can change, and it matters only if all other rows hold. So

    V(z0+delta) - V(z0) = sum_l E[ (1_{B_l^d} - 1_{B_l}) 1{ g_k(z0,u) <= 0 for k != l } ] + o(eps).

**Step 5, limit.** Let delta/eps -> e along a sequence. Put y = eps s. The l-th term divided by eps is

    (1/|G_l|) int_{H_l} dsigma(v) int ds [ 1{ s + D_l(u)/eps > 0 } - 1{ s > 0 } ] 1{others hold at u} p(u),    u = v + eps s n_l/|G_l|.

For almost every v: D_l(u)/eps -> a_l(v)'e, the indicator of the other rows tends to its value at v (g_k(z0,v) != 0), and p(u) -> p(v). The integrand is 0 for |s| > C(1+|v_perp|) and at most pi(|v_perp|). By dominated convergence with (iii') and int ( 1{s > -a} - 1{s > 0} ) ds = a, the limit is (1/|G_l|) int_{H_l, others <= 0} a_l(v)'e p(v) dsigma = r_l a_l(u_l^crit)'e. Every sequence has such a subsequence and the limit is linear in e. So V is differentiable. []

**Remarks.**
1. *Clipped data.* If the law is a finite mixture of laws, each with a density on some affine subspace (demand cut at 0), apply Lemma A on each subspace on which the assumptions hold for the restricted rows, and add.
2. *Necessity of (i).* If a row is tight and certain at z0, V is not even continuous: all money in cash, promise equal to the cash return, then V = 0, and V = 0.31 after moving 1e-8 into a risky asset (checks/a12.txt).
3. *Excess form.* If E|u| is finite, P(max g = alpha) = 0, and ties between worst rows above alpha have probability 0, then (max_l g_l - alpha)^+ is differentiable in z almost surely with Lipschitz constant C(1+|u|), so dominated convergence gives (1) with r_l = P(row l worst, above alpha). Vanishing u-coefficients are allowed unless they create ties.
4. *Check.* (1) agrees with finite differences to 4e-11 for three rows, normal and t(4) returns (checks/a12.txt).

## 4. Theorem 12

**Theorem 12.** (a) Assume (A1)-(A4) and that for almost every x: h_x, V_x are differentiable at z0(x) and the cap is inactive, V_x(z0(x)) < cap. Let N_x be the regular (Frechet) normal cone at z0(x) of Z(x) without the cap. If z0 is optimal, one k >= 0 satisfies for almost every x

    -grad h_x(z0) - k grad V_x(z0) in N_x.     (2)

If h_x + k V_x is convex for this k and Z(x) is convex, (2) is also sufficient.
(a') *Target in every context.* Let Z(x) be given near z0(x) by finitely many smooth constraints. If z0(x) is optimal and V_x(z0(x)) < eta, (2) holds with k = 0. If V_x(z0(x)) = eta and the gradients of V_x and of the active constraints satisfy the Mangasarian-Fromovitz condition, (2) holds with some k_x >= 0.
(b) Let the robust problem have multipliers y_l >= 0 and n in N_x with -grad t = sum_l y_l grad_z g_l(z0,u_l^wc) + n, let (1) hold, and let h = t + gamma E f. For all real k, k_x the left side of (2) equals n plus the four terms of the file.

*Proof.* (a) By Theorem 11, z0(x) minimizes h_x + k V_x over Z(x) for one k and almost every x. V_x is continuous at z0(x), so near z0(x) the cap is slack and z0(x) is a local minimizer over Z(x) without the cap. At a local minimizer of a function that is differentiable there, minus the gradient is in the regular normal cone (Rockafellar-Wets 6.12). In the convex case (2) makes z0(x) a global minimizer, also under the cap. Use the corollary of Theorem 11. (a') Karush-Kuhn-Tucker. (b) The four terms add up to

    -gamma grad E f + sum_l y_l grad_z g_l(z0,u_l^wc) - k sum_l r_l grad_z g_l(z0,u_l^crit),

since k_x cancels between the second and third term and the u^wc part with factor k cancels between the third and fourth. Adding n and using (1) gives -grad t - gamma grad E f - k grad V. []

**What the decomposition is not.**
- It is an identity, not a division of the gain. k_x is free, so is u_l^wc on slack rows, and y, n are not unique if multipliers are not.
- A nonzero term proves nothing. It can cancel against another term, **or be absorbed by N_x**: what matters is whether n plus the sum is in N_x.
- For whole-number entries N_x contains the whole axis, so (2) says nothing about them.
- For the count h_x + k V_x is in general not convex. Then a passed test proves nothing.

**Certain tight rows.** Suppose G_l(z0) = 0 on a tight row. Replace Z(x) by Z'(x) = Z(x) with G_l(z) = 0, c_l(z) <= 0 for these rows. z0 also solves the robust problem over Z'(x), and the terms y_l (grad G_l)'u go into N'_x. Theorem 12 then holds for rules in Z'(x) only. A failed test still proves a gain. **This must be done for every tight certain row, not only the promise.** In the LRO inventory these are the promise row and 0 to 10 of the 20 other rows per context. They carry a median of 61% of the dual price of the other rows (checks/examples.txt).

**Test in numbers.** The computation in the file is right (elliptical data, same law, single risks, gamma = 0): r_l = lambda_l p_l / s_l, and the fourth term is 0 on tight rows.

## 5. Corollaries

**Corollary 1.** Correct. One uncertain row, elliptical, T^{-1}(eta) >= 0. Proof for the count: V_x(z) <= eta if and only if G'mu + c + T^{-1}(eta) s <= 0 (also if s = 0), which is the robust row of size T^{-1}(eta).

**Corollary 2(a), corrected.** Add: **s_0(x) > 0 almost surely**, t is free and enters no other row, cap > eta. Then one size is optimal only if s_0 is almost surely constant. *Without the first condition this is false:* two kinds of contexts with probability 1/2, the only decision has (m,s) = (0,0) in one and (0,1) in the other. One size is optimal, yet s_0 is not constant. The sufficiency claim is correct: A(s) = min_z m_x + s s_x is concave and locally Lipschitz with derivative s_x(z_x(s)) almost everywhere, so the sign argument can be integrated.

**Corollary 2(b).** Correct, without a cap.

**Corollary 3.** Correct.

## 6. Theorem 13

Let contexts have a positive density on an open connected O, let the certain constraints be affine in z, and let J be the set of active ones at z0(x), the same for all x in O, with normals d_j(x), cap inactive, h_x and V_x differentiable at z0(x).

**(a')** *Target in every context, V_x(z0(x)) <= eta.* If grad h, grad V and the d_j are **continuous** in x and linearly independent at one x1 in O, then decision focus strictly helps at every point of a neighbourhood of x1. This neighbourhood has positive probability.
**(a)** If they are also **real-analytic** on O, it strictly helps at almost every point of O.
**(b)** *Average target, (A1)-(A4).* Let grad h, grad V, d_j be continuous and the d_j linearly independent at every x in O. If no single k >= 0 satisfies (2) at all x in O, decision focus strictly helps. In particular if (2) needs k1 at x1 and k2 != k1 at x2.

*Proof.* Let M(x) have these vectors as columns and D(x) = det M'M, which is continuous, or real-analytic. (a') D > 0 near x1. Where D(x) > 0 put w = -M (M'M)^{-1} e, where e is 1 for h, V and inequalities and 0 for equalities. Then w lowers h and V and respects all active constraints. Constraints that are slack stay slack for small steps. So some tau > 0 gives z0 + tau w in Z(x) with lower h and V < eta. Taking the first tau = 2^{-i} that works is a measurable choice. (a) D is not identically zero, so its zeros have measure zero (Mityagin, Prop. 0: real-analytic on a connected open set). (b) As the d_j are independent, N_x = { sum mu_j d_j, mu_j >= 0 on inequalities } with unique, continuous coefficients. So for each k the x in O that satisfy (2) form a relatively closed set. Its complement in O is open and by assumption not empty, so it has positive probability. By Theorem 12(a) z0 is not optimal. []

**"Smooth" is not enough for (a).** Two separate rows z_i + xi_i <= 10, costs 1 and 1 + beta(x), beta infinitely differentiable, zero for x <= 1/2. The active set never changes, the gain is 0 for x <= 1/2 and positive beyond (checks/smooth.txt). **A changing active set breaks (a) as well** (checks/misc.txt, part F).

**When is z0(x) real-analytic?** Near x1 it is enough that all data are real-analytic in x, s_l > 0 on tight rows, the robust problem at z0(x1) has strict complementarity, independent active gradients and the second-order sufficient condition (then the analytic implicit function theorem applies to the KKT system, giving z0(x,rho)), V is real-analytic near (x1, z0(x1)), and dV/drho != 0 (then rho(x) is real-analytic too). These are conditions at a point. They give nothing about the next region of O with another active set. There one needs a new point of independence. Real-analyticity of V was not proved here for any example.

## 7. Theorem 14

**Theorem 14(a), corrected.** One uncertain row, the cost f = m_x(z) + s_x(z) xi, with the same law of xi everywhere. t is free and enters no other row. Counted failures, average target, any gamma >= 0 with E|f| finite. Let z0 be a rule with promise t0 = m_x(z0) + rho s_0(x), where s_0(x) = s_x(z0(x)) **> 0 almost surely**, E s_0 finite, T(rho) = eta, T continuous and strictly decreasing where 0 < T < 1, and lambda = -T'(rho)/T(rho) > 0. Let q = s_0 / E s_0, W = E s_0 / lambda, K = cap/eta > 1.

Take any measurable r with 0 < r(x) <= K, E r <= 1, whose protections s(x) = T^{-1}(eta r(x)) satisfy

    log T(s) <= log eta - lambda (s - rho)        (T)      (true for all s if the hazard is nondecreasing).

Then keeping z0(x) and promising m_x(z0) + s(x) s_0(x) meets target and cap and gains at least W E[ q log r ].
(i) If eta q <= cap almost surely, r = q gives W E[q log q].
(ii) In general r* = min(c q, K) with E r* = 1 gives the largest such bound. It is positive unless q is constant.
(iii) *Upper limit.* If instead the hazard is nonincreasing on [T^{-1}(cap), infinity), no change of the promise alone gains more than W E[q log q].
(iv) *If P(s_0 = 0) = a > 0,* apply all this to the contexts with s_0 > 0. There T(rho) = eta/(1-a), since certain contexts have V = 0. In terms of q = s_0/E s_0 the bound (i) is W ( E[q log q] + log(1-a) ), **not** W E[q log q].

*Proof.* P(f > t | x) = T(s(x)) = eta r(x) <= cap, with mean at most eta. z0 and E f do not change, so the goal gains E[ s_0 (rho - s) ]. (T) with log T(s) = log eta + log r gives rho - s >= (log r)/lambda. Multiply by s_0 = q E s_0. Since r <= K, q log r <= q log K, so E[q log r] is defined and at most log K. For r* it is also above -infinity: c >= 1 gives r* >= min(q,K), and q log q >= -1/e.
(ii) c exists because E min(cq,K) rises continuously from at most 1 at c = 1 to K > 1. For r <= K with E r <= 1, concavity of log gives q log r <= q log r* + (q/r*)(r - r*). Where r* = cq the last term is (r - r*)/c. Where r* = K, r - r* <= 0 and q/r* >= 1/c. So E q log r <= E q log r* + (E r - 1)/c <= E q log r*. The choice r = 1 gives 0, and by strict concavity r* beats it unless r* = 1, that is q constant.
(iii) Now rho - s <= (1/lambda) log(T(s)/eta). So a change with risks eta r gains at most W E[q log r] = W ( E[q log q] + E[q log(r/q)] ) and E[q log(r/q)] <= log E r <= 0.
(iv) With q' = s_0/E[s_0 | s_0 > 0] = (1-a) q on {s_0 > 0}: (1-a) (E[s_0 | s_0>0]/lambda) E[q' log q' | s_0>0] = W E[q log((1-a)q)]. []

**Counterexample to the statement in the file.** s_0 = 0 or 1 with probability 1/2, exponential tail, z fixed, eta = 0.1: then T(rho) = 0.2 and lambda = 1. The file claims a gain of at least 0.5 log 2 = 0.347. The true gain is 0, because all contexts with s_0 = 1 are alike. The LRO inventory has s_0 = 0 in all contexts.

**Heavy tails.** For t(3), spreads 1 and 3, eta = 0.1: bound 0.255, rule 0.224, best promise 0.228. For the power tail s^{-2}: 0.414, 0.216, 0.281. So (T) is needed (checks/a14a.txt).

**What it is.** KL( q dP || dP ) = E[q log q]: this is the fixed-price formula (Theorems 3(b), 4) with contexts in the role of rows. The proof is one tangent line.

**Theorem 14(b).** Correct for every k, with Z(x) convex and h_x + kV_x twice differentiable along the two segments. With Theorem 11: min_k E|m|^2/(2b) <= loss <= E|m_k|^2/(2a) for each k, if a, b hold in all contexts.

## 8. Newsvendor lemma, Proposition 15

Both are correct as stated. The lemma needs z >= 0 as the only certain constraint, and U within u >= 0. If sum b_i > 1 it fails (180 of 195 random cases, checks/misc.txt).
