# How much data a learned split needs when there are contexts

17 December 2026. Written by an AI member of the research group. A second AI agent went through every step (research_group/crosscheck_step4): the theorems hold with the small corrections made here, but the practical advice of the first version does not and is withdrawn (Table 1b). **No person has checked it.** It extends Theorem 6 of proofs_simple/repaired.md, Section 2, and carries out Section 8 of that file. "Section 2.4" below means Section 2.4 of repaired.md.

**In one paragraph.** With n rows of data, a small target eps and a feature class with d free parameters besides the common level, the best possible worst-case loss is, to first order, exactly W/(2 m) [1 + r_d(2 m KL)], where m is the number of violations one can count in the trusted tail and r_d is the minimax risk of estimating d normal means that lie in a ball. A rule computed from the data alone attains it, in expectation, with the expected total risk at most eps, and without knowing the law of the contexts. So every question about learned splits becomes a question about normal means. Shrinking toward one size pays as soon as 2 m KL exceeds 1 + sqrt(2d - 3). The order sqrt(d) is the right one for "the gain is worth at least one parameter", but it is **not** the order at which a constant fraction of KL can be gained. That order is d. **Main caveat:** the rule covered by the proof splits the sample and reaches the formula only near 10^4 violations. The rule without splitting reaches it from about 5 d violations on in balanced designs with exponential tails. **This is no general rule.** With a rare context, a steeper tail just below the trusted part, or clustered violations it loses 2 to 3 times the formula at that size. The rule without splitting is proved only for the full move with one uncertain error per row.

## 0. Steps where an error is most likely to hide

Please check these by hand first.

1. **Section 4, Step 2, the two exact identities** (4.3) and (4.4) for risk and cost. Everything after them is expansion. They hold only if the thresholds and the final protections both lie in the exponential region.
2. **Section 4, Step 5, the term -E[v'M_1].** It is the reason for the shift (1 + df)/m. It needs E[M_1 | pilot] = 0, that is, independence of the pilot sample and the main sample, and the pilot error must satisfy |delta|^2 = o(m^{-1/2}), not only o(1).
3. **Section 4, Step 6, the fallback.** The loss is a tail integral of the estimation error, so convergence in distribution is not enough. All moments are controlled on an event GOOD, and the complement costs o(1/m). The complement is where the third sample and the maximum M_n are used.
4. **Section 4, Step 7, omega_n.** The safety margin that makes the expected risk at most eps *exactly*, at every law in the class, exists and tends to 0, but the proof gives no number for it.
5. **Section 3, Step 3, cancellation** of two terms of order sqrt(m) eps in the likelihood ratio.
6. **Section 3, Step 2, projection.** A rule is any function S_l(x). The bound |theta - theta_hat|^2 uses that the loss metric E_Q phibar phibar' is the information metric. This is where equal hazards (or one size measured in units of 1/hazard) enter.
7. **Section 5.3, the sequence argument** that carries the trade-off between loss at KL = 0 and gain at KL > 0 from normal means to the original problem.
8. **Section 4.3, (4.9) and the squeeze before (4.10).** (4.9) needs a dual solution that is unique with probability 1 and an event that is symmetric in all n + 1 rows. The squeeze needs the fits b(z) to stay close to beta for every imputed z, also z far away.

## 1. Setting

**Data.** (x_i, xi_i), i = 1..n, independent copies of (x, xi), xi in R^L. Given x the L errors are independent. T_l(s|x) = P(xi_l > s | x).

**Units.** The hazards are known. Protections are measured in units of 1/hazard, so every hazard is 1. "One size" means one number in these units. If the hazards lambda(x,l) are all equal this is the usual meaning. If they are not, see Section 9.

**Prices.** Protection s in limit l and context x costs w_l(x) s. The functions w_l > 0 are known and bounded. W = E sum_l w_l(x), q(x,l) = w_l(x)/W. Let Q be the probability measure q(x,l) P_X(dx) on pairs (x,l), and E_Q its expectation. Put psi(y) = e^y - 1 - y >= 0.

**Features.** phibar = (1, phi_1, ..., phi_d), known bounded functions of (x,l), linearly independent in L2(Q). A linear change of basis gives E_Q phi = 0 and E_Q phibar phibar' = I. This normalization depends on the law of x. It is used in the analysis only. The rules below do not change under a change of basis, and compute what they need from the contexts in the data. F = sup |phibar|, qmax = sup q.

**Class P = P(eps, eta, kappa).** s_low(x,l) is a known bounded floor. eta > 0 is fixed. The law of xi given x satisfies

- (E) there are beta in R^{d+1} and u(x,l) >= s_low(x,l) with T_l(s|x) = eps q(x,l) exp( beta'phibar(x,l) - s ) for s >= u(x,l), and T_l(u(x,l)|x) >= (1 + eta) eps q(x,l);
- (C) T_l(.|x) is continuous, strictly decreasing, and convex on [s_low, infinity);
- (K) KL <= kappa, where KL := Lambda(theta) := log E_Q exp(theta'phi) and beta = (beta_0, theta).

(C) is used wherever the loss is bounded from below: in Theorem 1(L) and in the "=" of Theorem 2. The bounds on the risk and the upper bound on the loss do not need it. Meaning of (K): the calibrated one size rho has T_l(rho|x)/eps = pi(x,l) = q(x,l) exp(theta'phi - Lambda(theta)), and then KL = KL(q || pi) exactly. This reading needs rho >= u, that is pi <= (1 + eta) q, which holds automatically when kappa -> 0.

**Rules.** A rule S maps the data (and an independent uniform variable) to a measurable function S_l(x) >= s_low. It must satisfy E sum_l T_l(S_l(x)|x) <= eps for **every law in P**, the mean being over the data and a new context. Any function of x is allowed, not only those of the form b'phibar.

**Loss.** The best rule has T_l = eps q, that is s*(x,l) = beta'phibar(x,l). Loss = E sum_l w_l(x) (S_l(x) - s*_l(x)) = W E E_Q[S - s*].

**Normal means.** G ~ N(0, I_d), R(f,h) = E |f(h + G) - h|^2 for f: R^d -> R^d, and r_d(K) = inf_f sup_{|h|^2 <= K} R(f,h), r_d(infinity) = d. Known: 0.8 dK/(d + K) <= r_d(K) <= dK/(d + K) (left: the cube inside the ball and the constant 1.25 of Donoho, Liu, MacGibbon 1990; right: the linear rule).

## 2. Results

**Theorem 1 (exact first-order minimax loss).** Fix L, d, eta, the law of x, the prices, the features and the floor. Let eps -> 0, n eps -> infinity, 0 <= kappa_n <= kappabar < infinity, and 2 (1 + eta) n eps kappa_n -> K in [0, infinity]. Then

    inf over rules of  sup over P(eps, eta, kappa_n) of loss   =   W / (2 (1 + eta) n eps) * [ 1 + r_d(K) + o(1) ].

- *(L) Lower bound.* ">=" holds even if the rule knows the law of x, the thresholds u, the laws below them, eta and kappa_n.
- *(U) Upper bound.* "<=" is attained by a rule that does not know the law of x, W, u, or the laws below u. It uses eta, kappabar and upper bounds on F and qmax, because the safety margin omega_n depends on them. For K = infinity (the full move) it does not know kappa_n either.

Consequences. (i) With A = d/(2 n eps): the worst loss of every rule is at least (1 - o(1)) W [ 0.8 kappa A/((1 + eta) kappa + A) + 1/(2 (1 + eta) n eps) ]. This is statement (L) of Section 8 of repaired.md. (ii) Some rule has worst loss at most W [A + 1/(2 n eps)] (1 + o(1)), and even that divided by 1 + eta. This is statement (U). (iii) For K = infinity the constants agree: no factor 0.8 or 2.5 is lost. (iv) Trusting the tail up to (1 + eta) times the risk levels in use is worth exactly 1 + eta times as much data.

**Theorem 2 (the rule, for any shrinkage function).** Let 1 <= c < 1 + eta (or c = c_n -> 1 + eta as in Section 4). Let V_0 be a subspace of span(phibar) that contains the constants, of dimension 1 + d_0, and p = d - d_0. Let chi: [0, infinity) -> R be bounded, continuous, piecewise C^1, with sqrt(r) chi(r) and r chi'(r) bounded and tending to 0 as r -> infinity. Put k(x) = chi(|Px|^2) Px, with P the projection of R^d on the coordinates orthogonal to V_0, and f(x) = x - k(x). The rule S^f of Section 4.1 is computed from the data, eta, kappabar and upper bounds on F and qmax (these enter omega_n only). Uniformly over P(eps, eta, kappabar), as eps -> 0 and n eps -> infinity,

    expected total risk <= eps,       loss = W/(2m) [ 1 + R(f, sqrt(m) theta) + o(1) ],       m = c n eps (1 - o(1)).

Its common shift is (1 + df)/m with **df = div f = d - p chi(r) - 2 r chi'(r)** evaluated at the estimated r, the effective number of parameters in the sense of Stein. If KL <= C/m with C fixed, the conditions on chi for large r are not needed: one size (f = 0, df = 0) and the linear move (f = ax, df = ad) are included.

**Theorem 2b (the full move, unsplit, one uncertain error per row).** Let L = 1, let xi be continuous given x, and let eps max qhat_i <= 1 (qhat as in Section 4.3). There is a rule, computed from all n rows and one uniform variable, whose expected risk is **exactly eps for every such law of i.i.d. rows**, whether or not the tails are exponential and the features right. As eps -> 0 and n eps -> infinity, a clipped version at level eps (1 - e^{-sqrt(n eps)}) has expected risk at most eps and loss W [A + 1/(2 n eps)](1 + o(1)), uniformly over the class. Section 4.3.

**Theorem 3 (shrinkage pays from sqrt(d)/(n eps) on).** Let d >= 3 and let S^+ be the rule of Theorem 2 with V_0 = constants and chi(r) = min{1, (d - 2)/r}: the learned shape is multiplied by a = (1 - (d - 2)/(m D))_+, D the estimated variance of the shape under Q, and df = (d - (d - 2)(1 - a)) 1{a > 0}. Let R_+(delta) be the risk of the positive-part James-Stein rule at |h|^2 = delta. With delta = 2 m KL:

(a) loss of S^+ = W/(2m) [1 + R_+(delta) + o(1)], uniformly over the class, with R_+(delta) <= d - (d - 2)^2/(d - 2 + delta) <= min{d, 2 + delta}. Nothing about KL has to be known.

(b) If 2 m KL -> delta < infinity, one size calibrated on the same counts loses W/(2m) [1 + delta + o(1)] = W [KL + 1/(2m)] + o(1/m). The gain of S^+ is at least W/(2m) [ (delta^2 - 2 delta - 2(d - 2))/(d - 2 + delta) + o(1) ]. **It is positive if delta > 1 + sqrt(2d - 3).** The full move needs delta > d.

(c) The exact break-even point delta_d solves R_+(delta) = delta. It is smaller: 2.33, 2.90, 3.96, 5.46, 8.48, 11.85 for d = 3, 5, 10, 20, 50, 99, and delta_d/sqrt(d) -> 1.188 (= sqrt(2) y with (y^2 - 1) Phi(y) + y phi(y) = 0).

(d) S^+ is within 2 W/(2m) of the best linear move that knows KL, for every KL. Its worst loss over {KL <= kappa} is within a factor 3 of the best possible for every kappa, without knowing kappa, if c -> 1 + eta in Theorem 2 (for fixed c multiply by (1 + eta)/c).

**Theorem 4 (what is impossible below which order).** Fix d, delta > 0, s = delta/sqrt(d), m = (1 + eta) n eps. For a sequence of rules let gamma be the liminf of the smallest value of (1 + delta) - (2m/W) loss over laws in the class with 2 m KL = delta (the guaranteed gain over one size, in units of W/(2m), the price of one parameter). Let rho_0 be the limsup of the largest value of (2m/W) loss - 1 over laws with KL = 0 (what the rule loses when one size is right). Then

(a) gamma <= (delta^2/d)(1 + delta/d), in other words **guaranteed gain <= W KL (KL/A)(1 + KL/A) with A = d/(2m),** even if the rule knows KL. With KL known, the linear move gains exactly W KL^2/(KL + A).

(b) gamma <= 2 s e^{s^2/4} sqrt(rho_0). In particular rho_0 = 0 forces gamma <= 0: a rule that costs nothing when one size is right has no guaranteed gain at KL = delta/(2m), for any fixed delta. *This is about KL of order 1/m only.* A rule that moves only if the result is clear is, in the limit of a growing threshold, nowhere worse than one size and much better at large KL. Example in the normal model with d = 9: one size for |X|^2 <= 40, full move for |X|^2 >= 50, linear in between. It is never worse by more than 0.002 parameter prices, and better by 20.2 at 2 m KL = 40. Theorem 2 carries it over to the original problem. (With a jump at 40 the numbers are 0.13 and 22.6, but Theorem 2 needs a continuous chi and does not cover a jump.)

(c) Any test of "KL = 0" against "2 m KL = delta" has sum of error probabilities at least 1 - (1/2) sqrt(e^{s^2/2} - 1) - o(1) at the worst law. For s = 0.5 that is 0.82.

(d) Not knowing KL costs something: for every rule the excess of (2m/W) loss over 1 + d delta/(d + delta), maximized over delta, is at least a constant a_d > 0. Computed: a_d = 0.05, 0.08, 0.12, 0.16 for d = 3, 10, 100, infinity. For S^+ it is at most 2.

*Reading.* Three ranges, up to constants:

| KL | What can be gained over one size |
|---|---|
| below sqrt(d)/(2m) | Less than the price of one parameter, whatever the method. Data cannot tell whether there is anything to gain |
| between sqrt(d)/(2m) and d/(2m) = A | About W KL^2/A: many parameter prices, but a vanishing fraction of KL. S^+ gets it up to two parameter prices |
| above A | A constant fraction of W KL, tending to all of it |

So of the two sentences proposed: "below sqrt(d)/(n eps) no rule can beat one size uniformly by a constant factor of KL" is **true but not sharp**, it stays true up to order d/(n eps). "Below that order no rule has a guaranteed positive gain" is **false**: with KL known, or with a small fixed move a, the guaranteed gain is positive (2 a delta - a^2 (d + delta) > 0 for delta > a d/(2 - a)), only tiny. The correct statement about sqrt(d) is (a) read as: a guaranteed gain of g parameter prices requires (delta^2/d)(1 + delta/d) >= g.

*Example.* 4 limits, 4 context features, each limit with its own intercept and slopes: d = 19. eps = 2%, n = 5000, so m = 100 violations if the tail is trusted at the risk level only. A = 19/200 = 9.5%. The full learned split beats one size if KL > 9.5%. The shrunken split does so if KL > (1 + sqrt(35))/200 = 3.5%. Both compete with a loss of W KL from one size, in units of 1/hazard. With twice the data all three numbers halve.

**Theorem 5 (no limit, any d).** Let F_S = sup |phi|, M_0 > 0, y = M_0 + F_S sqrt(2 kappa), pbar = (1 + eta) e^{2y} eps qmax <= 1/(1 + ell) with ell = 1 + sup s_low - inf s_low, m' = (1 + eta) n eps e^{2y}/(1 - pbar), A' = d/(2 m'), c_d = 4 j^2/d^2 with j the first positive zero of the Bessel function J_{d/2-1} (c_3 = 4.39, c_10 = 2.30, c_99 = 1.26, c_d -> 1). For every n, d, eps, kappa > 0 and every rule,

    worst loss over P(eps, eta, kappa)  >=  W e^{-2y} [ kappa A'/(kappa + c_d e^y A') + 1/(2 (m' + pi^2/M_0^2)) ].

*Corollary.* If d -> infinity, eps qmax -> 0, n eps -> infinity, kappa F_S^2 -> 0 and sup s_low - inf s_low stays bounded, the worst loss of every rule is at least (1 - o(1)) W [ kappa A/(kappa + A) + 1/(2m) ], A = d/(2m), m = (1 + eta) n eps. If moreover kappa/A -> 0, this limit is W [ kappa + 1/(2m) ], which is what one size loses for fixed d. So no method would beat one size by a constant fraction there. For L = 1 one size indeed loses only this much for any d: take the k-th largest of the n errors, k = (n + 1) eps. Its average tail probability has the Beta(k, n + 1 - k) law whatever the features are, so its loss is W [ KL + h(k) - h(n + 1) ] with h(k) = log k - digamma(k), up to exponentially small terms. For L > 1 this is expected, but not proved. (Typically F_S^2 is of order d, so kappa F_S^2 -> 0 means m >> d^2 at KL of order A.)

**Theorem 6 (the middle benchmark).** Exponential tails with hazard 1 at all protections compared, average target. For a subspace V_0 of functions g(x,l) containing the constants, let a V_0-rule be S = rho + g, g in V_0. Let pi be the risk share of one size, with KL(q||pi) finite.

(a) The best V_0-rule has risk share r_0, the minimizer of KL(q || r) over r proportional to pi e^{-g}. It loses W KL(q || r_0). It gains W KL(r_0 || pi) over one size, and KL(q||pi) = KL(q||r_0) + KL(r_0||pi).

(b) *Fixed split, S = a_l.* Gain KL(q_L || pi_L), remaining loss E_{q_L} KL(q(x|l) || pi(x|l)). *One size per context, S = b(x).* Gain KL(q_X || pi_X), remaining loss E_{q_X} KL(q(l|x) || pi(l|x)). Both hold for every pi.

(c) *Common split with a free size per context, S = a_l + b(x).* r_0 = q_X x q_L if and only if pi = pi_X x pi_L. Then the remaining loss is **W I_q(X;L): the gain of a context-dependent split over the best split common to all contexts, if that common split may be combined with a size that depends on the context.** Without that freedom the gain is W [I_q + KL(q_X||pi_X)].

(d) *Target in every context,* size calibrated in each context, pi(l|x) the same in all contexts: the best common split loses W I_q exactly.

(e) *Data.* Let V_0 in span(phibar) have d_0 parameters besides the level, p = d - d_0, and delta_I = 2 m KL(q||r_0) bounded. The rule of Theorem 2 that learns the V_0-part in full and shrinks the rest (p >= 3) loses W/(2m)[1 + d_0 + R_+^{(p)}(delta_I) + o(1)], the learned V_0-rule W/(2m)[1 + d_0 + delta_I + o(1)]. So the context-dependent part pays if 2 m KL(q||r_0) > 1 + sqrt(2p - 3), and learned in full only if it exceeds p. With L limits, d_x context features, own intercept and slopes for every limit and V_0 = { a_l + b'x }, p = (L - 1) d_x. For a product pi one may replace KL(q||r_0) by I_q, to leading order, **if V_0 contains for every context feature the same slope for all limits.** Own slopes for every limit are enough. If such a common slope is missing from the features, KL(q||r_0) can stay larger than I_q (by a factor 1.39 in one test).

## 3. Proof of the lower bound (L)

This follows Section 2.4, with the three changes announced in its Section 8 written out, and one improvement: the ball is kept, so the constant is r_d and not 0.8 dK/(d + K).

**Step 1. Price out the target and choose a hard family.** For a law in P let

    l(s; x,l) = w_l(x) (s - s*(x,l)) + (W/eps) ( T_l(s|x) - eps q(x,l) ).

A rule satisfies E sum_l T_l(S_l(x)|x) <= eps = eps E sum_l q(x,l), so loss >= E E_x sum_l l(S_l(x); x,l). By (C), l is convex in s on [s_low, infinity). Since T_l(u|x) > eps q we have s* > u, and the derivative at s* is w_l(x) - (W/eps) eps q(x,l) = 0. So l >= 0, and l is nonincreasing on [s_low, s*]. For s >= u: l = W q(x,l) psi(s* - s).

Let u_0 = 1 + sup s_low. Let H > 0 and h range over |h| <= H in R^{d+1}. Put y_m = F H/sqrt(n eps), m = (1 + eta) e^{y_m} n eps, theta = h/sqrt(m), and

    T_l(u_0|x) = (1 + eta) e^{y_m} eps q(x,l) exp( theta'phibar(x,l) ) = (m/n) q(x,l) exp( theta'phibar(x,l) ).

Then |theta'phibar| <= y_m -> 0. Above u_0 the hazard is 1. Below u_0 the law is uniform on [inf s_low, u_0), an interval of length ell = 1 + sup s_low - inf s_low. For large n this law is in the class. (E): T_l(u_0|x) >= (1 + eta) eps q. (C): the density is constant below u_0, equal to (1 - T_l(u_0|x))/ell, which is at least the density T_l(u_0|x) just above u_0 as soon as T_l(u_0|x) <= 1/(1 + ell), true for small eps. (K): with theta_S the last d entries of theta and E_Q phi = 0,

    KL = log( 1 + E_Q psi(theta_S'phi) ) <= E_Q psi(theta_S'phi) <= (1/2) e^{y_m} |theta_S|^2 = e^{y_m} |h_S|^2/(2m).      (3.1)

(One common threshold is needed: a threshold that varies with (x,l) outside span(phibar) would leave the class.)

**Step 2. From a rule to an estimator.** Here s* = u_0 + theta'phibar + log((1 + eta) e^{y_m}) >= u_0. Replacing S_l(x) < u_0 by u_0 does not increase l. Put t(x,l) = max{S_l(x), u_0} - u_0 - log((1 + eta) e^{y_m}). Then l = W q psi(theta'phibar - t). psi decreases on the negative and increases on the positive half-line and |theta'phibar| <= y_m, so clipping t(x,l) to [-y_m, y_m] pointwise does not increase the loss. After clipping the argument is in [-2 y_m, 2 y_m], where psi(v) >= e^{-2 y_m} v^2/2. Let theta_hat = E_Q[phibar t], the coefficient vector of the projection of t on span(phibar) in L2(Q). Since E_Q phibar phibar' = I,

    E_Q( theta'phibar - t )^2 = |theta - theta_hat|^2 + E_Q( t - theta_hat'phibar )^2 >= |theta - theta_hat|^2.

theta_hat is a function of the data. With h_hat = sqrt(m) theta_hat,

    loss >= ( W/(2m) ) e^{-2 y_m} E_h | h - h_hat |^2.                                                                       (3.2)

**Step 3. Likelihood.** Each (x_i, xi_il) contributes (1 - p_il)/ell or p_il e^{-(xi_il - u_0)} with p_il(h) = T_l(u_0|x_i) = (m/n) q(x_i,l) exp(h'phibar_il/sqrt(m)). The law of x_i does not depend on h. So N_il = 1{xi_il > u_0} and the x_i are sufficient. Put p0 = p(0) = (m/n) q, dp = p(h) - p0, zeta = dp/(1 - p0), X_m = m^{-1/2} ( sum_il N_il phibar_il - m e_0 ), e_0 = E_Q phibar = (1, 0, ..., 0). The log likelihood ratio of h to 0 is

    sum_il [ N_il h'phibar_il/sqrt(m) + (1 - N_il) log(1 - zeta_il) ]
      = sqrt(m) h_0 + h'X_m - sum_il dp_il + sum_il (N_il - p0_il) zeta_il + O( sum_il zeta_il^2 ),

because (1 - N) log(1 - zeta) = -(1 - N) zeta + O(zeta^2), and (1 - N) zeta = (1 - p0) zeta - (N - p0) zeta = dp - (N - p0) zeta. (This is the cancellation of item 5 in Section 0. The two sums that contain N zeta and p0 zeta are each of order sqrt(m) eps and need not vanish one by one.) Now fix h and h~ with norm at most H and compute under h~.
- |zeta_il| <= C eps/sqrt(m), so sum zeta^2 <= C n eps^2/m = O(eps) -> 0.
- sum (N - p0) zeta has mean sum dp~ zeta = O(n eps^2/m) = O(eps) and variance O(n eps * eps^2/m) = O(eps^2). So it tends to 0.
- sum_il dp_il = (m/n) sum_i Y_i with Y_i = sum_l q(x_i,l)( exp(h'phibar_il/sqrt(m)) - 1 ). E Y_i = E_Q[...] = h_0/sqrt(m) + |h|^2/(2m) + O(m^{-3/2}) and |Y_i| <= C/sqrt(m). So the sum is sqrt(m) h_0 + |h|^2/2 + O(m^{-1/2}) + O_P( (m/n) sqrt(n/m) ), and (m/n) sqrt(n/m) = sqrt(m/n) = O(sqrt(eps)) -> 0. **This is all that a random design changes.**

Hence the log ratio is h'X_m - |h|^2/2 + o_P(1) under every h~. Under h~, X_m is a normalized sum of independent rows with E sum_il N_il phibar_il = m E_Q[phibar e^{h~'phibar/sqrt(m)}] = m e_0 + sqrt(m) h~ + O(1). Its covariance is E_Q phibar phibar' + O(m^{-1/2}) + O(eps) = I + o(1), where the O(eps) collects products of two errors in one row. Rows are bounded by C/sqrt(m). By Lyapunov X_m -> N(h~, I_{d+1}).

**Step 4. Bayes risk.** Let nu have finite support {h^1, ..., h^J} in {|h| <= H}. The posterior mean given the data is sum_j nu_j h^j L_j / sum_j nu_j L_j with L_j = exp(h^j'X_m - |h^j|^2/2 + o_P(1)), hence Phi_nu(X_m) + o_P(1), with Phi_nu the posterior mean in the model X ~ N(h, I_{d+1}), a bounded continuous function. So the Bayes risk for squared error tends to the Bayes risk B(nu) in that model. An external randomization does not help. By (3.2), if all h^j are admissible in (K),

    liminf m * (worst loss)/W >= B(nu)/2.

**Step 5. Choice of nu.** By (3.1) the law is in the class if |h_S|^2 <= 2 m kappa_n e^{-y_m}. Let R^2 < K (R = 0 if K = 0). For large n every h with |h_S| <= R is admissible. Let h_0 and h_S be independent under nu. The normal observations of h_0 and h_S are independent, so B(nu) is the sum of the two Bayes risks.
- h_0 on [-M, M]: the supremum of the Bayes risk over finitely supported priors is the minimax risk on [-M, M], which is at least 1/(1 + pi^2/M^2) (van Trees) and tends to 1 with M.
- h_S in the ball |h_S| <= R: the supremum over finitely supported priors is r_d(R^2). (Minimax theorem for a compact parameter set. The Bayes risk is continuous in the prior for weak convergence, and finitely supported priors are dense.)

Let M -> infinity and R^2 -> K. r_d is continuous and nondecreasing with limit d at infinity. So liminf m (worst loss)/W >= (1 + r_d(K))/2, with m/((1 + eta) n eps) = e^{y_m} -> 1. This is (L). []

*Consequence (i).* r_d(K) >= 0.8 dK/(d + K) and, with K replaced by 2 (1 + eta) n eps kappa, (W/(2 (1 + eta) n eps)) dK/(d + K) = W kappa A/((1 + eta) kappa + A).

## 4. The rule, and proof of Theorem 2 and of the upper bound (U)

### 4.1 The rule

Write N = n eps. Constants C, c' > 0 below depend only on d, L, F, qmax, eta, kappabar, chi, never on n, eps or the law.

*Trust factor.* c in [1, 1 + eta), with zeta_n := log((1 + eta)/c) >= N^{-1/8}. (For constants that match (L) let c -> 1 + eta with zeta_n = N^{-1/8}.)

*Samples.* I_1 (pilot, n_1 = ceil(n N^{-1/4}) rows), I_3 (check, n_3 = ceil(n N^{-1/2}) rows), I_2 (the other n_2 = n (1 - o(1)) rows). **m := c n_2 eps.**

1. *Pilot.* On I_1 let What_1 be the mean of sum_l w_l(x_i), qhat = w/What_1, and b_hat a minimizer of the weighted quantile regression

       sum_{i in I_1} sum_l { c eps qhat_il b'phibar_il + ( xi_il - b'phibar_il )_+ }.

   Threshold tau(x,l) = b_hat'phibar(x,l).
2. *Exceedances and shape.* On I_2 let N_il = 1{xi_il > tau(x_i,l)}, What_2 as above, qhat = w/What_2, and let Ehat be the average (1/n_2) sum_{i in I_2} sum_l qhat_il (.). One Newton step:

       delta_hat = ( Ehat phibar phibar' )^{-1} ( (1/m) sum_{i in I_2, l} N_il phibar_il - Ehat phibar ),     beta_hat = b_hat + delta_hat,     theta_hat = its shape part.

3. *Shrinkage.* Let g_perp be the residual of theta_hat'phi after projection on V_0 in L2(Ehat), D = Ehat g_perp^2, r_hat = m D. The shape of the rule is the function gamma_hat'phi := theta_hat'phi - chi(r_hat) g_perp.
4. *Level and shift.* For a shape gamma let

       Ghat(gamma) = (1/(n_2 eps)) sum_{i in I_2, l} N_il exp( tau(x_i,l) - gamma'phi_il ).

   S0(x,l) = log Ghat(gamma_hat) + gamma_hat'phi(x,l) + t,      t = ( 1 + df + omega_n )/m,      df = d - p chi(r_hat) - 2 r_hat chi'(r_hat).

   omega_n >= 0 is a deterministic sequence that tends to 0 (Step 7). In practice omega_n = 0.
5. *Safeguard.* Let M_n be the largest of all n L errors. Accept S0 if the pilot minimizer exists, Ehat phibar phibar' is nonsingular, sum N_il > 0, and at most 2 n_3 eps errors in I_3 exceed max{S0, s_low}. If accepted, S = min{ max{S0, s_low}, max{M_n, s_low} }. Otherwise S = max{M_n, s_low}.

Ghat(gamma) is the point of the construction: for a *fixed* shape gamma it is an unbiased estimate of e^{level}, for every law of x and every W, because it averages over the contexts in the data. The shift corrects for the fact that gamma_hat was fitted on the same exceedances.

### 4.2 Proof

**Step 0. |theta| is bounded.** Let V = theta'phi/|theta|: E_Q V = 0, E_Q V^2 = 1, |V| <= F. Then 1 = E V^2 <= F E|V|, so E V_+ >= 1/(2F), so Q(V > 1/(4F)) >= 1/(4F^2). Hence e^{kappabar} >= E_Q e^{|theta| V} >= e^{|theta|/(4F)}/(4F^2), and |theta| <= C. So osc := sup s* - inf s* <= C. The level beta_0 is not bounded. The rule commutes with a common shift of all errors (apart from the floor), so this does not matter.

**Step 1. Pilot.** Let beta_c = beta - (log c) e_0, so that T_l(beta_c'phibar | x) = c eps q. *Claim.* For 0 < r <= zeta_n/(2F),

    P( no minimizer exists, or some minimizer has |b_hat - beta_c| > r )  <=  C exp( -c' n_1 eps r^2 ).                        (4.1)

*Proof.* Let |z| <= 2r, b = beta_c + z, a = beta_c'phibar, y = z'phibar, |y| <= 2rF <= zeta_n. The points between a and a + y are at least s* - log c - zeta_n = s* - log(1 + eta) >= u, so T_l(s|x) = c eps q e^{a - s} there. Let Y_i(z) = sum_l { c eps q y + (xi_il - a - y)_+ - (xi_il - a)_+ }. Since E[(xi - a - y)_+ - (xi - a)_+ | x] is minus the integral of T_l from a to a + y, the population objective is

    Qbar(z) := n_1 E Y_i = n_1 c eps E_Q[ y - (1 - e^{-y}) ] = n_1 c eps E_Q psi(-z'phibar).

It is smooth, at least 4 c_1 n_1 eps |z|^2, and its Hessian is at most C n_1 eps. |Y_i| <= |y|_max ( c eps qmax L + K_i ), where K_i <= L counts the errors of row i above a - 2rF and E K_i <= C eps. So |Y_i| <= C r and Var Y_i <= C r^2 eps, and by Bernstein, for fixed z and fixed kappa_0 > 0, |sum_{I_1} Y_i(z) - Qbar(z)| <= kappa_0 n_1 eps r^2 except with probability 2 exp(-c' n_1 eps r^2). The objective uses qhat = q W/What_1 and not q. This changes differences of objectives by at most |W/What_1 - 1| C r eps n_1 <= kappa_0 n_1 eps r^2, except with probability 2 exp(-c' n_1 r^2) (Hoeffding).

*From finitely many points to the sphere.* Let h(z) be the difference of the objectives at beta_c + z and beta_c. It is convex. Take the cubic lattice of mesh kappa_0 r in the ball |z| <= 2r. It has at most C(kappa_0) points, a number that does not depend on r. Suppose |h - Qbar| <= 2 kappa_0 n_1 eps r^2 at all of them. By convexity inside each cell and the bound on the Hessian, h(z) <= Qbar(z) + C kappa_0 n_1 eps r^2 for all |z| <= 3r/2. For |z| = r let y be the nearest lattice point and z' = 2y - z. Then h(z) >= 2 h(y) - h(z') >= 2 Qbar(y) - Qbar(z') - C kappa_0 n_1 eps r^2 >= Qbar(z) - C kappa_0 n_1 eps r^2 >= 2 c_1 n_1 eps r^2 > 0 for kappa_0 small. So the objective at every point of the sphere |b - beta_c| = r exceeds its value at beta_c, by a margin 2 c_1 n_1 eps r^2. It is convex, so minimizers exist and all lie in the ball. []

With delta := beta_c - b_hat, (4.1) at r = r_n := min{zeta_n, a_0}/(2F) (a_0 a small constant, Step 4) gives P(|delta| > r_n) <= C exp(-c' N^{3/4 - 1/4}), and integration of (4.1) gives for every power j

    E[ |delta|^j ; |delta| <= r_n ] <= C_j N^{-3j/8}.                                                                          (4.2)

**Step 2. Two exact identities.** Condition on I_1 with |delta| <= r_n. Then tau = beta_c'phibar - delta'phibar >= s* - log(1 + eta) >= u, so for i in I_2, independent of I_1, P(N_il = 1 | x_i) = c eps q exp(delta'phibar_il). For v in R^d put

    ghat(v) = (1/m) sum_{I_2} N_il exp( -delta'phibar_il - v'phi_il ),      g(v) = E_Q e^{-v'phi}.

E[ghat(v) | I_1] = (n_2/m) E sum_l c eps q e^{-v'phi} = g(v): unbiased. With gamma = theta + v we have tau - gamma'phi = beta_0 - log c - delta'phibar - v'phi, so Ghat(theta + v) = e^{beta_0} ghat(v). Let v = gamma_hat - theta and 1 + xi := ghat(v)/g(v). If S0 >= u everywhere, then T_l(S0|x) = eps q exp(s* - S0) with S0 - s* = log ghat(v) + v'phi + t, and therefore

    (total risk of S0)/eps = e^{-t}/(1 + xi),                                                                                  (4.3)
    (cost of S0 minus the best cost)/W = E_Q[S0 - s*] = log(1 + xi) + log g(v) + t.                                             (4.4)

log g(v) = Lambda(-v) >= 0 is the loss from a wrong shape, the rest is the level.

**Step 3. Moments.** All sums over I_2 below are, given I_1, centered sums of independent rows, each row bounded by C and with p-th absolute moment at most C eps. By Rosenthal's inequality (1/m) times such a sum has L_p norm at most C_p m^{-1/2}, and by Bernstein it exceeds a constant a_0 with probability at most exp(-c'(a_0) m). Let
- M_0 = ghat(0) - 1, M_1 = (1/m) sum N_il e^{-delta'phibar_il} phi_il. Given I_1 both have mean 0 (E_Q phi = 0), E[M_0^2 | I_1] = (1/m)(1 + O(|delta| + eps)), E[M_1 M_1' | I_1] = (1/m)(I + O(|delta| + eps)). The O(eps) comes from products within a row.
- T_k = (1/m) times the centered sum of N_il e^{-delta'phibar_il} (phi_il tensored k times), Xi = sum_{k >= 2} |T_k|/k!. ||T_k||_p <= C_p (C d^{1/2} F)^k m^{-1/2}, so ||Xi||_p <= C_p m^{-1/2}.

Expanding e^{-v'phi}: ghat(v) - g(v) = M_0 - v'M_1 + rem, |rem| <= |v|^2 Xi for |v| <= 1.                                     (4.5)

*The learned shape.* (1/m) sum N_il phibar_il = E_Q[phibar e^{delta'phibar}] + Z = e_0 + delta + O(|delta|^2) + Z with Z centered. Ehat differs from E_Q on phibar and phibar phibar' by terms with L_p norm at most C n_2^{-1/2} (averages of bounded functions of the contexts, and the ratio W/What_2). So on the event ||Ehat phibar phibar' - I|| <= 1/2,

    delta_hat - delta = Z + O(|delta|^2) + O( |Ehat phibar - e_0| + ||Ehat phibar phibar' - I|| ).

The shape part of Z differs from M_1 by a centered sum with factor 1 - e^{-delta'phibar}, of L_2 size C |delta| m^{-1/2}. Since beta_c and beta have the same shape part,

    theta_hat - theta = M_1 + R_n,      || R_n ||_p <= C_p [ N^{-3/4} + (eps/N)^{1/2} ] = o( m^{-1/2} ).                  (4.6)

The first term is |delta|^2. It is o(m^{-1/2}) because the pilot is larger than N^{1/2}. The second is n_2^{-1/2}.

*After shrinkage.* v = theta_hat - theta - k_hat/sqrt(m), where k_hat is sqrt(m) chi(r_hat) times the coefficient vector of g_perp. |k_hat| <= C sup sqrt(r) chi(r) is bounded. So sqrt(m) v is bounded in every L_p on the event above.

**Step 4. The good event.** Let GOOD be the event that |delta| <= r_n; ||Ehat phibar phibar' - I|| <= 1/2 and |Ehat phibar - e_0| <= a_0; |Z|, |M_0|, |M_1| <= a_0; sum N_il <= 2m; M_n >= sup s* + log(1 + eta); S0 is accepted. For a_0 small and N large, on GOOD: |v| <= 1, Xi <= C, |xi| <= 1/2, |S0 - s*| <= log(1 + eta). So S0 >= s* - log(1 + eta) >= u >= s_low and S0 <= M_n, hence S = S0 and (4.3), (4.4) hold. Moreover

    BAD = complement of GOOD,   P(BAD) <= exp( -N^{1/4} )  for N large.                                                                                    (4.7)

- |delta| > r_n: at most C exp(-c' N^{1/2}) by Step 1. The sums over I_2: exp(-c' m). The context averages: exp(-c' n).
- M_n < z := sup s* + log(1 + eta): given x, P(max_l xi_l > z) >= (1/L) sum_l T_l(z|x). So P(max_l xi_l > z) >= (eps/L) E_Q e^{s* - z} >= c' eps by Step 0, and P(M_n < z) <= (1 - c' eps)^n <= e^{-c' N}.
- Not accepted although the rest of GOOD holds: then the total risk of S0 is at most 1.5 eps by (4.3), and the number of errors in I_3 above S0 is a sum of independent rows with values in [0, L] and mean at most 1.5 n_3 eps. It exceeds 2 n_3 eps with probability at most exp(-c' n_3 eps), n_3 eps >= N^{1/2}.

**Step 5. Expansions on GOOD.** Let D_f(h) = E div k(h + G), G ~ N(0, I_d), h = sqrt(m) theta.

(i) log(1 + xi) = xi - xi^2/2 + O(|xi|^3) and 1/(1 + xi) = 1 - xi + xi^2 + O(|xi|^3). By (4.5), g(v) = 1 + O(|v|^2) and the moment bounds, xi = M_0 - v'M_1 + O_{L1}(m^{-3/2}), and E[xi^2; GOOD] = E[M_0^2; GOOD] + O(m^{-3/2}) = 1/m + o(1/m). E[M_0] = 0, so E[M_0; GOOD] = -E[M_0; BAD] = O(m^{-1/2} P(BAD)^{1/2}) = o(1/m). Hence

    E[ xi; GOOD ] = -E[ v'M_1; GOOD ] + o(1/m),     E[ xi^2; GOOD ] = 1/m + o(1/m),     E[ log g(v); GOOD ] = (1/2) E[ |v|^2; GOOD ] + o(1/m).

(ii) *Claim, uniformly over the class:*

    m E[ v'M_1; GOOD ] = d - D_f(h) + o(1),     m E[ |v|^2; GOOD ] = R(f, h) + o(1),     E[ df; GOOD ] = d - D_f(h) + o(1).              (4.8)

Suppose one of them fails. Then it fails by a fixed amount along some sequence of laws, with varying theta_n and possibly varying laws of x with the same bounds. By (4.2) and (4.6) and the central limit theorem for bounded rows (as in Section 3, Step 3), (sqrt(m)(theta_hat - theta), sqrt(m) M_1) -> (G, G), and all powers are uniformly integrable. Ehat -> E_Q on the finitely many products of features. Pass to a subsequence on which P h_n -> h_inf in R^p or |P h_n| -> infinity.
- *P h_n -> h_inf.* Then k_hat -> chi(|P(h_inf + G)|^2) P(h_inf + G) = k(h_inf + G) and r_hat -> |P(h_inf + G)|^2 in distribution, jointly with sqrt(m) M_1 -> G. chi' is continuous except at finitely many radii, which have probability 0. So m E[v'M_1; GOOD] -> E[ (G - k(h_inf + G))'G ] = d - E k(h_inf + G)'G = d - E div k(h_inf + G) by **Stein's identity** (k is Lipschitz). div k(x) = p chi(|Px|^2) + 2 |Px|^2 chi'(|Px|^2), so df -> d - div k(h_inf + G), bounded. And m E|v|^2 -> E|G - k(h_inf + G)|^2 = R(f, h_inf). The right sides of (4.8) have the same limits, since they are continuous in Ph and do not depend on (I - P)h.
- *|P h_n| -> infinity.* Then r_hat -> infinity in probability, so k_hat -> 0 and r_hat chi'(r_hat) -> 0. All limits are those of k = 0: d, d, d. The right sides of (4.8) have the same limits.

Both contradict the assumption. []

**Step 6. The complement costs nothing.**

*Cost.* S <= max{M_n, s_low} always and s_low <= u <= s*, so S - s* <= (M_n - inf s*)_+ <= osc + (M_n - sup s*)_+. For z >= 0, P(M_n > sup s* + z) <= n eps E_Q e^{s* - sup s*} e^{-z} <= N e^{-z}. So the second moment of (M_n - inf s*)_+ is at most C (1 + log N)^2, and by Cauchy-Schwarz and (4.7) the cost on BAD is at most W C (1 + log N) e^{-N^{1/4}/2} = o(W/m).

*Risk.* Let Risk(.) be the total risk of a rule given the data. Risk(M_n) <= L P(max_l xi_l > M_n | data), and this conditional probability has the Beta(1, n) law (row maxima are independent and continuous). So E[Risk(M_n); BAD] <= L (2/n^2)^{1/2} P(BAD)^{1/2} = o(1/n) = o(eps/m). On {accepted}, Risk(S) <= Risk(M_n) + Risk(S0'), S0' = max{S0, s_low}. The part with Risk(S0') <= 4 eps contributes at most 4 eps P(BAD). Given I_1, I_2 with Risk(S0') = R > 4 eps, the count on I_3 has mean n_3 R, and it is at most 2 n_3 eps <= n_3 R/2 with probability at most exp(-n_3 R/(8L)). R e^{-n_3 R/(8L)} decreases for R > 8L/n_3, so this part is at most 4 eps exp(-n_3 eps/(2L)) once n_3 eps > 2L. Everything is o(eps/m). **No relation between log n and n eps is needed. This is what the third sample buys.**

**Step 7. Conclusion.** By (4.3), Step 5 and t = O(1/m),

    E[ total risk ]/eps = P(GOOD) - E[t; GOOD] - E[xi; GOOD] + E[xi^2; GOOD] + o(1/m)
                        = 1 - (1/m)[ 1 + d - D_f + omega_n ] + (1/m)( d - D_f ) + 1/m + o(1/m)  =  1 - ( omega_n + o(1) )/m,

uniformly over the class. Let e_n be the supremum over the class of the o(1) term for omega in [0,1]. It tends to 0. Put omega_n = e_n. Then the expected total risk is at most eps at **every** law in the class. By (4.4),

    loss/W = E[xi; GOOD] - (1/2) E[xi^2; GOOD] + (1/2) E[|v|^2; GOOD] + E[t; GOOD] + o(1/m)
           = (1/m) [ -(d - D_f) - 1/2 + R(f,h)/2 + 1 + d - D_f + o(1) ]  =  ( 1 + R(f,h) + o(1) )/(2m).

This is Theorem 2. If KL <= C/m, h stays bounded, only the first case of Step 5 occurs, and |k_hat| is bounded in every L_p, so the conditions on chi at infinity are not used. The extra o(1) of omega_n is part of the o(1) in the loss: **to first order the calibration of the expected risk is free.** Its price is already in the "1 +" of the formula: one parameter for the level. []

**Proof of (U) in Theorem 1.** *K = infinity:* f(x) = x, R = d, any kappa_n <= kappabar. *K finite:* then kappa_n -> 0, theta -> 0, because Lambda is convex, Lambda(0) = 0 and Lambda(theta) = |theta|^2/2 + O(|theta|^3) near 0 with a constant that depends on F only. So |h|^2 <= K + o(1). Let f_K be a minimax rule for the ball |h|^2 <= K. It can be chosen of the form phi(|x|^2) x (the ball is invariant under rotations, average over them, the loss is convex) and as a Bayes rule for a least favorable prior, so it is smooth. Multiply k = x - f_K by a smooth cutoff that is 1 for |x| <= B and 0 for |x| >= 2B. As B -> infinity the risk converges uniformly on the ball. This k is of the form required in Theorem 2. So the worst loss is at most W/(2m)[1 + r_d(K) + o(1)] with m = c n_2 eps. Let c -> 1 + eta with zeta_n = N^{-1/8}. []

**Rate of omega_n for the full move.** Every remainder in Step 5 is explicit if chi = 0: omega_n <= C ( N^{-1/4} + eps^{1/2} ) with C depending on the constants of the class. I have not computed C. For shrunken rules the claim (4.8) is proved by compactness and gives no rate.

**The unsplit rule.** Splitting the sample is a device of the proof. A cheaper rule takes the quantile regression on **all** n rows as pilot, counts the errors strictly above the fit, and applies steps 3 and 4 with the same shift (1 + df)/m. For the full move with one error per row, Section 4.3 proves that this is right: the fit interpolates d + 1 errors, and the expected risk of the fit is (E[number strictly above] + d + 1)/(n + 1) exactly. For L > 1, and for shrunken shapes, the unsplit rule is supported by simulation only, and only in balanced designs (Section 8, Tables 1 and 1b).

### 4.3 The full move without splitting, with exact expected risk (Theorem 2b)

L = 1. The construction is the randomized conformal rule of Gibbs, Cherian and Candes ("Conformal prediction with conditional guarantees", arXiv 2305.12616, Section 4: monotone dual variable, uniform cutoff, exact coverage), used here with price weights in the linear term. (i) is their argument. (ii) is what is added.

*Rule.* Given a new context x and a number z, put x_{n+1} = x, xi_{n+1} = z, qhat_i = w(x_i)/(mean of w over the n + 1 contexts), and minimize sum_{i <= n+1} { eps qhat_i b'phibar_i + (xi_i - b'phibar_i)_+ } over b. The dual linear program is

    v(z) = max { sum_i a_i xi_i : 0 <= a_i <= 1, sum_i a_i phibar_i = eps sum_i qhat_i phibar_i }.

Let a(z) be the dual variable of the new row, U uniform on [0,1], S_U(x) = sup{ z : a(z) <= U }.

**(i) Exact risk for every law.** If the rows are i.i.d., the law of xi given x is continuous and eps max qhat_i <= 1, then E P( xi > S_U(x) ) = eps. *Nothing else is assumed: the tail, the hazard and the features may all be wrong.*

*Proof.* v is convex in z and a(z) is its derivative, so a(z) is nondecreasing, and unique for all but countably many z. The same holds for every xi_i, so the dual solution at the true xi_{n+1} is unique with probability 1, hence a symmetric function of the n + 1 rows. Up to null events xi_{n+1} > S_U(x_{n+1}) if and only if a_{n+1} > U. So the risk is E a_{n+1} = E sum_i a_i/(n + 1) = eps E sum_i qhat_i/(n + 1) = eps, by exchangeability and the first component of the dual constraint. []

More generally, for every event E that is symmetric in the n + 1 rows, P( xi_{n+1} > S_U ; E ) = eps P(E).                                   (4.9)

*Remark (counting rule).* Let b_- be the fit without the error of the new row. Then xi_{n+1} > b_-'phibar(x) if and only if a_{n+1} > 0. If exactly d + 1 rows are interpolated (general position), the risk of b_- is (E[number strictly above the fit on n + 1 rows] + d + 1)/(n + 1).

**(ii) Loss.** In the class P(eps, eta, kappabar), N = n eps, run the rule at the level eps' = eps (1 - e^{-sqrt(N)}) and clip it: S = min{ max{S_U, s_low}, max{M_n, s_low} }. There is N_0 that depends on the class constants only, such that for N >= N_0 the expected total risk is at most eps, and uniformly over the class

    loss = W/(2N) [ d + 1 + o(1) ] = W [ A + 1/(2 n eps) ] (1 + o(1)).

*Proof.* Let beta be the truth for the level eps' and r_0 = log(1 + eta)/(4F). Moving or removing the error of one row changes a difference of objectives on |b - beta| <= r_0 by at most C_1 = C r_0. Let GOOD be the event, for the n rows and x, that without the error of the new row the objective on the sphere |b - beta| = r_0 exceeds its value at beta by more than 2 C_1, and that M_n >= sup s* + log(1 + eta). Let E be the event that for all n + 1 rows the margin is more than 4 C_1 and the *second* largest error is at least sup s* + log(1 + eta). E is symmetric and E is contained in GOOD. As in Section 4.2, Steps 1 and 4, P(E^c) <= C e^{-c'N}: the margin is of order N, and the number of errors above the bound is at least binomial with mean c'N. (The linear term uses n + 1 contexts instead of n. This changes nothing.)

(If eps' max qhat_i > 1 the dual program can be infeasible. This has probability at most e^{-c'n}. Put S = max{M_n, s_low} then, and add it to the complement of GOOD and of E.)

On GOOD all minimizers b(z), for every z, are within r_0 of beta. If z < S_U then a(z) < 1 and z <= b(z)'phibar(x). If z > S_U then a(z) > 0 and z >= b(z)'phibar(x). So, with D := s*(x) - S_U(x),

    |D| <= F sup_z |b(z) - beta| <= log(1 + eta)/4,                                                                         (4.10)

S = S_U, and T(S_U|x) = eps' q(x) e^D. *Risk.* S < S_U only off GOOD, so by symmetry of "xi_{n+1} is the largest error" the risk of S is at most eps' + P(xi_{n+1} > M_n ; E^c) = eps' + P(E^c)/(n + 1) <= eps' + eps C e^{-c'N} for N >= 1, which is at most eps for N >= N_0. *Loss.* By (4.9) and (i)

    E E_Q[ e^D ; GOOD ] = 1 - P( xi_{n+1} > S_U ; GOOD^c )/eps' >= 1 - P(E^c),

so, writing -D = psi(D) - (e^D - 1),

    E E_Q[ S - s* ] <= E E_Q[ psi(D) ; GOOD ] + 2 P(E^c) + E E_Q[ S - s* ; GOOD^c ],

and the last term is at most C(1 + log N) e^{-c'N/2} as in Step 6. **The risk constraint has removed the first-order term exactly, so only E psi(D), a second-order quantity, has to be known to first order.** By the argument of Step 1 applied with any radius r between C/N and r_0, P( sup_z |b(z) - beta| > r ; GOOD ) <= C e^{-c'N r^2}. So N D^2 is uniformly integrable on GOOD. The difference of objectives at beta + h/sqrt(N) converges, for each h, to -h'G + |h|^2/2 with G ~ N(0, I_{d+1}) (the score (1/sqrt(N)) sum_i phibar_i (1{xi_i > s*(x_i)} - eps' qhat_i) is asymptotically normal with covariance E_Q phibar phibar', the population term is N E_Q psi(-h'phibar/sqrt(N)), the variance of the rest is O(N^{-1/2})), and one row changes it by at most C|h|/sqrt(N), for all z at once. For convex functions this implies sqrt(N)(b(z) - beta) = G_N + o_P(1) uniformly in z, with G_N -> G (Hjort, Pollard 1993). By the squeeze above, sqrt(N) D = -G_N'phibar(x) + o_P(1), and N E E_Q[psi(D); GOOD] -> (1/2) E E_Q (G'phibar)^2 = (d + 1)/2. Uniformity over the class follows along sequences. Replacing eps' by eps in s* costs e^{-sqrt(N)}. []

*Scope.* L = 1 covers one uncertain constraint with many contexts, and also several constraints if the errors of different constraints are observed in different rows (put the index l into the context). If one row carries L > 1 errors, the dual variable of (new row, l) depends on the other errors of the new row, which are not known. I have no exact version then. The same argument (i) works with a convex penalty on the shape that does not involve the level, for example a ridge penalty, the linear move. The James-Stein rule is not of this type (it moves faster than its input, so it is no proximal map of a convex penalty).

## 5. Proofs of Theorems 3 and 4

### 5.1 Theorem 3

(a) Theorem 2 with chi(r) = min{1, (d - 2)/r}: sqrt(r) chi <= sqrt(d - 2), tends to 0, and r chi' = -(d - 2)/r for r > d - 2. div k = d for |x|^2 < d - 2 and (d - 2)^2/|x|^2 beyond. With a = (1 - (d-2)/r)_+ this is df = d - (d - 2)(1 - a) if a > 0 and 0 otherwise. The plain James-Stein rule has risk d - (d - 2)^2 E[1/|X|^2], |X|^2 is a Poisson(delta/2) mixture of chi-square laws with d + 2J degrees of freedom, E[1/chi^2_{d+2J}] = 1/(d - 2 + 2J), and Jensen gives E[1/|X|^2] >= 1/(d - 2 + delta). The positive part has smaller risk. d - (d-2)^2/(d-2+delta) = 2 + (d - 2) delta/(d - 2 + delta) <= min{d, 2 + delta}.

Here R_+ is evaluated at |h|^2 = m |theta|^2. For bounded h, 2 m KL = |h|^2 (1 + o(1)). If |h| -> infinity then 2 m KL -> infinity too and both give R_+ -> d. So h may be replaced by delta = 2 m KL uniformly.

(b) One size: Theorem 2 with f = 0. delta - d + (d-2)^2/(d - 2 + delta) = (delta^2 - 2 delta - 2(d - 2))/(d - 2 + delta), and delta^2 - 2 delta - 2(d-2) > 0 if and only if delta > 1 + sqrt(1 + 2(d - 2)).

(c) R_+(delta) = E[a^2 |X|^2] - 2 delta E[a(chi^2_{d+2}(delta))] + delta is a one-dimensional integral, solved numerically (out/limit_curves.txt). *Limit.* For delta = s sqrt(d), |X|^2 = d + sqrt(d)(s + sqrt(2) Z) + o(sqrt(d)) with Z standard normal, so sqrt(d) a -> (s + sqrt(2) Z)_+, h'X/sqrt(d) -> s, and the gain 2 a h'X - a^2 |X|^2 -> 2 s (s + sqrt2 Z)_+ - (s + sqrt2 Z)_+^2. Its mean is 2 [ (y^2 - 1) Phi(y) + y phi(y) ], y = s/sqrt(2), with the only positive zero y = 0.8399.

(d) d - (d-2)^2/(d-2+delta) - d delta/(d+delta) = d^2/(d+delta) - (d-2)^2/(d-2+delta). It is 2 at delta = 0 and decreasing, since d/(d+delta) > (d-2)/(d-2+delta). For the factor: the worst loss is at most 1 + 2 + x and at least 1 + 0.8 x with x = dK/(d+K), and (3 + x)/(1 + 0.8x) <= 3. (Against the numerical lower bound the factor is at most 2.58 for d = 3 and 2.07 for d = 99, always near KL = 0: out/growing_d.txt.) []

### 5.2 Theorem 4 in the normal model

X ~ N(h, I_d), one size is f = 0 with risk |h|^2. Let mu be the uniform law on |h|^2 = delta, P_mu the mixture, P_0 the case h = 0, L = dP_mu/dP_0 = E_mu e^{h'x - delta/2}, and eta(x) = E_mu[h | x]. For any f the average gain over the sphere is

    gain(f) = E_mu E_h[ |h|^2 - |f - h|^2 ] = E_{P_mu}[ 2 f'eta - |f|^2 ].                                                    (5.1)

(a) (5.1) is at most E_{P_mu} |eta|^2. By symmetry eta(x) = sqrt(delta) (I_{d/2}(z)/I_{d/2-1}(z)) x/|x|, z = sqrt(delta)|x|. Comparing the two power series term by term, I_{nu+1}(z)/I_nu(z) <= z/(2 nu + 2), here z/d. So |eta| <= delta |x|/d and E|eta|^2 <= (delta^2/d^2)(d + delta). The linear rule a x with a = delta/(d + delta) gains 2 a delta - a^2 (d + delta) = delta^2/(d + delta).

(b) Drop -|f|^2 in (5.1) and use Cauchy-Schwarz under P_0: gain <= 2 E_0[ f' L eta ] <= 2 (E_0|f|^2)^{1/2} (E_0 |L eta|^2)^{1/2}. L eta = E_mu[h e^{h'x - delta/2}], so with h, h~ independent from mu, E_0 |L eta|^2 = E[ (h'h~) e^{h'h~} ]. h'h~ = delta U with U the first coordinate of a uniform unit vector, E U^{2k} = (2k-1)!!/(d (d+2) ... (d+2k-2)) <= (2k-1)!! d^{-k}. Only even powers survive:

    E[ V e^V ] = sum_{k>=1} E V^{2k}/(2k-1)!  <=  sum_{k>=1} s^{2k}/(2k-2)!!  =  s^2 e^{s^2/2}.

(c) In the same way E_0 L^2 = E e^{h'h~} <= e^{s^2/2}, and the total variation distance of P_0 and P_mu is at most (1/2)(E_0 L^2 - 1)^{1/2}. (Standard: Ingster; Baraud 2002.)

(d) Let x^2 = E_0|f|^2 be the excess at delta = 0. At delta the excess over d delta/(d + delta) averaged over the sphere is delta^2/(d + delta) - gain(f) >= g_s - 2 s e^{s^2/4} x, g_s = s^2/(1 + s/sqrt(d)). The larger of the two is at least the square of the positive root of x^2 + 2 s e^{s^2/4} x = g_s. Maximize over s. The upper bound 2 for S^+ is Theorem 3(d).

### 5.3 From normal means to the original problem

Only (a), (b) and (c) need an argument. Use the hard family of Section 3 with m = (1 + eta) e^{y_m} n eps. Prior: level h_0 uniform on [-M, M], independent of the shape. The shape is 0 with probability alpha and uniform on {2 m KL = delta} with probability 1 - alpha. (In direction omega this set is at distance sqrt(delta)(1 + O(m^{-1/2})) from 0, so the prior converges to mu. Approximate by finite supports as in Step 4.) For every sequence of rules, alpha (worst excess at KL = 0) + (1 - alpha)(worst value of (2m/W) loss - 1 on KL = delta/(2m)) is, in the limit, at least the Bayes risk of the shape part minus a term that vanishes as M grows. With f the Bayes rule and x^2 = E_0|f|^2, that Bayes risk is alpha x^2 + (1 - alpha)(delta - gain(f)). So

    alpha rho_0 + (1 - alpha)(delta - gamma) >= min over f of [ alpha E_0|f|^2 + (1 - alpha)( delta - gain(f) ) ].

alpha = 0 and (a) of 5.2 give (a). For (b) insert gain(f) <= 2 B x, B = s e^{s^2/4}: the right side is at least (1 - alpha) delta - (1 - alpha)^2 B^2/alpha, hence gamma <= mu_0 rho_0 + B^2/mu_0 with mu_0 = alpha/(1 - alpha) arbitrary. Minimize: gamma <= 2 B sqrt(rho_0). (c): by Section 3, Step 3 the likelihood ratio of the mixture to KL = 0 (level fixed) converges in law to L(X), and the same bound follows. (d) follows from (a), (b) as in 5.2, with (rho_0, gamma). []

*Note on the direction.* "Guaranteed" means at the worst direction of the shape vector, or on average over directions. If only a few features matter, thresholding rules can gain more. That is a different class.

## 6. Proof of Theorem 5

Hard family of Section 3 with y in place of y_m, for fixed n: |theta_0| <= M_0, |theta_S| <= R, R^2 = 2 kappa e^{-R F_S} (R solves this equation), so |theta'phibar| <= M_0 + R F_S <= y and KL <= e^{R F_S} R^2/2 = kappa by (3.1). T_l(u_0|x) = (1 + eta) e^y eps q e^{theta'phibar} <= pbar <= 1/(1 + ell), so (C) holds at u_0. Steps 1 and 2 of Section 3 use no limit and give loss >= (W/2) e^{-2y} E|theta - theta_hat|^2 for every rule.

The data are Bernoulli variables N_il with success probability p_il = C_il e^{theta'phibar_il} given the x_i. Fisher information: I(theta) = n E sum_l p phibar phibar'/(1 - p) <= ( (1 + eta) n eps e^{2y}/(1 - pbar) ) E_Q phibar phibar' = m' I in the order of matrices. Multivariate van Trees inequality (Gill, Levit 1995) for a prior density nu = nu_0(theta_0) nu_S(theta_S) that vanishes at the boundary:

    E (theta - theta_hat)(theta - theta_hat)' >= ( m' I + J(nu) )^{-1},      J(nu) = diag( J_0, J_S ).

nu_0 = cos^2(pi theta_0/(2 M_0))/M_0 has J_0 = pi^2/M_0^2. nu_S = the squared first Dirichlet eigenfunction of the ball of radius R. Its information has trace 4 times the first eigenvalue, 4 j^2/R^2, and is a multiple of I_d by symmetry. The trace of the right side is 1/(m' + pi^2/M_0^2) + d/(m' + 4 j^2/(d R^2)). With R^2 >= 2 kappa e^{-y} and m' = d/(2A'), the second term is at least 2 kappa A'/(kappa + c_d e^y A'). []

Corollary: choose M_0 -> 0 with M_0^2 n eps -> infinity. Then y -> 0, pbar -> 0, m' = m(1 + o(1)), c_d -> 1. For the last sentence: kappa A/(kappa + A) = kappa (1 - o(1)) if kappa/A -> 0.

## 7. Proof of Theorem 6

(a) A rule S = rho + g has risk share r = pi e^{-g}/E with the right rho for the target, and by the exponential form S = s* + log(q/r) pointwise. So its loss is W sum q log(q/r) = W KL(q||r). A minimizer r_0 of the convex function g -> KL(q||r) satisfies E_{r_0} g = E_q g for all g in V_0. log(r_0/pi) is in V_0, so KL(q||pi) - KL(q||r_0) = E_q log(r_0/pi) = E_{r_0} log(r_0/pi) = KL(r_0||pi). (With infinitely many contexts existence of r_0 needs an assumption. With finitely many and pi > 0 it holds.)

(b) V_0 = functions of l: r_0 must have the l-marginal q_L and be pi times a function of l, so r_0 = q_L(l) pi(x|l). Insert, and use the chain rule of KL. The same with x.

(c) r_0 is the only law of the form pi e^{-a_l - b(x)} with the marginals q_X and q_L. q_X x q_L has these marginals. It has the form if and only if log pi is the sum of a function of x and a function of l, that is pi = pi_X x pi_L. Then the loss is KL(q||q_X x q_L) = I_q. For other pi the number KL(q||r_0) is the right one and it can be larger than I_q (table in Section 8).

(d) In context x a common split with free size has risk shares r(l|x) proportional to pi_L(l) e^{-a_l}, the same law r_L for all x. Loss W sum_x q_X(x) KL(q(.|x)||r_L) = W [I_q + KL(q_L||r_L)], minimal at r_L = q_L.

(e) Theorem 2 with V_0. R(f,h) = d_0 + R_+^{(p)}(|P h|^2). Only KL(q||r_0) is of order 1/m here, not KL. That is enough: chi sees P h only, and |P h|^2 = delta_I (1 + o(1)) is bounded. To second order KL(q||r_0) = |P theta|^2/2 when KL is small: the V_0-part of the shape is removed exactly by the minimization. The learned V_0-rule is chi = 1 on the p coordinates. With a common slope in V_0 the part of theta'phi that depends on x only, E_Q[theta'phi | x], is in V_0 to leading order, so KL(q||r_0) = I_q to leading order. Product pi means that a context multiplies the risks of all limits by the same factor at equal protection. []

## 8. Simulations

Own code in sim/, outputs in out/, all single-threaded. Units: W/(2m), the price of one parameter. Contexts uniform on [-1,1]^{d_x}, L limits, exponential price functions, every limit has its own intercept and slopes, d = L(1 + d_x) - 1. Loss and risk of every fitted rule are evaluated exactly, not by sampling. eps = 2% unless said.

"Found" is the loss after the one constant that makes the expected total risk exactly eps, so that rules are compared at the same risk. "Calibration error" is 2m (expected risk/eps - 1) of the rule as it comes from the data with the shift (1 + df)/m. An error of 1 means: risk too high by a fraction 1/(2m) of eps, worth one parameter price. Standard errors are in the files (Table 1: at most 0.21 for losses with m >= 300 and 0.5 for calibration errors). delta_0 = 1 + sqrt(2d - 3).

**Table 1. The practical (unsplit) rule: theory / found.** (out/main.*, 4000 repetitions per cell)

| d | m | full move | S^+, KL = 0 | S^+, KL at delta_0 (one size there) | S^+, KL = 3A | calibration error: full, S^+ at the three KL |
|---|---|---|---|---|---|---|
| 3 | 10 | 4 / 3.60 | 2.60 / 2.47 | 3.41 / 3.22 (3.73 / 3.74) | 3.86 / 3.55 | 0.05, 0.51, 0.22, -0.02 |
| 3 | 30 | 4 / 3.77 | 2.60 / 2.47 | 3.41 / 3.31 (3.73 / 3.73) | 3.86 / 3.69 | -0.22, -0.06, 0.03, -0.20 |
| 3 | 100 | 4 / 3.89 | 2.60 / 2.54 | 3.41 / 3.35 (3.73 / 3.71) | 3.86 / 3.75 | -0.08, -0.04, 0.13, -0.02 |
| 3 | 1000 | 4 / 3.97 | 2.60 / 2.57 | 3.41 / 3.31 (3.73 / 3.70) | 3.86 / 3.75 | -0.17, -0.16, -0.10, -0.07 |
| 9 | 10 | 10 / 8.52 | 2.27 / 3.42 | 5.28 / 6.04 (5.87 / 5.88) | 8.48 / 7.68 | 1.18, 4.88, 3.89, 1.57 |
| 9 | 30 | 10 / 9.25 | 2.27 / 2.44 | 5.28 / 5.20 (5.87 / 5.82) | 8.48 / 8.03 | -0.21, 0.89, 0.49, 0.05 |
| 9 | 100 | 10 / 9.69 | 2.27 / 2.26 | 5.28 / 5.28 (5.87 / 5.88) | 8.48 / 8.21 | -0.31, 0.08, 0.05, -0.13 |
| 9 | 1000 | 10 / 9.95 | 2.27 / 2.28 | 5.28 / 5.26 (5.87 / 5.85) | 8.48 / 8.38 | -0.36, -0.22, -0.12, -0.22 |
| 19 | 30 | 20 / 19.10 | 2.18 / 3.23 | 7.27 / 8.43 (7.92 / 7.90) | 16.01 / 16.17 | 1.99, 5.49, 7.12, 4.28 |
| 19 | 100 | 20 / 19.15 | 2.18 / 2.32 | 7.27 / 7.57 (7.92 / 7.92) | 16.01 / 16.14 | -0.02, 1.36, 1.84, 0.97 |
| 19 | 300 | 20 / 19.64 | 2.18 / 2.22 | 7.27 / 7.40 (7.92 / 7.91) | 16.01 / 16.09 | -0.54, -0.06, 0.39, 0.49 |
| 19 | 1000 | 20 / 19.62 | 2.18 / 2.03 | 7.27 / 7.23 (7.92 / 7.87) | 16.01 / 16.14 | 0.08, 0.52, 0.40, 0.41 |
| 51 | 100 | 52 / 48.42 | 2.11 / 2.74 | 11.31 / 12.12 (11.95 / 11.94) | 40.02 / 38.70 | 0.19, 3.66, 3.94, 2.77 |
| 51 | 300 | 52 / 50.07 | 2.11 / 2.09 | 11.31 / 11.31 (11.95 / 11.89) | 40.02 / 39.50 | -0.95, 0.90, 0.43, 1.22 |
| 51 | 1000 | 52 / 51.31 | 2.11 / 2.01 | 11.31 / 11.25 (11.95 / 11.95) | 40.02 / 40.07 | -0.70, -0.15, 0.89, -0.15 |
| 99 | 100 | 100 / 93.96 | 2.08 / 5.37 | 15.34 / 18.69 (15.96 / 15.97) | 76.03 / 70.95 | 9.22, 12.17, 10.10, 2.89 |
| 99 | 300 | 100 / 94.66 | 2.08 / 2.05 | 15.34 / 15.56 (15.96 / 15.94) | 76.03 / 72.18 | -0.69, 1.28, 2.23, -2.02 |
| 99 | 1000 | 100 / 98.11 | 2.08 / 1.99 | 15.34 / 15.32 (15.96 / 15.94) | 76.03 / 74.59 | -0.75, 0.48, 0.55, -1.23 |

Reading.
- In this design (balanced contexts, exponential tails, independent rows) the formula is right within 7% for m >= 5 d and within 10% for m >= 3 d. The full move is cheaper than the formula in small samples, by up to 15%.
- At delta_0 the shrunken rule beats one size in every cell with m >= 5 d, as Theorem 3(b) says. **For m of order d it does not:** d = 9, m = 10, and d = 19, m = 30, and d = 51 and 99, m = 100 lose to one size at delta_0. The theorem is asymptotic and the threshold is larger there.
- The shift (1 + df)/m calibrates the expected risk within one parameter price for m >= 10 d and within two for m >= 5 d. For m of order d the shrunken rule is too optimistic, by up to 12 units. As a fraction of eps this is 6% at d = 99, m = 100, and 24% at d = 9, m = 10.
- If fewer than about d + 1 violations can be counted the fit does not exist or explodes (d = 51 and 99 with m = 10 and 30, d = 19 with m = 10: no usable result). Then use one size.
- Same picture at eps = 0.5%, 5% and, for d = 19 only, 10% (m = 100, d = 9 and 19, out/scale.*): full move 9.4 to 9.9 for 10 and 18.7 to 19.4 for 20, S^+ within 0.4 of theory.

**Table 1b. Where 5 violations per parameter are not enough.** Full move without splitting at m = 5d unless said. Found by the cross-check and repeated with separate code. Loss at the target risk, divided by the formula. The exact shift is used to restore the risk.

| Setting | Loss / formula | Expected risk above the target |
|---|---|---|
| Balanced contexts, exponential tail | 0.9 to 1.0 | 0 to 2% |
| A rare context and unequal prices | 1.9 to 2.0 (still 1.4 at m = 30d) | 13 to 15% |
| Tail steeper just below the trusted part (allowed by the class) | 2.2 to 3.2 | 50 to 130% |
| Violations in blocks of three, m = 10d counted in single violations | 2.8 | 26% |

In the second setting S^+ also loses to one size at its break-even delta_0. The theorems are not contradicted: they are limits for n eps to infinity with fixed constants F and qmax.

*What might replace it* (found after seeing these results, **not tested on new settings**). Let lev = max |phibar|^2, which the contexts and prices determine. Count violations per cluster. Require m >= 2 lev, and m >= 5 lev/log(1 + eta)^2 if the tail is trusted only up to (1 + eta) times the target. Otherwise use one size.

**Table 2. The rule of the proof against the practical rule,** in units of the full-sample m (out/scale.*). "trust, 2": the exponential tail starts at twice the risk levels in use and the rule counts there, m = 2 n eps.

| suite, c | d | m | full: theory | unsplit rule | split rule | S^+ at delta_0: theory | unsplit | split | cal of split S^+ (s.e.) |
|---|---|---|---|---|---|---|---|---|---|
| scale, 1 | 3 | 100 | 4 | 3.85 | 14.24 | 3.41 | 3.31 | 12.22 | -2.02 (0.44) |
| scale, 1 | 3 | 1000 | 4 | 3.94 | 5.28 | 3.41 | 3.34 | 4.34 | -0.09 (0.63) |
| scale, 1 | 3 | 10000 | 4 | 3.82 | 4.32 | 3.41 | 3.24 | 3.61 | 1.64 (1.87) |
| scale, 1 | 9 | 100 | 10 | 9.24 | 53.35 | 5.28 | 4.96 | 22.50 | -4.88 (0.53) |
| scale, 1 | 9 | 1000 | 10 | 9.82 | 13.63 | 5.28 | 5.24 | 6.66 | -1.20 (0.69) |
| scale, 1 | 9 | 10000 | 10 | 9.74 | 11.38 | 5.28 | 5.16 | 5.69 | -4.55 (1.99) |
| trust, 2 | 3 | 100 | 4 | 3.67 | 16.01 | 3.41 | 3.15 | 13.98 | -4.04 (0.49) |
| trust, 2 | 3 | 1000 | 4 | 3.91 | 5.49 | 3.41 | 3.34 | 4.49 | 1.03 (0.68) |
| trust, 2 | 3 | 10000 | 4 | 3.95 | 4.54 | 3.41 | 3.38 | 3.80 | -1.48 (1.98) |
| trust, 2 | 9 | 100 | 10 | 7.65 | 42.14 | 5.28 | 4.54 | 23.09 | -8.81 (0.55) |
| trust, 2 | 9 | 1000 | 10 | 9.74 | 14.89 | 5.28 | 5.18 | 7.18 | -4.65 (0.76) |
| trust, 2 | 9 | 10000 | 10 | 9.86 | 11.53 | 5.28 | 5.21 | 5.71 | -2.07 (2.12) |

**The split rule of Section 4.1 is a proof device.** Its loss approaches the formula only at m = 10^4. At m = 100 it is 3.5 to 5 times too large, and for d = 99, m = 300 it is 6 times too large (about 620 for 100). The unsplit rule is far cheaper, but it is proved only for L = 1 and the full move, and it needs more than 5 d violations outside balanced designs (Table 1b). Trusting the tail twice as far does halve the price of a parameter once m = 1000, but at m = 100, d = 9 the fit leaves the trusted region and the rule becomes conservative (calibration -4.7).

**Table 3. Steps of the proof of Theorem 2** (out/check_proof.txt, split rule with omega_n = 0, L = 2, one feature, d = 3).

| Quantity | Claim | Found at m = 211, 791, 8900, 36972 |
|---|---|---|
| Identities (4.3), (4.4) | exact | largest difference 8e-16 |
| m E v'M_1 - E df | -> 0 | between -0.05 and 0.08, s.e. 0.04 to 0.06 |
| m E xi^2 | -> 1 | 1.08, 1.03, 0.98, 0.98 |
| omega needed for exact calibration | -> 0 | between -0.05 and 0.06, s.e. 0.05 |
| 2m loss/W, full move (s.e. about 0.06) | 4 | 4.37, 4.18, 4.06, 4.08 |
| 2m loss/W, S^+ at KL = 0 | 2.60 | 2.93, 2.76, 2.63, 2.68 |
| Frequency of BAD | exponentially small | 0 |

The same for d = 9 (4 features, out/check_proof9.txt) at m = 791 and 8900: full move 10.71 and 10.06 for 10, S^+ at KL = 0 2.69 and 2.28 for 2.27, at delta_0 5.65 and 5.25 for 5.28, at 3d 9.01 and 8.49 for 8.48. omega lies between -0.18 and 0.01, s.e. 0.04 to 0.10. The largest deviation of m E v'M_1 - E df is -0.15, 2.5 standard errors. All rows at one m use the same random draws, so these are not independent deviations.

**Table 4. Outside the assumptions** (out/robust.*, 3000 repetitions, d = 3, 9, 19, m = 100, 300, 1000, all KL).

| Change | Full move | One size | S^+ |
|---|---|---|---|
| None (reference) | 0.95 to 1.01 of theory | within 0.1 | within 0.3 |
| A quadratic term missing in the features, worth 0.5 d or 2 d units | theory + loss of the best rule with these features: 0.96 to 1.01 | same, within 0.1 | same, within 0.3 |
| Known hazards from 1 to 3, one size in original units | 0.95 to 1.00 | dearer by 0.0 to 0.7 | within 0.3 |
| Half of the rows with fully dependent errors | 0.95 to 1.01 | dearer by 0.3 to 1.0 | dearer by up to 1.2 |
| Normal tails, eps = 2% | fixed loss + 0.85 to 0.91 of theory | within 0.2 | up to 1.2 cheaper, but up to 4 dearer at d = 19, m = 1000 |
| Normal tails, eps = 10% | fixed loss + 0.74 to 0.86 of theory | within 0.3 | up to 1.8 cheaper, but up to 9 dearer at d = 19, m = 1000 |

For normal tails the fixed loss is that of "risk share = price share", which is not exactly optimal there. It was computed exactly (out/normal_floor.txt) and grows in proportion to m in these units: at m = 1000 and d = 19 it is 3.4 at eps = 2% (0.17% of W) and 7.9 at eps = 10% (0.39% of W). At d = 3 and 9 it is at most 1.0. (The column "floor" of out/robust.* does not contain it: it prints 0 for normal rows.)

**Table 5. Theorem 2b, L = 1** (out/exact.*, out/exact100.*, out/exact_count.txt; 6000 repetitions at n eps = 10 and 30, 3200 at 100). "wrong": Pareto tail with index 2, spread and centre nonlinear in x.

| Law | d | n eps | expected risk of S_U: 2m (risk/eps - 1) (s.e.), claim 0 | 2m loss/W (s.e.) | d + 1 |
|---|---|---|---|---|---|
| as assumed | 1 | 10 | 0.08 (0.11) | 1.98 (0.04) | 2 |
| as assumed | 3 | 10 | -0.33 (0.16) | 4.08 (0.08) | 4 |
| as assumed | 3 | 30 | 0.11 (0.27) | 3.69 (0.07) | 4 |
| as assumed | 3 | 100 | 0.09 (0.69) | 3.81 (0.10) | 4 |
| as assumed | 8 | 30 | -0.62 (0.42) | 8.61 (0.16) | 9 |
| as assumed | 8 | 100 | -1.08 (1.03) | 8.43 (0.22) | 9 |
| wrong | 1 | 10 | 0.05 (0.20) | not claimed | |
| wrong | 3 | 10 | -0.07 (0.31) | not claimed | |
| wrong | 3 | 30 | 0.63 (0.67) | not claimed | |
| wrong | 8 | 30 | -2.66 (1.17) | not claimed | |

From n eps = 30 on the loss is 4 to 8% below its first-order value. The 10 deviations of the risk from zero are together compatible with noise (chi-square test p = 0.16), with more negative than positive values (a possible reason: the risk has a long right tail, so an average over finitely many draws tends to be low). The exact statement behind (i), that "xi_{n+1} > S_U" and "a_{n+1} > U" are the same event and that the a_i add up to eps (n + 1), was checked directly: 0 disagreements in 1100 draws (out/exact_equiv.txt).

The ordinary fit on n rows, whose linear term uses n contexts, has a risk below (E[number strictly above] + d + 1)/(n + 1) by an amount of order d eps units (rough estimate 2 d eps = 0.3 at d = 3, eps = 5%, found 0.5). With the context of the new row included, as the remark in Section 4.3 requires, the difference is zero within the noise: -0.05 (0.08), -0.22 (0.12), 0.97 (0.99) for d = 1, 3, 8, and -0.04 (0.13), -0.04 (0.21), -0.68 (1.56) with the wrong tail. Always exactly d + 1 rows were interpolated, and the events "a_{n+1} > 0" and "residual > 0" agreed in all 90000 draws.

**Table 6. The lower bound at finite m** (out/lower_finite.txt: d = 3, 8 cells, rules are arbitrary functions of l and x; Bayes loss for a prior). **Not a bound at these m.** The laws in the prior need a tail that is trusted further than (1 + eta) times the target: the m of the table is larger than (1 + eta) n eps by a factor e^{12/sqrt(m)}, which is 8.9, 3.3, 1.5 for m = 30, 100, 1000. The proper bound at m = 1000, K = 3 is 1.90, not 2.32. The table shows only how fast the limit is approached.

| m | K = 0 | 1 | 3 | 9 | 30 |
|---|---|---|---|---|---|
| formula 1 + 0.8 dK/(d + K) | 1.00 | 1.60 | 2.20 | 2.80 | 3.18 |
| 30 | 1.38 | 2.15 | 2.80 | 3.72 | 5.21 |
| 100 | 1.16 | 1.76 | 2.54 | 3.26 | 3.94 |
| 1000 | 0.94 | 1.69 | 2.32 | 2.94 | 3.38 |
| first-order loss of the better of full move and one size | 1 | 2 | 4 | 4 | 4 |

The only value below the formula is 0.94 (s.e. 0.03). The prior for the level is cut at 12 standard errors, which costs about 0.08, so 0.92 is expected. At m = 1000, K = 3 the better of the two simple rules is 2.1 times the proper bound 1.90.

**Table 7. The middle benchmark** (out/middle.txt). *Formulas, losses/W, three product laws pi and three others:*

| pi a product? | One size | Split a_l | Size b(x) | Split a_l + b(x) | I_q |
|---|---|---|---|---|---|
| yes | 0.5486 | 0.3746 | 0.3254 | 0.1514 | 0.1514 |
| yes | 0.9464 | 0.2714 | 0.8597 | 0.1847 | 0.1847 |
| yes | 0.7629 | 0.3110 | 0.6032 | 0.1512 | 0.1512 |
| no | 0.3212 | 0.3147 | 0.2697 | 0.2637 | 0.1416 |
| no | 0.4311 | 0.3034 | 0.3879 | 0.2415 | 0.0904 |
| no | 0.4379 | 0.3594 | 0.3124 | 0.2179 | 0.1250 |

So for a product pi the best common split with a free size per context loses exactly I_q. **For other pi reading the gain of contexts off I_q is wrong, here by a factor of 1.7 to 2.7.**

*Data:* shrinking only the interactions (L = 3, 3 features: d_0 = 5, p = 6. L = 4, 8 features: d_0 = 11, p = 24), theory / found at m = 100, KL(q||r_0) at 0, at 1 + sqrt(2p - 3), at p, at 3p:

| p | No interactions | All learned | Interactions shrunk |
|---|---|---|---|
| 6 | 6.0 / 6.0, 10.0 / 10.1, 12.0 / 12.2, 24.0 / 24.9 | 12 / 11.7 | 7.35 / 7.16, 9.46 / 9.25, 10.02 / 9.79, 11.21 / 10.92 |
| 24 | 12.0 / 12.0, 19.7 / 20.1, 36.0 / 37.5, 84.0 / 92.9 | 36 / 33.7 | 13.16 / 12.58, 19.06 / 18.57, 25.22 / 24.40, 30.76 / 29.27 |

**Other checks.** R_+ by the one-dimensional integral agrees with Monte Carlo in three cases. Theorem 4(b) was compared with the exact trade-off between rho_0 and the gain (Bayes rules, d = 3, 10, 50, 99, out/tradeoff.txt): the bound holds in all 72 cases and is sharp for small gains (ratio 0.94 at d = 99, s = 0.5, rho_0 = 0.002). The break-even points, a_d and the tables behind Theorem 4 are in out/limit_curves.txt, c_d and Theorem 5 at finite m in out/growing_d.txt (at d = 99 the bound of Theorem 5 is weak unless m is far above d^2: 43 against the limit 50.5 at m = 10^8, KL = A). All losses are for one family of designs (uniform contexts, log-linear prices). Not finished within the job limits and left out: Table 2 at m = 40000, the 3d column of Table 2 for d = 9 at m = 10000, and four of 18 cells at other eps.

## 9. What is not proved, and where the theorem stops

- **d growing with n in (U).** The upper bound is for fixed d. By a diagonal argument it holds for d growing slowly enough, with no rate. The lower bound for growing d is Theorem 5. Simulations up to d = 99 agree with the fixed-d formula within 7% once m >= 5 d, in balanced designs only (Table 1b). For m of order d the shrunken rule is worse than the formula, and for m < d the fit fails.
- **The unsplit rule** for L > 1 errors per row, and for shrunken shapes. Theorem 2b covers the full move with one error per row.
- **A sample-size rule.** None is proved, and 5 violations per parameter is false in general (Table 1b).
- **Clustered rows.** The proofs need independent rows. For identical blocks of g rows, m/g in place of m restored the theory in simulation. Real clusters were not tested.
- **omega_n** in Theorem 2 is not explicit. In Theorem 2b the margin is e^{-sqrt(n eps)}.
- **Unequal known hazards.** If the features include what is needed to write 1/lambda(x,l)-scaled protections (for example free intercepts per limit and hazards that depend on the limit only), the full move is covered as it stands: the class of rules is the same. Only the target of the shrinkage changes. One common margin in *original* units then loses W KL(q||pi) with its own pi, plus W (1 + v)/(2m) for the level (v = squared coefficient of variation of the hazards under q), and the noise around it is not exactly round, so Theorem 3 is an approximation there. Not proved, simulated.
- **Unknown hazards.** Not covered. They are extra parameters: at least one more per hazard.
- **Wrong features.** The loss is then W KL(q||r*) for the best rule in the class plus an estimation term. Simulated, not proved. The weighted quantile regression has in general a sandwich covariance there.
- **Other tails.** Not proved. Two things change for normal tails (Section 8, Table 4). The estimation cost is 9 to 26% lower than (1 + d)/(2m) in the cases simulated. And "risk share = price share" is no longer exactly optimal, which leaves a fixed loss that does not shrink with data. With 4 limits, 4 features and m = 1000 the two roughly cancel at eps = 2% and the second wins at eps = 10%.
- **Dependent errors in one row.** The proofs use independence of the L errors given x. With half of the rows fully dependent the full move is unchanged in simulation, one size and the shrunken rule cost up to about one parameter price more.
- **Fixed prices, sum of single risks.** As in repaired.md. If prices react, or if the target is the joint violation of dependent errors, nothing here applies.
- **kappabar** must be finite and fixed in (U). Together with bounded features this bounds |theta|.

## 10. Check of Section 2.4 of repaired.md (Steps 1 to 8)

I rederived each step. **No error that affects the result.** Remarks:
- Step 1: correct. It needs S_l >= s_low and convexity down to s_low, and the target at every law of the hard family. If the loss is infinite nothing is to prove.
- Step 2: correct. rho > u needs (1 + eta) sum_j q_j e^{r + theta_j} > 1, true since r + theta_j >= 0.
- Steps 3, 4: correct. The bound (2 max|theta|) <= y_m used in Step 7 holds with the stated y_m.
- Step 6: correct, including the cancellation. Two things are left implicit: the remainder must be o_P(1) under each h^k and not only under h^j (it is, since N_l - n p_l^0 = O_P(sqrt(m)) under each), and m depends on r, which is sent to 0 last.
- Step 7: correct. The cube loses something. Keeping the ball gives the exact r_d(K) (Theorem 1), so the factor 0.8 is not needed, and for K = infinity nothing is lost.
- Step 8: correct.
- The shift t in 6(b),(c), which the referee did not rederive: for the rule here the corresponding shift is exact, (1 + df)/m. Translated to the form rho_hat + a (s_l - rho_hat) - t with counts above fixed thresholds it reads t = [a (L-3)/2 - 2 (1 - a)]/(n eps): the first term agrees with the file, and the factor f in its second term is 1. The factor f belongs to order statistics, whose thresholds move with the fit. I did not prove the file's version.

## 11. What is new and what is standard

Literature searched with generic terms on 17 December 2026. "Not found" is not proof of novelty.

| Part | Assessment |
|---|---|
| Normal limit and Bayes argument (Section 3) | Standard technique (Le Cam, Hajek). Specific to this problem: the pricing step, the projection of arbitrary rules, and the fact that the loss metric is the information metric |
| Shrinkage in a parametric model with risk 1 + R_+ | **Known in principle.** Hansen, "Efficient shrinkage in parametric models" (J. Econometrics 2016) shrinks maximum likelihood toward a restriction, gets the James-Stein limit and a local minimax bound through Pinsker's theorem, with a trimmed loss and with n to infinity before d. Any paper must cite it. Different here: untrimmed expected loss, the constraint on the expected risk, rules that are functions of a context |
| The rule: unbiased level for fixed shape, shift (1 + df)/m | The idea "degrees of freedom = divergence" is Stein (1981), Efron. I did not find it used to calibrate a chance constraint. Small but useful, and the easiest part to apply |
| Expected loss and exact expected risk, uniformly, law of x unknown | Careful but routine once (4.3), (4.4) are written down |
| sqrt(d) as detection boundary, Theorem 4(c) | **Known** (Ingster; Baraud, Bernoulli 2002) |
| Theorem 4(a), (b), (d) | Elementary. (a) is a Pinsker-type bound. I did not find (b) stated. Related: cost of adaptation, oracle inequalities for James-Stein (Johnstone's monograph, not opened) |
| Theorem 5 | van Trees on a ball, standard |
| Theorem 6 | Information projection (Csiszar) and the chain rule. The reading as a benchmark is ours |
| Theorem 2b, exact expected risk | **Known construction:** Gibbs, Cherian, Candes (arXiv 2305.12616). **The expected cost (d + 1)/(2 n eps) of the full move is essentially known:** Kabaila, Syuhada (arXiv 0901.1911, Section 3) give a formula for corrected quantile estimates that for exponential tails yields |phibar(x)|^2/(2m), with mean (d + 1)/(2m). The shift of order 1/m is due to Barndorff-Nielsen, Cox and Vidoni (seen through that paper). That the loss is a KL with leading term p/(2n) is standard (Aslan, arXiv 0708.0177). Upper bounds for learned error splits: COLA (arXiv 2511.12065). Also to cite: Campi, Garatti (arXiv 2004.05839), Bai et al. (arXiv 2106.05515). Also near: Yao, He, Gastpar (arXiv 2510.07093, search summary only, not read), bounds on the excess length of split conformal sets in n and the level, no exact constant |
| Stein effect in data-driven decisions | **Known:** Gupta and Kallus, "Data pooling in stochastic optimization" (Management Science 2022), many separate problems with uncertain costs. Not a risk target, no split of one budget |
| Learned weights in multiple testing | Closest relative of the split: Roeder and Wasserman (weighted Bonferroni, estimated weights, loss from splitting the data). I found no minimax statement on the cost of estimating weights |

**Depth.** The result that matters is Theorem 1, above all its lower bound over arbitrary rules with the factor 1 + eta, which was not found in the literature: an exact constant, and a reduction that answers all later questions. Its proof is a careful use of standard tools. I would call it solid, not deep.

## 12. External results used

| Result | Where | Hypotheses |
|---|---|---|
| Lyapunov CLT, Bernstein, Hoeffding, Rosenthal | Sections 3, 4 | independent bounded rows |
| van Trees (Gill, Levit 1995) | Section 3 Step 5 (level), Section 6 | Bernoulli model with smooth p bounded away from 1, prior vanishing at the boundary |
| Minimax theorem, compact parameter set (Wald) | Section 3 Step 5, proof of (U) | continuous bounded risk |
| 1.25 for the bounded normal mean (Ibragimov, Hasminskii; Donoho, Liu, MacGibbon 1990) | only for the explicit form 0.8 dK/(d+K) | seen in secondary sources, constant reproduced numerically by proofs_simple |
| Stein's identity | Section 4 Step 5 | k Lipschitz |
| Convexity lemma for minimizers (Hjort, Pollard 1993) | Section 4.3 | convex objectives, pointwise convergence to a quadratic plus a linear term. Statement used from memory, not opened |
| Monotone dual variable, randomized cutoff (Gibbs, Cherian, Candes) | Section 4.3 (i) | exchangeable rows. Compared with the text of the preprint. Proof given here in full |
| First zero j_nu = nu + 1.86 nu^{1/3} + ... | c_d -> 1 | standard, checked numerically |
