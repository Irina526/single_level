"""Contextual inventory DGP of the paper: a store-level common factor in the demand
covariance, a misspecified (non-affine) conditional mean and covariance, and a fat-tailed
common-factor shock.

The robust optimization model is in `inve_common.build_problem`; this module only draws
the data. Every knob is set by the arm configs (`configs/_base.yaml`); the values and the
reasons for them:

Common factor (`factor_share`, `season_amp`).
    Sigma(zeta) = (1-factor_share)*diag(base_var + signal_scale * W w_reg) * level(x)^p
                  + f(zeta)*outer(ell, ell),
    at an expected trace that does NOT depend on factor_share. SKU demand within one store
    is correlated through footfall, weather and season. Mechanically, the epigraph row's
    normal -Y^T r is dense while the capacity/demand rows' normals are nearly coordinate
    vectors, so a common factor makes the per-row standard deviations span an order of
    magnitude -- the heterogeneity a single-radius mean-variance set cannot allocate
    (analysis/WHY_LRO_BEATS_PRETRAIN.md, Theorems 1-2).

    The loadings `ell` are SUBSTITUTION loadings: mixed-sign, orthogonal to the category
    indicators and to the nominal demand vector. The factor shifts demand BETWEEN SKUs
    (assortment cannibalization) rather than lifting the basket, so it adds per-coordinate
    variance heterogeneity without inflating the variance in the directions the conditional
    mean moves along, where the k-NN mean leakage lives.

Product economics (`r_lo/r_hi`, `c_lo/c_hi`, `capacity_frac`).
    Geometric revenue and shelf-cap ladders, anti-aligned (cheap fast movers get the big
    shelves) and permuted by a fixed seed so that the price tier is independent of the
    merchandise category; total capacity is a scarce fraction of expected demand.

Context.
    x = (r, zeta), zeta = (k category regimes, promotion, season, competitor price): the
    standard demand-forecasting covariates.

Misspecification (`promo_curvature`, `variance_power`, `factor_tail_dof`).
    By Elmachtoub, Lam, Zhang and Zhao (arXiv 2304.06833) estimate-then-optimize dominates
    integrated estimation-optimization exactly when the model class covers the truth, so a
    linear predictor against a nonlinear world is the ordinary case, not a handicap.
    promo_curvature   promotion lift with diminishing returns: the conditional MEAN is
                      quadratic in the promotion coordinate.
    variance_power    Taylor's law -- demand variance grows with demand level, normalized
                      by a fixed population constant (`_level_normalizer`), so Sigma(x) is
                      non-affine.
    factor_tail_dof   the common-factor shock is Student-t with this many degrees of
                      freedom, rescaled so Cov(u|x) is still exactly Sigma(x): store-level
                      shocks (weather, events, holidays) are fat-tailed while SKU-level noise
                      is close to Gaussian. The ETO estimand (mu, Sigma) is unchanged, but a
                      row's tail quantile depends on how much of its variance the factor
                      carries -- a per-direction error one radius cannot absorb.

Revenue noise is a truncated normal (|eps| <= PRICE_TRUNC * r_nom), so the context has
compact support; demand is clipped to [0, DEMAND_CLIP].
"""

import numpy as np

DEMAND_CLIP = 120.0
# Week-to-week relative price dispersion, sd of r / r_nom.
PRICE_NOISE = 0.05
# Revenue noise is TRUNCATED to +/- PRICE_TRUNC * r_nom (6 sd at PRICE_NOISE 0.05), as the
# paper's data appendix states. The truncation never binds on the paper's context seeds.
PRICE_TRUNC = 0.3


def category_matrix(n, k):
    """(n, k) 0/1 product-to-category indicator, one 1 per row."""
    W = np.zeros((n, k))
    for j, idxs in enumerate(np.array_split(np.arange(n), k)):
        W[idxs, j] = 1.0
    return W


def factor_loadings(n, k, d):
    """Substitution loadings of the common factor, normalized so mean(ell**2) == 1.

    Increasing in the SKU index (discretionary items swing more), alternating in sign so
    the factor moves demand between SKUs, then projected onto the orthogonal complement of
    the category indicators and the nominal demand level -- all at once: the indicators are
    mutually orthogonal but `d` is not orthogonal to them, so a sequential Gram-Schmidt
    would put category components straight back in.
    """
    ell = np.linspace(0.4, 1.6, n)
    ell = ell * ((-1.0) ** np.arange(n))
    B = np.hstack([category_matrix(n, k), np.asarray(d, dtype=float).reshape(n, 1)])
    ell = ell - B @ np.linalg.pinv(B) @ ell
    scale = np.sqrt(np.mean(ell ** 2))
    if scale <= 0:
        raise ValueError("degenerate factor loadings")
    return ell / scale


def factor_variance_coeffs(n, k, factor_share, base_var, signal_scale, season_amp, ell):
    """Solve for (f0, f1) in f(zeta) = f0 + f1 * w_season so that the common factor
    explains `factor_share` of the expected total demand variance.

    With w ~ U[0,1] coordinatewise,
        E tr(diag part)   = n*base_var + 0.5*signal_scale*n
        E tr(factor part) = E[f] * ||ell||^2
    and f(zeta) = E[f] * (1 - season_amp + 2*season_amp*w_season), so f ranges over
    E[f]*[1-season_amp, 1+season_amp] and averages to E[f].
    """
    diag_trace = n * base_var + 0.5 * signal_scale * n
    ef = factor_share * diag_trace / float(ell @ ell)
    return ef * (1.0 - season_amp), 2.0 * ef * season_amp


def make_problem_data(n, k, r_lo, r_hi, c_lo, c_hi, capacity_frac, return_scale, seed=27):
    """Deterministic problem economics, shared by every method and every seed.

    Returns
    -------
    r_nom : (n,) nominal unit revenue -- a geometric ladder over [r_lo, r_hi]
    c     : (n,) per-SKU shelf caps, anti-aligned with r_nom
    C     : scalar total capacity, `capacity_frac` of expected total demand
    t, h  : (n,) transportation and holding costs
    d     : (n,) nominal demand level
    """
    rng = np.random.RandomState(seed)
    # ONE shared permutation decouples the price tier from the merchandise category (a
    # contiguous index block) while revenue and shelf space stay anti-aligned.
    perm = rng.permutation(n)
    r_nom = np.geomspace(r_lo, r_hi, n)[perm]
    c = np.geomspace(c_hi, c_lo, n)[perm]
    d = rng.uniform(10, 20, n)
    t = rng.uniform(0.1, 0.3, n)
    h = rng.uniform(0.1, 0.3, n)
    # E[mu_i] = d_i - 0.1*r_i + 0.5*return_scale (promo/competitor terms are mean-zero).
    expected_demand = float(np.sum(d - 0.1 * r_nom + 0.5 * return_scale))
    C = capacity_frac * expected_demand
    if C >= c.sum():
        raise ValueError(
            f"total capacity C={C:.1f} exceeds the sum of shelf caps {c.sum():.1f}; "
            "no feasible allocation exists")
    return r_nom, c, C, t, h, d


# Dedicated stream for the variance normalizer below. Fixed and independent of every
# experiment seed, so the constant it produces is the same for every split and every run.
_LEVEL_CAL_SEED = 907_001_337
_LEVEL_CAL_N = 200_000


def _price_noise(rng, r_nom, price_noise, shape, resample_seed):
    """N(0, (price_noise * r_nom)^2) truncated to |eps| <= PRICE_TRUNC * r_nom.

    A true truncated normal: out-of-range draws are REDRAWN, not clipped. Redraws come from
    a dedicated stream so the caller's `rng` is consumed exactly as without truncation and
    every later draw of the DGP is unchanged.
    """
    sd = price_noise * np.asarray(r_nom, dtype=float)
    eps = rng.normal(0, sd, shape)
    bound = PRICE_TRUNC * np.asarray(r_nom, dtype=float)
    bad = np.abs(eps) > bound
    if bad.any():
        aux = np.random.RandomState(resample_seed)
        while bad.any():
            eps = np.where(bad, aux.normal(0, sd, shape), eps)
            bad = np.abs(eps) > bound
    return eps


def _conditional_mean(r_data, w_reg, w_promo, w_comp, d, W, return_scale,
                      promo_scale, comp_scale, promo_curvature):
    """The conditional mean mu(x): category regime boost, promotion lift with diminishing
    returns, competitor-price substitution. The curvature term is centered at its mean
    over w_promo ~ U[0,1] (E[(w-1/2)^2] = 1/12), so it changes the SHAPE of the promotion
    response without shifting the average demand level."""
    mu = (d[None, :] - 0.1 * r_data + return_scale * (w_reg @ W.T)
          + promo_scale * np.outer(w_promo - 0.5, d)
          + comp_scale * np.outer(w_comp - 0.5, d))
    return mu + promo_curvature * np.outer((w_promo - 0.5) ** 2 - 1.0 / 12.0, d)


def _level_normalizer(n, k, r_nom, d, W, return_scale, promo_scale, comp_scale,
                      promo_curvature, price_noise):
    """E[mu] estimated on a large INDEPENDENT draw, for the variance_power scaling.

    A property of the population rather than of the sample, so the generated pairs are
    i.i.d. across the train / validation / test splits: normalizing by the sample's own
    mean would make the training covariance depend on the held-out contexts.
    """
    rng = np.random.RandomState(_LEVEL_CAL_SEED)
    r_cal = np.clip(r_nom + _price_noise(rng, r_nom, price_noise, (_LEVEL_CAL_N, n),
                                         _LEVEL_CAL_SEED + 1), 0.1, None)
    ctx = rng.uniform(-1, 1, size=(_LEVEL_CAL_N, k + 3))
    w = (ctx + 1) / 2
    mu_cal = _conditional_mean(r_cal, w[:, :k], w[:, k], w[:, k + 2], d, W,
                               return_scale, promo_scale, comp_scale, promo_curvature)
    return float(mu_cal.mean())


def gen_context_and_moments(n, N, seed, r_nom, d, *, k, base_var, signal_scale,
                            return_scale, factor_share, season_amp, promo_scale,
                            comp_scale, promo_curvature, variance_power,
                            price_noise=PRICE_NOISE, return_parts=False):
    """Draw N independent contexts and the conditional demand moments they induce.

    The context is x = (r, zeta) with zeta = (regime_1..regime_k, promo, season, comp),
    so `context` below has k+3 columns and the full predictor input has n + k + 3 dims.

    Returns (r_data, context, mu, sig) with shapes (N,n), (N,k+3), (N,n), (N,n,n).
    With `return_parts=True` also returns (diag_var, fvar, ell_x), the idiosyncratic and
    common-factor blocks with sig = diag(diag_var) + fvar * ell_x ell_x^T.

    Draw order (load-bearing for reproduction): the revenue noise, then the context.
    """
    rng = np.random.RandomState(seed)
    r_data = np.clip(r_nom + _price_noise(rng, r_nom, price_noise, (N, n), seed + 7_919_000),
                     0.1, None)

    W = category_matrix(n, k)
    ell = factor_loadings(n, k, d)
    f0, f1 = factor_variance_coeffs(n, k, factor_share, base_var, signal_scale,
                                    season_amp, ell)

    context = rng.uniform(-1, 1, size=(N, k + 3))
    w = (context + 1) / 2                       # in [0,1], affine in the context
    w_reg, w_promo, w_season, w_comp = w[:, :k], w[:, k], w[:, k + 1], w[:, k + 2]

    mu = _conditional_mean(r_data, w_reg, w_promo, w_comp, d, W, return_scale,
                           promo_scale, comp_scale, promo_curvature)

    # Covariance: idiosyncratic category variance + a seasonal common factor, at a FIXED
    # expected trace -- the factor takes `factor_share` of the variance budget away from
    # the idiosyncratic block rather than adding to it.
    diag_var = (1.0 - factor_share) * (base_var + signal_scale * (w_reg @ W.T))
    # Taylor's law, normalized by a population constant so the knob changes the variance's
    # DEPENDENCE on context without changing its overall scale.
    norm = _level_normalizer(n, k, r_nom, d, W, return_scale, promo_scale, comp_scale,
                             promo_curvature, price_noise)
    level = np.clip(mu / np.maximum(norm, 1e-9), 1e-6, None)
    diag_var = diag_var * level ** variance_power
    fvar = f0 + f1 * w_season                                   # (N,)
    ell_x = np.broadcast_to(ell, (N, n))
    outer_ell = ell_x[:, :, None] * ell_x[:, None, :]           # (N,n,n)
    sig = (diag_var[:, None, :] * np.eye(n)[None, :, :]
           + fvar[:, None, None] * outer_ell)
    if return_parts:
        return r_data, context, mu, sig, (diag_var, fvar, ell_x)
    return r_data, context, mu, sig


def generate_factor_data(n_train, n_val, n_test, n, y_nom, d, demand_seed, context_seed, *,
                         k, base_var, signal_scale, return_scale, factor_share, season_amp,
                         promo_scale, comp_scale, promo_curvature, variance_power,
                         factor_tail_dof, demand_clip=DEMAND_CLIP):
    """One i.i.d. draw of (data, r_data, context, indices_dict).

    `y_nom` plays the role of `r_nom` from `make_problem_data`. Train / validation / test
    are three disjoint blocks of the draw, so contexts are never shared across splits.

    Demand is u = mu + e + ell_x * f with e ~ N(0, diag_var) and f a Student-t_nu shock
    deflated by (nu-2)/nu, so Var f = fvar and Cov u = sig EXACTLY. The per-row draw order
    (e, then the factor normal, then its chi-square) is load-bearing for reproduction.
    """
    n_total = n_train + n_val + n_test
    r_data, context, mu, _, (diag_var, fvar, ell_x) = gen_context_and_moments(
        n, n_total, context_seed, y_nom, d, k=k, base_var=base_var,
        signal_scale=signal_scale, return_scale=return_scale,
        factor_share=factor_share, season_amp=season_amp, promo_scale=promo_scale,
        comp_scale=comp_scale, promo_curvature=promo_curvature,
        variance_power=variance_power, return_parts=True)

    nu = float(factor_tail_dof)
    if nu <= 2:
        raise ValueError(f"factor_tail_dof must exceed 2, got {nu}")
    rng = np.random.RandomState(demand_seed)
    data = np.empty((n_total, n))
    for i in range(n_total):
        e = rng.normal(0.0, 1.0, n) * np.sqrt(diag_var[i])
        f = rng.normal() * np.sqrt(fvar[i] * (nu - 2.0) / nu)
        f /= np.sqrt(rng.chisquare(nu) / nu)
        data[i] = np.clip(mu[i] + e + ell_x[i] * f, 0, demand_clip)

    indices_dict = {
        "train": np.arange(n_train),
        "validate": np.arange(n_train, n_train + n_val),
        "test": np.arange(n_train + n_val, n_total),
    }
    return data, r_data, context, indices_dict
