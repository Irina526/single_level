"""Contextual sector-factor return DGP for `portfolio`.

n assets in k contiguous sectors. The context is (k sector heats, volatility state, momentum
state) ~ U[-1, 1]^(k+2). The sigmoid sector structure acts on the LOG-return moments and the
realized return is lognormal, so 1 + u > 0 holds by construction and the arithmetic moments
are exponential in the context: a linear predictor head is misspecified, a nonlinear one can
represent the map, and `moments()` gives the exact conditional (mu, Sigma) the oracle arms use.

Every draw is confined to the compact box [u_clip_lo, u_clip_hi] = [-1, 3] so the support is
bounded in both directions, as the finite-sample theory assumes (see the U_CLIP comment).

Why the structure is what it is
-------------------------------
`inventory/analysis/WHY_LRO_BEATS_PRETRAIN.md` decomposes the LRO-over-Pretrained advantage
as Psi_B * Psi_A. Psi_A (Theorem 2, the dispersion of lambda_l sigma_l over active rows) is
raised by a common factor in the covariance: the epigraph row's normal is DENSE (portfolio
weights) while the loss-limit rows' normals are near-coordinate, so an all-positive market
factor makes sigma_l span an order of magnitude across rows. A market factor over a
sector-dependent idiosyncratic block is the textbook finance model, not a contrivance.

Everything is implemented in torch and the numpy sampler wraps it, so the dataset and the
oracle's moments cannot disagree.
"""

import numpy as np
import torch

DTYPE = torch.double

CONTEXT_EXTRA = 2            # volatility state + momentum state, on top of the k sector heats
MU_NOM_LO, MU_NOM_HI = 0.0, 0.01


# --- signal-to-noise -----------------------------------------------------------
#   vol_level  target per-period return standard deviation
#   snr        cross-sectional spread of the conditional mean, in units of vol_level
# The raw scales are derived from these two so the knob's value is the quantity it names
# (`_calibrate_snr` then pins the ACHIEVED snr). The paper's snr 2 is a very strong quant
# factor (a long-short sector bet with a per-period Sharpe ~1.4); 0.5 would be an
# equity-market Sharpe.
def derive_scales(snr, vol_level, base_frac=0.030 / 0.075):
    """(base_var, signal_scale, return_scale) in LOG space from (snr, vol_level).

    Variance is split between a floor and a sector-dependent part in the 2:3 ratio, so
    `snr`/`vol_level` change the LEVEL without changing how much of the variance the
    context explains.
    """
    total_var = float(vol_level) ** 2
    # E[w] = 0.5, so E[var] = base_var + 0.5 * signal_scale = total_var
    base_var = base_frac * total_var
    signal_scale = 2.0 * (total_var - base_var)
    return base_var, signal_scale, float(snr) * float(vol_level)


# u_clip_lo / u_clip_hi: the COMPACT SUPPORT box the realized return is confined to, so the
# finite-sample results' bounded-support assumption holds literally.
#   u >= -1  is NOT a truncation: returns are exp(draw) - 1, so it holds with probability 1
#            (limited liability); it is written down only so the support is explicit.
#   u <=  3  IS the only truncation: P(u > 3) = 1.2e-8 per name-draw at (snr 2.0, vol 0.15),
#            an expected 0.012 clipped draws across all four reported blocks.
# Why 3 and not tighter: at 2.0 the rate is 1.9e-6 (~2 expected clipped draws), and the set's
# reach max_x (mean_i(x) + rho sd_i(x)) is +2.04 (n=10) / +2.38 (n=30) at rho = 5, the top of
# the `lro_rho_hi` bracket. The clip can only make the reported metrics WORSE: every uncertain
# row is nonincreasing in u with z >= 0, so clipping the upper tail only touches draws far
# below the 90th percentile of the loss. `moments()` keeps the untruncated lognormal formula,
# so the oracle arms are exact up to this 1.2e-8 of mass.


def sector_matrix(n, k):
    """(n, k) 0/1 asset-to-sector indicator, one 1 per row."""
    W = np.zeros((n, k))
    for j, idxs in enumerate(np.array_split(np.arange(n), k)):
        W[idxs, j] = 1.0
    return W


def sector_adjacency(k):
    """Ring/supply-chain adjacency: sector j couples to j-1 and j+1 only."""
    A = np.zeros((k, k))
    for j in range(k):
        for nb in {(j - 1) % k, (j + 1) % k} - {j}:
            A[j, nb] = 1.0
    return A


def factor_loadings(n):
    """All-positive market-factor loadings (larger for higher-beta names), mean(ell**2) = 1.
    All-positive keeps the dense epigraph row's sigma large relative to the sparse rows'."""
    ell = np.linspace(0.4, 1.6, n)
    rms = np.sqrt(np.mean(ell ** 2))
    return ell / rms


def factor_variance_coeffs(n, factor_share, base_var, signal_scale, ell, vol_amp):
    """(f0, f1) so the factor carries `factor_share` of the EXPECTED total variance.

    Trace-preserving: the diagonal block is scaled by (1 - factor_share) and the factor
    supplies the rest, so `factor_share` is pure anisotropy at flat total variance rather
    than a variance-level change.
    """
    diag_budget = n * base_var + signal_scale * n * 0.5      # E[w] = 0.5 per sector
    target = factor_share * diag_budget
    # E[f(x_vol)] = f0 with x_vol ~ U(-1,1) symmetric, so E[trace] = f0 * sum(ell^2).
    f0 = target / float(np.sum(ell ** 2))
    return f0, vol_amp * f0


def _sector_weights(ctx_sector, steepness, interaction_scale, adj):
    """Sector 'hotness' in (0,1)^k: a sigmoid with sector-adjacency cross terms."""
    inter = ctx_sector * (ctx_sector @ adj.T)
    return torch.sigmoid(steepness * ctx_sector + interaction_scale * inter)


class SectorReturnDGP:
    """Conditional return law: moments, sampler and context draw."""

    def __init__(self, n, context_k, mu_nom, snr, vol_level, extra_mean_scale, steepness,
                 interaction_scale, factor_share, vol_amp, momentum_scale, u_clip_lo,
                 u_clip_hi):
        base_var, signal_scale, return_scale = derive_scales(snr, vol_level)
        self.snr, self.vol_level = snr, vol_level
        self.extra_mean_scale = extra_mean_scale
        self.n, self.k = n, context_k
        self.context_extra = CONTEXT_EXTRA
        self.context_dim = context_k + CONTEXT_EXTRA
        self.base_var, self.signal_scale, self.return_scale = base_var, signal_scale, return_scale
        self.steepness, self.interaction_scale = steepness, interaction_scale
        self.momentum_scale = momentum_scale
        self.u_clip_lo, self.u_clip_hi = float(u_clip_lo), float(u_clip_hi)
        if self.u_clip_lo >= self.u_clip_hi:
            raise ValueError(f"u_clip_lo {self.u_clip_lo} must be below u_clip_hi {self.u_clip_hi}")
        if self.u_clip_lo < -1.0:
            raise ValueError(f"u_clip_lo {self.u_clip_lo} is below the 1 + u > 0 floor")

        self.mu_nom = torch.as_tensor(mu_nom, dtype=DTYPE)
        self.W = torch.tensor(sector_matrix(n, context_k), dtype=DTYPE)
        self.adj = torch.tensor(sector_adjacency(context_k), dtype=DTYPE)
        ell_np = factor_loadings(n)
        self.ell = torch.tensor(ell_np, dtype=DTYPE)
        self.factor_share = factor_share
        self.f0, self.f1 = factor_variance_coeffs(
            n, factor_share, base_var, signal_scale, ell_np, vol_amp)
        # Fixed per-asset loadings on the non-sector context, mean-zero across assets so
        # this adds cross-sectional dispersion rather than a common drift.
        rng0 = np.random.RandomState(9876)
        el = rng0.randn(CONTEXT_EXTRA, n) / np.sqrt(CONTEXT_EXTRA)
        el = el - el.mean(axis=1, keepdims=True)
        self.extra_loadings = torch.tensor(el, dtype=DTYPE)
        self._calibrate_snr(float(snr))

    def _calibrate_snr(self, target):
        """Rescale `return_scale` so the ACHIEVED signal-to-noise equals `target`.

        Needed because the mean spread has two sources -- the sector term and the
        non-sector context term -- so a raw `return_scale` does not by itself pin the SNR
        (requesting snr = 2.0 delivered 2.87 before this). Deterministic: a fixed-seed
        context sample, three passes (the arithmetic moments are exponential in the log
        ones, so the spread is only very nearly proportional to `return_scale`).
        """
        g = torch.Generator().manual_seed(20240917)
        ctx = torch.rand(512, self.context_dim, dtype=DTYPE, generator=g) * 2 - 1
        for _ in range(3):
            mean, cov = self.moments(ctx)
            sd = float(torch.diagonal(cov, dim1=-2, dim2=-1).mean().sqrt())
            spread = float(mean.max(dim=0).values.mean() - mean.min(dim=0).values.mean())
            if spread <= 1e-12 or sd <= 1e-12:
                return
            achieved = spread / sd
            if abs(achieved - target) < 1e-3 * max(target, 1.0):
                return
            self.return_scale *= target / achieved

    # -- conditional moments ---------------------------------------------------
    def moments(self, context):
        """(mean, cov) of the ARITHMETIC return, given a (B, context_dim) context: the
        quantities a predictor is trying to learn."""
        m_link, cov_link = self._link_moments(context)
        var = torch.diagonal(cov_link, dim1=-2, dim2=-1)
        mean = torch.exp(m_link + 0.5 * var) - 1.0
        outer = (1.0 + mean).unsqueeze(-1) * (1.0 + mean).unsqueeze(-2)
        return mean, outer * (torch.exp(cov_link) - 1.0)

    def _link_moments(self, context):
        """Moments of the LOG return, where the sigmoid/factor structure lives."""
        ctx_sector = context[:, :self.k]
        vol = context[:, self.k]
        mom = context[:, self.k + 1]
        w = _sector_weights(ctx_sector, self.steepness, self.interaction_scale, self.adj)
        hot = w @ self.W.T                                            # (B, n)
        # Centred heat, return_scale * (hot - 0.5): without centring every name has
        # E[u] ~ +return_scale/2 per period (a Sharpe near 1 for every single name), and the
        # robust position cap beta_i / (rho*sd_i - mu_i) blows up for hot low-vol names.
        hot_m = hot - 0.5
        mean = (self.mu_nom.unsqueeze(0) + self.return_scale * hot_m
                + self.momentum_scale * self.return_scale * mom.unsqueeze(1))
        # Every non-sector context coordinate also moves the mean, with per-asset loadings,
        # so adding context dimensions adds mean variation instead of only diluting the kNN
        # neighbourhood.
        mean = mean + (self.extra_mean_scale * self.return_scale
                       * (context[:, self.k:] @ self.extra_loadings))
        diag = (1.0 - self.factor_share) * (self.base_var + self.signal_scale * hot)
        fvar = (self.f0 + self.f1 * vol).clamp_min(0.0)               # (B,)
        ell = self.ell.unsqueeze(0)                                    # (1, n)
        cov = torch.diag_embed(diag)
        cov = cov + fvar.view(-1, 1, 1) * (ell.unsqueeze(-1) * ell.unsqueeze(-2))
        return mean, cov

    def _chol(self, cov):
        eye = torch.eye(self.n, dtype=DTYPE).unsqueeze(0)
        return torch.linalg.cholesky(cov + 1e-10 * eye)

    # -- sampling --------------------------------------------------------------
    def sample_returns(self, context, generator=None):
        """One arithmetic return per context row: a Gaussian draw in log space, exp - 1,
        clipped to the support box."""
        centre, cov = self._link_moments(context)
        chol = self._chol(cov)
        B = context.shape[0]
        eps = torch.randn(B, self.n, dtype=DTYPE, generator=generator)
        draw = centre + torch.einsum("bij,bj->bi", chol, eps)
        return (torch.exp(draw) - 1.0).clamp(min=self.u_clip_lo, max=self.u_clip_hi)

    def sample_context(self, batch_size, generator=None):
        """Context draw, U[-1, 1]^context_dim."""
        return torch.rand(batch_size, self.context_dim, dtype=DTYPE, generator=generator) * 2 - 1


def generate_pretrain_dataset(dgp, N, seed, context_seed):
    """i.i.d. (context, return) sample from two explicit torch Generators: contexts on
    `context_seed`, returns on `seed` (separate streams, the inventory convention). No global
    torch seed is touched, so an MLP head's own initialization is unaffected."""
    g_ctx = torch.Generator().manual_seed(int(context_seed))
    g_ret = torch.Generator().manual_seed(int(seed))
    context = dgp.sample_context(N, generator=g_ctx)
    returns = dgp.sample_returns(context, generator=g_ret)
    return context.detach().numpy(), returns.detach().numpy()
