"""Figures of the paper. Reads the outputs of the studies, trains nothing.
Run: CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 python make_figures.py
"""
import csv, json, os, re
import numpy as np
from scipy.stats import norm
from scipy.optimize import brentq, minimize_scalar
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
RG = os.path.join(HERE, "..", "..", "research_group")
BLUE, ORANGE, AQUA, PURPLE = "#257de0", "#f47230", "#00b894", "#8e44ad"
INK, INK2, GRID = "#191919", "#666666", "#dddddd"
plt.rcParams.update({
    "font.family": "serif", "font.serif": ["cmr10"], "mathtext.fontset": "cm",
    "axes.formatter.use_mathtext": True, "axes.unicode_minus": False,
    "font.size": 9, "axes.labelsize": 9, "xtick.labelsize": 8, "ytick.labelsize": 8,
    "legend.fontsize": 8, "axes.spines.top": False, "axes.spines.right": False,
    "axes.edgecolor": INK2, "axes.linewidth": 0.6, "xtick.color": INK2, "ytick.color": INK2,
    "axes.labelcolor": INK, "text.color": INK, "legend.frameon": False,
    "pdf.fonttype": 42, "savefig.bbox": "tight", "savefig.pad_inches": 0.02})


def save(fig, name):
    fig.savefig(os.path.join(HERE, name + ".pdf"))
    fig.savefig(os.path.join(HERE, name + ".png"), dpi=170)
    plt.close(fig)


def two_constraints(eps=0.10, g=(1.0, 4.0)):
    T = norm.sf
    rho = brentq(lambda r: 1 - (1 - T(r)) ** 2 - eps, 0, 5)
    s2 = lambda s1: norm.isf(1 - (1 - eps) / (1 - T(s1)))
    lo = norm.isf(eps) + 1e-6
    cost = lambda s1: g[0] * s1 + g[1] * s2(s1)
    best = minimize_scalar(cost, bounds=(lo, 5), method="bounded", options=dict(xatol=1e-10)).x
    s_best = (best, s2(best))
    lam = norm.pdf(rho) / T(rho)
    q = np.array(g) / sum(g)
    rec = rho - np.log(q / 0.5) / lam
    shift = brentq(lambda t: 1 - (1 - T(rec[0] + t)) * (1 - T(rec[1] + t)) - eps, -1, 1)
    s_rec = rec + shift
    share = lambda s: T(s[1]) / (T(s[0]) + T(s[1]))
    out = dict(rho=rho, best=s_best, recipe=tuple(s_rec), share_best=share(s_best), share_rec=share(s_rec),
               save_best=1 - cost(best) / (sum(g) * rho), save_rec=1 - np.dot(g, s_rec) / (sum(g) * rho))
    print("two constraints", out)

    fig, (a, b) = plt.subplots(1, 2, figsize=(6.3, 2.75), gridspec_kw=dict(wspace=0.32))
    u = np.random.default_rng(3).standard_normal((700, 2))
    a.scatter(u[:, 0], u[:, 1], s=4, color="#b5b5b5", lw=0, zorder=1)
    L = 3.3
    for s, c in (((rho, rho), BLUE), (s_best, ORANGE)):
        a.plot([-L, s[0], s[0]], [s[1], s[1], -L], color=c, lw=2, zorder=3, solid_joinstyle="round")
    a.annotate("one size", (-3.2, rho + 0.12), color=INK, fontsize=8)
    a.annotate("best set", (-3.2, s_best[1] - 0.45), color=INK, fontsize=8, bbox=dict(fc="white", ec="none", pad=0.8, alpha=0.85))
    a.set(xlim=(-L, L), ylim=(-L, L), xlabel=r"error of constraint 1, price 1", ylabel=r"error of constraint 2, price 4",
          xticks=[-3, 0, 3], yticks=[-3, 0, 3])
    a.set_aspect("equal")
    s1 = np.linspace(lo + 1e-3, 3.6, 3000)
    x = np.array([share((v, s2(v))) for v in s1]); y = np.array([cost(v) for v in s1])
    ref = sum(g) * rho
    b.plot(x, 100 * (y / ref - 1), color=INK2, lw=2, zorder=2)
    b.axvline(0.8, color=GRID, lw=1, zorder=0)
    b.annotate("price share\nof constraint 2", (0.79, 13.2), ha="right", va="top", fontsize=8, color=INK2)
    for s, c, lab, off, ha in (((rho, rho), BLUE, "one size", (6, 5), "left"), (s_best, ORANGE, "best set", (0, -13), "center")):
        yy = 100 * (np.dot(g, s) / ref - 1)
        b.plot(share(s), yy, "o", ms=8, color=c, mec="white", mew=1.5, zorder=4)
        b.annotate(lab, (share(s), yy), xytext=off, textcoords="offset points", ha=ha, fontsize=8)
    b.set(xlim=(0.2, 1), ylim=(-10, 14), xlabel="share of the risk given to constraint 2", ylabel="cost of protection, change in %",
          yticks=[-5, 0, 5, 10])
    b.grid(axis="y", color=GRID, lw=0.5); b.set_axisbelow(True)
    save(fig, "two_constraints")
    return out


def trained():
    txt = open(os.path.join(RG, "trained", "analysis.txt")).read()
    blocks = {}
    for tails, design, body in re.findall(r"== (\w+) tails, design (D\d): 2m loss / W\n(.*?)(?=\n\n|\n==|\Z)", txt, re.S):
        lines = body.strip().split("\n"); head = lines[0].split()
        blocks[tails, design] = [dict(zip(head, map(float, l.split()))) for l in lines[1:] if re.match(r"\s*\d", l)]
    fig, axes = plt.subplots(1, 2, figsize=(6.3, 2.6), gridspec_kw=dict(wspace=0.22))
    # d = 9 and 19 are the numbers of free parameters fixed in trained/PREREGISTRATION.md
    for ax, design, d in zip(axes, ("D0", "D1"), (9, 19)):
        rows = [r for r in blocks["exp", design] if r["m"] >= 100]
        k = np.linspace(0, 4.2, 200)
        ax.plot(k, 1 + d * k, color=BLUE, lw=2, zorder=2)
        ax.plot(k, 0 * k + 1 + d, color=ORANGE, lw=2, zorder=2)
        ax.plot(k, 0 * k + 1 + d / np.e, color=AQUA, lw=2, zorder=2)
        for key, c in (("one", BLUE), ("cvar", ORANGE), ("cvar_e", AQUA)):
            ax.plot([r["KL/A"] for r in rows], [r[key] for r in rows], "o", ms=5, color=c, mec="white", mew=0.7, zorder=3)
        ax.set(xlim=(-0.08, 4.2), ylim=(0, 4.25 * (1 + d)), xlabel=r"divergence in units of $d/(2m)$", yticks=np.arange(5) * (10 if d == 9 else 20))
        ax.grid(axis="y", color=GRID, lw=0.5); ax.set_axisbelow(True)
        ax.text(2.55, 1 + 2.85 * d, "one size", ha="right", fontsize=8)
        ax.text(4.15, 1.06 * (1 + d), "trained at the target", ha="right", va="bottom", fontsize=8)
        ax.text(4.15, 1.12 * (1 + d / np.e), "trained at a looser level", ha="right", va="bottom", fontsize=8)
        ax.set_title(r"$d=%d$" % d, fontsize=9, loc="left", color=INK2)
    axes[0].set_ylabel(r"loss in units of $W/(2m)$")
    save(fig, "trained")


def reserve():
    rows = [r for r in csv.DictReader(open(os.path.join(RG, "why", "why.csv"))) if r["control"] == "False" and r["eps"] == "0.1"]
    R = np.array([float(x["R"]) for x in rows]); F = np.array([float(x["F1"]) for x in rows]); H = np.array([float(x["transfer"]) for x in rows])
    rank = lambda v: np.argsort(np.argsort(v))
    print("reserve", len(rows), "rank corr", np.corrcoef(rank(F), rank(R))[0, 1], np.corrcoef(rank(H), rank(R))[0, 1])
    fig, axes = plt.subplots(1, 4, figsize=(6.7, 2.2), gridspec_kw=dict(wspace=0.3, width_ratios=[1, 1, 0.12, 1])); axes[2].remove(); axes = [axes[0], axes[1], axes[3]]
    lo, hi = -9, 11
    for ax, v, lab in ((axes[0], F, "shares of the past, %"), (axes[1], H, "shares of the test period, %")):
        ax.plot([lo, hi], [lo, hi], color=INK2, lw=0.8, zorder=1); ax.axhline(0, color=GRID, lw=0.8, zorder=0); ax.axvline(0, color=GRID, lw=0.8, zorder=0)
        ax.plot(v, R, "o", ms=5, color=BLUE, mec="white", mew=0.7, zorder=3)
        ax.set(xlim=(lo, hi), ylim=(lo, hi), xticks=[-5, 0, 5, 10], yticks=[-5, 0, 5, 10], xlabel="formula with\n" + lab)
        ax.set_aspect("equal")
    axes[0].set_ylabel("realized gain, %")
    # means over the 28 cases at 10% violation, confirm/REPORT.md, Section 7
    weeks, half, full = [2, 4, 8, 32], [-0.6, 0.2, 0.9, 1.5], [-5.3, -2.9, -0.9, 0.9]
    ax = axes[2]; ax.axhline(0, color=GRID, lw=0.8, zorder=0)
    ax.plot(weeks, half, "-o", color=AQUA, lw=2, ms=6, mec="white", mew=0.8); ax.plot(weeks, full, "-o", color=ORANGE, lw=2, ms=6, mec="white", mew=0.8)
    ax.text(3.2, 0.75, "half move", fontsize=8, ha="center"); ax.text(9.5, -2.1, "full move", fontsize=8)
    ax.set_xscale("log"); ax.set_xticks(weeks); ax.set_xticklabels([str(w) for w in weeks]); ax.minorticks_off()
    ax.set(xlabel="weeks of training data", ylabel="mean realized gain, %", ylim=(-6, 3), yticks=[-6, -3, 0, 3])
    ax.set_box_aspect(1)
    save(fig, "reserve")


def learned_mult():
    import glob
    D = [json.load(open(f)) for f in glob.glob(os.path.join(RG, "multiply_trained", "main", "*.json"))]
    rat = np.array([0, 0.25, 0.5, 1, 2, 4]); ms = (100, 200, 400, 800)
    val = lambda c, m, k: np.array([np.median([np.nanmean(d["cells"][j]["loss"][k]) * m / 2 for d in D if d["coupling"] == c and d["m"] == m]) for j in range(6)])
    fig, axes = plt.subplots(1, 3, figsize=(6.5, 2.45), sharey=True, gridspec_kw=dict(wspace=0.12))
    for ax, c, title in zip(axes, ("separate", "dense", "parallel"), ("no shared products", "shared products", "nearly parallel constraints")):
        for key, col in (("one", BLUE), ("vec", ORANGE), ("vec_e", AQUA), ("split", PURPLE)):
            Y = np.array([val(c, m, key) for m in ms])
            if key == "vec" and c == "parallel":
                for y in Y: ax.plot(rat, y, color=col, lw=1, alpha=0.6, zorder=2)
            else: ax.plot(rat, Y.mean(0), color=col, lw=2, zorder=2)
            for y in Y: ax.plot(rat, y, "o", ms=4.2, color=col, mec="white", mew=0.6, zorder=3)
        ax.set(xlim=(-0.1, 4.2), ylim=(0, 4.2), xticks=range(5), yticks=range(5), xlabel=r"divergence in units of $d/(2m)$")
        ax.grid(axis="y", color=GRID, lw=0.5); ax.set_axisbelow(True); ax.set_title(title, fontsize=8.5, loc="left", color=INK2)
    box = dict(fc="white", ec="none", pad=0.6, alpha=0.85); T = lambda i, x, y, s, **k: axes[i].text(x, y, s, fontsize=7.5, bbox=box, zorder=4, **k)
    T(0, 2.45, 3.62, "one size", ha="right"); T(0, 4.1, 1.38, "trained at the target", ha="right"); T(0, 4.1, 0.1, "trained at a looser level", ha="right")
    T(1, 4.1, 1.42, "trained at the target", ha="right"); T(1, 4.1, 0.55, "price split", ha="right"); T(1, 1.75, 2.35, "one size", ha="right")
    for y, m in zip([val("parallel", m, "vec")[2] for m in ms], ms): T(2, 0.62, y + 0.12, r"$m=%d$" % m, color=INK2)
    T(2, 4.1, 2.85, "trained at the target", ha="right"); T(2, 2.55, 0.95, "one size"); T(2, 4.1, 0.08, "price split, and looser level", ha="right")
    axes[0].set_ylabel(r"loss in units of $Wd/(2m)$")
    save(fig, "learned_mult")


if __name__ == "__main__":
    two_constraints(); trained(); learned_mult(); reserve()
