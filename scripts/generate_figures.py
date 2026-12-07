#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Figure 1 for ARR-2026-413NDN10VG8TTBA4 v2
from data/verification_report.json.
"""

from __future__ import annotations

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def v2(x: int) -> int:
    if x <= 0:
        return 0
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c


def main() -> None:
    root = pathlib.Path(__file__).resolve().parent.parent
    report = json.loads(root.joinpath("data", "verification_report.json").read_text(encoding="utf-8"))
    out_dir = root.joinpath("paper", "figures")
    out_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 8.5,
        "axes.titlesize": 9.2,
        "axes.labelsize": 8.5,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 7.4,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(1, 3, figsize=(12.2, 3.65), dpi=300)
    plt.subplots_adjust(wspace=0.30, left=0.055, right=0.985, top=0.86, bottom=0.18)

    # ------------------------------------------------------------------
    # Panel (a): Double-cover 2-adic sandwich on K4 (all -1) and C4^-
    # ------------------------------------------------------------------
    ax = axes[0]
    ex_map = {e["name"]: e for e in report["double_cover_examples"]}
    k4_ex = ex_map["K4 all-minus"]
    s_dc = [x for x in k4_ex["snf_dc"] if x > 0]
    s_sum = [x for x in k4_ex["snf_L_plus_Lsig"] if x > 0]
    idxs = list(range(1, len(s_dc) + 1))
    v_dc = [v2(x) for x in s_dc]
    v_sum = [v2(x) for x in s_sum]

    ax.fill_between(
        idxs,
        [max(0, v - 1) for v in v_sum],
        [v + 1 for v in v_sum],
        color="#dbeafe",
        alpha=0.85,
        label=r"$\pm 1$ sandwich band",
    )
    ax.plot(idxs, v_sum, "s--", color="#1d4ed8", linewidth=1.5, markersize=5.0,
            label=r"$v_2(s_i(L \oplus L_\sigma))$")
    ax.plot(idxs, v_dc, "o-", color="#b91c1c", linewidth=1.6, markersize=5.2,
            label=r"$v_2(s_i(L(\widetilde{G}^\sigma)))$")
    ax.set_title(r"(a) Double-Cover $2$-Adic Sandwich ($K_4^-$)")
    ax.set_xlabel(r"Nonzero invariant-factor index $i$")
    ax.set_ylabel(r"$2$-adic valuation $v_2(s_i)$")
    ax.set_xticks(idxs)
    ax.set_yticks([0, 1, 2, 3, 4])
    ax.set_ylim(-0.2, 4.2)
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")
    ax.annotate(r"odd part $= 3$ identical", xy=(7, 3.03), xytext=(4.15, 3.62),
                fontsize=7.3, color="#334155",
                arrowprops=dict(arrowstyle="->", color="#64748b", lw=0.8))

    # ------------------------------------------------------------------
    # Panel (b): Bicyclic bridge scaling across all 3 sign regimes
    # ------------------------------------------------------------------
    ax = axes[1]
    ds = [0, 1, 2, 3, 4, 5, 6]
    a, b = 4, 6
    det_ff = [4 * (a + b + 4 * d) for d in ds]
    det_bf = [4 * a for _ in ds]
    prod_bb = [a * b for _ in ds]  # product of nonzero invariant factors gcd(a,b)*lcm(a,b)=a*b

    ax.plot(ds, det_ff, "o-", color="#b91c1c", linewidth=1.8, markersize=5.0,
            label=r"$(-,-)$: $\det L = 4(a+b+4d)$")
    ax.plot(ds, prod_bb, "^-.", color="#0f766e", linewidth=1.6, markersize=5.0,
            label=r"$(+,+)$: $\prod_{s_i>0} s_i = ab$ (flat)")
    ax.plot(ds, det_bf, "s--", color="#1d4ed8", linewidth=1.6, markersize=4.8,
            label=r"$(+,-)$: $\det L = 4a$ (flat)")
    ax.set_title(r"(b) Complete $3$-Regime Bridge Scaling ($a=4, b=6$)")
    ax.set_xlabel(r"Bridge path length $d$ (edges)")
    ax.set_ylabel(r"Nonzero torsion product $\prod_{s_i>0} s_i$")
    ax.set_xticks(ds)
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")

    # ------------------------------------------------------------------
    # Panel (c): Signature-invariant F_2-corank rigidity
    # ------------------------------------------------------------------
    ax = axes[2]
    f2_rows = report["f2_rigidity_summary"]
    labels = [r"$K_{3,3}$", "Petersen", r"$K_5$", r"$Q_3$", r"$C_4^+\!\sqcup\!C_3^-\!\sqcup\!C_5^-\!\sqcup\!K_2$"]
    coranks = [row["f2_corank"] for row in f2_rows]
    orders = [row["n"] for row in f2_rows]
    x = list(range(len(labels)))
    w = 0.36
    ax.bar([i - w / 2 for i in x], orders, width=w, color="#cbd5e1", edgecolor="#475569",
           linewidth=0.7, label=r"Order $n$")
    bars = ax.bar([i + w / 2 for i in x], coranks, width=w, color="#0f766e", edgecolor="#134e4a",
                  linewidth=0.7, label=r"$n - \mathrm{rank}_{\mathbb{F}_2}(L(G))$")
    for bar, val in zip(bars, coranks):
        ax.text(bar.get_x() + bar.get_width() / 2, val + 0.35, str(val),
                ha="center", va="bottom", fontsize=7.6, fontweight="bold", color="#0f172a")
    ax.set_title(r"(c) Signature-Invariant $\mathbb{F}_2$-Corank Rigidity")
    ax.set_xticks(x)
    ax.set_xticklabels(labels, rotation=14, ha="right")
    ax.set_ylabel("Vertex count / even-factor count")
    ax.set_ylim(0, max(orders) + 2.8)
    ax.grid(axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cbd5e1")

    pdf_path = out_dir.joinpath("fig1_signed_graph_snf_v2.pdf")
    png_path = out_dir.joinpath("fig1_signed_graph_snf_v2.png")
    fig.savefig(pdf_path)
    fig.savefig(png_path, dpi=240)
    plt.close(fig)
    print(f"WROTE {pdf_path} and {png_path}")


if __name__ == "__main__":
    main()
