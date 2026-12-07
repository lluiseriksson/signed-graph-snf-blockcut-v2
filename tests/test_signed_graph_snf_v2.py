"""Adversarial pytest suite for ARR-2026-413NDN10VG8TTBA4 v2."""

from __future__ import annotations

import math
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_signed_graph_snf_v2 as V  # noqa: E402


def test_ast_zero_float_gate() -> None:
    audit = V.ast_audit_file(ROOT.joinpath("scripts", "verify_signed_graph_snf_v2.py"))
    assert audit["passed"] is True
    assert audit["float_literals"] == 0
    assert audit["float_calls"] == 0
    assert audit["true_divs"] == 0
    assert audit["banned_imports"] == []
    assert audit["ast_nodes"] >= 2000


def test_full_verification_suite_and_report() -> None:
    rc = V.main()
    assert rc == 0
    report = V.run_all_suites()
    assert report["total_assertions"] >= 800
    assert report["double_cover_v2_bounds"] == {
        "max_v2_dc_minus_sum": 1,
        "max_v2_sum_minus_dc": 1,
    }


def test_adversarial_m_arrow_extreme_divisibility() -> None:
    """High-multiplicity prime powers and mixed parities for k = 1..7."""
    cases = [
        [2 ** 5],
        [3 ** 4],
        [12, 12, 12, 12, 12],
        [3, 9, 27, 81, 243],
        [4, 8, 16, 32, 64],
        [3, 4, 6, 9, 12, 18],
        [5, 10, 15, 20, 25, 30, 35],
        [2, 2, 2, 2, 2, 2, 2],
        [7, 7, 7, 14, 14, 28],
    ]
    for ells in cases:
        assert V.snf_exact(V.m_arrow(ells)) == V.m_arrow_closed_snf(ells)


def test_adversarial_balanced_block_gluing_multi_block_chain() -> None:
    """Iterated balanced block peeling on a non-cactus block-cut graph with arbitrary switchings."""
    rng = random.Random(99413)
    # Unbalanced core K_5^- (vertices 0..4) glued to balanced K_{3,3}^+ at v=4 and balanced C_8^+ at v=0
    h_edges = [(u, v, -1 if (u == 0 and v == 1) else 1) for u in range(5) for v in range(u + 1, 5)]
    # Attach K_{3,3}^+ at v=4 (new vertices 5..9)
    b1_local = [(u, v, 1) for u in range(3) for v in range(3, 6)]
    b1_edges = [(4 if u == 0 else 4 + u, 4 if v == 0 else 4 + v, 1) for u, v, _ in b1_local]
    # Attach C_8^+ at v=0 (new vertices 10..16)
    b2_edges = [(0, 10, 1)] + [(10 + i, 11 + i, 1) for i in range(6)] + [(16, 0, 1)]
    all_edges = h_edges + b1_edges + b2_edges
    chi = [rng.choice((1, -1)) for _ in range(17)]
    L_tot = V.signed_laplacian(17, V.switch_edges(all_edges, chi))
    L_H = V.signed_laplacian(5, h_edges)
    L_b1 = V.signed_laplacian(6, b1_local)
    Lv_b1 = [row[1:] for row in L_b1[1:]]
    L_b2 = V.signed_laplacian(8, [(i, (i + 1) % 8, 1) for i in range(8)])
    Lv_b2 = [row[1:] for row in L_b2[1:]]
    assert V.snf_exact(L_tot) == V.snf_exact(V.block_diag(L_H, Lv_b1, Lv_b2))


def test_adversarial_bicyclic_all_three_regimes_large_bridge() -> None:
    """Verify (+,+), (+,-), (-,-) for large bridge length d = 7 and arbitrary non-hub forests."""
    rng = random.Random(77413)
    d = 7
    for a, b in ((3, 3), (3, 4), (4, 6), (6, 9), (5, 8)):
        # (+,+)
        n1, e1 = V.build_bicyclic_bridge(a, 1, d, b, 1, 5, rng)
        g = math.gcd(a, b)
        assert V.snf_exact(V.signed_laplacian(n1, e1)) == [1] * (n1 - 3) + [g, (a // g) * b, 0]
        # (+,-)
        n2, e2 = V.build_bicyclic_bridge(a, 1, d, b, -1, 5, rng)
        s2 = V.snf_exact(V.signed_laplacian(n2, e2))
        if b % 2 == 1:
            g4 = math.gcd(a, 4)
            exp2 = [1] * (n2 - 1) + [4 * a] if g4 == 1 else [1] * (n2 - 2) + [g4, (a // g4) * 4]
        else:
            exp2 = [1] * (n2 - 2) + [2, 2 * a] if a % 2 == 1 else [1] * (n2 - 3) + [2, 2, a]
        assert s2 == exp2
        # (-,-)
        n3, e3 = V.build_bicyclic_bridge(a, -1, d, b, -1, 5, rng)
        s_val = a + b + 4 * d
        if a % 2 == 1 and b % 2 == 1:
            exp3 = [1] * (n3 - 1) + [4 * s_val]
        elif (a + b) % 2 == 1:
            exp3 = [1] * (n3 - 2) + [2, 2 * s_val]
        else:
            exp3 = [1] * (n3 - 3) + [2, 2, s_val]
        assert V.snf_exact(V.signed_laplacian(n3, e3)) == exp3


def test_adversarial_double_cover_balanced_and_disconnected() -> None:
    """Verify Theorem 2.2 holds even on balanced and disconnected signed graphs."""
    rng = random.Random(55413)
    # Disjoint union of balanced C_4^+ and unbalanced C_5^- with random switching
    edges = [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1),
        (4, 5, 1), (5, 6, 1), (6, 7, 1), (7, 8, 1), (8, 4, -1),
    ]
    chi = [rng.choice((1, -1)) for _ in range(9)]
    sw = V.switch_edges(edges, chi)
    L_uns = V.signed_laplacian(9, [(u, v, 1) for u, v, _ in sw])
    L_sig = V.signed_laplacian(9, sw)
    L_dc = V.double_cover_laplacian(9, sw)
    s_dc = V.snf_exact(L_dc)
    s_sum = V.snf_exact(V.block_diag(L_uns, L_sig))
    assert [V.odd_part(x) for x in s_dc] == [V.odd_part(x) for x in s_sum]
    for a, b in zip(s_dc, s_sum):
        assert (a == 0) == (b == 0)
        if a > 0:
            assert abs(V.v2(a) - V.v2(b)) <= 1
