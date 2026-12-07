#!/usr/bin/env python3
"""
Exact Pure-Integer Verification Suite for ARR-2026-413NDN10VG8TTBA4 v2:
Integral Smith Normal Forms of Signed Graphs: Block-Cut Congruence Splitting,
Closed-Form Frustrated Cactus Flowers, Complete Bicyclic Bridges, and
Double-Cover 2-Primary Interleaving.

Strictly pure integer (Z) arithmetic:
- Zero floating-point literals, float() casts, or ast.Div ('/') nodes.
- Self-auditing AST checker guarantees zero floats, zero true divisions,
  and zero banned scientific/float imports.
"""

from __future__ import annotations

import ast
import json
import math
import pathlib
import random
import sys
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Pure-Integer Linear Algebra & Graph Primitives
# ---------------------------------------------------------------------------

def mat_zeros(rows: int, cols: int) -> List[List[int]]:
    return [[0] * cols for _ in range(rows)]


def mat_eye(n: int) -> List[List[int]]:
    M = mat_zeros(n, n)
    for i in range(n):
        M[i][i] = 1
    return M


def mat_transpose(A: Sequence[Sequence[int]]) -> List[List[int]]:
    if not A:
        return []
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_mul(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]]) -> List[List[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0]) if k else 0
    C = mat_zeros(m, n)
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for t in range(k):
            v = Ai[t]
            if v != 0:
                Bt = B[t]
                for j in range(n):
                    Ci[j] += v * Bt[j]
    return C


def mat_scale(c: int, A: Sequence[Sequence[int]]) -> List[List[int]]:
    return [[c * x for x in row] for row in A]


def block_diag(*blocks: Sequence[Sequence[int]]) -> List[List[int]]:
    rows = sum(len(b) for b in blocks)
    cols = sum(len(b[0]) if b else 0 for b in blocks)
    M = mat_zeros(rows, cols)
    r0 = 0
    c0 = 0
    for b in blocks:
        rb = len(b)
        cb = len(b[0]) if rb else 0
        for i in range(rb):
            for j in range(cb):
                M[r0 + i][c0 + j] = b[i][j]
        r0 += rb
        c0 += cb
    return M


def det_bareiss(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    n = len(mat)
    if n == 0:
        return 1
    A = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n):
        piv_row = -1
        for i in range(k, n):
            if A[i][k] != 0:
                piv_row = i
                break
        if piv_row == -1:
            return 0
        if piv_row != k:
            A[k], A[piv_row] = A[piv_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * piv - A[i][k] * A[k][j]) // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def snf_exact(mat: Sequence[Sequence[int]]) -> List[int]:
    """Exact pure-integer Smith Normal Form returning sorted non-negative diagonal."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    A = [list(row) for row in mat]
    r = 0
    lim = min(m, n)
    for _ in range(lim):
        while True:
            best = 0
            bi = -1
            bj = -1
            for i in range(r, m):
                row = A[i]
                for j in range(r, n):
                    v = abs(row[j])
                    if v > 0 and (best == 0 or v < best):
                        best = v
                        bi = i
                        bj = j
                        if best == 1:
                            break
                if best == 1:
                    break
            if best == 0:
                diag = [abs(A[i][i]) for i in range(r)] + [0] * (lim - r)
                return diag
            if bi != r:
                A[r], A[bi] = A[bi], A[r]
            if bj != r:
                for i in range(m):
                    A[i][r], A[i][bj] = A[i][bj], A[i][r]
            if A[r][r] < 0:
                for j in range(r, n):
                    A[r][j] = -A[r][j]
            piv = A[r][r]
            changed = False
            for i in range(r + 1, m):
                if A[i][r] != 0:
                    q = A[i][r] // piv
                    for j in range(r, n):
                        A[i][j] -= q * A[r][j]
                    if A[i][r] != 0:
                        changed = True
            if changed:
                continue
            for j in range(r + 1, n):
                if A[r][j] != 0:
                    q = A[r][j] // piv
                    for i in range(r, m):
                        A[i][j] -= q * A[i][r]
                    if A[r][j] != 0:
                        changed = True
            if changed:
                continue
            bad = -1
            for i in range(r + 1, m):
                for j in range(r + 1, n):
                    if A[i][j] % piv != 0:
                        bad = i
                        break
                if bad != -1:
                    break
            if bad != -1:
                for j in range(r, n):
                    A[r][j] += A[bad][j]
                continue
            break
        r += 1
    return [abs(A[i][i]) for i in range(lim)]


def rank_f2(mat: Sequence[Sequence[int]]) -> int:
    """Exact Gaussian elimination rank over GF(2)."""
    m = len(mat)
    n = len(mat[0]) if m else 0
    rows = [0] * m
    for i in range(m):
        mask = 0
        for j in range(n):
            if mat[i][j] & 1:
                mask |= 1 << j
        rows[i] = mask
    rk = 0
    for col in range(n):
        bit = 1 << col
        piv = -1
        for i in range(rk, m):
            if rows[i] & bit:
                piv = i
                break
        if piv == -1:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(m):
            if i != rk and (rows[i] & bit):
                rows[i] ^= rows[rk]
        rk += 1
    return rk


def odd_part(x: int) -> int:
    if x == 0:
        return 0
    v = abs(x)
    while (v & 1) == 0:
        v >>= 1
    return v


def v2(x: int) -> int:
    if x == 0:
        return -1
    v = abs(x)
    c = 0
    while (v & 1) == 0:
        v >>= 1
        c += 1
    return c


def diag_snf(vals: Sequence[int]) -> List[int]:
    """Exact SNF of diag(vals) via pairwise gcd/lcm bubble in O(k^2)."""
    g = [abs(x) for x in vals]
    k = len(g)
    for i in range(k):
        for j in range(i + 1, k):
            if g[i] == 0 and g[j] == 0:
                continue
            d = math.gcd(g[i], g[j])
            g[j] = (g[i] // d) * g[j] if d > 0 else 0
            g[i] = d
    # Move zeros to end
    nz = [x for x in g if x > 0]
    zs = [0] * (k - len(nz))
    return nz + zs


def merge_snfs(s1: Sequence[int], s2: Sequence[int]) -> List[int]:
    return diag_snf(list(s1) + list(s2))


# ---------------------------------------------------------------------------
# Signed Graph Builders & Matrix Constructors
# ---------------------------------------------------------------------------

def signed_incidence(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[List[int]]:
    m = len(edges)
    B = mat_zeros(n, m)
    for idx, (u, v, s) in enumerate(edges):
        B[u][idx] = 1
        B[v][idx] = -s
    return B


def signed_laplacian(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[List[int]]:
    L = mat_zeros(n, n)
    for u, v, s in edges:
        L[u][u] += 1
        L[v][v] += 1
        L[u][v] -= s
        L[v][u] -= s
    return L


def double_cover_laplacian(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[List[int]]:
    L = mat_zeros(2 * n, 2 * n)
    for u, v, s in edges:
        if s == 1:
            pairs = ((u, v), (u + n, v + n))
        else:
            pairs = ((u, v + n), (u + n, v))
        for a, b in pairs:
            L[a][a] += 1
            L[b][b] += 1
            L[a][b] -= 1
            L[b][a] -= 1
    return L


def switch_edges(
    edges: Sequence[Tuple[int, int, int]], chi: Sequence[int]
) -> List[Tuple[int, int, int]]:
    return [(u, v, s * chi[u] * chi[v]) for u, v, s in edges]


def component_balance_counts(n: int, edges: Sequence[Tuple[int, int, int]]) -> Tuple[int, int]:
    """Return (c_balanced, c_unbalanced) via exact BFS 2-coloring of signed components."""
    adj: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, s in edges:
        adj[u].append((v, s))
        adj[v].append((u, s))
    color = [0] * n
    c_b = 0
    c_u = 0
    for start in range(n):
        if color[start] != 0:
            continue
        color[start] = 1
        stack = [start]
        balanced = True
        while stack:
            u = stack.pop()
            for v, s in adj[u]:
                want = color[u] * s
                if color[v] == 0:
                    color[v] = want
                    stack.append(v)
                elif color[v] != want:
                    balanced = False
        if balanced:
            c_b += 1
        else:
            c_u += 1
    return c_b, c_u


def m_arrow(ells: Sequence[int]) -> List[List[int]]:
    k = len(ells)
    M = mat_zeros(k + 1, k + 1)
    for i, l in enumerate(ells, 1):
        M[0][i] = 2
        M[i][0] = 2
        M[i][i] = -l
    return M


def m_arrow_closed_snf(ells: Sequence[int]) -> List[int]:
    """Exact closed-form SNF of M_arrow(ell_1,...,ell_k) from Theorem 4.1(b)."""
    k = len(ells)
    if k == 0:
        return [0]
    c = sum(1 for x in ells if (x & 1) == 1)
    if k == 1:
        return [1, 4] if c == 1 else [2, 2]
    g = diag_snf(ells)
    G = [1]
    for x in g:
        G.append(G[-1] * x)
    S_k = 0
    for i in range(k):
        p = 1
        for j in range(k):
            if j != i:
                p *= ells[j]
        S_k += p
    d = [1, 2 if c == 0 else 1]
    for r in range(2, k + 1):
        er = max(0, min(2, r - c))
        d.append((1 << er) * G[r - 2])
    d.append(4 * S_k)
    return [d[r] // d[r - 1] for r in range(1, k + 2)]


def build_flower_with_forest(
    petals: Sequence[Tuple[int, int]],
    forest_attachments: Sequence[int],
    rng: random.Random,
) -> Tuple[int, List[Tuple[int, int, int]]]:
    """
    Build signed flower W(C_{l_1}^{eps_1}, ..., C_{l_b}^{eps_b}) * F
    with arbitrary forest attachments on arbitrary vertices of W, then apply
    random vertex switching.
    """
    n = 1  # hub = 0
    edges: List[Tuple[int, int, int]] = []
    for l, eps in petals:
        prev = 0
        for _ in range(l - 1):
            nxt = n
            n += 1
            edges.append((prev, nxt, 1))
            prev = nxt
        edges.append((prev, 0, eps))
    for parent in forest_attachments:
        anchor = parent % n
        nxt = n
        n += 1
        edges.append((anchor, nxt, rng.choice((1, -1))))
    chi = [rng.choice((1, -1)) for _ in range(n)]
    return n, switch_edges(edges, chi)


def build_bicyclic_bridge(
    a: int,
    eps1: int,
    d: int,
    b: int,
    eps2: int,
    forest_size: int,
    rng: random.Random,
) -> Tuple[int, List[Tuple[int, int, int]]]:
    """Build C_a^{eps1} -- P_d -- C_b^{eps2} * F with arbitrary forest attachments and random switching."""
    edges: List[Tuple[int, int, int]] = []
    # Cycle C_a: 0, 1, ..., a-1 with hub u0 = 0
    for i in range(a - 1):
        edges.append((i, i + 1, 1))
    edges.append((a - 1, 0, eps1))
    n = a
    if d == 0:
        ud = 0
    else:
        prev = 0
        for _ in range(d):
            nxt = n
            n += 1
            edges.append((prev, nxt, 1))
            prev = nxt
        ud = prev
    # Cycle C_b anchored at ud
    prev = ud
    for _ in range(b - 1):
        nxt = n
        n += 1
        edges.append((prev, nxt, 1))
        prev = nxt
    edges.append((prev, ud, eps2))
    # Attach arbitrary rooted forest of size forest_size onto arbitrary vertices
    for _ in range(forest_size):
        anchor = rng.randrange(0, n)
        nxt = n
        n += 1
        edges.append((anchor, nxt, rng.choice((1, -1))))
    chi = [rng.choice((1, -1)) for _ in range(n)]
    return n, switch_edges(edges, chi)


def explicit_flower_unimodular_collapse(
    petals: Sequence[Tuple[int, int]],
) -> Tuple[List[List[int]], List[List[int]], List[List[int]], List[List[int]]]:
    """
    Construct explicit U, V in GL_n(Z) (|det U| = |det V| = 1) realizing
    Theorem 4.1(a): U * L(W, sigma) * V = I_{n-b-1} (+) diag(l_i^+) (+) M_arrow(l_j^-).
    Uses canonical switching (+1 on tree edges, eps on closing edge).
    """
    # Build canonical flower on n vertices
    n = 1
    edges: List[Tuple[int, int, int]] = []
    petal_verts: List[List[int]] = []
    for l, eps in petals:
        vs: List[int] = []
        prev = 0
        for _ in range(l - 1):
            nxt = n
            n += 1
            vs.append(nxt)
            edges.append((prev, nxt, 1))
            prev = nxt
        edges.append((prev, 0, eps))
        petal_verts.append(vs)

    L = signed_laplacian(n, edges)
    A = [list(row) for row in L]
    U = mat_eye(n)
    V = mat_eye(n)

    def add_row(dst: int, src: int, k: int) -> None:
        if k == 0:
            return
        for j in range(n):
            A[dst][j] += k * A[src][j]
            U[dst][j] += k * U[src][j]

    def neg_row(idx: int) -> None:
        for j in range(n):
            A[idx][j] = -A[idx][j]
            U[idx][j] = -U[idx][j]

    def add_col(dst: int, src: int, k: int) -> None:
        if k == 0:
            return
        for i in range(n):
            A[i][dst] += k * A[i][src]
            V[i][dst] += k * V[i][src]

    def neg_col(idx: int) -> None:
        for i in range(n):
            A[i][idx] = -A[i][idx]
            V[i][idx] = -V[i][idx]

    ident_rows: List[int] = []
    ident_cols: List[int] = []
    bal_rows: List[int] = []
    bal_cols: List[int] = []
    frust_rows: List[int] = []
    frust_cols: List[int] = []

    for (l, eps), vs in zip(petals, petal_verts):
        m = l - 1  # number of non-hub vertices on this petal
        v1 = vs[0]
        # Interleaved steps r = 1 .. m-1
        for r in range(1, m):
            vr = vs[r - 1]
            vr_next = vs[r]
            # Eliminate (vr, 0) and (vr, v1) using col vr_next (entry at vr is -1)
            add_col(0, vr_next, A[vr][0])
            add_col(v1, vr_next, A[vr][v1])
            # Clear col vr_next in hub 0 and subsequent petal vertices
            if A[0][vr_next] != 0:
                add_row(0, vr, A[0][vr_next])
            for k_idx in range(r, m):
                vk = vs[k_idx]
                if A[vk][vr_next] != 0:
                    add_row(vk, vr, A[vk][vr_next])
            # Negate row vr so (vr, vr_next) becomes +1
            neg_row(vr)
            ident_rows.append(vr)
            ident_cols.append(vr_next)
        vm = vs[m - 1]
        if eps == 1:
            # Balanced petal: A[vm][v1] == l, A[0][v1] == -l, A[vm][0] == -l
            add_row(0, vm, 1)
            add_col(0, v1, 1)
            bal_rows.append(vm)
            bal_cols.append(v1)
        else:
            # Frustrated petal: A[vm][v1] == l, A[0][v1] == l-2, A[vm][0] == -(l-2)
            neg_row(vm)
            add_row(0, vm, 1)
            add_col(0, v1, 1)
            neg_row(vm)
            neg_col(v1)
            frust_rows.append(vm)
            frust_cols.append(v1)

    # Permute rows and columns to display exact block direct sum
    row_order = ident_rows + bal_rows + [0] + frust_rows
    col_order = ident_cols + bal_cols + [0] + frust_cols
    P_r = mat_zeros(n, n)
    P_c = mat_zeros(n, n)
    for idx, orig in enumerate(row_order):
        P_r[idx][orig] = 1
    for idx, orig in enumerate(col_order):
        P_c[orig][idx] = 1
    U_final = mat_mul(P_r, U)
    V_final = mat_mul(V, P_c)
    D_final = mat_mul(mat_mul(U_final, L), V_final)
    return L, U_final, V_final, D_final


# ---------------------------------------------------------------------------
# Verification Suites 1 -- 6
# ---------------------------------------------------------------------------

def run_all_suites() -> Dict[str, object]:
    rng = random.Random(20261207)
    checks = 0
    showcases: List[Dict[str, object]] = []

    # -----------------------------------------------------------------------
    # SUITE 1: Theorem 2.1 -- Signed Incidence SNF, Switching Invariance,
    #          4^{c_u} Divisibility, and F_2-Corank Rigidity
    # -----------------------------------------------------------------------
    suite1_checks = 0
    # Named benchmark graphs: K_{3,3}, Petersen, K_5, Q_3, disjoint mixtures
    k33_edges = [(u, v, 1) for u in range(3) for v in range(3, 6)]
    petersen_edges = (
        [(i, (i + 1) % 5, 1) for i in range(5)]
        + [(5 + i, 5 + ((i + 2) % 5), 1) for i in range(5)]
        + [(i, 5 + i, 1) for i in range(5)]
    )
    k5_edges = [(u, v, 1) for u in range(5) for v in range(u + 1, 5)]
    q3_edges = [(u, u ^ (1 << b), 1) for u in range(8) for b in range(3) if u < (u ^ (1 << b))]
    # Disjoint union: C_4^+ U C_3^- U C_5^- U K_2
    disjoint_edges = [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, 1),      # C4^+ (balanced)
        (4, 5, 1), (5, 6, 1), (6, 4, -1),                # C3^- (unbalanced)
        (7, 8, 1), (8, 9, 1), (9, 10, 1), (10, 11, 1), (11, 7, -1),  # C5^- (unbalanced)
        (12, 13, -1),                                    # K2 (balanced)
    ]

    named_graphs = [
        ("K_{3,3}", 6, k33_edges),
        ("Petersen", 10, petersen_edges),
        ("K_5", 5, k5_edges),
        ("Q_3", 8, q3_edges),
        ("C4+ U C3- U C5- U K2", 14, disjoint_edges),
    ]

    f2_rigidity_summary: List[Dict[str, object]] = []
    for name, n, base_edges in named_graphs:
        L_uns = signed_laplacian(n, [(u, v, 1) for u, v, _ in base_edges])
        expected_f2_corank = n - rank_f2(L_uns)
        trials = 12 if name != "C4+ U C3- U C5- U K2" else 6
        first_sig_snf: List[int] = []
        first_B_snf: List[int] = []
        for t in range(trials):
            if name == "C4+ U C3- U C5- U K2" and t == 0:
                edges = list(base_edges)
            else:
                edges = [(u, v, rng.choice((1, -1))) for u, v, _ in base_edges]
            c_b, c_u = component_balance_counts(n, edges)
            B = signed_incidence(n, edges)
            L = signed_laplacian(n, edges)
            # Check L == B B^T
            assert mat_mul(B, mat_transpose(B)) == L
            suite1_checks += 1
            # Check SNF(B)
            m = len(edges)
            s_B = snf_exact(B)
            exp_B = [1] * (n - c_b - c_u) + [2] * c_u + [0] * (min(n, m) - (n - c_b))
            assert s_B == exp_B, f"B SNF mismatch on {name}: {s_B} vs {exp_B}"
            suite1_checks += 1
            # Check SNF(L): rank, 4^{c_u}, and F_2 corank
            s_L = snf_exact(L)
            nz = [x for x in s_L if x > 0]
            assert len(nz) == n - c_b
            prod_nz = 1
            for x in nz:
                prod_nz *= x
            assert prod_nz % (4 ** c_u) == 0
            even_cnt = sum(1 for x in s_L if (x & 1) == 0)
            assert even_cnt == expected_f2_corank
            suite1_checks += 3
            # Check switching congruence invariance D_U L(G, sigma) D_U = L(G, sigma^U)
            chi = [rng.choice((1, -1)) for _ in range(n)]
            D = mat_zeros(n, n)
            for i in range(n):
                D[i][i] = chi[i]
            L_sw = signed_laplacian(n, switch_edges(edges, chi))
            assert mat_mul(mat_mul(D, L), D) == L_sw
            assert snf_exact(L_sw) == s_L
            suite1_checks += 2
            if t == 0:
                first_sig_snf = s_L
                first_B_snf = s_B
        f2_rigidity_summary.append({
            "graph": name,
            "n": n,
            "m": len(base_edges),
            "f2_corank": expected_f2_corank,
            "trials": trials,
            "sample_B_snf": first_B_snf,
            "sample_L_snf": first_sig_snf,
        })
        if name in ("K_{3,3}", "Petersen", "C4+ U C3- U C5- U K2"):
            showcases.append({
                "instance": f"{name} (signed trial 0)",
                "theorem": "Thm 2.1",
                "snf": first_sig_snf,
            })

    checks += suite1_checks

    # -----------------------------------------------------------------------
    # SUITE 2: Theorem 2.2 -- Signed Double-Cover Odd-Prime Splitting,
    #          Factor-of-2 Sandwich, and Spanning-Tree Law
    # -----------------------------------------------------------------------
    suite2_checks = 0
    max_v2_up = 0
    max_v2_dn = 0
    dc_examples: List[Dict[str, object]] = []

    dc_named = [
        ("C3^-", 3, [(0, 1, 1), (1, 2, 1), (2, 0, -1)]),
        ("C4^-", 4, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, -1)]),
        ("C5^-", 5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, -1)]),
        ("K4 all-minus", 4, [(u, v, -1) for u in range(4) for v in range(u + 1, 4)]),
        ("K4 one-minus", 4, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1), (2, 3, -1)]),
        ("K33 one-minus", 6, [(u, v, -1 if (u == 0 and v == 3) else 1) for u in range(3) for v in range(3, 6)]),
    ]

    # Build 40 random connected signed graphs as well
    dc_cases = list(dc_named)
    for idx in range(40):
        n = rng.randint(4, 8)
        edges_r: List[Tuple[int, int, int]] = []
        seen_e = set()
        for v in range(1, n):
            u = rng.randrange(0, v)
            edges_r.append((u, v, rng.choice((1, -1))))
            seen_e.add((min(u, v), max(u, v)))
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) not in seen_e and rng.randrange(0, 10) < 4:
                    edges_r.append((u, v, rng.choice((1, -1))))
                    seen_e.add((u, v))
        dc_cases.append((f"rand_dc_{idx}", n, edges_r))

    for name, n, edges in dc_cases:
        L_uns = signed_laplacian(n, [(u, v, 1) for u, v, _ in edges])
        L_sig = signed_laplacian(n, edges)
        L_dc = double_cover_laplacian(n, edges)
        L_sum = block_diag(L_uns, L_sig)
        # Build Hadamard H = [[I, I], [I, -I]]
        H = mat_zeros(2 * n, 2 * n)
        for i in range(n):
            H[i][i] = 1
            H[i][n + i] = 1
            H[n + i][i] = 1
            H[n + i][n + i] = -1
        assert mat_mul(mat_mul(H, L_dc), H) == mat_scale(2, L_sum)
        assert mat_mul(mat_mul(H, L_sum), H) == mat_scale(2, L_dc)
        suite2_checks += 2
        s_dc = snf_exact(L_dc)
        s_sum = snf_exact(L_sum)
        # Exact odd-prime isomorphism
        assert [odd_part(x) for x in s_dc] == [odd_part(x) for x in s_sum]
        suite2_checks += 1
        # Sharp factor-of-2 sandwich at p=2
        for a_val, b_val in zip(s_dc, s_sum):
            va = v2(a_val)
            vb = v2(b_val)
            assert (va == -1) == (vb == -1)
            if va != -1:
                assert abs(va - vb) <= 1
                if va - vb > max_v2_up:
                    max_v2_up = va - vb
                if vb - va > max_v2_dn:
                    max_v2_dn = vb - va
        suite2_checks += 1
        # Spanning-tree law when connected and unbalanced
        c_b, c_u = component_balance_counts(n, edges)
        if c_b == 0 and c_u == 1:
            tau_G = 1
            for x in snf_exact(L_uns):
                if x > 0:
                    tau_G *= x
            det_sig = 1
            for x in snf_exact(L_sig):
                det_sig *= x
            tau_dc = 1
            for x in s_dc:
                if x > 0:
                    tau_dc *= x
            assert 2 * tau_dc == tau_G * det_sig
            suite2_checks += 1
        if not name.startswith("rand_"):
            dc_examples.append({
                "name": name,
                "snf_dc": s_dc,
                "snf_L_plus_Lsig": s_sum,
            })
            if name in ("C4^-", "K4 all-minus"):
                showcases.append({
                    "instance": f"Double cover of {name}",
                    "theorem": "Thm 2.2",
                    "snf": s_dc,
                })

    assert max_v2_up == 1 and max_v2_dn == 1
    suite2_checks += 1
    checks += suite2_checks

    # -----------------------------------------------------------------------
    # SUITE 3: Theorem 3.1 -- Balanced-Block Congruence Splitting (det P = +1),
    #          Additive Block-Cut F_2-Corank, and Complete Unicyclic Law
    # -----------------------------------------------------------------------
    suite3_checks = 0
    # 3(a) Explicit det(P) = +1 congruence splitting on diverse unbalanced H U_v balanced B
    h_templates = [
        ("K4^-", 4, [(0, 1, -1), (1, 2, 1), (2, 3, 1), (3, 0, 1), (0, 2, -1), (1, 3, 1)]),
        ("C5^-", 5, [(0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, -1)]),
    ]
    b_templates = [
        ("K_{3,3}^+", 6, [(u, v, 1) for u in range(3) for v in range(3, 6)]),
        ("K_4^+", 4, [(u, v, 1) for u in range(4) for v in range(u + 1, 4)]),
        ("C_6^+", 6, [(i, (i + 1) % 6, 1) for i in range(6)]),
        ("K_2^+", 2, [(0, 1, 1)]),
    ]
    for h_name, nH, h_edges in h_templates:
        for b_name, nB, b_edges in b_templates:
            # Glue cut vertex v = nH - 1 of H with vertex 0 of B
            v_cut = nH - 1
            n_tot = nH + nB - 1
            # Random switching on B\v (keeping chi_B[0] = 1)
            chi_B = [1] + [rng.choice((1, -1)) for _ in range(nB - 1)]
            b_mapped: List[Tuple[int, int, int]] = []
            for u, v, s in b_edges:
                gu = v_cut if u == 0 else nH - 1 + u
                gv = v_cut if v == 0 else nH - 1 + v
                b_mapped.append((gu, gv, s * chi_B[u] * chi_B[v]))
            L_full = signed_laplacian(n_tot, list(h_edges) + b_mapped)
            # Construct P = S_sign * E * D_B with det(P) = +1
            P = mat_eye(n_tot)
            prod_chi = 1
            for local_w in range(1, nB):
                gw = nH - 1 + local_w
                cw = chi_B[local_w]
                prod_chi *= cw
                P[gw][gw] = cw
                P[v_cut][gw] = cw
            if prod_chi == -1:
                # Negate last row of B\v to make det(P) = +1; conjugate Lv_B by diag(1,...,1,-1)
                last_w = n_tot - 1
                for j in range(n_tot):
                    P[last_w][j] = -P[last_w][j]
            assert det_bareiss(P) == 1
            PLPT = mat_mul(mat_mul(P, L_full), mat_transpose(P))
            L_H = signed_laplacian(nH, h_edges)
            L_B_uns = signed_laplacian(nB, b_edges)
            Lv_B = [row[1:] for row in L_B_uns[1:]]
            if prod_chi == -1:
                S_fix = mat_eye(nB - 1)
                S_fix[nB - 2][nB - 2] = -1
                Lv_B = mat_mul(mat_mul(S_fix, Lv_B), S_fix)
            assert PLPT == block_diag(L_H, Lv_B)
            suite3_checks += 2

    # 3(b) Exact root-vertex change-of-basis congruence Q^T L_v(B) Q = L_c(B) (|det Q| = 1)
    for b_name, nB, b_edges in b_templates:
        if nB < 3:
            continue
        L_B = signed_laplacian(nB, b_edges)
        Lv = [row[1:] for row in L_B[1:]]  # delete vertex 0
        # Compare against deleting vertex c = nB - 1
        c_idx = nB - 1
        keep_c = [i for i in range(nB) if i != c_idx]
        Lc = [[L_B[i][j] for j in keep_c] for i in keep_c]
        # Basis change Q mapping keep_c (indexed 0..nB-2: vertices 0, 1, ..., nB-2)
        # to V\0 (vertices 1, ..., nB-1):
        # e_0 -> -(e_1 + ... + e_{nB-1}), and e_x -> e_x for x = 1..nB-2
        r_dim = nB - 1
        Q = mat_zeros(r_dim, r_dim)
        for row_i in range(r_dim):
            Q[row_i][0] = -1  # image of vertex 0 in V\{0} basis
        for col_j in range(1, r_dim):
            # vertex col_j maps to index col_j - 1 in V\{0}
            Q[col_j - 1][col_j] = 1
        assert abs(det_bareiss(Q)) == 1
        assert mat_mul(mat_mul(mat_transpose(Q), Lv), Q) == Lc
        suite3_checks += 2

    # 3(c) Additive block-cut F_2-corank across 50 random general signed cacti
    for _ in range(50):
        n_c = 1
        e_c: List[Tuple[int, int, int]] = []
        even_cyc = 0
        steps = rng.randint(2, 6)
        for _ in range(steps):
            anchor = rng.randrange(0, n_c)
            if rng.randrange(0, 10) < 6:
                l = rng.randint(3, 7)
                if (l & 1) == 0:
                    even_cyc += 1
                prev = anchor
                for _ in range(l - 1):
                    nxt = n_c
                    n_c += 1
                    e_c.append((prev, nxt, rng.choice((1, -1))))
                    prev = nxt
                e_c.append((prev, anchor, rng.choice((1, -1))))
            else:
                nxt = n_c
                n_c += 1
                e_c.append((anchor, nxt, rng.choice((1, -1))))
        s_c = snf_exact(signed_laplacian(n_c, e_c))
        even_cnt = sum(1 for x in s_c if (x & 1) == 0)
        assert even_cnt == 1 + even_cyc
        suite3_checks += 1

    # 3(d) Complete unicyclic law (all k=3..10, balanced & frustrated, arbitrary forests & switchings)
    for k in range(3, 11):
        for eps in (1, -1):
            for t in (0, 2, 4):
                n_u, e_u = build_flower_with_forest([(k, eps)], [rng.randrange(0, k + i) for i in range(t)], rng)
                s_u = snf_exact(signed_laplacian(n_u, e_u))
                if eps == 1:
                    exp_u = [1] * (n_u - 2) + [k, 0]
                elif (k & 1) == 1:
                    exp_u = [1] * (n_u - 1) + [4]
                else:
                    exp_u = [1] * (n_u - 2) + [2, 2]
                assert s_u == exp_u
                suite3_checks += 1

    checks += suite3_checks

    # -----------------------------------------------------------------------
    # SUITE 4: Theorem 4.1 -- Closed-Form SNF of Arbitrary Mixed-Sign Flowers
    #          and M_arrow(l_1, ..., l_k) for ALL k >= 1
    # -----------------------------------------------------------------------
    suite4_checks = 0
    # 4(a) Explicit unimodular collapse U L(W) V = I (+) diag(l+) (+) M_arrow(l-) with |det U|=|det V|=1
    explicit_flower_cases = [
        [(3, -1), (4, -1), (5, -1)],
        [(4, -1), (6, -1), (8, -1)],
        [(5, 1), (4, -1), (6, -1)],
        [(4, 1), (6, 1), (3, -1), (5, -1)],
        [(3, 1), (4, 1)],
        [(6, -1), (6, -1), (6, -1), (6, -1)],
    ]
    for petals in explicit_flower_cases:
        L_f, U_f, V_f, D_f = explicit_flower_unimodular_collapse(petals)
        assert abs(det_bareiss(U_f)) == 1
        assert abs(det_bareiss(V_f)) == 1
        n_f = len(L_f)
        b_f = len(petals)
        bal = [l for l, e in petals if e == 1]
        frust = [l for l, e in petals if e == -1]
        blocks_exp: List[List[List[int]]] = []
        if n_f - b_f - 1 > 0:
            blocks_exp.append(mat_eye(n_f - b_f - 1))
        if bal:
            Db = mat_zeros(len(bal), len(bal))
            for idx, l in enumerate(bal):
                Db[idx][idx] = l
            blocks_exp.append(Db)
        blocks_exp.append(m_arrow(frust) if frust else [[0]])
        assert D_f == block_diag(*blocks_exp)
        suite4_checks += 3

    # 4(b) Closed-form SNF of M_arrow across 250 diverse parameter tuples (k = 1..6)
    arrow_structured = [
        [3], [4], [6], [9],
        [3, 3], [3, 4], [4, 4], [4, 6], [6, 9],
        [3, 3, 3], [3, 5, 4], [4, 6, 8], [4, 4, 4], [6, 6, 6], [9, 9, 9],
        [3, 3, 3, 3], [4, 4, 4, 4], [6, 6, 6, 6], [3, 6, 9, 12], [4, 6, 8, 10],
        [3, 3, 3, 3, 3], [4, 6, 8, 10, 12], [6, 6, 6, 6, 6],
        [3, 3, 4, 4, 6, 6], [4, 8, 12, 16, 20, 24],
    ]
    for ells in arrow_structured:
        assert snf_exact(m_arrow(ells)) == m_arrow_closed_snf(ells)
        suite4_checks += 1
    for _ in range(225):
        k = rng.randint(1, 6)
        base = rng.choice((1, 2, 3, 4, 6, 8, 12))
        ells = [base * rng.randint(1, 9) for _ in range(k)]
        assert snf_exact(m_arrow(ells)) == m_arrow_closed_snf(ells)
        suite4_checks += 1

    # 4(c) Full mixed-sign arbitrary-parity flowers with arbitrary forest attachments & random switchings
    flower_showcase_specs = [
        ("W(C4-, C6-, C8-)", [(4, -1), (6, -1), (8, -1)], []),
        ("W(C3-, C3-, C3-, C3-)", [(3, -1), (3, -1), (3, -1), (3, -1)], []),
        ("W(C4-, C4-, C4-, C4-)", [(4, -1), (4, -1), (4, -1), (4, -1)], []),
        ("W(C3-, C5-, C4-) * F2", [(3, -1), (5, -1), (4, -1)], [2, 5]),
        ("W(C5+, C4-, C6-) * F2", [(5, 1), (4, -1), (6, -1)], [1, 7]),
        ("W(C6+, C4-, C6-, C8-) * F3", [(6, 1), (4, -1), (6, -1), (8, -1)], [0, 3, 9]),
    ]
    flower_results: List[Dict[str, object]] = []
    for fname, petals, f_att in flower_showcase_specs:
        n_f, e_f = build_flower_with_forest(petals, f_att, rng)
        s_true = snf_exact(signed_laplacian(n_f, e_f))
        b_f = len(petals)
        bal = [l for l, e in petals if e == 1]
        frust = [l for l, e in petals if e == -1]
        s_core = merge_snfs(bal, m_arrow_closed_snf(frust))
        s_exp = [1] * (n_f - b_f - 1) + s_core
        assert s_true == s_exp, f"Flower mismatch {fname}: {s_true} vs {s_exp}"
        suite4_checks += 1
        flower_results.append({"name": fname, "n": n_f, "snf": s_true})
        if fname in ("W(C4-, C6-, C8-)", "W(C3-, C3-, C3-, C3-)", "W(C6+, C4-, C6-, C8-) * F3"):
            showcases.append({"instance": fname, "theorem": "Thm 4.1", "snf": s_true})

    checks += suite4_checks

    # -----------------------------------------------------------------------
    # SUITE 5: Theorem 5.1 -- General Signed Cactus Tree M_tree,
    #          TU-Forest Determinant Expansion, and Complete 3-Regime Bridges
    # -----------------------------------------------------------------------
    suite5_checks = 0
    # 5(a) Complete 3-regime bicyclic bridges: (+,+), (+,-), (-,-) with random forests & switchings
    bridge_showcase_data: List[Dict[str, object]] = []
    for a in (3, 4, 5, 6, 8):
        for b in (3, 4, 6, 8):
            for d in (0, 1, 2, 3):
                t_f = (a + b + d) % 3
                # Regime 1: (+,+)
                n_bb, e_bb = build_bicyclic_bridge(a, 1, d, b, 1, t_f, rng)
                s_bb = snf_exact(signed_laplacian(n_bb, e_bb))
                g_ab = math.gcd(a, b)
                l_ab = (a // g_ab) * b
                assert s_bb == [1] * (n_bb - 3) + [g_ab, l_ab, 0]
                suite5_checks += 1
                # Regime 2: (+,-)
                n_bf, e_bf = build_bicyclic_bridge(a, 1, d, b, -1, t_f, rng)
                s_bf = snf_exact(signed_laplacian(n_bf, e_bf))
                if (b & 1) == 1:
                    g4 = math.gcd(a, 4)
                    if g4 == 1:
                        exp_bf = [1] * (n_bf - 1) + [4 * a]
                    else:
                        exp_bf = [1] * (n_bf - 2) + [g4, (a // g4) * 4]
                else:
                    if (a & 1) == 1:
                        exp_bf = [1] * (n_bf - 2) + [2, 2 * a]
                    else:
                        exp_bf = [1] * (n_bf - 3) + [2, 2, a]
                assert s_bf == exp_bf
                suite5_checks += 1
                # Regime 3: (-,-)
                n_ff, e_ff = build_bicyclic_bridge(a, -1, d, b, -1, t_f, rng)
                s_ff = snf_exact(signed_laplacian(n_ff, e_ff))
                s_val = a + b + 4 * d
                if (a & 1) == 1 and (b & 1) == 1:
                    exp_ff = [1] * (n_ff - 1) + [4 * s_val]
                elif ((a + b) & 1) == 1:
                    exp_ff = [1] * (n_ff - 2) + [2, 2 * s_val]
                else:
                    exp_ff = [1] * (n_ff - 3) + [2, 2, s_val]
                assert s_ff == exp_ff
                suite5_checks += 1

    # Add bridge showcases
    for label, a, e1, d, b, e2, tf in [
        ("C6+ -- P2 -- C8+ * F2", 6, 1, 2, 8, 1, 2),
        ("C4+ -- P1 -- C3- * F2", 4, 1, 1, 3, -1, 2),
        ("C4- -- P2 -- C6- * F2", 4, -1, 2, 6, -1, 2),
        ("C3- -- P2 -- C4- * F2", 3, -1, 2, 4, -1, 2),
    ]:
        nb, eb = build_bicyclic_bridge(a, e1, d, b, e2, tf, rng)
        sb = snf_exact(signed_laplacian(nb, eb))
        bridge_showcase_data.append({"name": label, "n": nb, "snf": sb})
        showcases.append({"instance": label, "theorem": "Thm 5.1", "snf": sb})

    # 5(b) General signed cactus tree M_tree reduction & Zaslavsky TU-forest determinant
    # Test 3 frustrated cycles on a bridge path P_{d1 + d2} + balanced cycle + forest
    tree_cases = [
        (3, 3, 3, 1, 1, 5),
        (4, 4, 4, 1, 1, 6),
        (3, 4, 5, 1, 2, 4),
        (4, 6, 8, 2, 3, 3),
        (6, 6, 6, 1, 2, 5),
        (3, 5, 7, 2, 2, 6),
    ]
    tree_results: List[Dict[str, object]] = []
    for l1, l2, l3, d1, d2, l_bal in tree_cases:
        # Build full signed cactus graph: path 0..d1+d2 with frustrated cycles at 0, d1, d1+d2
        # and balanced cycle C_{l_bal}^+ at d1, plus 2 pendant vertices
        m_p = d1 + d2 + 1
        edges_t: List[Tuple[int, int, int]] = [(i, i + 1, 1) for i in range(m_p - 1)]
        n_t = m_p
        for anchor, l_c, eps in ((0, l1, -1), (d1, l2, -1), (d1 + d2, l3, -1), (d1, l_bal, 1)):
            prev = anchor
            for _ in range(l_c - 1):
                nxt = n_t
                n_t += 1
                edges_t.append((prev, nxt, 1))
                prev = nxt
            edges_t.append((prev, anchor, eps))
        # Add 2 forest leaves at arbitrary vertices
        edges_t.append((1, n_t, -1))
        n_t += 1
        edges_t.append((n_t - 2, n_t, 1))
        n_t += 1
        # Apply random switching
        chi_t = [rng.choice((1, -1)) for _ in range(n_t)]
        L_full_t = signed_laplacian(n_t, switch_edges(edges_t, chi_t))
        s_full_t = snf_exact(L_full_t)
        # Build M_tree directly
        M_t = mat_zeros(m_p + 3, m_p + 3)
        for i in range(m_p - 1):
            M_t[i][i] += 1
            M_t[i + 1][i + 1] += 1
            M_t[i][i + 1] -= 1
            M_t[i + 1][i] -= 1
        for idx, (u, lc) in enumerate(((0, l1), (d1, l2), (d1 + d2, l3))):
            w = m_p + idx
            M_t[u][w] = 2
            M_t[w][u] = 2
            M_t[w][w] = -lc
        s_mtree = snf_exact(M_t)
        s_pred_t = [1] * (n_t - m_p - 4) + merge_snfs([l_bal], s_mtree)
        assert s_full_t == s_pred_t
        det_mtree = abs(det_bareiss(M_t))
        det_tu = (
            4 * (l1 * l2 + l1 * l3 + l2 * l3)
            + 16 * d1 * (l2 + l3)
            + 16 * d2 * (l1 + l2)
            + 64 * d1 * d2
        )
        assert det_mtree == det_tu
        suite5_checks += 2
        tree_results.append({
            "params": [l1, l2, l3, d1, d2, l_bal],
            "n": n_t,
            "det_mtree": det_mtree,
            "snf_mtree": s_mtree,
        })
    showcases.append({
        "instance": "Path-tree (C4-, C6-, C8-; d=2,3) + C3+ * F2",
        "theorem": "Thm 5.1(1)",
        "snf": tree_results[3]["snf_mtree"],
    })

    # 5(c) Star bridge tree K_{1,3} with 3 frustrated cycles at leaves (d1, d2, d3 = 1)
    for l1, l2, l3 in ((3, 4, 5), (4, 6, 8), (3, 3, 3)):
        # Star vertices: center=0, leaves=1,2,3; frustrated cycles at 1,2,3
        M_s = mat_zeros(7, 7)
        for leaf in (1, 2, 3):
            M_s[0][0] += 1
            M_s[leaf][leaf] += 1
            M_s[0][leaf] = -1
            M_s[leaf][0] = -1
        for idx, (leaf, lc) in enumerate(((1, l1), (2, l2), (3, l3))):
            w = 4 + idx
            M_s[leaf][w] = 2
            M_s[w][leaf] = 2
            M_s[w][w] = -lc
        det_s = abs(det_bareiss(M_s))
        # Cuts of K_{1,3} leaving each component with >=1 frustrated cycle:
        # 0 cuts: 4*(l1*l2 + l1*l3 + l2*l3)
        # 1 cut (edge 0-i): isolates leaf i (det 4) + component with center and other two leaves => 32*(l1+l2+l3)
        # 2 cuts (edges 0-i, 0-j): 3 components {i}, {j}, {0, k}, each with 1 frustrated cycle => 3 * 64 = 192
        # 3 cuts: leaves center isolated without frustrated cycle => 0!
        det_star_tu = 4 * (l1 * l2 + l1 * l3 + l2 * l3) + 32 * (l1 + l2 + l3) + 192
        assert det_s == det_star_tu
        suite5_checks += 1

    # 5(d) Non-bridge-supported internal-cycle separator examples (Remark 5.2):
    # G1 = C3^- U_0 C5^+ U_2 C5^- (n=11): det L = 256, SNF = (1^10, 256), F2-corank = 1 (0 even cycles)
    # G2 = C3^- U_0 C4^- U_2 C5^- (n=10): det L = 252, SNF = (1^8, 2, 126), F2-corank = 2 (1 even cycle)
    g1_edges = [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 0, 1),          # C5^+ on 0..4
        (0, 5, 1), (5, 6, 1), (6, 0, -1),                                # C3^- at vertex 0
        (2, 7, 1), (7, 8, 1), (8, 9, 1), (9, 10, 1), (10, 2, -1),        # C5^- at vertex 2
    ]
    s_g1 = snf_exact(signed_laplacian(11, g1_edges))
    assert s_g1 == [1] * 10 + [256]
    assert sum(1 for x in s_g1 if (x & 1) == 0) == 1  # Thm 3.1(3): 1 + 0 even cycles
    g2_edges = [
        (0, 1, 1), (1, 2, 1), (2, 3, 1), (3, 0, -1),                     # C4^- on 0..3
        (0, 4, 1), (4, 5, 1), (5, 0, -1),                                # C3^- at vertex 0
        (2, 6, 1), (6, 7, 1), (7, 8, 1), (8, 9, 1), (9, 2, -1),          # C5^- at vertex 2
    ]
    s_g2 = snf_exact(signed_laplacian(10, g2_edges))
    assert s_g2 == [1] * 8 + [2, 126]
    assert sum(1 for x in s_g2 if (x & 1) == 0) == 2  # Thm 3.1(3): 1 + 1 even cycle
    suite5_checks += 4

    checks += suite5_checks

    return {
        "total_assertions": checks,
        "suite_breakdown": {
            "suite1_incidence_f2_switching": suite1_checks,
            "suite2_double_cover_splitting": suite2_checks,
            "suite3_balanced_block_unicyclic": suite3_checks,
            "suite4_flower_m_arrow_closed_snf": suite4_checks,
            "suite5_bridges_and_cactus_trees": suite5_checks,
        },
        "double_cover_v2_bounds": {"max_v2_dc_minus_sum": max_v2_up, "max_v2_sum_minus_dc": max_v2_dn},
        "f2_rigidity_summary": f2_rigidity_summary,
        "double_cover_examples": dc_examples,
        "flower_results": flower_results,
        "bridge_showcases": bridge_showcase_data,
        "cactus_tree_results": tree_results,
        "showcases": showcases,
    }


# ---------------------------------------------------------------------------
# Self-Auditing Pure-Integer AST Gate
# ---------------------------------------------------------------------------

BANNED_MODULES = frozenset({"numpy", "scipy", "mpmath", "decimal", "fractions", "sympy", "torch", "jax"})


def ast_audit_file(path: pathlib.Path) -> Dict[str, object]:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    nodes = 0
    float_lits = 0
    float_calls = 0
    true_divs = 0
    banned_imports: List[str] = []
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    banned_imports.append(root)
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in BANNED_MODULES:
                banned_imports.append(root)
    return {
        "file": path.name,
        "ast_nodes": nodes,
        "float_literals": float_lits,
        "float_calls": float_calls,
        "true_divs": true_divs,
        "banned_imports": banned_imports,
        "passed": (float_lits == 0 and float_calls == 0 and true_divs == 0 and not banned_imports),
    }


def main() -> int:
    this_file = pathlib.Path(__file__).resolve()
    audit = ast_audit_file(this_file)
    assert audit["passed"], f"AST audit failed: {audit}"
    report = run_all_suites()
    report["ast_audit"] = audit
    out_dir = this_file.parent.parent.joinpath("data")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir.joinpath("verification_report.json")
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(
        f"PASS: total_assertions={report['total_assertions']} "
        f"ast_nodes={audit['ast_nodes']} floats={audit['float_literals']} "
        f"divs={audit['true_divs']} banned={len(audit['banned_imports'])}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
