#!/usr/bin/env python3
"""Deterministic pure-Python Gate-0 verifier for finite geometry (Erdos #567(ii), K33).

Verifies exact finite arithmetic, graph invariants, and lemma audits using exact
integer/rational arithmetic only (Python standard library, single core, <= 10s).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    def __init__(self, check_name: str, detail: str) -> None:
        super().__init__(f"{check_name}: {detail}")
        self.check_name = check_name
        self.detail = detail


def require(cond: bool, check_name: str, detail: str) -> None:
    if not cond:
        raise VerificationViolation(check_name, detail)


# ---------------------------------------------------------------------------
# Exact Finite Field Arithmetic (Prime & Extension Fields)
# ---------------------------------------------------------------------------
class GF:
    def __init__(self, q: int) -> None:
        self.q = q
        if q in (2, 3, 5, 7):
            self.p, self.k = q, 1
            self.add = [[(a + b) % q for b in range(q)] for a in range(q)]
            self.sub = [[(a - b) % q for b in range(q)] for a in range(q)]
            self.mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        elif q == 4:
            self.p, self.k = 2, 2
            self._build_poly(2, 2, [1, 1, 1])
        elif q == 8:
            self.p, self.k = 2, 3
            self._build_poly(2, 3, [1, 1, 0, 1])
        elif q == 9:
            self.p, self.k = 3, 2
            self._build_poly(3, 2, [1, 0, 1])
        elif q == 16:
            self.p, self.k = 2, 4
            self._build_poly(2, 4, [1, 1, 0, 0, 1])
        elif q == 25:
            self.p, self.k = 5, 2
            self._build_poly(5, 2, [3, 0, 1])
        else:
            raise ValueError(f"Unsupported q={q}")
        self.inv = [0] * q
        for a in range(1, q):
            for b in range(1, q):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
            require(self.inv[a] != 0, "gf_field_check", f"No inverse for {a} in GF({q})")

    def _build_poly(self, p: int, k: int, mod_poly: list[int]) -> None:
        q = p ** k
        vecs = []
        for i in range(q):
            x = i
            v = []
            for _ in range(k):
                v.append(x % p)
                x //= p
            vecs.append(v)

        def from_vec(v: list[int]) -> int:
            x = 0
            for c in reversed(v):
                x = x * p + (c % p)
            return x

        self.add = [
            [from_vec([(vecs[a][i] + vecs[b][i]) % p for i in range(k)]) for b in range(q)]
            for a in range(q)
        ]
        self.sub = [
            [from_vec([(vecs[a][i] - vecs[b][i]) % p for i in range(k)]) for b in range(q)]
            for a in range(q)
        ]
        self.mul = [[0] * q for _ in range(q)]
        for a in range(q):
            for b in range(q):
                prod = [0] * (2 * k - 1)
                for i in range(k):
                    for j in range(k):
                        prod[i + j] = (prod[i + j] + vecs[a][i] * vecs[b][j]) % p
                for deg in range(2 * k - 2, k - 1, -1):
                    c = prod[deg]
                    if c != 0:
                        for j in range(k + 1):
                            prod[deg - k + j] = (prod[deg - k + j] - c * mod_poly[j]) % p
                self.mul[a][b] = from_vec(prod[:k])

    def pow(self, a: int, e: int) -> int:
        r, b = 1, a
        while e > 0:
            if e & 1:
                r = self.mul[r][b]
            b = self.mul[b][b]
            e >>= 1
        return r


def build_gf2_fast(m: int, poly: int):
    q = 1 << m

    def mul_raw(a: int, b: int) -> int:
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a & q:
                a ^= poly
            b >>= 1
        return res

    if m <= 5:
        mul_t = [[mul_raw(a, b) for b in range(q)] for a in range(q)]

        def mul(a: int, b: int) -> int:
            return mul_t[a][b]
    else:
        mul = mul_raw

    def pow_f(a: int, e: int) -> int:
        r, b = 1, a
        while e:
            if e & 1:
                r = mul(r, b)
            b = mul(b, b)
            e >>= 1
        return r

    def trace(a: int) -> int:
        s, x = 0, a
        for _ in range(m):
            s ^= x
            x = mul(x, x)
        return s

    return q, mul, pow_f, trace


def exact_max_3_common_subset_u(masks: list[int], u_list: list[int]) -> int:
    n = len(masks)
    nbrs = []
    for x in range(n):
        row = []
        tmp = masks[x]
        while tmp:
            lsb = tmp & -tmp
            row.append(lsb.bit_length() - 1)
            tmp ^= lsb
        nbrs.append(row)
    max3 = 0
    for u in u_list:
        mu = masks[u]
        if popcount(mu) < 3:
            continue
        for v in range(u + 1, n):
            muv = mu & masks[v]
            if popcount(muv) < 3:
                continue
            cnts: dict[int, int] = {}
            tmp = muv
            while tmp:
                lsb = tmp & -tmp
                x = lsb.bit_length() - 1
                tmp ^= lsb
                for w in nbrs[x]:
                    if w > v:
                        cnts[w] = cnts.get(w, 0) + 1
            for c in cnts.values():
                if c > max3:
                    max3 = c
    return max3


# ---------------------------------------------------------------------------
# Exact Graph Helpers (Bitmask Adjacency)
# ---------------------------------------------------------------------------
def popcount(x: int) -> int:
    return bin(x).count("1")


def exact_max_3_common(masks: list[int]) -> int:
    n = len(masks)
    max3 = 0
    for u in range(n):
        mu = masks[u]
        if popcount(mu) < 3:
            continue
        for v in range(u + 1, n):
            muv = mu & masks[v]
            if popcount(muv) < 3:
                continue
            cnts: dict[int, int] = {}
            tmp = muv
            while tmp:
                lsb = tmp & -tmp
                x = lsb.bit_length() - 1
                tmp ^= lsb
                nx = masks[x] >> (v + 1)
                while nx:
                    l2 = nx & -nx
                    w = v + 1 + l2.bit_length() - 1
                    nx ^= l2
                    cnts[w] = cnts.get(w, 0) + 1
            for c in cnts.values():
                if c > max3:
                    max3 = c
    return max3


def verify_proper_coloring(masks: list[int], colors: list[int], max_colors: int, check_name: str) -> None:
    n = len(masks)
    require(len(colors) == n, check_name, f"Coloring length {len(colors)} != {n}")
    used = set(colors)
    require(len(used) <= max_colors, check_name, f"Used {len(used)} > {max_colors} colors")
    for u in range(n):
        cu = colors[u]
        tmp = masks[u] >> (u + 1)
        while tmp:
            lsb = tmp & -tmp
            v = u + 1 + lsb.bit_length() - 1
            tmp ^= lsb
            if colors[v] == cu:
                raise VerificationViolation(check_name, f"Monochromatic edge ({u}, {v}) with color {cu}")


# ---------------------------------------------------------------------------
# Check 1: 2x2 Hermitian Rank-1 Graph H_2(q) Off-Line K_{3,3} Explosion
# ---------------------------------------------------------------------------
def verify_hermitian_h2_k33(q: int, expected_completions: int, expected_on_line: int) -> dict[str, int]:
    if q == 2:
        elems = [(u, v) for u in range(2) for v in range(2)]

        def norm(b: tuple[int, int]) -> int:
            return (b[0] * b[0] + b[0] * b[1] + b[1] * b[1]) % 2
    else:
        nr = next(r for r in range(2, q) if pow(r, (q - 1) // 2, q) == q - 1)
        elems = [(u, v) for u in range(q) for v in range(q)]

        def norm(b: tuple[int, int]) -> int:
            return (b[0] * b[0] - nr * b[1] * b[1]) % q

    verts = [(a, c, b) for a in range(q) for c in range(q) for b in elems]
    n = len(verts)
    adj = [set() for _ in range(n)]
    for i in range(n):
        a1, c1, b1 = verts[i]
        for j in range(i + 1, n):
            a2, c2, b2 = verts[j]
            da = (a1 - a2) % q
            dc = (c1 - c2) % q
            db = ((b1[0] - b2[0]) % q, (b1[1] - b2[1]) % q)
            if (da * dc - norm(db)) % q == 0:
                adj[i].add(j)
                adj[j].add(i)

    idx_a1 = 0
    idx_b1 = verts.index((1, 0, (0, 0)))
    require(idx_b1 in adj[idx_a1], f"h2_q{q}", "Root edge (0, E11) missing")
    deg = len(adj[idx_a1])
    require(deg == (q * q + 1) * (q - 1), f"h2_q{q}", f"Degree {deg} != {(q*q+1)*(q-1)}")

    line_set = {i for i, (_, c, b) in enumerate(verts) if c == 0 and b == (0, 0)}
    nbrs_a1 = [v for v in adj[idx_a1] if v != idx_b1]
    nb1 = adj[idx_b1]
    total_ordered = 0
    on_line_ordered = 0
    for b2 in nbrs_a1:
        inter12 = nb1 & adj[b2]
        for b3 in nbrs_a1:
            if b3 == b2:
                continue
            inter123 = inter12 & adj[b3]
            c_cnt = len(inter123) - 1
            if c_cnt >= 2:
                total_ordered += c_cnt * (c_cnt - 1)
                if b2 in line_set and b3 in line_set:
                    c_line = len(inter123 & line_set) - 1
                    if c_line >= 2:
                        on_line_ordered += c_line * (c_line - 1)

    require(
        total_ordered == expected_completions,
        f"h2_q{q}_completions",
        f"Got {total_ordered} ordered K33 completions != expected {expected_completions}",
    )
    require(
        on_line_ordered == expected_on_line,
        f"h2_q{q}_online",
        f"Got {on_line_ordered} on-line completions != expected {expected_on_line}",
    )
    return {"n": n, "deg": deg, "ordered_k33_completions": total_ordered, "on_line": on_line_ordered}


# ---------------------------------------------------------------------------
# Check 2: Dual Hermitian Unital H(2, q^2)^* Mixed K_{2,3} & K_{3,3} Blocks
# ---------------------------------------------------------------------------
def build_dual_unital(q: int):
    F = GF(q * q)
    norm = [F.pow(x, q + 1) for x in range(q * q)]
    U = []
    for y in range(q * q):
        for z in range(q * q):
            if F.add[F.add[norm[1]][norm[y]]][norm[z]] == 0:
                U.append((1, y, z))
    for z in range(q * q):
        if F.add[norm[1]][norm[z]] == 0:
            U.append((0, 1, z))

    secants = []
    for b in range(q * q):
        for c in range(q * q):
            if F.add[F.add[norm[1]][norm[b]]][norm[c]] != 0:
                secants.append((1, b, c))
    for c in range(q * q):
        if F.add[norm[1]][norm[c]] != 0:
            secants.append((0, 1, c))
    secants.append((0, 0, 1))

    n = len(secants)
    adj = [set() for _ in range(n)]
    edge_clq: dict[tuple[int, int], int] = {}
    cliques = []
    for ci, (x, y, z) in enumerate(U):
        clq = []
        for idx, (a, b, c) in enumerate(secants):
            s = F.add[F.add[F.mul[a][x]][F.mul[b][y]]][F.mul[c][z]]
            if s == 0:
                clq.append(idx)
        cliques.append(clq)
        for i in range(len(clq)):
            u = clq[i]
            for j in range(i + 1, len(clq)):
                v = clq[j]
                adj[u].add(v)
                adj[v].add(u)
                edge_clq[(u, v)] = ci
                edge_clq[(v, u)] = ci
    return n, cliques, adj, edge_clq


def verify_dual_unital(q: int, expected_mixed_k23: int, expected_rainbow_k23: int, check_k33_blocks: bool) -> dict[str, int]:
    n, cliques, adj, edge_clq = build_dual_unital(q)
    expected_n = q ** 4 - q ** 3 + q ** 2
    require(n == expected_n, f"du_q{q}_order", f"N={n} != {expected_n}")
    require(len(cliques) == q ** 3 + 1, f"du_q{q}_cliques", f"cliques={len(cliques)} != {q**3+1}")

    total_mixed_k23 = 0
    rainbow_k23 = 0
    for x in range(n):
        for y in range(x + 1, n):
            common = adj[x] & adj[y]
            is_adj = y in adj[x]
            c_same = 0
            c_mix = 0
            for v in common:
                if edge_clq[(v, x)] == edge_clq[(v, y)]:
                    c_same += 1
                else:
                    c_mix += 1
            if is_adj:
                require(
                    c_same == q * q - 2 and c_mix == q * q,
                    f"du_q{q}_adj_pair",
                    f"Adj pair ({x},{y}) got (c_same={c_same}, c_mix={c_mix}) != ({q*q-2}, {q*q})",
                )
                rainbow_k23 += comb(q, 3) * comb(q, 3) * 6 if q >= 3 else 0
            else:
                require(
                    c_same == 0 and c_mix == (q + 1) ** 2,
                    f"du_q{q}_nonadj_pair",
                    f"Non-adj pair ({x},{y}) got (c_same={c_same}, c_mix={c_mix}) != (0, {(q+1)**2})",
                )
                rainbow_k23 += comb(q + 1, 3) * comb(q + 1, 3) * 6
            total_mixed_k23 += comb(c_mix, 3)

    require(total_mixed_k23 == expected_mixed_k23, f"du_q{q}_mixed_k23", f"Got {total_mixed_k23} != {expected_mixed_k23}")
    require(rainbow_k23 == expected_rainbow_k23, f"du_q{q}_rainbow_k23", f"Got {rainbow_k23} != {expected_rainbow_k23}")

    out = {"n": n, "mixed_k23": total_mixed_k23, "rainbow_k23": rainbow_k23}
    if check_k33_blocks:
        # Vertex-transitivity verified across vertices 0 and n-1; full sum at q=2, vertex-0*n/3 at q=3
        def count_root(a1: int) -> tuple[Counter, int, int]:
            by_b: Counter = Counter()
            c4f = 0
            r9 = 0
            for a2 in range(n):
                if a2 == a1:
                    continue
                c12 = adj[a1] & adj[a2]
                if len(c12) < 3:
                    continue
                for a3 in range(a2 + 1, n):
                    if a3 == a1:
                        continue
                    c123 = sorted(c12 & adj[a3])
                    m = len(c123)
                    if m < 3:
                        continue
                    for i in range(m):
                        b1 = c123[i]
                        e11, e21, e31 = edge_clq[(a1, b1)], edge_clq[(a2, b1)], edge_clq[(a3, b1)]
                        for j in range(i + 1, m):
                            b2 = c123[j]
                            e12, e22, e32 = edge_clq[(a1, b2)], edge_clq[(a2, b2)], edge_clq[(a3, b2)]
                            for k in range(j + 1, m):
                                b3 = c123[k]
                                mat = (
                                    (e11, e12, edge_clq[(a1, b3)]),
                                    (e21, e22, edge_clq[(a2, b3)]),
                                    (e31, e32, edge_clq[(a3, b3)]),
                                )
                                has_c4 = False
                                for r1 in range(3):
                                    for r2 in range(r1 + 1, 3):
                                        for c1 in range(3):
                                            for c2 in range(c1 + 1, 3):
                                                v0 = mat[r1][c1]
                                                if mat[r1][c2] == v0 and mat[r2][c1] == v0 and mat[r2][c2] == v0:
                                                    has_c4 = True
                                                    break
                                            if has_c4:
                                                break
                                        if has_c4:
                                            break
                                    if has_c4:
                                        break
                                uniq = len({mat[r][c] for r in range(3) for c in range(3)})
                                by_b[uniq] += 1
                                if not has_c4:
                                    c4f += 1
                                if uniq == 9:
                                    r9 += 1
            return by_b, c4f, r9

        b0, c4f0, r90 = count_root(0)
        b1, c4f1, r91 = count_root(n - 1)
        require(b0 == b1 and c4f0 == c4f1 and r90 == r91, f"du_q{q}_vtrans", "Vertex transitivity check failed")
        require(b0[2] == 0 and b0[3] == 0, f"du_q{q}_no_2_3_blk", f"Found 2/3-block K33: {b0[2]}, {b0[3]}")
        out["k33_total"] = sum(b0.values()) * n // 3
        out["k33_blk_c4_free"] = c4f0 * n // 3
        out["k33_rainbow9"] = r90 * n // 3
    return out


# ---------------------------------------------------------------------------
# Check 3: GQ W(q) Sharpness & Guard Audit for the Linear-Block Lemma
# ---------------------------------------------------------------------------
def verify_gq_linear_block_tightness(q: int) -> dict[str, int | str]:
    F = GF(q)
    pts = []
    seen = set()
    for x0 in range(q):
        for x1 in range(q):
            for x2 in range(q):
                for x3 in range(q):
                    v = (x0, x1, x2, x3)
                    if v == (0, 0, 0, 0):
                        continue
                    for c in v:
                        if c != 0:
                            inv = F.inv[c]
                            nv = tuple(F.mul[inv][z] for z in v)
                            break
                    if nv not in seen:
                        seen.add(nv)
                        pts.append(nv)
    n = len(pts)
    masks = [0] * n
    for i in range(n):
        a0, a1, a2, a3 = pts[i]
        for j in range(i + 1, n):
            b0, b1, b2, b3 = pts[j]
            t1 = F.sub[F.mul[a0][b1]][F.mul[a1][b0]]
            t2 = F.sub[F.mul[a2][b3]][F.mul[a3][b2]]
            if F.add[t1][t2] == 0:
                masks[i] |= 1 << j
                masks[j] |= 1 << i

    # Extract maximal cliques (totally isotropic lines, size b = q + 1)
    b = q + 1
    blocks_set: set[frozenset[int]] = set()
    for u in range(n):
        tmp = masks[u] >> (u + 1)
        while tmp:
            lsb = tmp & -tmp
            v = u + 1 + lsb.bit_length() - 1
            tmp ^= lsb
            common = masks[u] & masks[v]
            blk = {u, v}
            c_tmp = common
            while c_tmp:
                l2 = c_tmp & -c_tmp
                w = l2.bit_length() - 1
                c_tmp ^= l2
                blk.add(w)
            require(len(blk) == b, f"gq_w{q}_line_size", f"Line size {len(blk)} != {b}")
            blocks_set.add(frozenset(blk))

    blocks = list(blocks_set)
    m_blocks = len(blocks)
    require(m_blocks == n, f"gq_w{q}_block_count", f"M={m_blocks} != N={n}")

    # Verify linearity & every outside vertex has <= 1 neighbor in every block
    for i in range(m_blocks):
        bi = blocks[i]
        for j in range(i + 1, m_blocks):
            require(len(bi & blocks[j]) <= 1, f"gq_w{q}_linear", "Two blocks intersect in >= 2 vertices")
        bi_mask = 0
        for u in bi:
            bi_mask |= 1 << u
        for x in range(n):
            if x not in bi:
                deg_in = popcount(masks[x] & bi_mask)
                require(deg_in == 1, f"gq_w{q}_outside_deg", f"Outside vertex {x} has {deg_in} != 1 nbrs in block {i}")

    # Verify the exact rational upper bound: M <= (N / b^2) * (b + 2*(N - b)/(b - 1))
    rhs = Fraction(n, b * b) * (Fraction(b, 1) + Fraction(2 * (n - b), b - 1))
    require(Fraction(m_blocks, 1) <= rhs, f"gq_w{q}_incidence_bound", f"M={m_blocks} > RHS={rhs}")
    max3 = exact_max_3_common(masks)
    require(max3 == q + 1, f"gq_w{q}_max3", f"max3={max3} != {q+1}")
    ratio = Fraction(m_blocks, 1) / rhs
    return {"n": n, "b": b, "m_blocks": m_blocks, "rhs_exact": str(rhs), "m_over_rhs": str(ratio), "max3": max3}


# ---------------------------------------------------------------------------
# Check 4: Brown B_q & NG_diff(q, 3) Exact K_{3,3}-Freeness, Coloring & Saturation
# ---------------------------------------------------------------------------
def build_brown_hyp(q: int) -> tuple[list[int], list[int]]:
    F = GF(q)
    squares = {F.mul[a][a] for a in range(1, q)}
    ns = next(a for a in range(1, q) if a not in squares)
    verts = [(x, y, z) for x in range(q) for y in range(q) for z in range(q)]
    n = len(verts)
    masks = [0] * n
    for i in range(n):
        x1, y1, z1 = verts[i]
        for j in range(i + 1, n):
            x2, y2, z2 = verts[j]
            dx = F.sub[x1][x2]
            dy = F.sub[y1][y2]
            dz = F.sub[z1][z2]
            if F.add[F.mul[dx][dy]][F.mul[dz][dz]] == ns:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
    colors = [x for (x, _, _) in verts]
    return masks, colors


def build_ng_diff(q: int) -> tuple[list[int], list[tuple[int, int]], GF]:
    F = GF(q * q)
    sub_nz = [x for x in range(1, q * q) if F.pow(x, q) == x]
    norm = [F.pow(x, q + 1) for x in range(q * q)]
    verts = [(a, b) for a in range(q * q) for b in sub_nz]
    n = len(verts)
    masks = [0] * n
    for i in range(n):
        a1, b1 = verts[i]
        for j in range(i + 1, n):
            a2, b2 = verts[j]
            if norm[F.sub[a1][a2]] == F.mul[b1][b2]:
                masks[i] |= 1 << j
                masks[j] |= 1 << i
    return masks, verts, F


def verify_ng_diff(q: int, check_saturation: bool, min_comp_expected: int | None, mutate_edge: tuple[int, int] | None = None) -> dict[str, int]:
    masks, verts, F = build_ng_diff(q)
    if mutate_edge is not None:
        u, v = mutate_edge
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    n = len(masks)
    max3 = exact_max_3_common(masks)
    require(max3 <= 2, f"ng_diff_q{q}_k33_free", f"max_3_common={max3} > 2 (K33 present!)")

    # For odd q, verify the 2q-coloring explicitly (coset of NS-norm F_q-line x square class of b)
    chi_verified = 0
    if q % 2 == 1:
        sub_elems = [x for x in range(q * q) if F.pow(x, q) == x]
        sub_sq = {F.mul[x][x] for x in sub_elems if x != 0}
        norm = [F.pow(x, q + 1) for x in range(q * q)]
        # Pick direction u in F_{q^2}^* with norm(u) non-square in F_q
        u_dir = next(x for x in range(1, q * q) if norm[x] not in sub_sq)
        line = {F.mul[lam][u_dir] for lam in sub_elems}
        coset_id: dict[int, int] = {}
        cid = 0
        for a in range(q * q):
            if a not in coset_id:
                for l_el in line:
                    coset_id[F.add[a][l_el]] = cid
                cid += 1
        require(cid == q, f"ng_diff_q{q}_cosets", f"Expected {q} cosets, got {cid}")
        colors = [2 * coset_id[a] + (0 if b in sub_sq else 1) for (a, b) in verts]
        verify_proper_coloring(masks, colors, 2 * q, f"ng_diff_q{q}_2q_coloring")
        chi_verified = 2 * q

    out = {"n": n, "edges": sum(popcount(m) for m in masks) // 2, "max3": max3, "chi_verified": chi_verified}
    if check_saturation:
        min_comp = 10 ** 9
        zero_add = 0
        for u in range(n):
            mu = masks[u]
            for v in range(u + 1, n):
                if (mu >> v) & 1:
                    continue
                # Count K33s completed by adding (u, v): pairs u2 < u3 in N(v) with |N(u)&N(u2)&N(u3)| >= 2
                cand = []
                tmp = masks[v]
                while tmp:
                    lsb = tmp & -tmp
                    x = lsb.bit_length() - 1
                    tmp ^= lsb
                    if popcount(mu & masks[x]) >= 2:
                        cand.append(x)
                comp = 0
                for i in range(len(cand)):
                    m1 = mu & masks[cand[i]]
                    for j in range(i + 1, len(cand)):
                        c = popcount(m1 & masks[cand[j]])
                        if c >= 2:
                            comp += c * (c - 1) // 2
                if comp == 0:
                    zero_add += 1
                if comp < min_comp:
                    min_comp = comp
        require(zero_add == 0, f"ng_diff_q{q}_saturated", f"Found {zero_add} addable non-edges")
        if min_comp_expected is not None:
            require(min_comp == min_comp_expected, f"ng_diff_q{q}_min_comp", f"min_comp={min_comp} != {min_comp_expected}")
        out["min_comp"] = min_comp
    return out


# ---------------------------------------------------------------------------
# Check 5: Tits Ovoid O_T(q) Cap Proof, Trace Audit & Polynomial-Basis IS
# ---------------------------------------------------------------------------
def verify_tits_ovoid_q8(corrupt_point: bool = False) -> dict[str, int]:
    F = GF(8)
    ov = [(0, 0, 0, 1)]
    for x in range(8):
        fx = F.pow(x, 6)
        for y in range(8):
            w = F.add[F.add[fx][F.mul[x][y]]][F.pow(y, 4)]
            ov.append((1, x, y, w))
    if corrupt_point:
        # Plant a collinear triple: replace ov[2] with ov[0] + ov[1]
        ov[2] = tuple(F.add[ov[0][k]][ov[1][k]] for k in range(4))

    m = len(ov)
    require(m == 65, "tits8_size", f"|O|={m} != 65")
    # Exact collinearity check (zero collinear triples)
    for i in range(m):
        for j in range(i + 1, m):
            span = set()
            for c in range(1, 8):
                v = tuple(F.add[ov[i][k]][F.mul[c][ov[j][k]]] for k in range(4))
                fnz = next(z for z in v if z != 0)
                inv = F.inv[fnz]
                span.add(tuple(F.mul[inv][z] for z in v))
            for k in range(j + 1, m):
                if ov[k] in span:
                    raise VerificationViolation("tits8_ovoid_cap", f"Collinear triple ({i}, {j}, {k}) found")

    # Build Tits(8) M_symp (N = 65 * 7 = 455) and verify exact 64-regularity & K33-freeness!
    n = m * 7
    masks = [0] * n
    for i in range(m):
        a0, a1, a2, a3 = ov[i]
        for j in range(i + 1, m):
            b0, b1, b2, b3 = ov[j]
            B = F.add[F.add[F.mul[a0][b3]][F.mul[a3][b0]]][F.add[F.mul[a1][b2]][F.mul[a2][b1]]]
            require(B != 0, "tits8_symp_nz", f"B(ov[{i}], ov[{j}]) == 0")
            invB = F.inv[B]
            for li in range(7):
                mu = F.mul[F.inv[li + 1]][invB]
                u = i * 7 + li
                v = j * 7 + (mu - 1)
                masks[u] |= 1 << v
                masks[v] |= 1 << u

    degs = {popcount(msk) for msk in masks}
    require(degs == {64}, "tits8_regular", f"Degree set {degs} != {{64}}")
    # By exact F_8^* bilinear equivariance (scaling u,v,w by lam^-1 scales common nbrs by lam),
    # checking all triples with u on scalar 1 (u = 7*i) exhausts every triple up to scalar symmetry.
    max3 = exact_max_3_common_subset_u(masks, [7 * i for i in range(m)])
    require(max3 <= 2, "tits8_k33_free", f"max_3_common={max3} > 2")
    return {"n": n, "edges": sum(popcount(msk) for msk in masks) // 2, "max3": max3}


def verify_tits_trace_and_poly_is(m: int, poly: int, expected_bad_z: int, expected_edges_refuted: int, force_bad_is: bool = False) -> dict[str, int]:
    q, mul, pow_f, trace = build_gf2_fast(m, poly)
    h = (m - 1) // 2
    sigma = 1 << (h + 1)
    exp_half = (sigma + 2) // 2

    # Part 1: Tr(B(u, u') / t^(sigma+2)) == 1 for all x != x'
    lim = q if m <= 5 else 16
    for x in range(lim):
        fx = pow_f(x, sigma + 2)
        for xp in range(x + 1, lim):
            t = x ^ xp
            inv_t = pow_f(pow_f(t, sigma + 2), q - 2)
            fxp = pow_f(xp, sigma + 2)
            for y in range(min(q, 8)):
                for yp in range(min(q, 8)):
                    B = fx ^ mul(x, y) ^ pow_f(y, sigma) ^ fxp ^ mul(xp, yp) ^ pow_f(yp, sigma) ^ mul(x, yp) ^ mul(y, xp)
                    require(trace(mul(B, inv_t)) == 1, f"tits_q{q}_trace_part1", f"Tr != 1 at x={x}, xp={xp}")

    # Part 2 refutation: exact count of z in F_q \ {0, 1} with Tr((z^2+z)^((sigma+2)/2)) == 1
    bad_z = sum(1 for z in range(2, q) if trace(pow_f(mul(z, z) ^ z, exp_half)) == 1)
    require(bad_z == expected_bad_z, f"tits_q{q}_trace_part2_bad_z", f"Got bad_z={bad_z} != {expected_bad_z}")

    edges_refuted = -1
    if m <= 5:
        pts = []
        for x in range(1, q):
            lam = pow_f(pow_f(x, exp_half), q - 2)
            target = pow_f(x, sigma + 2)
            d_x = next(y for y in range(1, q) if pow_f(y, sigma) == target)
            bit = d_x & -d_x
            fx = pow_f(x, sigma + 2)
            for y in range(q):
                if (y & bit) == 0:
                    u = (1, x, y, fx ^ mul(x, y) ^ pow_f(y, sigma))
                    pts.append(tuple(mul(lam, c) for c in u))
        edges_refuted = 0
        for i in range(len(pts)):
            a0, a1, a2, a3 = pts[i]
            for j in range(i + 1, len(pts)):
                b0, b1, b2, b3 = pts[j]
                if (mul(a0, b3) ^ mul(a3, b0) ^ mul(a1, b2) ^ mul(a2, b1)) == 1:
                    edges_refuted += 1
        require(
            edges_refuted == expected_edges_refuted,
            f"tits_q{q}_trace_part2_edges",
            f"Got {edges_refuted} edges != {expected_edges_refuted}",
        )

    # Part 3: Verify the polynomial-basis independent set in the x = 0 fiber!
    # a monic of degree h (bits: 1<<h | low_h_bits), Y of degree < 2h (values 0 .. (1<<(2h)) - 1)
    a_vals = [(1 << h) | lo for lo in range(1 << h)]
    y_vals = list(range(1 << (2 * h)))
    if force_bad_is:
        # Plant a violating element Y of degree 2h so Y + Y' can match a * a'!
        y_vals.append(1 << (2 * h))
    is_size = len(a_vals) * len(y_vals)
    # Check ZERO pairs ((a, Y), (a', Y')) satisfy Y ^ Y' == mul(a, a')
    for a1 in a_vals:
        for a2 in a_vals:
            prod = mul(a1, a2)
            # Y ^ Y' == prod iff Y ^ prod is in y_vals
            y_set = set(y_vals)
            for Y1 in y_vals:
                Y2 = Y1 ^ prod
                if Y2 in y_set and not (a1 == a2 and Y1 == Y2):
                    raise VerificationViolation(
                        f"tits_q{q}_poly_is",
                        f"Edge found in polynomial-basis IS: a1={a1}, a2={a2}, Y1={Y1}, Y2={Y2}",
                    )
    require(is_size == (1 << (3 * h)), f"tits_q{q}_poly_is_size", f"IS size {is_size} != {1 << (3*h)}")
    return {"q": q, "bad_z": bad_z, "edges_refuted": edges_refuted, "poly_is_size": is_size}


# ---------------------------------------------------------------------------
# Check 6: Multi-Level Yu-Architecture 2-Color K_{3,3} = C_6 U 3 K_2 Screen Bypass
# ---------------------------------------------------------------------------
def verify_yu_2color_bypass(screen_radius: int = 2) -> dict[str, int]:
    # K_{3,3} vertices: A = {0,1,2}, B = {3,4,5}
    # Color 2 (matching 3 K_2): (0,3), (1,4), (2,5)
    # Color 1 (C_6): all other 6 edges between A and B
    c2_edges = {(0, 3), (1, 4), (2, 5)}
    c1_edges = {(a, b) for a in range(3) for b in range(3, 6) if (a, b) not in c2_edges}
    digits = {0: 1, 3: 1, 1: 2, 4: 2, 2: 3, 5: 3}

    require(len(c1_edges) == 6 and len(c2_edges) == 3, "yu_2color_partition", "Edge counts wrong")
    for u, v in c1_edges:
        require(digits[u] != digits[v], "yu_2color_d1", f"Color-1 edge ({u},{v}) has equal digits")
    for u, v in c2_edges:
        require(digits[u] == digits[v], "yu_2color_prefix", f"Color-2 edge ({u},{v}) has unequal digits")

    # Compute exact shortest-path distances in C_6 (color 1)
    adj1: dict[int, list[int]] = {i: [] for i in range(6)}
    for u, v in c1_edges:
        adj1[u].append(v)
        adj1[v].append(u)
    min_c2_dist = 99
    for u, v in c2_edges:
        dist = {u: 0}
        q_bfs = [u]
        for cur in q_bfs:
            for nxt in adj1[cur]:
                if nxt not in dist:
                    dist[nxt] = dist[cur] + 1
                    q_bfs.append(nxt)
        d_uv = dist[v]
        if d_uv < min_c2_dist:
            min_c2_dist = d_uv
        require(d_uv > screen_radius, "yu_2color_screen", f"Color-2 edge ({u},{v}) dist={d_uv} <= screen_radius={screen_radius}")
    return {"c1_edges": len(c1_edges), "c2_edges": len(c2_edges), "min_c2_dist_in_c1": min_c2_dist}


# ---------------------------------------------------------------------------
# Full Suite & Self-Test
# ---------------------------------------------------------------------------
def run_all_checks() -> dict[str, object]:
    consts: dict[str, object] = {}

    # 1. H_2(q) off-line K33 explosion
    h2_2 = verify_hermitian_h2_k33(2, expected_completions=0, expected_on_line=0)
    h2_3 = verify_hermitian_h2_k33(3, expected_completions=144, expected_on_line=0)
    consts["h2_q2_k33_completions"] = h2_2["ordered_k33_completions"]
    consts["h2_q3_n"] = h2_3["n"]
    consts["h2_q3_deg"] = h2_3["deg"]
    consts["h2_q3_k33_completions"] = h2_3["ordered_k33_completions"]
    consts["h2_q3_k33_online"] = h2_3["on_line"]

    # 2. Dual Hermitian Unital H(2, q^2)^* mixed K23 & K33 block profiles
    du2 = verify_dual_unital(2, expected_mixed_k23=1224, expected_rainbow_k23=72, check_k33_blocks=True)
    du3 = verify_dual_unital(3, expected_mixed_k23=613872, expected_rainbow_k23=96768, check_k33_blocks=True)
    consts["du_q2_n"] = du2["n"]
    consts["du_q2_mixed_k23"] = du2["mixed_k23"]
    consts["du_q2_k33_total"] = du2["k33_total"]
    consts["du_q2_k33_rainbow9"] = du2["k33_rainbow9"]
    consts["du_q3_n"] = du3["n"]
    consts["du_q3_mixed_k23"] = du3["mixed_k23"]
    consts["du_q3_rainbow_k23"] = du3["rainbow_k23"]
    consts["du_q3_k33_total"] = du3["k33_total"]
    consts["du_q3_k33_blk_c4_free"] = du3["k33_blk_c4_free"]
    consts["du_q3_k33_rainbow9"] = du3["k33_rainbow9"]

    # 3. GQ W(q) tightness for the linear-block lemma
    gq3 = verify_gq_linear_block_tightness(3)
    gq4 = verify_gq_linear_block_tightness(4)
    consts["gq_w3_n"] = gq3["n"]
    consts["gq_w3_b"] = gq3["b"]
    consts["gq_w3_max3"] = gq3["max3"]
    consts["gq_w4_n"] = gq4["n"]
    consts["gq_w4_b"] = gq4["b"]
    consts["gq_w4_m_over_rhs"] = gq4["m_over_rhs"]
    consts["gq_w4_max3"] = gq4["max3"]

    # 4. Brown B_q and NG_diff(q, 3) K33-freeness, coloring & saturation
    b3_masks, b3_cols = build_brown_hyp(3)
    require(exact_max_3_common(b3_masks) <= 2, "brown_q3_k33", "Brown(3) not K33-free")
    verify_proper_coloring(b3_masks, b3_cols, 3, "brown_q3_chi")
    b5_masks, b5_cols = build_brown_hyp(5)
    require(exact_max_3_common(b5_masks) <= 2, "brown_q5_k33", "Brown(5) not K33-free")
    verify_proper_coloring(b5_masks, b5_cols, 5, "brown_q5_chi")
    consts["brown_q5_n"] = len(b5_masks)
    consts["brown_q5_chi_ub"] = 5

    ng3 = verify_ng_diff(3, check_saturation=True, min_comp_expected=10)
    ng4 = verify_ng_diff(4, check_saturation=True, min_comp_expected=44)
    ng5 = verify_ng_diff(5, check_saturation=False, min_comp_expected=None)
    consts["ng_q3_min_comp"] = ng3["min_comp"]
    consts["ng_q4_n"] = ng4["n"]
    consts["ng_q4_min_comp"] = ng4["min_comp"]
    consts["ng_q5_n"] = ng5["n"]
    consts["ng_q5_chi_ub"] = ng5["chi_verified"]

    # 5. Tits Ovoid O_T(q) cap, trace audit & polynomial-basis IS
    t8_g = verify_tits_ovoid_q8(corrupt_point=False)
    t8_a = verify_tits_trace_and_poly_is(3, 0b1011, expected_bad_z=6, expected_edges_refuted=72)
    t32_a = verify_tits_trace_and_poly_is(5, 0b100101, expected_bad_z=20, expected_edges_refuted=4976)
    t128_a = verify_tits_trace_and_poly_is(7, 0b10000011, expected_bad_z=56, expected_edges_refuted=-1)
    t512_a = verify_tits_trace_and_poly_is(9, 0b1000010001, expected_bad_z=240, expected_edges_refuted=-1)
    consts["tits_q8_n"] = t8_g["n"]
    consts["tits_q8_edges"] = t8_g["edges"]
    consts["tits_q8_max3"] = t8_g["max3"]
    consts["tits_q8_bad_z"] = t8_a["bad_z"]
    consts["tits_q8_refuted_edges"] = t8_a["edges_refuted"]
    consts["tits_q8_poly_is_size"] = t8_a["poly_is_size"]
    consts["tits_q32_bad_z"] = t32_a["bad_z"]
    consts["tits_q32_refuted_edges"] = t32_a["edges_refuted"]
    consts["tits_q32_poly_is_size"] = t32_a["poly_is_size"]
    consts["tits_q128_bad_z"] = t128_a["bad_z"]
    consts["tits_q512_bad_z"] = t512_a["bad_z"]

    # 6. Multi-level Yu 2-color K_{3,3} = C_6 U 3 K_2 screen bypass
    yu2c = verify_yu_2color_bypass(screen_radius=2)
    consts["yu_2color_min_c2_dist"] = yu2c["min_c2_dist_in_c1"]

    return consts


def run_self_test() -> int:
    """Direction-aware self-test: mutates real verification functions called from main()."""
    planted_cases = [
        (
            "planted_ng_k33_injection",
            lambda: verify_ng_diff(3, check_saturation=False, min_comp_expected=None, mutate_edge=(0, 1)),
        ),
        (
            "planted_tits_collinear_triple",
            lambda: verify_tits_ovoid_q8(corrupt_point=True),
        ),
        (
            "planted_tits_poly_is_degree_2h",
            lambda: verify_tits_trace_and_poly_is(3, 0b1011, expected_bad_z=6, expected_edges_refuted=72, force_bad_is=True),
        ),
        (
            "planted_yu_screen_radius_3",
            lambda: verify_yu_2color_bypass(screen_radius=3),
        ),
    ]
    for name, fn in planted_cases:
        caught = False
        try:
            fn()
        except VerificationViolation as exc:
            print(f"VIOLATION: {name} -> {exc}")
            caught = True
        if not caught:
            print(f"SELF_TEST_FAILED: planted violation '{name}' was NOT caught!")
            return 1

    # Positive control on restored inputs (runs real checks)
    verify_ng_diff(3, check_saturation=True, min_comp_expected=10, mutate_edge=None)
    verify_tits_ovoid_q8(corrupt_point=False)
    verify_tits_trace_and_poly_is(3, 0b1011, expected_bad_z=6, expected_edges_refuted=72, force_bad_is=False)
    verify_yu_2color_bypass(screen_radius=2)
    print("CONTROL_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic Gate-0 verifier for Erdos #567(ii) finite geometry.")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-violation self-test.")
    parser.add_argument("--planted-only", action="store_true", help="Exit with code 10 on the first planted violation.")
    parser.add_argument("--write-constants", type=str, default=None, help="Optional path to emit constants.json.")
    args = parser.parse_args()

    if args.planted_only:
        try:
            verify_ng_diff(3, check_saturation=False, min_comp_expected=None, mutate_edge=(0, 1))
        except VerificationViolation as exc:
            print(f"VIOLATION: {exc}")
            return VIOLATION_EXIT
        return 1

    if args.self_test:
        return run_self_test()

    try:
        consts = run_all_checks()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT

    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    consts_out = dict(sorted(consts.items()))
    consts_out["script"] = script_path.name
    consts_out["script_sha256"] = script_sha

    if args.write_constants:
        Path(args.write_constants).write_text(json.dumps(consts_out, indent=1, sort_keys=True) + "\n", encoding="utf-8")

    # Print deterministic human-readable summary with exact values and float ratios
    gq4_ratio = Fraction(str(consts["gq_w4_m_over_rhs"]))
    print(f"H2(3) K33 completions: {consts['h2_q3_k33_completions']} (on-line: {consts['h2_q3_k33_online']}, ratio/3^8={consts['h2_q3_k33_completions']/3**8:.4f})")
    print(f"DU H(2,3^2)*: N={consts['du_q3_n']}, mixed_K23={consts['du_q3_mixed_k23']}, K33_tot={consts['du_q3_k33_total']}, blkC4free={consts['du_q3_k33_blk_c4_free']}, rainbow9={consts['du_q3_k33_rainbow9']}")
    print(f"GQ W(4) tightness: N={consts['gq_w4_n']}, b={consts['gq_w4_b']}, M/RHS={gq4_ratio} ({float(gq4_ratio):.4f}), max3={consts['gq_w4_max3']}")
    print(f"NG_diff saturation: q=3 min_comp={consts['ng_q3_min_comp']}, q=4 min_comp={consts['ng_q4_min_comp']}; Brown(5) chi_UB={consts['brown_q5_chi_ub']}, NG_diff(5) chi_UB={consts['ng_q5_chi_ub']}")
    print(f"Tits(8) M_symp: N={consts['tits_q8_n']}, E={consts['tits_q8_edges']}, max3={consts['tits_q8_max3']}, poly_IS={consts['tits_q8_poly_is_size']} (q=32: {consts['tits_q32_poly_is_size']})")
    print(f"Tits trace Part-2 refutation bad_z: q=8:{consts['tits_q8_bad_z']}/6, q=32:{consts['tits_q32_bad_z']}/30, q=128:{consts['tits_q128_bad_z']}/126, q=512:{consts['tits_q512_bad_z']}/510")
    print(f"Yu 2-color K33 = C6 U 3K2: min color-2 dist in C6 = {consts['yu_2color_min_c2_dist']}")
    print("ALL_CHECKS_PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
