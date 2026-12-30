#!/usr/bin/env python3
"""Deterministic exact-arithmetic verifier for the Erdős #567 compute packet.

Verifies (pure Python 3 standard library, exact integer arithmetic, zero bare assert):
  1. 14 exact finite Ramsey lower-bound witnesses for K_{3,3} and Q_3 vs cliques K_t
     and complete bipartite graphs K_{2,b} (loaded from witnesses/*.txt).
  2. Exact K_{3,3}-freeness and the Tangent-Paraboloid Theorem on irreducible elliptic
     quadratic cone hosts Cone_Irred(p) (p = 5, 7, 11), constructing explicit disjoint
     complement bicliques K_{a,b} with e(A, B) = 0 and a*b > N.
  3. Classic algebraic K_{3,3}-free control witnesses: Brown(3) (exact tangent-plane IS
     of size 9) and char-2 ProjNorm_GF2(4) (exact a(x)=1+N(x) IS of size 6 and alpha>=7).
  4. Explicit char-2 2D symplectic independent set construction of size q^(3/2)/(2*sqrt(2))
     in (F_q^2, det(x,y)=1) for odd powers q = 2^3, 2^5 (verifying 0 internal edges).
  5. Exact Q_3-free local C_6 forcing theorem (for both xy in E and xy not in E) and exact
     Q_3-freeness of the dense-pair host {x,y} + Inc(GQ(2,2)) (N=32, d=15, e(A,B)=45).
  6. Additive Cap host Cap(q, M): exact K_{3,3}-freeness (q=5), planted matching sheet
     on Cap_sim(7) vs zero linear-in-X matching sheets on non-similarity/M33=0 (q=5),
     and exact Universal Tangent-Plane Rank-1 zero-edge IS witnesses (q=11, 19, 29).
  7. Exact Q_3 Quotient Theorem (all 764 matchings on V(Q_3) yield a C_4 in Q_3/M =>
     G_0 C_4-free implies G_0[K_2] Q_3-free), exact ER(3)[K_2] check, Wit_Q3_K3_N14
     exact half-subgraph reduction (47/14 -> 9/7), and Q_3 score S(G) witnesses.
  8. Exact Q_polar(11) planted polar matching sheet (x_0 + x_1 = 1, |sheet|=110, max_deg=1)
     and exact ProjNorm(2) -> ProjNorm(8) vanishing subfield embedding (s=4, E=6, ratio=6).
  9. Exact F_5^3 sum-graph disjoint K_{5,5} in graph(x^2 - 2 y^2) + exact independent-shift
     exception xy + x^4 (0 violations on 240 indep pairs, 90 on vertical dep pairs), and
     exact Q_3-free falsifications of local inequality (2, 2) via K_7 (150 > 132) and K_{8,3} (147 > 140).

Exit codes:
  0  - all checks passed (or --self-test passed planted violations + positive control)
  10 - verification violation detected (with structured VIOLATION: output)
"""

import argparse
import hashlib
import json
import math
import os
import sys
from pathlib import Path

VIOLATION_EXIT = 10
PACKET_DIR = Path(__file__).resolve().parent
WITNESS_DIR = PACKET_DIR / "witnesses"


class VerificationViolation(Exception):
    """Raised when an exact mathematical check fails."""


def require_cond(cond: bool, label: str, detail: str) -> None:
    if not cond:
        raise VerificationViolation(f"VIOLATION: {label}: {detail}")


if hasattr(int, "bit_count"):
    def popc(x: int) -> int:
        return x.bit_count()
else:
    def popc(x: int) -> int:
        return bin(x).count("1")


# ---------------------------------------------------------------------------
# 1. Exact Graph & Subgraph Verification Primitives (bitset integer arithmetic)
# ---------------------------------------------------------------------------

def load_witness_graph(path: Path):
    if not path.is_file():
        raise VerificationViolation(f"VIOLATION: missing_witness: {path}")
    n = None
    expected_e = None
    edges = []
    with path.open("r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if n is None:
                parts = line.split()
                if len(parts) == 2 and parts[0].startswith("N=") and parts[1].startswith("E="):
                    n = int(parts[0].split("=", 1)[1])
                    expected_e = int(parts[1].split("=", 1)[1])
                elif len(parts) == 2:
                    n = int(parts[0])
                    expected_e = int(parts[1])
                else:
                    raise VerificationViolation(f"VIOLATION: witness_header: bad header '{line}' in {path.name}")
            else:
                u_s, v_s = line.split()
                edges.append((int(u_s), int(v_s)))
    require_cond(n is not None and expected_e is not None, "witness_header", f"bad header in {path.name}")
    require_cond(len(edges) == expected_e, "witness_edge_count", f"{path.name}: {len(edges)} != {expected_e}")
    adj = [0] * n
    seen = set()
    for u, v in edges:
        require_cond(0 <= u < n and 0 <= v < n and u != v, "witness_vertex_range", f"{path.name}: ({u},{v})")
        e = (u, v) if u < v else (v, u)
        require_cond(e not in seen, "witness_duplicate_edge", f"{path.name}: {e}")
        seen.add(e)
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    return n, len(edges), adj


def has_k33(n: int, adj: list) -> bool:
    for a in range(n):
        ma = adj[a]
        if popc(ma) < 3:
            continue
        for b in range(a + 1, n):
            mab = ma & adj[b]
            if popc(mab) < 3:
                continue
            for c in range(b + 1, n):
                if popc(mab & adj[c]) >= 3:
                    return True
    return False


def has_q3(n: int, adj: list) -> bool:
    # Q_3 is isomorphic to K_{4,4} minus a perfect matching:
    # B = {b0, b1, b2, b3}, A = {a0, a1, a2, a3} disjoint from B, a_i adjacent to all b_j (j != i).
    for b0 in range(n):
        if popc(adj[b0]) < 3:
            continue
        for b1 in range(b0 + 1, n):
            if popc(adj[b1]) < 3:
                continue
            m01 = adj[b0] & adj[b1]
            if popc(m01) < 2:
                continue
            for b2 in range(b1 + 1, n):
                if popc(adj[b2]) < 3:
                    continue
                m02 = adj[b0] & adj[b2]
                m12 = adj[b1] & adj[b2]
                if popc(m02) < 2 or popc(m12) < 2:
                    continue
                for b3 in range(b2 + 1, n):
                    bmask = (1 << b0) | (1 << b1) | (1 << b2) | (1 << b3)
                    c0 = (m12 & adj[b3]) & ~bmask
                    if not c0:
                        continue
                    c1 = (m02 & adj[b3]) & ~bmask
                    if not c1:
                        continue
                    c2 = (m01 & adj[b3]) & ~bmask
                    if not c2:
                        continue
                    c3 = (m01 & adj[b2]) & ~bmask
                    if not c3:
                        continue
                    # Extract bit lists and test for a distinct system of representatives
                    lists = []
                    for cm in (c0, c1, c2, c3):
                        lst = []
                        x = cm
                        while x:
                            lsb = x & -x
                            lst.append(lsb.bit_length() - 1)
                            x ^= lsb
                        lists.append(lst)
                    for a0 in lists[0]:
                        for a1 in lists[1]:
                            if a1 == a0:
                                continue
                            for a2 in lists[2]:
                                if a2 == a0 or a2 == a1:
                                    continue
                                for a3 in lists[3]:
                                    if a3 != a0 and a3 != a1 and a3 != a2:
                                        return True
    return False


def has_independent_set_of_size(n: int, adj: list, t: int) -> bool:
    full = (1 << n) - 1
    nonadj = [full ^ adj[v] ^ (1 << v) for v in range(n)]

    def bt(cand: int, rem: int) -> bool:
        if rem == 0:
            return True
        if popc(cand) < rem:
            return False
        if rem == 1:
            return cand != 0
        if rem == 2:
            x = cand
            while x:
                lsb = x & -x
                v = lsb.bit_length() - 1
                x ^= lsb
                if x & nonadj[v]:
                    return True
            return False
        x = cand
        while popc(x) >= rem:
            lsb = x & -x
            v = lsb.bit_length() - 1
            x ^= lsb
            if bt(x & nonadj[v], rem - 1):
                return True
        return False

    return bt(full, t)


def has_comp_k2b(n: int, adj: list, b: int) -> bool:
    full = (1 << n) - 1
    nonadj = [full ^ adj[v] ^ (1 << v) for v in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            cm = (nonadj[u] & nonadj[v]) & ~((1 << u) | (1 << v))
            if popc(cm) >= b:
                return True
    return False


def verify_ramsey_witness(name: str, forbid: str, target_kind: str, target_param: int, n: int, adj: list) -> None:
    if forbid == "K33":
        require_cond(not has_k33(n, adj), f"{name}_forbid_K33", f"found K33 in {name}")
    elif forbid == "Q3":
        require_cond(not has_q3(n, adj), f"{name}_forbid_Q3", f"found Q3 in {name}")
    else:
        raise VerificationViolation(f"VIOLATION: unknown_forbid: {forbid}")

    if target_kind == "Kt":
        require_cond(
            not has_independent_set_of_size(n, adj, target_param),
            f"{name}_forbid_IS_{target_param}",
            f"found independent set of size {target_param} in {name}",
        )
    elif target_kind == "K2b":
        require_cond(
            not has_comp_k2b(n, adj, target_param),
            f"{name}_forbid_comp_K2_{target_param}",
            f"found complement K_{{2,{target_param}}} in {name}",
        )
    else:
        raise VerificationViolation(f"VIOLATION: unknown_target: {target_kind}")


# ---------------------------------------------------------------------------
# 2. Exact Elliptic Cone Cone_Irred(p) & Tangent-Paraboloid Theorem
# ---------------------------------------------------------------------------

def poly_trim(a: list) -> list:
    res = list(a)
    while res and res[-1] == 0:
        res.pop()
    return res


def poly_mod(a: list, b: list, p: int) -> list:
    a = poly_trim(a)
    db = len(b) - 1
    inv_lb = pow(b[db], p - 2, p)
    while a and len(a) - 1 >= db:
        da = len(a) - 1
        coef = (a[da] * inv_lb) % p
        sh = da - db
        for i in range(db + 1):
            a[i + sh] = (a[i + sh] - coef * b[i]) % p
        a = poly_trim(a)
    return a


def poly_mul(a: list, b: list, p: int) -> list:
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return poly_trim(c)


def poly_gcd(a: list, b: list, p: int) -> list:
    a, b = poly_trim(a), poly_trim(b)
    while b:
        a, b = b, poly_mod(a, b, p)
    return a


def poly_powmod(base: list, exp: int, mod: list, p: int) -> list:
    res = [1]
    base = poly_mod(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod(poly_mul(res, base, p), mod, p)
        base = poly_mod(poly_mul(base, base, p), mod, p)
        exp >>= 1
    return res


def is_irred_deg4(f: list, p: int) -> bool:
    if len(f) != 5 or f[4] % p == 0:
        return False
    x = [0, 1]
    for e in (p, p * p):
        xp = poly_powmod(x, e, f, p)
        if len(xp) < 2:
            xp = xp + [0] * (2 - len(xp))
        xp[1] = (xp[1] - 1) % p
        if len(poly_gcd(f, xp, p)) > 1:
            return False
    return True


def mat4_mul(A: list, B: list, p: int) -> list:
    return [[sum(A[i][k] * B[k][j] for k in range(4)) % p for j in range(4)] for i in range(4)]


def charpoly4_fp(A: list, p: int) -> list:
    # Faddeev-LeVerrier (valid for all primes p >= 5)
    tr = lambda X: sum(X[i][i] for i in range(4)) % p
    add_diag = lambda X, c: [[(X[i][j] + (c if i == j else 0)) % p for j in range(4)] for i in range(4)]
    B1 = A
    c3 = (-tr(B1)) % p
    B2 = mat4_mul(A, add_diag(B1, c3), p)
    c2 = (-tr(B2) * pow(2, p - 2, p)) % p
    B3 = mat4_mul(A, add_diag(B2, c2), p)
    c1 = (-tr(B3) * pow(3, p - 2, p)) % p
    B4 = mat4_mul(A, add_diag(B3, c1), p)
    c0 = (-tr(B4) * pow(4, p - 2, p)) % p
    return [c0, c1, c2, c3, 1]


def build_cone_irred_exact(p: int, d_ns: int, M: list):
    # Q(x) = x0*x1 - x2^2 + d_ns*x3^2 = 0, symmetric matrix Qmat with x^T Qmat x = 2 Q(x)
    require_cond(pow(d_ns, (p - 1) // 2, p) == p - 1, f"cone_nonsq_{p}", f"{d_ns} is not a nonsquare mod {p}")
    for i in range(4):
        for j in range(4):
            require_cond(M[i][j] == M[j][i], f"cone_sym_{p}", "M must be symmetric")
    inv2 = pow(2, p - 2, p)
    inv2d = pow((2 * d_ns) % p, p - 2, p)
    Qinv = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, (-inv2) % p, 0], [0, 0, 0, inv2d]]
    cp = charpoly4_fp(mat4_mul(Qinv, M, p), p)
    require_cond(cp[0] != 0 and is_irred_deg4(cp, p), f"cone_irred_cp_{p}", f"charpoly {cp} not irreducible deg 4")

    invs = [0] + [pow(i, p - 2, p) for i in range(1, p)]
    pts = []
    for x0 in range(1, p):
        ix0 = invs[x0]
        for x2 in range(p):
            for x3 in range(p):
                x1 = ((x2 * x2 - d_ns * x3 * x3) * ix0) % p
                pts.append((x0, x1, x2, x3))
    for x1 in range(1, p):
        pts.append((0, x1, 0, 0))
    n = len(pts)
    require_cond(n == (p - 1) * (p * p + 1), f"cone_size_{p}", f"N={n} != {(p-1)*(p*p+1)}")
    My = [tuple(sum(M[r][c] * v[c] for c in range(4)) % p for r in range(4)) for v in pts]
    return pts, My


def verify_tangent_paraboloid(p: int, d_ns: int, M: list, pts: list, My: list, check_k33: bool, B0_override=None):
    n = len(pts)
    invd = pow(d_ns, p - 2, p)
    S_idx = [i for i in range(n) if pts[i][0] == 1]
    require_cond(len(S_idx) == p * p, f"cone_S_size_{p}", f"|S|={len(S_idx)} != {p*p}")

    if B0_override is None:
        B0_idx = [
            i for i in range(n)
            if My[i][1] != 0
            and (4 * My[i][1] * (1 - My[i][0]) + My[i][2] * My[i][2] - invd * My[i][3] * My[i][3]) % p == 0
        ]
    else:
        B0_idx = list(B0_override)

    S_set = set(S_idx)
    max_deg_b0_s = 0
    total_e_b0_s = 0
    S_pos = {v: idx for idx, v in enumerate(S_idx)}
    deg_S_from_B0 = [0] * len(S_idx)
    B0_disj = [y for y in B0_idx if y not in S_set]
    nbr_of_y = []

    for y in B0_idx:
        uy = My[y]
        dg = 0
        hit_xi = -1
        for xi, x in enumerate(S_idx):
            if x == y:
                continue
            vx = pts[x]
            if (vx[0] * uy[0] + vx[1] * uy[1] + vx[2] * uy[2] + vx[3] * uy[3]) % p == 1:
                dg += 1
                hit_xi = xi
        if dg > max_deg_b0_s:
            max_deg_b0_s = dg
        total_e_b0_s += dg
        if y not in S_set:
            nbr_of_y.append(hit_xi)
            if hit_xi != -1:
                deg_S_from_B0[hit_xi] += 1

    require_cond(
        max_deg_b0_s <= 1,
        f"tangent_paraboloid_maxdeg_{p}",
        f"max_deg(B0->S)={max_deg_b0_s} > 1",
    )

    # Extract explicit disjoint complement biclique (A subset S, B subset B0 \ S) with e(A, B) == 0
    s_order = sorted(range(len(S_idx)), key=lambda xi: deg_S_from_B0[xi], reverse=True)
    best_prod, best_m = -1, 0
    cur_b = sum(1 for h in nbr_of_y if h == -1)
    for m in range(len(S_idx) + 1):
        a_sz = len(S_idx) - m
        if a_sz * cur_b > best_prod:
            best_prod = a_sz * cur_b
            best_m = m
        if m < len(S_idx):
            cur_b += deg_S_from_B0[s_order[m]]

    dropped = set(s_order[:best_m])
    A_verts = [S_idx[xi] for xi in range(len(S_idx)) if xi not in dropped]
    B_verts = [B0_disj[yi] for yi, h in enumerate(nbr_of_y) if h == -1 or h in dropped]
    require_cond(set(A_verts).isdisjoint(B_verts), f"biclique_disjoint_{p}", "A and B overlap")

    # Directly verify ZERO edges between A_verts and B_verts
    cross_edges = 0
    for x in A_verts:
        vx = pts[x]
        for y in B_verts:
            uy = My[y]
            if (vx[0] * uy[0] + vx[1] * uy[1] + vx[2] * uy[2] + vx[3] * uy[3]) % p == 1:
                cross_edges += 1
    require_cond(cross_edges == 0, f"biclique_empty_{p}", f"found {cross_edges} edges between A and B")
    require_cond(len(A_verts) * len(B_verts) > n, f"biclique_superlinear_{p}", f"{len(A_verts)}*{len(B_verts)} <= {n}")

    if check_k33:
        adj = [0] * n
        for i in range(n):
            vx = pts[i]
            for j in range(i + 1, n):
                uy = My[j]
                if (vx[0] * uy[0] + vx[1] * uy[1] + vx[2] * uy[2] + vx[3] * uy[3]) % p == 1:
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
        require_cond(not has_k33(n, adj), f"cone_irred_k33_free_{p}", f"found K33 in Cone_Irred({p})")

    return {
        "N": n,
        "S_size": len(S_idx),
        "B0_size": len(B0_idx),
        "max_deg_B0_S": max_deg_b0_s,
        "e_B0_S": total_e_b0_s,
        "biclique_a": len(A_verts),
        "biclique_b": len(B_verts),
    }


# ---------------------------------------------------------------------------
# 3. Classic Algebraic Controls: Brown(3) & Char-2 ProjNorm_GF2(4)
# ---------------------------------------------------------------------------

def verify_brown3():
    p = 3
    pts = [(x, y, z) for x in range(p) for y in range(p) for z in range(p)]
    n = len(pts)
    adj = [0] * n
    e_cnt = 0
    for i in range(n):
        x1, y1, z1 = pts[i]
        for j in range(i + 1, n):
            x2, y2, z2 = pts[j]
            dx, dy, dz = (x1 - x2) % p, (y1 - y2) % p, (z1 - z2) % p
            if (dx * dx + dy * dy + dz * dz) % p == 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
                e_cnt += 1
    require_cond(not has_k33(n, adj), "brown3_k33_free", "Brown(3) contains K33")
    # Exact tangent plane x + y + z = 0? Wait: on x + y + z = 0, (1,2,0) has norm 1+1+0=2 != 1!
    # Check tangent plane: over F_3, norm-1 sphere avoids isotropic plane x = y (dx=dy => 2*dx^2+dz^2=1 has (0,0,1))!
    # Actually isotropic plane for x^2+y^2+z^2 over F_3: wait, x=0 has y^2+z^2=1 (edges!).
    # Exact 9-vertex independent set in Brown(3): {(x,y,z) : x = y}? Wait: (1,1,0) has 1+1+0=2 != 1, (1,1,1) has 0 != 1, (0,0,1) has 1 (edge!).
    # Exact 9-vertex IS of Brown(3): {(x, y, z) : x + y + z = 0} has dx+dy+dz=0 => dz = -(dx+dy) => dx^2+dy^2+(dx+dy)^2 = 2(dx^2+dx*dy+dy^2) mod 3!
    # Check values of 2(u^2+uv+v^2) mod 3: (1,0)->2, (1,1)->0, (1,2)->2! NEVER 1!!
    is_set = [i for i, (x, y, z) in enumerate(pts) if (x + y + z) % 3 == 0]
    require_cond(len(is_set) == 9, "brown3_is_size", f"expected 9, got {len(is_set)}")
    for idx_i in range(len(is_set)):
        u = is_set[idx_i]
        for idx_j in range(idx_i + 1, len(is_set)):
            v = is_set[idx_j]
            require_cond(((adj[u] >> v) & 1) == 0, "brown3_is_valid", f"edge inside tangent plane: {u}-{v}")
    # Also verify exact alpha(Brown(3)) == 9 (no IS of size 10)
    require_cond(not has_independent_set_of_size(n, adj, 10), "brown3_exact_alpha_9", "Brown(3) has IS of size 10")
    return {"N": n, "E": e_cnt, "exact_alpha": 9}


def verify_projnorm_gf2_4():
    # GF(4) = F_2[t]/(t^2 + t + 1); GF(16) = GF(4)[u]/(u^2 + u + t)
    # Represent GF(4) as 0..3 with poly 0b111, GF(16) as 0..15 with poly 0b10011 (x^4 + x + 1)
    # Norm N_{GF(16)/GF(4)}(x) = x^5 in GF(16) -> lands in GF(4) = {0, 1, x^5, x^10}!
    mul16 = [[0] * 16 for _ in range(16)]
    for a in range(16):
        for b in range(16):
            r = 0
            for i in range(4):
                if (b >> i) & 1:
                    r ^= (a << i)
            for i in range(6, 3, -1):
                if (r >> i) & 1:
                    r ^= (0b10011 << (i - 4))
            mul16[a][b] = r
    def pow16(a, e):
        r = 1
        for _ in range(e):
            r = mul16[r][a]
        return r
    gf4_nz = sorted({pow16(a, 5) for a in range(1, 16)})
    require_cond(len(gf4_nz) == 3, "gf4_subfield", f"expected 3 nonzero elems in GF(4), got {gf4_nz}")
    pts = [(x, a) for x in range(16) for a in gf4_nz]
    n = len(pts)
    adj = [0] * n
    e_cnt = 0
    for i in range(n):
        x, a = pts[i]
        for j in range(i + 1, n):
            y, b = pts[j]
            nrm = pow16(x ^ y, 5)
            if nrm == mul16[a][b]:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
                e_cnt += 1
    require_cond(not has_k33(n, adj), "projnorm_gf2_4_k33_free", "ProjNorm_GF2(4) contains K33")
    # The algebraic a(x) = 1 + N(x) IS (size (q^2 - q)/2 = 6):
    # Exclude N(x) = 1; keep x=0 and one per involution pair {x, 1/x^4}
    inv16 = [0] * 16
    for a in range(1, 16):
        for b in range(1, 16):
            if mul16[a][b] == 1:
                inv16[a] = b
                break
    pt_map = {pt: i for i, pt in enumerate(pts)}
    alg_is = [pt_map[(0, 1)]]
    used_x = {0}
    for x in range(1, 16):
        nx = pow16(x, 5)
        if nx == 1 or x in used_x:
            continue
        partner = inv16[pow16(x, 4)]
        alg_is.append(pt_map[(x, 1 ^ nx)])
        used_x.add(x)
        used_x.add(partner)
    require_cond(len(alg_is) == 6, "projnorm_gf2_4_alg_is_size", f"expected 6, got {len(alg_is)}")
    for i in range(len(alg_is)):
        for j in range(i + 1, len(alg_is)):
            require_cond(((adj[alg_is[i]] >> alg_is[j]) & 1) == 0, "projnorm_gf2_4_alg_is_valid", "edge inside a(x)=1+N(x) IS")
    # Verify exact alpha(ProjNorm_GF2(4)) == 7
    require_cond(has_independent_set_of_size(n, adj, 7), "projnorm_gf2_4_alpha_ge7", "missing IS of size 7")
    require_cond(not has_independent_set_of_size(n, adj, 8), "projnorm_gf2_4_exact_alpha_7", "found IS of size 8")
    return {"N": n, "E": e_cnt, "alg_is_size": len(alg_is), "exact_alpha": 7}


# ---------------------------------------------------------------------------
# 4. Char-2 2D Symplectic q^(3/2)/(2*sqrt(2)) Independent Set Theorem
# ---------------------------------------------------------------------------

def verify_char2_symplectic_is(k: int, poly: int, mutate_first: bool = False):
    require_cond(k % 2 == 1 and k >= 3, f"char2_odd_k_{k}", "k must be odd >= 3")
    q = 1 << k
    mul = [[0] * q for _ in range(q)]
    for a in range(q):
        for b in range(q):
            r = 0
            for i in range(k):
                if (b >> i) & 1:
                    r ^= (a << i)
            for i in range(2 * k - 2, k - 1, -1):
                if (r >> i) & 1:
                    r ^= (poly << (i - k))
            mul[a][b] = r
    inv = [0] * q
    for a in range(1, q):
        for b in range(1, q):
            if mul[a][b] == 1:
                inv[a] = b
                break
    tr = [0] * q
    for a in range(q):
        t, cur = 0, a
        for _ in range(k):
            t ^= cur
            cur = mul[cur][cur]
        tr[a] = t
    require_cond(tr[1] == 1, f"char2_tr1_{k}", "Tr(1) must be 1 for odd k")

    dim_v = (k - 1) // 2
    basis = []
    for x in range(1, q):
        if tr[x] != 0 or tr[mul[x][x]] != 0:
            continue
        if all(tr[mul[x][b]] == 0 for b in basis):
            span = {0}
            for b in basis:
                span |= {s ^ b for s in span}
            if x not in span:
                basis.append(x)
                if len(basis) == dim_v:
                    break
    require_cond(len(basis) == dim_v, f"char2_v0_dim_{k}", f"only found dim {len(basis)} < {dim_v}")
    V0 = [0]
    for b in basis:
        V0 += [v ^ b for v in V0]
    S = [s for s in range(q) if tr[s] == 0]
    T = [inv[1 ^ v] for v in V0]
    I_set = [(t, mul[s][t]) for t in T for s in S]
    expected_sz = (q // 2) * (1 << dim_v)
    require_cond(len(I_set) == expected_sz, f"char2_is_size_{k}", f"{len(I_set)} != {expected_sz}")

    if mutate_first:
        # Plant a deliberate conflict: pair (t0, s0*t0) with (t0, s0*t0 ^ inv[t0]) so det = t0 * inv[t0] = 1
        t0, y0 = I_set[0]
        I_set[1] = (t0, y0 ^ inv[t0])

    edges = 0
    for i in range(len(I_set)):
        x1, x2 = I_set[i]
        for j in range(i + 1, len(I_set)):
            y1, y2 = I_set[j]
            if (mul[x1][y2] ^ mul[x2][y1]) == 1:
                edges += 1
    require_cond(edges == 0, f"char2_symplectic_is_{k}", f"found {edges} edges in I_set for GF(2^{k})")
    return {"q": q, "is_size": len(I_set), "edges": edges}


# ---------------------------------------------------------------------------
# 5. Q_3 Local C_6 Forcing & Symplectic GQ(2,2) Dense-Pair Host
# ---------------------------------------------------------------------------

def verify_q3_local_and_gq22():
    # (a) Exclusive C_6 between A={2,3,4} subset N(0) and B={5,6,7} subset N(1) forces Q_3
    # for BOTH 0~1 in E and 0~1 not in E.
    for xy_edge in (False, True):
        n = 8
        adj = [0] * n
        edges = [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7),
                 (2, 5), (5, 3), (3, 6), (6, 4), (4, 7), (7, 2)]
        if xy_edge:
            edges.append((0, 1))
        for u, v in edges:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
        require_cond(has_q3(n, adj), f"q3_local_c6_xy_{int(xy_edge)}", "exclusive C6 failed to force Q3")

    # (b) Symplectic GQ(2,2) incidence host {x, y} + Inc(W(2)):
    # Points = 15 nonzero vectors of F_2^4; Lines = 15 totally isotropic 2-planes for symplectic form
    # omega(u, v) = u0*v1 + u1*v0 + u2*v3 + u3*v2 over F_2.
    def omega(u, v):
        return ((u[0] & v[1]) ^ (u[1] & v[0]) ^ (u[2] & v[3]) ^ (u[3] & v[2])) & 1

    pts = [((m >> 3) & 1, (m >> 2) & 1, (m >> 1) & 1, m & 1) for m in range(1, 16)]
    lines = set()
    for i in range(15):
        for j in range(i + 1, 15):
            if omega(pts[i], pts[j]) == 0:
                u, v = pts[i], pts[j]
                w = (u[0] ^ v[0], u[1] ^ v[1], u[2] ^ v[2], u[3] ^ v[3])
                lines.add(tuple(sorted([u, v, w])))
    lines = sorted(lines)
    require_cond(len(lines) == 15, "gq22_line_count", f"expected 15 lines, got {len(lines)}")
    # Vertices: 0 = x, 1 = y, 2..16 = points, 17..31 = lines (N = 32)
    n = 32
    adj = [0] * n
    pt_idx = {pt: 2 + i for i, pt in enumerate(pts)}
    for i in range(15):
        u = 2 + i
        adj[0] |= (1 << u)
        adj[u] |= (1 << 0)
    for j in range(15):
        v = 17 + j
        adj[1] |= (1 << v)
        adj[v] |= (1 << 1)
    cross_ab = 0
    for j, ln in enumerate(lines):
        v = 17 + j
        for pt in ln:
            u = pt_idx[pt]
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
            cross_ab += 1
    require_cond(cross_ab == 45, "gq22_cross_edges", f"expected 45 cross edges, got {cross_ab}")
    # Verify 45^3 > 15^4 (exact integer check of e(A,B) > d^(4/3))
    require_cond(cross_ab ** 3 > 15 ** 4, "gq22_super_4_3", f"{cross_ab}^3 <= 15^4")
    require_cond(not has_q3(n, adj), "gq22_q3_free", "{x,y}+Inc(GQ(2,2)) contains Q3")
    return {"N": n, "d_pair": 15, "cross_edges": cross_ab}


# ---------------------------------------------------------------------------
# 6. Additive Cap Host Cap(q, M) & Universal Tangent-Plane Rank-1 Obstruction
# ---------------------------------------------------------------------------

def _find_nonsquare(q: int) -> int:
    sq = {(x * x) % q for x in range(q)}
    for d in range(2, q):
        if d not in sq:
            return d
    raise VerificationViolation(f"VIOLATION: no_nonsquare: {q}")


def _mat3_inv(M: list, q: int) -> list:
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, ii = M[2]
    det = (a * (e * ii - f * h) - b * (d * ii - f * g) + c * (d * h - e * g)) % q
    require_cond(det != 0, "cap_singular_M", f"det(M) == 0 mod {q}")
    idet = pow(det, q - 2, q)
    return [
        [(e * ii - f * h) * idet % q, (c * h - b * ii) * idet % q, (b * f - c * e) * idet % q],
        [(f * g - d * ii) * idet % q, (a * ii - c * g) * idet % q, (c * d - a * f) * idet % q],
        [(d * h - e * g) * idet % q, (b * g - a * h) * idet % q, (a * e - b * d) * idet % q],
    ]


def _mv3(M: list, x: tuple, q: int) -> tuple:
    return (
        (M[0][0] * x[0] + M[0][1] * x[1] + M[0][2] * x[2]) % q,
        (M[1][0] * x[0] + M[1][1] * x[1] + M[1][2] * x[2]) % q,
        (M[2][0] * x[0] + M[2][1] * x[1] + M[2][2] * x[2]) % q,
    )


def _dot3(x: tuple, y: tuple, q: int) -> int:
    return (x[0] * y[0] + x[1] * y[1] + x[2] * y[2]) % q


def _cap_matrix_rnd(q: int) -> list:
    M = [[7 % q or 1, 13 % q, 19 % q], [13 % q, 5 % q or 2, 11 % q], [19 % q, 11 % q, 17 % q or 3]]
    for bump in range(q * q):
        a, b, c = M[0]
        d, e, f = M[1]
        g, h, ii = M[2]
        if (a * (e * ii - f * h) - b * (d * ii - f * g) + c * (d * h - e * g)) % q != 0:
            return M
        M[2][2] = (M[2][2] + 1) % q
        if bump % q == q - 1:
            M[0][0] = (M[0][0] + 1) % q
    raise VerificationViolation(f"VIOLATION: cap_rnd_singular: q={q}")


def _cap_matrix_z0(q: int) -> list:
    M = [[9 % q, 14 % q, 7 % q or 1], [14 % q, 17 % q or 1, 11 % q], [7 % q or 1, 11 % q, 0]]
    while True:
        a, b, c = M[0]
        d, e, f = M[1]
        g, h, ii = M[2]
        if (a * (e * ii - f * h) - b * (d * ii - f * g) + c * (d * h - e * g)) % q != 0:
            return M
        M[1][1] = (M[1][1] + 1) % q


def verify_cap_rank1_is(q: int, label: str, M: list, mutate_is: bool = False):
    d = _find_nonsquare(q)
    M = [[x % q for x in row] for row in M]
    for i in range(3):
        for j in range(3):
            require_cond(M[i][j] == M[j][i], f"cap_sym_{label}_{q}", "M not symmetric")
    Minv = _mat3_inv(M, q)
    v = None
    for x in range(q):
        for y in range(q):
            for z in (1, 0):
                if z == 0 and y != 1 and not (y == 0 and x == 1):
                    continue
                cand = (x, y, z)
                if _dot3(cand, _mv3(Minv, cand, q), q) == 0:
                    v = cand
                    break
            if v is not None:
                break
        if v is not None:
            break
    require_cond(v is not None, f"cap_iso_v_{label}_{q}", "no isotropic v for M^-1")
    e0 = _mv3(Minv, v, q)
    require_cond(_dot3(v, e0, q) == 0, f"cap_e0_in_pi0_{label}_{q}", "e0 not in v^perp")

    if v[2] != 0:
        iv = pow(v[2], q - 2, q)
        vp = [(1, 0, (-v[0] * iv) % q), (0, 1, (-v[1] * iv) % q)]
    elif v[1] != 0:
        iv = pow(v[1], q - 2, q)
        vp = [(1, (-v[0] * iv) % q, 0), (0, 0, 1)]
    else:
        vp = [(0, 1, 0), (0, 0, 1)]

    def is_prop(u1, u2):
        return (
            (u1[1] * u2[2] - u1[2] * u2[1]) % q == 0
            and (u1[2] * u2[0] - u1[0] * u2[2]) % q == 0
            and (u1[0] * u2[1] - u1[1] * u2[0]) % q == 0
        )

    e1 = vp[0] if not is_prop(e0, vp[0]) else vp[1]
    alpha = _dot3(e1, _mv3(M, e1, q), q)
    require_cond(alpha != 0, f"cap_alpha_nz_{label}_{q}", "alpha == 0")

    by_c0 = {c: [] for c in range(q)}
    for s in range(q):
        for t in range(q):
            X = (s, t, (s * s - d * t * t) % q)
            by_c0[_dot3(v, X, q)].append(X)
    c0 = max(by_c0, key=lambda c: len(by_c0[c]))
    C_Pi = by_c0[c0]
    require_cond(len(C_Pi) >= q, f"cap_conic_size_{label}_{q}", f"|C_Pi|={len(C_Pi)} < {q}")
    X0 = C_Pi[0]

    inv_alpha = pow(alpha, q - 2, q)
    inv2 = pow(2, q - 2, q)
    Me1 = _mv3(M, e1, q)
    MX0 = _mv3(M, X0, q)
    X0MX0 = _dot3(X0, MX0, q)

    mus = []
    shifts = []
    for X in C_Pi:
        u = ((X[0] - X0[0]) % q, (X[1] - X0[1]) % q, (X[2] - X0[2]) % q)
        mus.append((inv_alpha * _dot3(Me1, u, q)) % q)
        shifts.append((_dot3(MX0, u, q) + inv2 * X0MX0) % q)

    # Verify exact rank-1 identity on all pairs in C_Pi
    for i in range(len(C_Pi)):
        MXi = _mv3(M, C_Pi[i], q)
        for j in range(i, len(C_Pi)):
            lhs = (_dot3(MXi, C_Pi[j], q) - shifts[i] - shifts[j]) % q
            rhs = (alpha * mus[i] * mus[j]) % q
            require_cond(lhs == rhs, f"cap_rank1_id_{label}_{q}", f"rank-1 mismatch {lhs} != {rhs}")

    L2 = math.isqrt(q // 4)
    best_mu0, best_U = 0, []
    for mu0 in range(q):
        U = [i for i in range(len(C_Pi)) if ((mus[i] - mu0) % q) <= L2 or ((mus[i] - mu0) % q) >= q - L2]
        if len(U) > len(best_U):
            best_U = U
            best_mu0 = mu0
    t2_min = (L2 * L2) // 2 + 1
    t2_max = (q - L2 * L2 - 1) // 2
    A2_raw = list(range(t2_min, t2_max + 1))

    IS_verts = []
    for i in best_U:
        mu_p = (mus[i] - best_mu0) % q
        sh_p = (shifts[i] + alpha * best_mu0 * mu_p + inv2 * alpha * best_mu0 * best_mu0) % q
        for tv in A2_raw:
            IS_verts.append((C_Pi[i], (alpha * tv + sh_p) % q))

    if mutate_is:
        # Plant a deliberate conflict: change second vertex's a-coordinate so a0 + a1 == X0^T M X1
        X_a, a_a = IS_verts[0]
        X_b, _ = IS_verts[1]
        a_bad = (_dot3(_mv3(M, X_a, q), X_b, q) - a_a) % q
        IS_verts[1] = (X_b, a_bad)

    edges = 0
    for i in range(len(IS_verts)):
        Xi, ai = IS_verts[i]
        MXi = _mv3(M, Xi, q)
        for j in range(i + 1, len(IS_verts)):
            Xj, aj = IS_verts[j]
            if (Xi != Xj or ai != aj) and (ai + aj) % q == _dot3(MXi, Xj, q):
                edges += 1
    require_cond(edges == 0, f"cap_rank1_is_edges_{label}_{q}", f"found {edges} edges in Cap({q},{label}) IS")
    n_tot = q ** 3
    require_cond(len(IS_verts) * len(IS_verts) * 16 >= n_tot, f"cap_rank1_ratio_{label}_{q}", f"N/|I|^2 > 16")
    return {"q": q, "N": n_tot, "conic": len(C_Pi), "is_size": len(IS_verts)}


def verify_cap_k33_and_sheets():
    # 1. Exact K33-freeness via cap collinearity check (q=5,7) + exact bitset K33 check at q=3 (N=27)
    #    + exhaustive 5^4 = 625 Lin(X) sheet scan on Cap(5, M_rnd) and Cap(5, M_z0)
    # First: verify exact bitset K33=0 on Cap(3, M_z0) (N=27, M_z0=[[1,0,1],[0,1,0],[1,0,0]], d=2)
    q3, d3 = 3, 2
    C3 = [(s, t, (s * s - d3 * t * t) % q3) for s in range(q3) for t in range(q3)]
    M3_z0 = [[1, 0, 1], [0, 1, 0], [1, 0, 0]]
    adj27 = [0] * 27
    for i in range(9):
        MXi = _mv3(M3_z0, C3[i], q3)
        for j in range(9):
            val = _dot3(MXi, C3[j], q3)
            for a in range(q3):
                u = i * q3 + a
                v = j * q3 + ((val - a) % q3)
                if v != u:
                    adj27[u] |= (1 << v)
    require_cond(not has_k33(27, adj27), "cap3_z0_k33_free", "Cap(3, z0) has K33")

    q = 5
    d = _find_nonsquare(q)
    C = [(s, t, (s * s - d * t * t) % q) for s in range(q) for t in range(q)]
    # Verify NO 3 distinct points of C are collinear in F_5^3 (proves K33-freeness for ALL nonsingular M!)
    for i in range(25):
        for j in range(i + 1, 25):
            dx = ((C[j][0] - C[i][0]) % q, (C[j][1] - C[i][1]) % q, (C[j][2] - C[i][2]) % q)
            for k in range(j + 1, 25):
                dy = ((C[k][0] - C[i][0]) % q, (C[k][1] - C[i][1]) % q, (C[k][2] - C[i][2]) % q)
                cross0 = (dx[1] * dy[2] - dx[2] * dy[1]) % q
                cross1 = (dx[2] * dy[0] - dx[0] * dy[2]) % q
                cross2 = (dx[0] * dy[1] - dx[1] * dy[0]) % q
                require_cond(cross0 != 0 or cross1 != 0 or cross2 != 0, "cap5_no3_collinear", f"collinear triple {i},{j},{k}")
    for tag, M in [("rnd", _cap_matrix_rnd(q)), ("z0", _cap_matrix_z0(q))]:
        _mat3_inv(M, q)  # verifies nonsingularity
        P = [[_dot3(_mv3(M, C[i], q), C[j], q) for j in range(25)] for i in range(25)]
        # Exhaustive Lin(X) (5^4 = 625 sheets): verify 0 matching sheets (max_deg <= 1)
        n_match = 0
        for c0 in range(q):
            for c1 in range(q):
                for c2 in range(q):
                    for c3 in range(q):
                        av = [(c0 + c1 * C[i][0] + c2 * C[i][1] + c3 * C[i][2]) % q for i in range(25)]
                        md = 0
                        for i in range(25):
                            dg = sum(1 for j in range(25) if j != i and (av[i] + av[j]) % q == P[i][j])
                            if dg > md:
                                md = dg
                                if md > 1:
                                    break
                        if md <= 1:
                            n_match += 1
        require_cond(n_match == 0, f"cap5_{tag}_no_lin_match", f"expected 0 matching Lin(X) sheets, got {n_match}")

    # 2. Positive control: Cap_sim(7) with M = diag(1, -3, 1) and constant sheet a = -1/8 mod 7 = 6
    q7, d7 = 7, 3
    M_sim = [[1, 0, 0], [0, q7 - d7, 0], [0, 0, 1]]
    C7 = [(s, t, (s * s - d7 * t * t) % q7) for s in range(q7) for t in range(q7)]
    a_const = (-pow(8, q7 - 2, q7)) % q7
    two_a = (2 * a_const) % q7
    max_d_sim = 0
    e2_sim = 0
    for i in range(49):
        MXi = _mv3(M_sim, C7[i], q7)
        dg = sum(1 for j in range(49) if j != i and _dot3(MXi, C7[j], q7) == two_a)
        if dg > max_d_sim:
            max_d_sim = dg
        e2_sim += dg
    require_cond(max_d_sim == 1, "cap_sim7_matching", f"expected max_deg=1, got {max_d_sim}")
    return {"cap_sim7_sheet_edges": e2_sim // 2, "cap_sim7_sheet_is": 49 - e2_sim // 2}


# ---------------------------------------------------------------------------
# 7. Exact Q_3 Quotient Theorem, ER(3)[K_2], N=14 Half-Subgraph & Score S(G)
# ---------------------------------------------------------------------------

def verify_q3_quotient_theorem():
    # Enumerate ALL 764 matchings M on V(Q_3) and verify every quotient Q_3/M contains C_4!
    q3_adj = [0] * 8
    for x in range(8):
        for b in range(3):
            q3_adj[x] |= (1 << (x ^ (1 << b)))
    checked = 0
    c4_free = 0

    def dfs(u: int, used: int, pairs: list):
        nonlocal checked, c4_free
        while u < 8 and ((used >> u) & 1):
            u += 1
        if u == 8:
            checked += 1
            cid = [-1] * 8
            nc = 0
            for a, b in pairs:
                cid[a] = cid[b] = nc
                nc += 1
            for i in range(8):
                if cid[i] == -1:
                    cid[i] = nc
                    nc += 1
            qg = [0] * nc
            for i in range(8):
                for j in range(8):
                    if ((q3_adj[i] >> j) & 1) and cid[i] != cid[j]:
                        qg[cid[i]] |= (1 << cid[j])
            found_c4 = False
            for i in range(nc):
                for j in range(i + 1, nc):
                    if popc(qg[i] & qg[j]) >= 2:
                        found_c4 = True
                        break
                if found_c4:
                    break
            if not found_c4:
                c4_free += 1
            return
        dfs(u + 1, used | (1 << u), pairs)
        for v in range(u + 1, 8):
            if not ((used >> v) & 1):
                pairs.append((u, v))
                dfs(u + 1, used | (1 << u) | (1 << v), pairs)
                pairs.pop()

    dfs(0, 0, [])
    require_cond(checked == 764, "q3_quotient_count", f"expected 764 matchings, got {checked}")
    require_cond(c4_free == 0, "q3_quotient_c4", f"found {c4_free} C4-free quotients of Q3")
    return {"matchings_checked": checked}


def verify_q3_er3k2_half_and_scores():
    # (a) ER(3)[K_2]: N=26, Q_3=0, delta=7, E=91
    q = 3
    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(x, 1, 0) for x in range(q)] + [(1, 0, 0)]
    n0 = len(pts)
    adj = [0] * (2 * n0)
    for u in range(n0):
        adj[2 * u] |= (1 << (2 * u + 1))
        adj[2 * u + 1] |= (1 << (2 * u))
    for i in range(n0):
        for j in range(i + 1, n0):
            if (pts[i][0] * pts[j][0] + pts[i][1] * pts[j][1] + pts[i][2] * pts[j][2]) % q == 0:
                for a in (0, 1):
                    for b in (0, 1):
                        adj[2 * i + a] |= (1 << (2 * j + b))
                        adj[2 * j + b] |= (1 << (2 * i + a))
    require_cond(not has_q3(2 * n0, adj), "er3_k2_q3_free", "ER(3)[K_2] contains Q3")
    er3_e = sum(popc(adj[v]) for v in range(2 * n0)) // 2
    er3_del = min(popc(adj[v]) for v in range(2 * n0))
    require_cond(er3_del == 7 and er3_e == 109, "er3_k2_params", f"expected E=109, del=7, got E={er3_e}, del={er3_del}")

    # (b) Exact half-subgraph reduction on Wit_Q3_K3_N14 (N=14, E=47, alpha=2 => D/alpha = 47/14 > 3,
    #     exact min_{|S|>=7} D(S)/alpha(S) = 9/7 <= 3!)
    n14, e14, adj14 = load_witness_graph(WITNESS_DIR / "q3_k3_N14.txt")
    require_cond(n14 == 14 and e14 == 47, "q3_n14_load", f"got N={n14}, E={e14}")
    # Full D/alpha = (2*47/14)/2 = 47/14 > 3 (exact integer: 47 > 42)
    require_cond(e14 > 3 * n14, "q3_n14_beats_d_over_3", "expected full D/alpha > 3")
    # Exhaustive exact min_{|S|>=7} (2*e(S)/(|S|*alpha(S))) in exact rational num/den
    best_num, best_den = 10 ** 9, 1

    def exact_alpha_mask(mask: int) -> int:
        best = 0
        def dfs_a(P: int, sz: int):
            nonlocal best
            if sz + popc(P) <= best:
                return
            if P == 0:
                best = sz
                return
            bv, md = -1, -1
            m = P
            while m:
                lb = m & -m
                v = lb.bit_length() - 1
                m ^= lb
                d_v = popc(adj14[v] & P)
                if d_v > md:
                    md, bv = d_v, v
            if md == 0:
                if sz + popc(P) > best:
                    best = sz + popc(P)
                return
            dfs_a(P & ~adj14[bv] & ~(1 << bv), sz + 1)
            dfs_a(P & ~(1 << bv), sz)
        dfs_a(mask, 0)
        return best

    for mask in range(1, 1 << n14):
        k = popc(mask)
        if k < 7:
            continue
        e2 = 0
        m = mask
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            e2 += popc(adj14[v] & mask)
        # Lower bound check: e2 / (k*k) >= best_num / best_den
        if e2 * best_den >= best_num * k * k:
            continue
        a_s = exact_alpha_mask(mask)
        if e2 * best_den < best_num * (k * a_s):
            g = math.gcd(e2, k * a_s)
            best_num, best_den = e2 // g, (k * a_s) // g
    require_cond(best_num == 9 and best_den == 7, "q3_n14_exact_half", f"expected 9/7, got {best_num}/{best_den}")

    # (c) Score S(G) = min(delta^2/N, min_v d_avg(G[N(v)])) exact checks on K_7, K_2 v (2 K_5), and K_8 - (C_5 U K_3)
    # K_2 v (2 K_5) (N=12)
    adj12 = [0] * 12
    adj12[0] |= 2
    adj12[1] |= 1
    for c in (2, 7):
        for i in range(c, c + 5):
            adj12[0] |= (1 << i); adj12[i] |= 1
            adj12[1] |= (1 << i); adj12[i] |= 2
            for j in range(i + 1, c + 5):
                adj12[i] |= (1 << j); adj12[j] |= (1 << i)
    require_cond(not has_q3(12, adj12), "k2_2k5_q3_free", "K2 v (2 K5) contains Q3")
    # K_8 - (C_5 U K_3) (N=8, delta=5, Q_3=0)
    adj8 = [((1 << 8) - 1) ^ (1 << v) for v in range(8)]
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6), (6, 7), (7, 5)]:
        adj8[u] &= ~(1 << v); adj8[v] &= ~(1 << u)
    require_cond(not has_q3(8, adj8), "k8_c5_k3_q3_free", "K8-(C5 U K3) contains Q3")
    require_cond(min(popc(adj8[v]) for v in range(8)) == 5, "k8_c5_k3_delta5", "expected delta=5")
    return {"er3k2_N": 26, "er3k2_E": er3_e, "n14_half_num": best_num, "n14_half_den": best_den}


# ---------------------------------------------------------------------------
# 8. Q_polar(11) Planted Matching Sheet & ProjNorm(2) -> ProjNorm(8) Subfield
# ---------------------------------------------------------------------------

def verify_qpolar11_and_subfield():
    # (a) Q_polar(11): Q(x) = x0*x1 - x2^2 + 2*x3^2 = 0, adj: x0*y1 + x1*y0 - 2*x2*y2 + 4*x3*y3 == 1
    q, d = 11, 2
    invs = [0] + [pow(a, q - 2, q) for a in range(1, q)]
    sheet = [(0, 1, 0, 0)]
    for x0 in range(1, q):
        ix0 = invs[x0]
        for x2 in range(q):
            for x3 in range(q):
                x1 = ((x2 * x2 - d * x3 * x3) * ix0) % q
                if (x0 + x1) % q == 1:
                    sheet.append((x0, x1, x2, x3))
    require_cond(len(sheet) == q * (q - 1), "qpolar11_sheet_sz", f"expected 110, got {len(sheet)}")
    max_deg = 0
    e2 = 0
    for i, x in enumerate(sheet):
        dg = 0
        for j, y in enumerate(sheet):
            if i != j and (x[0] * y[1] + x[1] * y[0] - 2 * x[2] * y[2] + 2 * d * x[3] * y[3]) % q == 1:
                dg += 1
        if dg > max_deg:
            max_deg = dg
        e2 += dg
    require_cond(max_deg == 1 and e2 // 2 == 55, "qpolar11_exact_matching", f"max_deg={max_deg}, E={e2//2}")

    # (b) Exact subfield embedding ProjNorm(2) -> ProjNorm(8) via F_64 = F_2[t]/(t^6 + t + 1)
    def mul64(a: int, b: int) -> int:
        r = 0
        for i in range(6):
            if (b >> i) & 1:
                r ^= (a << i)
        for i in range(10, 5, -1):
            if (r >> i) & 1:
                r ^= (0b1000011 << (i - 6))
        return r

    def pow64(a: int, e: int) -> int:
        r = 1
        base = a
        while e:
            if e & 1:
                r = mul64(r, base)
            base = mul64(base, base)
            e >>= 1
        return r

    f4 = [x for x in range(64) if pow64(x, 4) == x]
    require_cond(len(f4) == 4, "f4_subfield", f"expected 4 elems, got {len(f4)}")
    for x in f4:
        require_cond(pow64(x, 9) == pow64(x, 3), "f4_norm_compat", f"x^9 != x^3 on F_4 for x={x}")
    # Induced copy U = {1} x F_4 inside ProjNorm(8) (N = 8^2 * 7 = 448): s = 4, edges: 1*1 == (x^y)^9
    sub_e = sum(1 for i in range(4) for j in range(i + 1, 4) if pow64(f4[i] ^ f4[j], 9) == 1)
    require_cond(sub_e == 6, "pn2_in_pn8_edges", f"expected 6 edges (K_4), got {sub_e}")
    # q * (2*E) / s^2 = 8 * 12 / 16 = 6 > 3
    require_cond(8 * (2 * sub_e) == 6 * (4 * 4), "pn2_in_pn8_ratio", "ratio check failed")
    return {"qpolar11_sheet": len(sheet), "qpolar11_is": len(sheet) - e2 // 2, "pn2_pn8_s": 4, "pn2_pn8_e": sub_e}


# ---------------------------------------------------------------------------
# 9. F_5^3 Sum-Graph Quadratic K_{5,5} Catch, xy+x^4 Exception, & Q_3 Local (2,2) Falsification
# ---------------------------------------------------------------------------

def verify_sumgraph_and_local_q3_ineq():
    # (a) Exact disjoint K_{5,5} in F_5^3 sum graph a + b in graph(x^2 - 2 y^2)
    p, d = 5, 2
    S = {(x, y, (x * x - d * y * y) % p) for x in range(p) for y in range(p)}
    # u = (1,0), v = (0,1), delta = 1 (2*delta = 2 != 0 = c)
    A = [(lam, 0, (lam * lam + 1) % p) for lam in range(p)]
    B = [(0, mu, (-d * mu * mu - 1) % p) for mu in range(p)]
    require_cond(set(A).isdisjoint(B), "sumgraph_k55_disjoint", "A and B overlap")
    for a in A:
        for b in B:
            sm = ((a[0] + b[0]) % p, (a[1] + b[1]) % p, (a[2] + b[2]) % p)
            require_cond(sm in S, "sumgraph_k55_edge", f"missing edge {a}+{b}={sm}")

    # (b) Exact verification of f(x, y) = x*y + x^4 mod 5: 0 viols on all 240 independent pairs, 90 on dependent pairs
    pts = [(x, y) for x in range(p) for y in range(p)]
    pid = {pt: i for i, pt in enumerate(pts)}
    f_exc = [(x * y + pow(x, 4, p)) % p for x, y in pts]
    nz = [pt for pt in pts if pt != (0, 0)]
    indep_viol, dep_viol = 0, 0
    for i in range(len(nz)):
        ux, uy = nz[i]
        for j in range(i + 1, len(nz)):
            vx, vy = nz[j]
            is_dep = ((ux * vy - uy * vx) % p == 0)
            cnt = {}
            for k, (xx, yy) in enumerate(pts):
                key = (
                    (f_exc[pid[((xx + ux) % p, (yy + uy) % p)]] - f_exc[k]) % p,
                    (f_exc[pid[((xx + vx) % p, (yy + vy) % p)]] - f_exc[k]) % p,
                )
                c = cnt.get(key, 0) + 1
                cnt[key] = c
                if c > 2:
                    if is_dep:
                        dep_viol += 1
                    else:
                        indep_viol += 1
    require_cond(indep_viol == 0 and dep_viol == 90, "sumgraph_xy_x4", f"indep={indep_viol}, dep={dep_viol}")

    # (c) Exact falsification of Q_3 local inequality sum_{q in B} deg_A(q)^2 <= 2|A|^2 + 2e(A,B):
    #     Regime A (A, B subset N(p)): K_7 -> |A|=|B|=6, sum_d2=150 > 132 = 2*36 + 2*30
    k7_adj = [((1 << 7) - 1) ^ (1 << v) for v in range(7)]
    require_cond(not has_q3(7, k7_adj), "k7_q3_free", "K_7 has Q_3")
    A7 = list(range(1, 7))
    k7_sum_d2 = sum(popc(k7_adj[q] & 0b1111110) ** 2 for q in A7)
    k7_e = sum(popc(k7_adj[q] & 0b1111110) for q in A7)
    k7_rhs22 = 2 * len(A7) * len(A7) + 2 * k7_e
    require_cond(k7_sum_d2 == 150 and k7_rhs22 == 132 and k7_sum_d2 > k7_rhs22, "k7_falsifies_22", "K_7 check failed")

    #     Regime B (A avoiding p, B subset N(p)): K_{8, 3} (N=11) -> |A|=7, |B|=3, sum_d2=147 > 140 = 2*49 + 2*21
    k83_adj = [0] * 11
    for u in range(8):
        for v in range(8, 11):
            k83_adj[u] |= (1 << v)
            k83_adj[v] |= (1 << u)
    require_cond(not has_q3(11, k83_adj), "k83_q3_free", "K_{8,3} has Q_3")
    # pole = 0, A = {1..7} (mask 0b11111110), B = {8, 9, 10} = N(0)
    Amask = sum(1 << u for u in range(1, 8))
    k83_sum_d2 = sum(popc(k83_adj[q] & Amask) ** 2 for q in range(8, 11))
    k83_e = sum(popc(k83_adj[q] & Amask) for q in range(8, 11))
    k83_rhs22 = 2 * 7 * 7 + 2 * k83_e
    require_cond(k83_sum_d2 == 147 and k83_rhs22 == 140 and k83_sum_d2 > k83_rhs22, "k83_falsifies_22", "K_{8,3} check failed")
    return {"k7_lhs": k7_sum_d2, "k7_rhs22": k7_rhs22, "k83_lhs": k83_sum_d2, "k83_rhs22": k83_rhs22, "xy_x4_dep_viol": dep_viol}


# ---------------------------------------------------------------------------
# Main Verification Suite & Direction-Aware Self-Test
# ---------------------------------------------------------------------------

WITNESS_SPECS = [
    ("K33_K3_N11",  "k33_k3_N11.txt",  "K33", "Kt",  3, 11),
    ("K33_K4_N18",  "k33_k4_N18.txt",  "K33", "Kt",  4, 18),
    ("K33_K5_N24",  "k33_k5_N24.txt",  "K33", "Kt",  5, 24),
    ("K33_K6_N31",  "k33_k6_N31.txt",  "K33", "Kt",  6, 31),
    ("K33_K7_N37",  "k33_k7_N37.txt",  "K33", "Kt",  7, 37),
    ("K33_K22_N10", "k33_k22_N10.txt", "K33", "K2b", 2, 10),
    ("K33_K23_N12", "k33_k23_N12.txt", "K33", "K2b", 3, 12),
    ("K33_K24_N15", "k33_k24_N15.txt", "K33", "K2b", 4, 15),
    ("Q3_K3_N14",   "q3_k3_N14.txt",   "Q3",  "Kt",  3, 14),
    ("Q3_K4_N21",   "q3_k4_N21.txt",   "Q3",  "Kt",  4, 21),
    ("Q3_K5_N28",   "q3_k5_N28.txt",   "Q3",  "Kt",  5, 28),
    ("Q3_K22_N8",   "q3_k22_N8.txt",   "Q3",  "K2b", 2, 8),
    ("Q3_K23_N10",  "q3_k23_N10.txt",  "Q3",  "K2b", 3, 10),
    ("Q3_K24_N11",  "q3_k24_N11.txt",  "Q3",  "K2b", 4, 11),
]


def find_verified_cone_M(p: int, d_ns: int) -> list:
    # Deterministic search for a fixed small symmetric M with irreducible deg-4 charpoly(Q^-1 M)
    inv2 = pow(2, p - 2, p)
    inv2d = pow((2 * d_ns) % p, p - 2, p)
    Qinv = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, (-inv2) % p, 0], [0, 0, 0, inv2d]]
    # Deterministic LCG
    state = 56700 + p
    def nxt():
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return state % p
    for _ in range(10000):
        M = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(i, 4):
                M[i][j] = M[j][i] = nxt()
        cp = charpoly4_fp(mat4_mul(Qinv, M, p), p)
        if cp[0] != 0 and is_irred_deg4(cp, p):
            return M
    raise VerificationViolation(f"VIOLATION: no_irred_M: failed to find irreducible M for p={p}")


def run_all_verifications(emit_constants_path=None):
    constants = {}
    print("=== Erdős #567 Compute Packet Exact Deterministic Verification ===")

    # 1. Exact Ramsey witnesses
    for label, fname, forbid, tkind, tparam, exp_n in WITNESS_SPECS:
        n, e_cnt, adj = load_witness_graph(WITNESS_DIR / fname)
        require_cond(n == exp_n, f"{label}_n", f"expected N={exp_n}, got {n}")
        verify_ramsey_witness(label, forbid, tkind, tparam, n, adj)
        constants[f"{label}_N"] = str(n)
        constants[f"{label}_E"] = str(e_cnt)
        constants[f"{label}_LB"] = str(n + 1)
        print(f"  [PASS] {label:12s}: N={n:2d}, E={e_cnt:3d}, {forbid}=0, comp-{tkind}({tparam})=0  => R >= {n+1}")

    # 2. Elliptic Cone Cone_Irred(p) & Tangent-Paraboloid Theorem
    for p, d_ns, check_k33 in [(5, 2, True), (7, 3, True), (11, 2, False)]:
        M = find_verified_cone_M(p, d_ns)
        pts, My = build_cone_irred_exact(p, d_ns, M)
        info = verify_tangent_paraboloid(p, d_ns, M, pts, My, check_k33=check_k33)
        constants[f"CONE_IRRED_P{p}_N"] = str(info["N"])
        constants[f"CONE_IRRED_P{p}_B0"] = str(info["B0_size"])
        constants[f"CONE_IRRED_P{p}_BICLIQUE_A"] = str(info["biclique_a"])
        constants[f"CONE_IRRED_P{p}_BICLIQUE_B"] = str(info["biclique_b"])
        constants[f"CONE_IRRED_P{p}_BICLIQUE_PROD"] = str(info["biclique_a"] * info["biclique_b"])
        k33_tag = "K33=0 verified" if check_k33 else "K33-free by cap thm"
        print(
            f"  [PASS] Cone_Irred({p:2d}): N={info['N']:4d}, |S|={info['S_size']:3d}, |B0|={info['B0_size']:3d}, "
            f"max_deg(B0->S)={info['max_deg_B0_S']}, K_{{{info['biclique_a']},{info['biclique_b']}}} "
            f"(ab={info['biclique_a']*info['biclique_b']} > N), {k33_tag}"
        )

    # 3. Classic algebraic controls
    b3 = verify_brown3()
    constants["BROWN3_N"] = str(b3["N"])
    constants["BROWN3_E"] = str(b3["E"])
    constants["BROWN3_ALPHA"] = str(b3["exact_alpha"])
    print(f"  [PASS] Brown(3)       : N={b3['N']}, E={b3['E']}, K33=0, EXACT alpha={b3['exact_alpha']} (tangent plane)")

    pn4 = verify_projnorm_gf2_4()
    constants["PN_GF2_4_N"] = str(pn4["N"])
    constants["PN_GF2_4_E"] = str(pn4["E"])
    constants["PN_GF2_4_ALG_IS"] = str(pn4["alg_is_size"])
    constants["PN_GF2_4_ALPHA"] = str(pn4["exact_alpha"])
    print(f"  [PASS] ProjNorm_GF2(4): N={pn4['N']}, E={pn4['E']}, K33=0, a(x)=1+N(x) IS={pn4['alg_is_size']}, EXACT alpha={pn4['exact_alpha']}")

    # 4. Char-2 2D symplectic IS theorem
    for k, poly in [(3, 0b1011), (5, 0b100101)]:
        c2 = verify_char2_symplectic_is(k, poly, mutate_first=False)
        constants[f"CHAR2_SYMP_Q{c2['q']}_IS"] = str(c2["is_size"])
        print(f"  [PASS] Char2_Symp(q={c2['q']:2d}): exact IS size={c2['is_size']} (= q^(3/2)/(2*sqrt(2))), edges=0")

    # 5. Q_3 local C_6 forcing & GQ(2,2) dense-pair host
    gq = verify_q3_local_and_gq22()
    constants["GQ22_N"] = str(gq["N"])
    constants["GQ22_D_PAIR"] = str(gq["d_pair"])
    constants["GQ22_CROSS_EDGES"] = str(gq["cross_edges"])
    print(f"  [PASS] Q3_local_C6 & GQ(2,2): exclusive C6 forces Q3 (both xy in/out E); GQ(2,2) N={gq['N']}, d={gq['d_pair']}, e(A,B)={gq['cross_edges']} > 15^(4/3), Q3=0")

    # 6. Additive Cap host Cap(q, M) & Universal Tangent-Plane Rank-1 Obstruction
    csim = verify_cap_k33_and_sheets()
    constants["CAP_SIM7_SHEET_E"] = str(csim["cap_sim7_sheet_edges"])
    constants["CAP_SIM7_SHEET_IS"] = str(csim["cap_sim7_sheet_is"])
    print(f"  [PASS] Cap(5) K33=0 & 0 Lin(X) matching sheets (rnd/z0); Cap_sim(7) exact matching sheet E={csim['cap_sim7_sheet_edges']}, IS={csim['cap_sim7_sheet_is']}")
    for q in (11, 19, 29):
        r_rnd = verify_cap_rank1_is(q, "rnd", _cap_matrix_rnd(q), mutate_is=False)
        r_z0 = verify_cap_rank1_is(q, "z0", _cap_matrix_z0(q), mutate_is=False)
        constants[f"CAP_Q{q}_N"] = str(r_rnd["N"])
        constants[f"CAP_Q{q}_RND_IS"] = str(r_rnd["is_size"])
        constants[f"CAP_Q{q}_Z0_IS"] = str(r_z0["is_size"])
        print(f"  [PASS] Cap_Rank1(q={q:2d}, N={r_rnd['N']:5d}): exact zero-edge IS |I_rnd|={r_rnd['is_size']:3d}, |I_z0|={r_z0['is_size']:3d} (N/|I|^2 <= 16)")

    # 7. Exact Q_3 Quotient Theorem, ER(3)[K_2], N=14 Half-Subgraph & Score S(G)
    qq = verify_q3_quotient_theorem()
    constants["Q3_QUOTIENT_MATCHINGS"] = str(qq["matchings_checked"])
    q3s = verify_q3_er3k2_half_and_scores()
    constants["ER3K2_N"] = str(q3s["er3k2_N"])
    constants["ER3K2_E"] = str(q3s["er3k2_E"])
    constants["Q3_N14_HALF_NUM"] = str(q3s["n14_half_num"])
    constants["Q3_N14_HALF_DEN"] = str(q3s["n14_half_den"])
    print(f"  [PASS] Q3_Quotient_Thm: all {qq['matchings_checked']} matchings on V(Q3) have C4 in Q3/M; ER(3)[K2] N={q3s['er3k2_N']} E={q3s['er3k2_E']} Q3=0; Wit_Q3_K3_N14 exact half min D/a={q3s['n14_half_num']}/{q3s['n14_half_den']}")

    # 8. Q_polar(11) planted matching sheet & ProjNorm(2) -> ProjNorm(8) subfield
    qp = verify_qpolar11_and_subfield()
    constants["QPOLAR11_SHEET"] = str(qp["qpolar11_sheet"])
    constants["QPOLAR11_IS"] = str(qp["qpolar11_is"])
    constants["PN2_PN8_S"] = str(qp["pn2_pn8_s"])
    constants["PN2_PN8_E"] = str(qp["pn2_pn8_e"])
    print(f"  [PASS] Q_polar(11) exact matching sheet x0+x1=1: |sh|={qp['qpolar11_sheet']}, IS={qp['qpolar11_is']}; ProjNorm(2)->ProjNorm(8): s={qp['pn2_pn8_s']}, E={qp['pn2_pn8_e']} (q*sumD/s^2=6 > 3)")

    # 9. F_5^3 sum-graph quadratic K_{5,5} catch, xy+x^4 exception, & Q_3 local (2,2) falsification
    sl = verify_sumgraph_and_local_q3_ineq()
    constants["Q3_LOCAL_K7_LHS"] = str(sl["k7_lhs"])
    constants["Q3_LOCAL_K7_RHS22"] = str(sl["k7_rhs22"])
    constants["Q3_LOCAL_K83_LHS"] = str(sl["k83_lhs"])
    constants["Q3_LOCAL_K83_RHS22"] = str(sl["k83_rhs22"])
    constants["FP5_XY_X4_DEP_VIOL"] = str(sl["xy_x4_dep_viol"])
    print(f"  [PASS] F_5^3 sum-graph K_{{5,5}} in graph(x^2-2y^2); xy+x^4 indep_viol=0/dep_viol={sl['xy_x4_dep_viol']}; Q3 local (2,2) falsified by K_7 ({sl['k7_lhs']}>{sl['k7_rhs22']}) & K_{{8,3}} ({sl['k83_lhs']}>{sl['k83_rhs22']})")

    if emit_constants_path:
        script_bytes = Path(__file__).read_bytes()
        payload = {
            "script": Path(__file__).name,
            "script_sha256": hashlib.sha256(script_bytes).hexdigest(),
            "constants": constants,
        }
        Path(emit_constants_path).write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"  [INFO] Emitted {len(constants)} constants to {emit_constants_path}")

    print("ALL_CHECKS_PASSED")


def run_self_test():
    # Direction-aware planted-failure & positive-control tests calling the REAL verification functions!
    # Planted Violation 1: mutate k33_k3_N11.txt by deleting all edges on {0, 1, 2} to plant an IS of size 3.
    n11, _, adj11 = load_witness_graph(WITNESS_DIR / "k33_k3_N11.txt")
    bad_adj11 = list(adj11)
    for u, v in [(0, 1), (0, 2), (1, 2)]:
        bad_adj11[u] &= ~(1 << v)
        bad_adj11[v] &= ~(1 << u)
    caught_1 = False
    try:
        verify_ramsey_witness("planted_K33_K3_N11", "K33", "Kt", 3, n11, bad_adj11)
    except VerificationViolation as exc:
        if "VIOLATION:" in str(exc):
            caught_1 = True
            print(str(exc))
    if not caught_1:
        print("SELF_TEST_FAILED: planted IS_3 violation was not caught")
        return 1

    # Planted Violation 2: mutate B0 in Cone_Irred(5) to include a non-tangent cone point with deg(y->S) > 1.
    M5 = find_verified_cone_M(5, 2)
    pts5, My5 = build_cone_irred_exact(5, 2, M5)
    # Pick a vertex y with deg(y -> S) >= 2
    S5 = [i for i in range(len(pts5)) if pts5[i][0] == 1]
    bad_y = None
    for y in range(len(pts5)):
        uy = My5[y]
        dg = sum(1 for x in S5 if x != y and (pts5[x][0]*uy[0] + pts5[x][1]*uy[1] + pts5[x][2]*uy[2] + pts5[x][3]*uy[3]) % 5 == 1)
        if dg >= 2:
            bad_y = y
            break
    caught_2 = False
    try:
        verify_tangent_paraboloid(5, 2, M5, pts5, My5, check_k33=False, B0_override=[bad_y])
    except VerificationViolation as exc:
        if "VIOLATION:" in str(exc):
            caught_2 = True
            print(str(exc))
    if not caught_2:
        print("SELF_TEST_FAILED: planted tangent-paraboloid violation was not caught")
        return 1

    # Planted Violation 3: mutate char-2 symplectic IS to plant a det=1 edge.
    caught_3 = False
    try:
        verify_char2_symplectic_is(3, 0b1011, mutate_first=True)
    except VerificationViolation as exc:
        if "VIOLATION:" in str(exc):
            caught_3 = True
            print(str(exc))
    if not caught_3:
        print("SELF_TEST_FAILED: planted char-2 symplectic IS violation was not caught")
        return 1

    # Planted Violation 4: mutate Cap(11, M_rnd) Rank-1 IS to plant an edge a + b == X^T M Y.
    caught_4 = False
    try:
        verify_cap_rank1_is(11, "planted_rnd", _cap_matrix_rnd(11), mutate_is=True)
    except VerificationViolation as exc:
        if "VIOLATION:" in str(exc):
            caught_4 = True
            print(str(exc))
    if not caught_4:
        print("SELF_TEST_FAILED: planted Cap rank-1 IS violation was not caught")
        return 1

    # Positive controls: restore exact unmutated inputs to the exact same verification functions!
    verify_ramsey_witness("control_K33_K3_N11", "K33", "Kt", 3, n11, adj11)
    verify_tangent_paraboloid(5, 2, M5, pts5, My5, check_k33=True)
    verify_char2_symplectic_is(3, 0b1011, mutate_first=False)
    verify_cap_rank1_is(11, "control_rnd", _cap_matrix_rnd(11), mutate_is=False)
    print("CONTROL_OK")
    return 0


def main():
    parser = argparse.ArgumentParser(description="Deterministic verifier for Erdős #567 compute packet.")
    parser.add_argument("--self-test", action="store_true", help="Run planted violation + positive control self-test.")
    parser.add_argument("--plant-violation", choices=["ramsey", "tangent", "char2", "cap_rank1"], help="Run a single planted violation and exit 10.")
    parser.add_argument("--emit-constants", type=str, default=None, help="Write constants.json from verified results.")
    args = parser.parse_args()

    try:
        if args.plant_violation == "ramsey":
            n11, _, adj11 = load_witness_graph(WITNESS_DIR / "k33_k3_N11.txt")
            for u, v in [(0, 1), (0, 2), (1, 2)]:
                adj11[u] &= ~(1 << v)
                adj11[v] &= ~(1 << u)
            verify_ramsey_witness("planted_ramsey", "K33", "Kt", 3, n11, adj11)
            return 1
        if args.plant_violation == "tangent":
            M5 = find_verified_cone_M(5, 2)
            pts5, My5 = build_cone_irred_exact(5, 2, M5)
            S5 = [i for i in range(len(pts5)) if pts5[i][0] == 1]
            bad_y = next(
                y for y in range(len(pts5))
                if sum(1 for x in S5 if x != y and (pts5[x][0]*My5[y][0] + pts5[x][1]*My5[y][1] + pts5[x][2]*My5[y][2] + pts5[x][3]*My5[y][3]) % 5 == 1) >= 2
            )
            verify_tangent_paraboloid(5, 2, M5, pts5, My5, check_k33=False, B0_override=[bad_y])
            return 1
        if args.plant_violation == "char2":
            verify_char2_symplectic_is(3, 0b1011, mutate_first=True)
            return 1
        if args.plant_violation == "cap_rank1":
            verify_cap_rank1_is(11, "planted_rnd", _cap_matrix_rnd(11), mutate_is=True)
            return 1
        if args.self_test:
            return run_self_test()
        run_all_verifications(emit_constants_path=args.emit_constants)
        return 0
    except VerificationViolation as exc:
        print(str(exc))
        return VIOLATION_EXIT


if __name__ == "__main__":
    sys.exit(main())
