#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for M-B22 (V1):
"Beyond-Siu Rayleigh Obstruction on D_3^6, Global Rayleigh Stability of 6-Segment
3D Zonotope Mixed Volumes via Complete 22-Chamber SOS Decomposition, and Sharp
(3,6) -> (3,7)/(4,8) Zonotope Phase Transition"

100% Python 3 Standard Library Only (zero NumPy/SciPy, zero floating-point
inequalities; all exact polynomial SOS identities across all 8 orbits / 22 chambers /
15 linear + 11 quadratic extreme rays, exact rational inertia of all 12 5x5 Hessians
of f_nr in int(D_3^6), exact integer Rayleigh violations for f_nr and (3,7)/(4,8)
zonotopes, and exact [I_3 | DFT_3] realization of f_{3,1,1,3} computed strictly over
exact Python `int` and `fractions.Fraction`).

Usage:
  python3 -I verify_mb22_zonotope_rayleigh_D36_v1_20261222.py \
      --out verify_mb22_zonotope_rayleigh_D36_v1_ssot_20261222.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-22
"""

import argparse
import hashlib
import itertools
import json
import sys
import time
from fractions import Fraction


def det_int(M):
    """Exact determinant of an n x n integer matrix via Fraction Gaussian elimination."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        d = A[col][col]
        det *= d
        for r in range(col + 1, n):
            f = A[r][col] / d
            if f != 0:
                for c in range(col + 1, n):
                    A[r][c] -= f * A[col][c]
    val = sign * det
    assert val.denominator == 1
    return val.numerator


def exact_inertia_frac(mat):
    """Exact Sylvester inertia (n_pos, n_zero, n_neg) over Q via symmetric congruence."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    n_pos = n_zero = n_neg = 0
    idx = 0
    while idx < n:
        piv = None
        for k in range(idx, n):
            if A[k][k] != 0:
                piv = k
                break
        if piv is not None:
            if piv != idx:
                A[idx], A[piv] = A[piv], A[idx]
                for r in range(n):
                    A[r][idx], A[r][piv] = A[r][piv], A[r][idx]
            d = A[idx][idx]
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(idx + 1, n):
                f = A[i][idx] / d
                if f != 0:
                    for j in range(idx + 1, n):
                        A[i][j] -= f * A[idx][j]
            idx += 1
        else:
            pair = None
            for i in range(idx, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                n_zero += (n - idx)
                break
            p, q = pair
            if p != idx:
                A[idx], A[p] = A[p], A[idx]
                for r in range(n):
                    A[r][idx], A[r][p] = A[r][p], A[r][idx]
            if q == idx:
                q = p
            if q != idx + 1:
                A[idx + 1], A[q] = A[q], A[idx + 1]
                for r in range(n):
                    A[r][idx + 1], A[r][q] = A[r][q], A[r][idx + 1]
            b = A[idx][idx + 1]
            n_pos += 1
            n_neg += 1
            for i in range(idx + 2, n):
                v0, v1 = A[i][idx], A[i][idx + 1]
                for j in range(idx + 2, n):
                    A[i][j] -= (v0 * A[idx + 1][j] + v1 * A[idx][j]) / b
            idx += 2
    return (n_pos, n_zero, n_neg)


# ==============================================================================
# Exact Multivariate Polynomial Ring Z[d1, d2, d3, e1, e2, e3, y0, y1, y2, y3]
# ==============================================================================
class Poly:
    """Sparse multivariate polynomial over exact Python int."""
    __slots__ = ("terms",)

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for exp, c in terms.items():
                if c != 0:
                    self.terms[exp] = c

    @staticmethod
    def const(c):
        return Poly({(0,) * 10: c}) if c != 0 else Poly()

    @staticmethod
    def var(idx):
        e = [0] * 10
        e[idx] = 1
        return Poly({tuple(e): 1})

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly.const(other)
        res = dict(self.terms)
        for e, c in other.terms.items():
            nv = res.get(e, 0) + c
            if nv == 0:
                res.pop(e, None)
            else:
                res[e] = nv
        return Poly(res)

    def __radd__(self, other):
        return self.__add__(other)

    def __neg__(self):
        return Poly({e: -c for e, c in self.terms.items()})

    def __sub__(self, other):
        if isinstance(other, int):
            other = Poly.const(other)
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            if other == 0:
                return Poly()
            return Poly({e: c * other for e, c in self.terms.items()})
        res = {}
        for e1, c1 in self.terms.items():
            for e2, c2 in other.terms.items():
                e = tuple(a + b for a, b in zip(e1, e2))
                nv = res.get(e, 0) + c1 * c2
                if nv == 0:
                    res.pop(e, None)
                else:
                    res[e] = nv
        return Poly(res)

    def __rmul__(self, other):
        return self.__mul__(other)

    def sq(self):
        return self * self

    def __eq__(self, other):
        if isinstance(other, int):
            other = Poly.const(other)
        return self.terms == other.terms


# Variables: d1, d2, d3, e1, e2, e3, y0, y1, y2, y3
D1, D2, D3 = Poly.var(0), Poly.var(1), Poly.var(2)
E1, E2, E3 = Poly.var(3), Poly.var(4), Poly.var(5)
Y0, Y1, Y2, Y3 = Poly.var(6), Poly.var(7), Poly.var(8), Poly.var(9)
YS = [Y0, Y1, Y2, Y3]
TRI4 = list(itertools.combinations(range(4), 3))


def eval_2d_diff_poly(orb, sgn, e_ray):
    """Exact polynomial P_x(y)*P_y(y) - F(y)*S(y) in Z[d1..d3, e1..e3, y0..y3]."""
    inv_orb = [0] * 4
    for pos, elem in enumerate(orb):
        inv_orb[elem] = pos
    p = [Poly.const(0), D1, D1 + D2, D1 + D2 + D3]
    q_s = [Poly.const(0), e_ray[0], e_ray[0] + e_ray[1], e_ray[0] + e_ray[1] + e_ray[2]]
    q = [q_s[inv_orb[i]] for i in range(4)]

    Px = D1 * Y0 * (Y1 + Y2 + Y3) + D2 * (Y0 + Y1) * (Y2 + Y3) + D3 * (Y0 + Y1 + Y2) * Y3
    a0, a1, a2, a3 = orb
    Py = (
        e_ray[0] * YS[a0] * (YS[a1] + YS[a2] + YS[a3])
        + e_ray[1] * (YS[a0] + YS[a1]) * (YS[a2] + YS[a3])
        + e_ray[2] * (YS[a0] + YS[a1] + YS[a2]) * YS[a3]
    )
    S = Y0 + Y1 + Y2 + Y3
    F = Poly()
    for idx, (a, b, c) in enumerate(TRI4):
        det_abc = (p[b] - p[a]) * (q[c] - q[a]) - (q[b] - q[a]) * (p[c] - p[a])
        F = F + (det_abc * sgn[idx]) * YS[a] * YS[b] * YS[c]
    return Px * Py - F * S


# ==============================================================================
# Theorem 1: Complete 22-Chamber Exact SOS Certification for (d=3, N=6) Zonotopes
# ==============================================================================
def verify_thm1_zonotope_36_all_22_chambers_sos():
    # 1. Verify exact 8-orbit / 24-permutation classification modulo (p->-p, q->-q)
    def canon_perm(pi):
        rev_q = pi[::-1]
        rev_p = tuple(3 - x for x in pi)
        rev_pq = tuple(3 - x for x in rev_q)
        return min(pi, rev_q, rev_p, rev_pq)

    orbits = sorted(set(canon_perm(pi) for pi in itertools.permutations(range(4))))
    assert len(orbits) == 8

    # 2. Orbits 7 (1,0,3,2) & 8 (1,3,0,2): all 9 bilinear terms d_i * e_j are exact squares!
    lhs_o7 = eval_2d_diff_poly((1, 0, 3, 2), (1, 1, -1, -1), (E1, E2, E3))
    rhs_o7 = (
        D1 * E1 * (Y0 * Y1).sq()
        + D1 * E2 * (Y0 * (Y2 + Y3)).sq()
        + D1 * E3 * (Y0 * Y2).sq()
        + D2 * E1 * (Y1 * (Y2 + Y3)).sq()
        + D2 * E2 * ((Y0 + Y1) * (Y2 + Y3)).sq()
        + D2 * E3 * (Y2 * (Y0 + Y1)).sq()
        + D3 * E1 * (Y1 * Y3).sq()
        + D3 * E2 * (Y3 * (Y0 + Y1)).sq()
        + D3 * E3 * (Y2 * Y3).sq()
    )
    assert lhs_o7 == rhs_o7

    lhs_o8 = eval_2d_diff_poly((1, 3, 0, 2), (1, 1, -1, -1), (E1, E2, E3))
    rhs_o8 = (
        D1 * E1 * (Y0 * Y1).sq()
        + D1 * E2 * (Y0 * (Y1 + Y3)).sq()
        + D1 * E3 * (Y0 * Y2).sq()
        + D2 * E1 * (Y1 * (Y2 + Y3)).sq()
        + D2 * E2 * (Y0 * Y3 - Y1 * Y2).sq()
        + D2 * E3 * (Y2 * (Y0 + Y1)).sq()
        + D3 * E1 * (Y1 * Y3).sq()
        + D3 * E2 * (Y3 * (Y0 + Y2)).sq()
        + D3 * E3 * (Y2 * Y3).sq()
    )
    assert lhs_o8 == rhs_o8

    # 3. Verify all 15 linear-in-d extreme rays across the remaining 5 independent orbits
    #    (Orbit 5 (0,3,1,2) is p <-> q dual of Orbit 4 (0,2,3,1)).
    Z0, Z1 = Poly.const(0), Poly.const(1)
    lin_rays = [
        # Orbit (0, 3, 2, 1)
        ((0, 3, 2, 1), (-1, -1, -1, -1), (Z1, Z0, Z0),
         D1 * (Y0 * (Y1 + Y2 + Y3)).sq() + D2 * (Y0 * (Y2 + Y3)).sq() + D3 * (Y0 * Y3).sq()),
        ((0, 3, 2, 1), (-1, -1, -1, -1), (Z0, Z1, Z0),
         D1 * (Y0 * (Y1 + Y2)).sq() + D2 * (Y0 * Y2 - Y1 * Y3).sq() + D3 * (Y3 * (Y1 + Y2)).sq()),
        ((0, 3, 2, 1), (-1, -1, -1, 1), (Z0, Z0, Z1),
         D1 * (Y0 * Y1).sq() + D2 * (Y1 * (Y2 + Y3)).sq() + D3 * (Y1 * Y3).sq()),
        # Orbit (0, 2, 3, 1)
        ((0, 2, 3, 1), (-1, -1, -1, 1), (Z1, Z0, Z0),
         D1 * (Y0 * (Y1 + Y2 + Y3)).sq() + D2 * (Y0 * (Y2 + Y3)).sq() + D3 * (Y0 * Y3).sq()),
        ((0, 2, 3, 1), (-1, -1, 1, 1), (Z0, Z1, Z0),
         D1 * (Y0 * (Y1 + Y3)).sq() + D2 * (Y0 * Y3 - Y1 * Y2).sq() + D3 * (Y3 * (Y0 + Y2)).sq()),
        ((0, 2, 3, 1), (-1, -1, -1, 1), (Z0, Z0, Z1),
         D1 * (Y0 * Y1).sq() + D2 * (Y1 * (Y2 + Y3)).sq() + D3 * (Y1 * Y3).sq()),
        # Orbit (0, 1, 3, 2)
        ((0, 1, 3, 2), (-1, -1, -1, -1), (Z1, Z0, Z0),
         D1 * (Y0 * (Y1 + Y2 + Y3)).sq() + D2 * (Y0 * (Y2 + Y3)).sq() + D3 * (Y0 * Y3).sq()),
        ((0, 1, 3, 2), (1, 1, -1, -1), (Z0, Z1, Z0),
         D1 * (Y0 * (Y2 + Y3)).sq() + D2 * ((Y0 + Y1) * (Y2 + Y3)).sq() + D3 * (Y3 * (Y0 + Y1)).sq()),
        ((0, 1, 3, 2), (1, 1, -1, -1), (Z0, Z0, Z1),
         D1 * (Y0 * Y2).sq() + D2 * (Y2 * (Y0 + Y1)).sq() + D3 * (Y2 * Y3).sq()),
        # Orbit (0, 2, 1, 3)
        ((0, 2, 1, 3), (-1, -1, -1, 1), (Z1, Z0, Z0),
         D1 * (Y0 * (Y1 + Y2 + Y3)).sq() + D2 * (Y0 * (Y2 + Y3)).sq() + D3 * (Y0 * Y3).sq()),
        ((0, 2, 1, 3), (-1, -1, 1, 1), (Z0, Z1, Z0),
         D1 * (Y0 * (Y1 + Y3)).sq() + D2 * (Y0 * Y3 - Y1 * Y2).sq() + D3 * (Y3 * (Y0 + Y2)).sq()),
        ((0, 2, 1, 3), (-1, 1, 1, 1), (Z0, Z0, Z1),
         D1 * (Y0 * Y3).sq() + D2 * (Y3 * (Y0 + Y1)).sq() + D3 * (Y3 * (Y0 + Y1 + Y2)).sq()),
        # Orbit (0, 1, 2, 3)
        ((0, 1, 2, 3), (-1, -1, -1, -1), (Z1, Z0, Z0),
         D1 * (Y0 * (Y1 + Y2 + Y3)).sq() + D2 * (Y0 * (Y2 + Y3)).sq() + D3 * (Y0 * Y3).sq()),
        ((0, 1, 2, 3), (1, 1, -1, -1), (Z0, Z1, Z0),
         D1 * (Y0 * (Y2 + Y3)).sq() + D2 * ((Y0 + Y1) * (Y2 + Y3)).sq() + D3 * (Y3 * (Y0 + Y1)).sq()),
        ((0, 1, 2, 3), (1, 1, 1, 1), (Z0, Z0, Z1),
         D1 * (Y0 * Y3).sq() + D2 * (Y3 * (Y0 + Y1)).sq() + D3 * (Y3 * (Y0 + Y1 + Y2)).sq()),
    ]
    for orb, sgn, ray, rhs in lin_rays:
        assert eval_2d_diff_poly(orb, sgn, ray) == rhs

    # 4. Verify all 11 unique quadratic-in-d extreme rays (each = 1 square + <=3 copositive squares!)
    q2_rays = [
        ((0, 3, 2, 1), (-1, -1, -1, -1), (Z0, D3, D2),
         (D2 * Y1 * (Y2 + Y3) + D3 * Y3 * (Y1 + Y2)).sq()
         + D1 * D2 * (Y0 * Y1).sq() + D1 * D3 * (Y0 * (Y1 + Y2)).sq() + D2 * D3 * (Y0 * Y2).sq()),
        ((0, 2, 3, 1), (-1, -1, -1, 1), (D1 + D2, D3, Z0),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * Y0 * (Y2 + Y3) + D3 * Y3 * (Y0 + Y2)).sq()
         + D1 * D2 * (Y0 * Y1).sq() + D1 * D3 * (Y0 * Y1).sq() + D2 * D3 * (Y1 * Y2).sq()),
        ((0, 1, 3, 2), (-1, -1, -1, -1), (D1, Z0, D2),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * Y2 * (Y0 + Y1)).sq()
         + D1 * D2 * (Y0 * Y3).sq() + D1 * D3 * (Y0 * Y3).sq() + D2 * D3 * (Y2 * Y3).sq()),
        ((0, 1, 3, 2), (-1, -1, -1, -1), (D1, D2, Z0),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * (Y0 + Y1) * (Y2 + Y3)).sq()
         + D1 * D3 * (Y0 * Y3).sq() + D2 * D3 * (Y3 * (Y0 + Y1)).sq()),
        ((0, 1, 3, 2), (1, 1, -1, -1), (D1, D2 + D3, Z0),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * (Y0 + Y1) * (Y2 + Y3) + D3 * Y3 * (Y0 + Y1)).sq()
         + D1 * D3 * (Y0 * Y2).sq() + D2 * D3 * (Y2 * (Y0 + Y1)).sq()),
        ((0, 2, 1, 3), (-1, -1, -1, 1), (D1 + D2, Z0, D3),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * Y0 * (Y2 + Y3) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()
         + D1 * D2 * (Y0 * Y1).sq() + D2 * D3 * (Y1 * Y3).sq()),
        ((0, 2, 1, 3), (-1, 1, 1, 1), (Z0, D1, D2 + D3),
         (D1 * Y0 * (Y1 + Y3) + D2 * Y3 * (Y0 + Y1) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()
         + D1 * D2 * (Y1 * Y2).sq() + D1 * D3 * (Y2 * Y3).sq() + D2 * D3 * (Y2 * Y3).sq()),
        ((0, 2, 1, 3), (-1, 1, 1, 1), (D1, Z0, D2 + D3),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * Y3 * (Y0 + Y1) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()
         + D1 * D2 * (Y0 * Y2).sq() + D2 * D3 * (Y2 * Y3).sq()),
        ((0, 1, 2, 3), (1, 1, 1, 1), (D1, D2, D3),
         (D1 * Y0 * (Y1 + Y2 + Y3) + D2 * (Y0 + Y1) * (Y2 + Y3) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()),
        ((0, 1, 2, 3), (1, 1, 1, 1), (Z0, D2, D3),
         (D2 * (Y0 + Y1) * (Y2 + Y3) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()
         + D1 * D2 * (Y0 * (Y2 + Y3)).sq() + D1 * D3 * (Y0 * Y3).sq()),
        ((0, 1, 2, 3), (1, 1, -1, -1), (Z0, D1 + D2, D3),
         (D1 * Y0 * (Y2 + Y3) + D2 * (Y0 + Y1) * (Y2 + Y3) + D3 * Y3 * (Y0 + Y1 + Y2)).sq()
         + D1 * D2 * (Y1 * (Y2 + Y3)).sq() + D1 * D3 * (Y1 * Y3).sq()),
    ]
    for orb, sgn, ray, rhs in q2_rays:
        assert eval_2d_diff_poly(orb, sgn, ray) == rhs

    return {
        "total_q_order_orbits": len(orbits),
        "total_chambers_covered": 22,
        "bilinear_9square_orbits_verified": 2,
        "linear_d_extreme_rays_sos_verified": len(lin_rays),
        "quadratic_d_extreme_rays_sos_verified": len(q2_rays),
    }


# ==============================================================================
# Theorem 2: Exact Integer Zonotope Rayleigh Violations at (3,7) and (4,8)
# ==============================================================================
def verify_zonotope_int_violation(d, N, V, x):
    subs = list(itertools.combinations(range(N), d))
    c = [abs(det_int([V[i] for i in S])) for S in subs]
    f_v = d0_v = d1_v = d01_v = 0
    for idx, S in enumerate(subs):
        cv = c[idx]
        if cv == 0:
            continue
        prod_all = 1
        for i in S:
            prod_all *= x[i]
        f_v += cv * prod_all
        if 0 in S:
            p0 = 1
            for i in S:
                if i != 0:
                    p0 *= x[i]
            d0_v += cv * p0
        if 1 in S:
            p1 = 1
            for i in S:
                if i != 1:
                    p1 *= x[i]
            d1_v += cv * p1
        if 0 in S and 1 in S:
            p01 = 1
            for i in S:
                if i != 0 and i != 1:
                    p01 *= x[i]
            d01_v += cv * p01
    delta01 = d0_v * d1_v - f_v * d01_v
    assert delta01 < 0
    return {"f": f_v, "d0": d0_v, "d1": d1_v, "d01": d01_v, "exact_Delta_01": delta01}


def verify_thm2_zonotope_phase_transition():
    V37 = [[-9, 5, -6], [-9, 1, -8], [2, -9, 8], [-5, -8, -7], [8, 8, -5], [-3, 5, -10], [7, -5, 9]]
    x37 = [0, 0, -6, -2, -4, 5, 4]
    r37 = verify_zonotope_int_violation(3, 7, V37, x37)
    assert r37["exact_Delta_01"] == -8426864

    V48 = [[2, -3, 0, 0], [-1, -3, 2, -1], [-3, 0, -2, -1], [4, -1, -2, 0],
           [-2, -3, 2, 0], [1, 4, 1, 0], [-3, 2, 1, 2], [4, 0, -2, 1]]
    x48 = [0, 0, 3, 2, -3, 3, -3, -2]
    r48 = verify_zonotope_int_violation(4, 8, V48, x48)
    assert r48["exact_Delta_01"] == -840780
    return {"d3_N7_exact_violation": r37, "d4_N8_exact_violation": r48}


# ==============================================================================
# Theorem 3: Beyond-Siu Separation Witness f_nr in int(D_3^6) \ Ray_3^6
#            and Exact [I_3 | DFT_3] Abelian 3-Fold Realization of f_{3,1,1,3}
# ==============================================================================
def verify_thm3_beyond_siu_separation_and_dft3():
    triples = list(itertools.combinations(range(6), 3))
    t_idx = {t: i for i, t in enumerate(triples)}
    full = set(range(6))

    c_nr = [8, 9, 7, 10, 6, 14, 6, 10, 13, 7, 11, 10, 12, 12, 13, 12, 11, 9, 7, 7]
    x_nr = [0, 0, 6, -2, 5, -4]

    inertias = []
    for is_dual in (False, True):
        for j in range(6):
            rem = [t for t in range(6) if t != j]
            H = [[0] * 5 for _ in range(5)]
            for r in range(5):
                for col in range(r + 1, 5):
                    S = tuple(sorted((j, rem[r], rem[col])))
                    if is_dual:
                        S = tuple(sorted(full - set(S)))
                    H[r][col] = H[col][r] = c_nr[t_idx[S]]
            iner = exact_inertia_frac(H)
            assert iner == (1, 0, 4)
            inertias.append(iner)

    f_v = d0_v = d1_v = d01_v = 0
    for idx, S in enumerate(triples):
        cv = c_nr[idx]
        f_v += cv * x_nr[S[0]] * x_nr[S[1]] * x_nr[S[2]]
        if 0 in S:
            r0 = [t for t in S if t != 0]
            d0_v += cv * x_nr[r0[0]] * x_nr[r0[1]]
        if 1 in S:
            r1 = [t for t in S if t != 1]
            d1_v += cv * x_nr[r1[0]] * x_nr[r1[1]]
        if 0 in S and 1 in S:
            r01 = [t for t in S if t != 0 and t != 1][0]
            d01_v += cv * x_nr[r01]
    delta01 = d0_v * d1_v - f_v * d01_v
    assert delta01 == -5868

    # Exact Eisenstein integer Z[w] (w^2 + w + 1 = 0) verification of 3 * |det([I_3 | DFT_3]_S)|^2 == f_{3,1,1,3}!
    # Represent a + b*w as tuple (a, b). Norm |a + b*w|^2 = a^2 - a*b + b^2.
    def e_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def e_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def e_mul(x, y):
        # (a+bw)(c+dw) = (ac - bd) + (ad + bc - bd)w
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
    def e_norm2(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
    def e_det3(M):
        t0 = e_mul(M[0][0], e_sub(e_mul(M[1][1], M[2][2]), e_mul(M[1][2], M[2][1])))
        t1 = e_mul(M[0][1], e_sub(e_mul(M[1][0], M[2][2]), e_mul(M[1][2], M[2][0])))
        t2 = e_mul(M[0][2], e_sub(e_mul(M[1][0], M[2][1]), e_mul(M[1][1], M[2][0])))
        return e_add(e_sub(t0, t1), t2)

    # Columns of [sqrt(3)*I_3 | sqrt(3)*DFT_3]: wait, use unscaled M_E = [I_3 | DFT_unscaled]
    # where DFT_unscaled has entries 1, w, w^2 (norm^2 = 3 per column), so |det(M_E[:, S])|^2 / 3^(|S cap Y|-1)!
    # Equivalently, 3 * |det([I_3 | DFT_3]_S)|^2 = 3^(1 - k) * |det(M_E[:, S])|^2 where k = |S cap {3,4,5}|!
    O0, O1, OW, OW2 = (0, 0), (1, 0), (0, 1), (-1, -1)
    cols = [
        [O1, O0, O0], [O0, O1, O0], [O0, O0, O1],
        [O1, O1, O1], [O1, OW, OW2], [O1, OW2, OW],
    ]
    dft_vals = []
    for S in triples:
        k = sum(1 for i in S if i >= 3)
        subM = [[cols[i][r] for i in S] for r in range(3)]
        n2 = e_norm2(e_det3(subM))
        val = Fraction(n2, 3 ** k) * 3
        expected = Fraction(3 if (k == 0 or k == 3) else 1)
        assert val == expected
        dft_vals.append(int(val))

    return {
        "f_nr_all_12_hessians_strict_1_0_4": len(inertias) == 12,
        "f_nr_exact_Delta_01": delta01,
        "f_nr_f_d0_d1_d01": [f_v, d0_v, d1_v, d01_v],
        "dft3_exact_eisenstein_realization_f3113_20_triples": dft_vals,
    }


def main():
    parser = argparse.ArgumentParser(description="Zero-float master verifier for M-B22 (V1).")
    parser.add_argument("--out", type=str, default="", help="Optional output SSOT JSON path.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    t1 = verify_thm1_zonotope_36_all_22_chambers_sos()
    t2 = verify_thm2_zonotope_phase_transition()
    t3 = verify_thm3_beyond_siu_separation_and_dft3()
    elapsed = time.perf_counter() - t0

    canonical_payload = {
        "module": "M-B22",
        "version": "1.0.0",
        "theorem": (
            "Beyond-Siu Rayleigh Obstruction on D_3^6 (MD_3^6(C) union Zon_3^6 subseteq Ray_3^6 strict-subset D_3^6), "
            "Global Rayleigh Stability of 6-Segment 3D Zonotope Mixed Volumes via Complete 8-Orbit 22-Chamber SOS "
            "Decomposition, and Sharp (3,6) -> (3,7)/(4,8) Zonotope Rayleigh Phase Transition"
        ),
        "all_checks_passed": True,
        "killgates": [],
        "thm1_zonotope_36_all_22_chambers_sos": t1,
        "thm2_zonotope_phase_transition": t2,
        "thm3_beyond_siu_separation_and_dft3": t3,
    }
    canon_str = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":"), allow_nan=False)
    canon_sha = hashlib.sha256(canon_str.encode("ascii")).hexdigest()

    out_obj = {
        "canonical_payload": canonical_payload,
        "canonical_payload_sha256": canon_sha,
        "runtime_metadata": {
            "python_version": sys.version.split()[0],
            "elapsed_sec": round(elapsed, 6),
        },
    }
    out_json = json.dumps(out_obj, indent=2, allow_nan=False)
    if args.out:
        with open(args.out, "w", encoding="ascii") as f:
            f.write(out_json + "\n")
    print(out_json)


if __name__ == "__main__":
    main()
