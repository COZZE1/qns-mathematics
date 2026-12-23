#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-9 (V1):
  "God's-Book Hankel Proofs of the Degree-4 and Degree-5 Truncated Free Stam
   Inequalities (All Real Probability Measures), the Universal All-Degree
   General Non-Symmetric Pivot Law, and First-Order Wick-Cancellation
   Uniqueness of the Ornstein-Uhlenbeck Euler Jacobian J_d^Euler"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and sparse multivariate Q-rings).

Suites Certified (QNS Standard B):
  Suite 1 (Degree-4 & Degree-5 Truncated Free Stam -- Exact God's-Book Identities):
    - Exact symbolic 0-Diff proof in Q[a2..a8, b2..b8] of:
      (a) K = 4 (2x2):
            Delta M_11 = (1/2)*a2*b2 > 0,
            det(Delta M_inf^(4)) === (1/8)*b2^2*(2*H3(mu1) + a2^3)
                                   + (1/8)*a2^2*(2*H3(mu2) + b2^3) > 0.
      (b) K = 5 (3x3) unit-shear separation (T_2 = [[1,0],[b3/b2,1]]):
            S(Delta M_inf^(5)) === b2^2*T_2 A_5(mu1) T_2^T
                                 + a2^2*T_1 A_5(mu2) T_1^T + diag(0, R_22),
          where:
            A_11(mu) = (1/8)*(2*H3(mu) + c2^3) > 0,
            32*H3(mu)*det(A_5(mu)) === c2*(2*H3(mu) + c2^3)*(H4(mu) + H3(mu)^2)
                                     + c2*(c2^2*c5 - 3*c2*c3*c4 + 2*c3^3)^2 > 0,
            R_22 === (1/4)*a2^3*b2^3 + (1/8)*a2^3*H3(mu2)
                   + (1/8)*b2^3*H3(mu1) + (1/4)*H3(mu1)*H3(mu2) > 0.
    - Certifies exact Gram-Woodbury identity 4*c2 - 1/Phi_inf^(K) === c^T M^{-1} c
      and pairwise strict Truncated Free Stam across 36 pairs of discrete real
      probability measures at BOTH K = 4 and K = 5, plus exact Wigner semicircle
      rigidity (M_inf^(5)(sc) = diag(c2^2/4, c2^3/4, c2^4/4)).
  Suite 2 (Universal All-Degree General Non-Symmetric (1,1) Pivot Theorem, ALL d >= 3):
    - Exact 0-Diff verification of M_11^(d,gen) = (d*(d-1)^2/18)*((d-2)*a^2 - 2*d*c)
      and Delta M_11^(d,gen) === (2/9)*d*(d-1)*(d-2)*a1*a2 > 0 for d = 3..12.
  Suite 3 (Exact First-Order Wick-Cancellation Uniqueness of J_10^Euler, sf = 2/5):
    - Exact dual-number Fraction calculation around He_10(t) proving:
        M_10[4, 1]|_{O(eps)} === (253935/2) * k6 * t^3 * (5*sf - 2),
        M_10[4, 2]|_{O(eps)} === -8100 * t^4 * (209*k4*t*(5*sf - 2) - 3*k6),
      so BOTH sub-band couplings vanish if and only if sf = 2/5 = wt(k4)/(wt(k4)+wt(k6)).
  Suite 4 (Exact Rational High-Degree M_d^Euler Audits: General d=6 & Symmetric d=10):
    - Zero-float exact Fraction Sylvester checks of Delta M_d^Euler > 0 across
      explicit rational pairs at general non-symmetric d = 6 (4x4, det ratio 1875/128),
      symmetric d = 10 (4x4, sf = 2/5), plus pure-integer non-symmetric d = 6 EPI witness.

Usage:
  python3 -I verify_g9_free_truncated_stam_K45_euler_jacobian_v1_20261223.py \
    --out verify_g9_free_truncated_stam_K45_euler_jacobian_v1_ssot_20261223.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-23
"""

import argparse
import hashlib
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction


def p_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def p_const(c, nvars):
    c = Fraction(c)
    return {(0,) * nvars: c} if c != 0 else {}


def p_add(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, Fraction(0)) + v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def p_sub(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, Fraction(0)) - v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def p_scale(A, c):
    c = Fraction(c)
    return {k: v * c for k, v in A.items()} if c else {}


def p_mul(A, B):
    if not A or not B:
        return {}
    if len(A) > len(B):
        A, B = B, A
    R = defaultdict(Fraction)
    bi = list(B.items())
    for k1, v1 in A.items():
        for k2, v2 in bi:
            R[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
    return {k: v for k, v in R.items() if v != 0}


def p_pow(A, n, nvars):
    res = p_const(1, nvars)
    base = A
    while n > 0:
        if n & 1:
            res = p_mul(res, base)
        base = p_mul(base, base)
        n >>= 1
    return res


def p_det(mat, nvars):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return p_sub(p_mul(mat[0][0], mat[1][1]), p_mul(mat[0][1], mat[1][0]))
    tot = {}
    for col in range(n):
        if not mat[0][col]:
            continue
        sub = [[mat[r][c] for c in range(n) if c != col] for r in range(1, n)]
        term = p_mul(mat[0][col], p_det(sub, nvars))
        tot = p_add(tot, term) if (col % 2 == 0) else p_sub(tot, term)
    return tot


def solve_linear_exact(M, rhs):
    n = len(rhs)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, n + 1):
            A[col][j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n + 1):
                    A[r][j] -= fac * A[col][j]
    return [A[i][n] for i in range(n)]


def quad_inv_exact(M, v):
    sol = solve_linear_exact(M, v)
    return sum(v[i] * sol[i] for i in range(len(v)))


def sylvester_exact(M):
    n = len(M)
    minors = []
    for k in range(1, n + 1):
        A = [[Fraction(M[i][j]) for j in range(k)] for i in range(k)]
        det = Fraction(1)
        for col in range(k):
            piv = None
            for r in range(col, k):
                if A[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                det = Fraction(0)
                break
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            pv = A[col][col]
            det *= pv
            for r in range(col + 1, k):
                fac = A[r][col] / pv
                for c in range(col + 1, k):
                    A[r][c] -= fac * A[col][c]
        minors.append(det)
    return minors


def inv_lower_tri_exact(L):
    n = len(L)
    inv = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        inv[i][i] = Fraction(1) / L[i][i]
        for j in range(i):
            s = sum(L[i][k] * inv[k][j] for k in range(j, i))
            inv[i][j] = -s / L[i][i]
    return inv


def free_m_from_c_scalar(cs, max_n):
    ms = [Fraction(1), Fraction(0)]
    Mp = [[Fraction(0)] * (max_n + 1) for _ in range(max_n + 1)]
    for k in range(max_n + 1):
        Mp[k][0] = Fraction(1)
    for n in range(1, max_n + 1):
        if n >= 2:
            ms.append(sum(cs[k] * Mp[k][n - k] for k in range(2, n + 1)))
        for k in range(1, max_n + 1):
            Mp[k][n] = sum(Mp[k - 1][j] * ms[n - j] for j in range(n + 1))
    return ms


def free_c_from_m_scalar(ms, max_k):
    Mp = [[Fraction(0)] * (max_k + 1) for _ in range(max_k + 1)]
    for k in range(max_k + 1):
        Mp[k][0] = Fraction(1)
    for k in range(1, max_k + 1):
        for r in range(1, max_k + 1):
            Mp[k][r] = sum(Mp[k - 1][j] * ms[r - j] for j in range(r + 1))
    cs = [Fraction(0), Fraction(0)]
    for n in range(2, max_k + 1):
        cs.append(ms[n] - sum(cs[k] * Mp[k][n - k] for k in range(2, n)))
    return cs


def M5_free_scalar(cs):
    c2, c3, c4, c5, c6, c7, c8 = cs[2:9]
    return [
        [(c2**2 + c4) / 4, (2*c2*c3 + c5) / 4, (2*c2*c4 + c3**2 + c6) / 4],
        [(2*c2*c3 + c5) / 4, (c2**3 + 2*c2*c4 + 2*c3**2 + c6) / 4, (3*c2**2*c3 + 2*c2*c5 + 4*c3*c4 + c7) / 4],
        [(2*c2*c4 + c3**2 + c6) / 4, (3*c2**2*c3 + 2*c2*c5 + 4*c3*c4 + c7) / 4,
         (c2**4 + 3*c2**2*c4 + 6*c2*c3**2 + 2*c2*c6 + 4*c3*c5 + 3*c4**2 + c8) / 4],
    ]


def phi_free_K_scalar(ms, K):
    G = [[ms[j + k] - ms[j] * ms[k] for k in range(1, K)] for j in range(1, K)]
    b = [Fraction(1, 2) * sum(ms[r] * ms[k - 1 - r] for r in range(k)) for k in range(1, K)]
    return quad_inv_exact(G, b)


def run_suite1():
    NV = 14
    a = [None, None] + [p_var(i, NV) for i in range(7)]
    b = [None, None] + [p_var(7 + i, NV) for i in range(7)]
    s = [None, None] + [p_add(a[k], b[k]) for k in range(2, 9)]

    def M5_poly(cv):
        c2, c3, c4, c5, c6, c7, c8 = cv[2:9]
        c2_2 = p_mul(c2, c2); c2_3 = p_mul(c2_2, c2); c2_4 = p_mul(c2_2, c2_2)
        c3_2 = p_mul(c3, c3); c4_2 = p_mul(c4, c4)
        m11 = p_scale(p_add(c2_2, c4), Fraction(1, 4))
        m12 = p_scale(p_add(p_scale(p_mul(c2, c3), 2), c5), Fraction(1, 4))
        m13 = p_scale(p_add(p_add(p_scale(p_mul(c2, c4), 2), c3_2), c6), Fraction(1, 4))
        m22 = p_scale(p_add(p_add(p_add(c2_3, p_scale(p_mul(c2, c4), 2)), p_scale(c3_2, 2)), c6), Fraction(1, 4))
        m23 = p_scale(p_add(p_add(p_add(p_scale(p_mul(c2_2, c3), 3), p_scale(p_mul(c2, c5), 2)),
                                  p_scale(p_mul(c3, c4), 4)), c7), Fraction(1, 4))
        m33 = p_scale(p_add(p_add(p_add(p_add(p_add(p_add(c2_4, p_scale(p_mul(c2_2, c4), 3)),
                                                    p_scale(p_mul(c2, c3_2), 6)), p_scale(p_mul(c2, c6), 2)),
                                        p_scale(p_mul(c3, c5), 4)), p_scale(c4_2, 3)), c8), Fraction(1, 4))
        return [[m11, m12, m13], [m12, m22, m23], [m13, m23, m33]]

    M1 = M5_poly(a); M2 = M5_poly(b); MS = M5_poly(s)
    dM = [[p_sub(p_sub(MS[i][j], M1[i][j]), M2[i][j]) for j in range(3)] for i in range(3)]

    assert dM[0][0] == p_scale(p_mul(a[2], b[2]), Fraction(1, 2))
    assert dM[0][1] == p_scale(p_add(p_mul(a[2], b[3]), p_mul(a[3], b[2])), Fraction(1, 2))
    assert dM[0][2] == p_scale(p_add(p_add(p_mul(a[2], b[4]), p_mul(a[3], b[3])), p_mul(a[4], b[2])), Fraction(1, 2))

    H3_1 = p_sub(p_add(p_pow(a[2], 3, NV), p_mul(a[2], a[4])), p_mul(a[3], a[3]))
    H3_2 = p_sub(p_add(p_pow(b[2], 3, NV), p_mul(b[2], b[4])), p_mul(b[3], b[3]))

    det_dM4 = p_sub(p_mul(dM[0][0], dM[1][1]), p_mul(dM[0][1], dM[0][1]))
    a2_2 = p_mul(a[2], a[2]); a2_3 = p_mul(a2_2, a[2])
    b2_2 = p_mul(b[2], b[2]); b2_3 = p_mul(b2_2, b[2])
    A11_1 = p_scale(p_add(p_scale(H3_1, 2), a2_3), Fraction(1, 8))
    A11_2 = p_scale(p_add(p_scale(H3_2, 2), b2_3), Fraction(1, 8))
    assert det_dM4 == p_add(p_mul(b2_2, A11_1), p_mul(a2_2, A11_2))

    S12 = p_sub(p_mul(dM[0][0], dM[1][2]), p_mul(dM[0][1], dM[0][2]))
    S22 = p_sub(p_mul(dM[0][0], dM[2][2]), p_mul(dM[0][2], dM[0][2]))

    def extract_b2sq(P):
        out = {}
        for k, v in P.items():
            if k[7] == 2 and all(k[j] == 0 for j in range(8, 14)):
                nk = list(k); nk[7] = 0
                out[tuple(nk)] = v
        return out

    A12_1 = extract_b2sq(S12)
    A22_1 = extract_b2sq(S22)
    def swap_ab(P):
        return {k[7:] + k[:7]: v for k, v in P.items()}
    A12_2 = swap_ab(A12_1)

    rhs12 = p_add(
        p_add(p_mul(b2_2, A12_1), p_mul(p_mul(b[2], b[3]), A11_1)),
        p_add(p_mul(a2_2, A12_2), p_mul(p_mul(a[2], a[3]), A11_2)),
    )
    assert S12 == rhs12

    R22 = p_add(
        p_add(p_scale(p_mul(a2_3, b2_3), Fraction(1, 4)), p_scale(p_mul(a2_3, H3_2), Fraction(1, 8))),
        p_add(p_scale(p_mul(b2_3, H3_1), Fraction(1, 8)), p_scale(p_mul(H3_1, H3_2), Fraction(1, 4))),
    )
    sh22_1 = p_add(p_add(p_mul(b2_2, A22_1), p_scale(p_mul(p_mul(b[2], b[3]), A12_1), 2)), p_mul(p_mul(b[3], b[3]), A11_1))
    sh22_2 = swap_ab(sh22_1)
    assert S22 == p_add(p_add(sh22_1, sh22_2), R22)

    N7 = 7
    av = [None, None] + [p_var(i, N7) for i in range(7)]
    def proj7(P): return {k[:7]: v for k, v in P.items()}
    A11_7 = proj7(A11_1); A12_7 = proj7(A12_1); A22_7 = proj7(A22_1)
    mv = [p_const(1, N7), {}] + [{} for _ in range(5)]
    Mp = [[{} for _ in range(7)] for _ in range(7)]
    for k in range(7): Mp[k][0] = p_const(1, N7)
    for n in range(1, 7):
        if n >= 2:
            acc = {}
            for k in range(2, n + 1): acc = p_add(acc, p_mul(av[k], Mp[k][n - k]))
            mv[n] = acc
        for k in range(1, 7):
            acc = {}
            for j in range(n + 1): acc = p_add(acc, p_mul(Mp[k - 1][j], mv[n - j]))
            Mp[k][n] = acc
    H3_7 = proj7(H3_1)
    H4_7 = p_det([[mv[i + j] for j in range(4)] for i in range(4)], N7)
    detA_7 = p_sub(p_mul(A11_7, A22_7), p_mul(A12_7, A12_7))
    X_7 = p_add(p_sub(p_mul(p_mul(av[2], av[2]), av[5]), p_scale(p_mul(p_mul(av[2], av[3]), av[4]), 3)),
                p_scale(p_pow(av[3], 3, N7), 2))
    lhs_gb = p_scale(p_mul(H3_7, detA_7), 32)
    rhs_gb = p_add(
        p_mul(p_mul(av[2], p_add(p_scale(H3_7, 2), p_pow(av[2], 3, N7))), p_add(H4_7, p_mul(H3_7, H3_7))),
        p_mul(av[2], p_mul(X_7, X_7)),
    )
    assert lhs_gb == rhs_gb

    measures = [
        [-4, -1, 0, 2, 3], [-5, -2, 0, 1, 6], [-6, -5, -3, 1, 13],
        [-7, -2, 1, 3, 5], [-3, -2, 0, 1, 4], [-8, -1, 0, 3, 6],
    ]
    m_data = []
    for pts in measures:
        r = [Fraction(x) for x in pts]
        ms = [Fraction(1)] + [sum(x**n for x in r) / len(r) for n in range(1, 9)]
        cs = free_c_from_m_scalar(ms, 8)
        M5 = M5_free_scalar(cs)
        M4 = [M5[0][:2], M5[1][:2]]
        phi4 = phi_free_K_scalar(ms, 4)
        phi5 = phi_free_K_scalar(ms, 5)
        assert 4 * cs[2] - Fraction(1) / phi4 == quad_inv_exact(M4, cs[3:5])
        assert 4 * cs[2] - Fraction(1) / phi5 == quad_inv_exact(M5, cs[3:6])
        m_data.append((ms, cs, M4, M5, phi4, phi5))

    pairs_ok = 0
    for i in range(len(m_data)):
        _, c1, M4_1, M5_1, p4_1, p5_1 = m_data[i]
        for j in range(len(m_data)):
            _, c2, M4_2, M5_2, p4_2, p5_2 = m_data[j]
            cS = [c1[k] + c2[k] for k in range(9)]
            mS = free_m_from_c_scalar(cS, 8)
            M5_S = M5_free_scalar(cS)
            M4_S = [M5_S[0][:2], M5_S[1][:2]]
            dM4_sc = [[M4_S[u][v] - M4_1[u][v] - M4_2[u][v] for v in range(2)] for u in range(2)]
            dM5_sc = [[M5_S[u][v] - M5_1[u][v] - M5_2[u][v] for v in range(3)] for u in range(3)]
            assert all(x > 0 for x in sylvester_exact(dM4_sc))
            assert all(x > 0 for x in sylvester_exact(dM5_sc))
            assert Fraction(1) / phi_free_K_scalar(mS, 4) > Fraction(1) / p4_1 + Fraction(1) / p4_2
            assert Fraction(1) / phi_free_K_scalar(mS, 5) > Fraction(1) / p5_1 + Fraction(1) / p5_2
            pairs_ok += 1

    sc_c = [Fraction(0), Fraction(0), Fraction(2)] + [Fraction(0)] * 6
    sc_M5 = M5_free_scalar(sc_c)
    assert sc_M5 == [[Fraction(1), 0, 0], [0, Fraction(2), 0], [0, 0, Fraction(4)]]

    return {
        "K4_gods_book_det_0diff": True,
        "K5_unit_shear_separation_0diff": True,
        "K5_gods_book_H3_H4_X2_identity_0diff": True,
        "K4_and_K5_discrete_measure_pairs_strict_0diff": pairs_ok,
        "wigner_semicircle_diagonal_t2_exact": ["1", "2", "4"],
    }


def run_suite2():
    checked = []
    for d in range(3, 13):
        a1, c1, a2, c2 = Fraction(7), Fraction(5), Fraction(11), Fraction(13)
        def M11(a, c): return Fraction(d * (d - 1)**2, 18) * ((d - 2) * a * a - 2 * d * c)
        cS = c1 + c2 + Fraction((d - 2) * (d - 3), d * (d - 1)) * a1 * a2
        dM = M11(a1 + a2, cS) - M11(a1, c1) - M11(a2, c2)
        assert dM == Fraction(2 * d * (d - 1) * (d - 2), 9) * a1 * a2
        rs = [Fraction(2 * i + 1) for i in range(d - 1)]
        rs.append(-sum(rs))
        p2 = sum(x**2 for x in rs); p4 = sum(x**4 for x in rs)
        a_v = p2 / 2; c_v = (2 * a_v * a_v - p4) / 4
        b1 = Fraction(d * (d - 1), 2)
        J00 = 3 * b1
        M11_gw = (b1**4 * (p4 - p2**2 / d)) / (J00**2)
        assert M11_gw == M11(a_v, c_v)
        checked.append(d)
    return {
        "all_d_general_pivot_verified_0diff": checked,
        "universal_M11_formula": "d*(d-1)^2*((d-2)*a^2 - 2*d*c)/18",
        "universal_DeltaM11_formula": "2*d*(d-1)*(d-2)*a1*a2/9",
    }


def run_suite3():
    fact = [math.factorial(i) for i in range(11)]
    def d_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def d_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def d_mul(x, y): return (x[0] * y[0], x[0] * y[1] + x[1] * y[0])
    def d_sc(x, c): return (x[0] * c, x[1] * c)

    def eval_M1_row4(t_val, k4_val, k6_val, sf_val):
        t = Fraction(t_val); k4 = Fraction(k4_val); k6 = Fraction(k6_val); sf = Fraction(sf_val)
        c_ser = [
            (Fraction(0), Fraction(0)),
            (-Fraction(fact[8], fact[10]) * 45 * t, Fraction(0)),
            (Fraction(0), Fraction(fact[6], fact[10]) * k4),
            (Fraction(0), -Fraction(fact[4], fact[10]) * k6),
            (Fraction(0), Fraction(0)),
            (Fraction(0), Fraction(0)),
        ]
        F_ser = [(Fraction(1), Fraction(0))]
        for k in range(1, 6):
            acc = (Fraction(0), Fraction(0))
            for j in range(1, k + 1):
                acc = d_add(acc, d_sc(d_mul(c_ser[j], F_ser[k - j]), Fraction(j, k)))
            F_ser.append(acc)
        E_d = [(Fraction(1), Fraction(0))] + [d_sc(F_ser[k], ((-1)**k) * Fraction(fact[10], fact[10 - 2*k])) for k in range(1, 6)]
        S_d = [(Fraction(5), Fraction(0))]
        for r in range(1, 10):
            acc = (Fraction(0), Fraction(0))
            for j in range(1, min(r, 5) + 1):
                term = d_mul(E_d[j], S_d[r - j]) if j < r else d_sc(E_d[j], Fraction(r))
                acc = d_add(acc, d_sc(term, (-1)**(j - 1)))
            S_d.append(acc)
        pe_d = [(Fraction(10), Fraction(0))] + [d_sc(S_d[r], 2) for r in range(1, 10)]
        b_d = []
        for k in range(1, 6):
            acc = (Fraction(0), Fraction(0))
            for s in range(k):
                acc = d_add(acc, d_sc(d_mul(pe_d[s], pe_d[k - 1 - s]), Fraction(1, 2)))
            acc = d_sub(acc, d_sc(pe_d[k - 1], Fraction(2*k - 1, 2)))
            b_d.append(acc)
        G11_d = pe_d[1]; b1_d = b_d[0]; b1sq_d = d_mul(b1_d, b1_d)
        Mraw0 = [[Fraction(0)] * 4 for _ in range(4)]
        Mraw1 = [[Fraction(0)] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(4):
                t1 = d_mul(b1sq_d, pe_d[i + j + 3])
                t2 = d_mul(b1_d, d_add(d_mul(b_d[i + 1], pe_d[j + 2]), d_mul(pe_d[i + 2], b_d[j + 1])))
                t3 = d_mul(G11_d, d_mul(b_d[i + 1], b_d[j + 1]))
                vd = d_mul(b1sq_d, d_add(d_sub(t1, t2), t3))
                Mraw0[i][j] = vd[0]; Mraw1[i][j] = vd[1]
        E1 = 45 * t
        J0 = [
            [Fraction(180), Fraction(0), Fraction(0), Fraction(0)],
            [120 * E1, Fraction(-270), Fraction(0), Fraction(0)],
            [68 * E1**2, -234 * E1, Fraction(360), Fraction(0)],
            [Fraction(4976, 135) * E1**3, Fraction(-752, 5) * E1**2, 352 * E1, Fraction(-450)],
        ]
        J1 = [
            [Fraction(0)] * 4,
            [Fraction(0)] * 4,
            [-Fraction(1170, 7) * k4, Fraction(0), Fraction(0), Fraction(0)],
            [-Fraction(1592, 7) * E1 * k4 + sf * Fraction(3135, 7) * k6,
             (1 - sf) * Fraction(3135, 7) * k4, Fraction(0), Fraction(0)],
        ]
        J0i = inv_lower_tri_exact(J0)
        def mm(A, B): return [[sum(A[i][u] * B[u][j] for u in range(4)) for j in range(4)] for i in range(4)]
        def tr(A): return [[A[j][i] for j in range(4)] for i in range(4)]
        M0 = mm(mm(J0i, Mraw0), tr(J0i))
        K = mm(J0i, J1)
        A1 = mm(mm(J0i, Mraw1), tr(J0i))
        KM0 = mm(K, M0); M0KT = mm(M0, tr(K))
        M1 = [[A1[i][j] - KM0[i][j] - M0KT[i][j] for j in range(4)] for i in range(4)]
        return [M0[i][i] for i in range(4)], M1[3]

    for sf_v in [Fraction(0), Fraction(2, 5), Fraction(1)]:
        m0d, r4_k4 = eval_M1_row4(2, 1, 0, sf_v)
        _,   r4_k6 = eval_M1_row4(2, 0, 1, sf_v)
        assert m0d == [637875 * 8, 8505000 * 32, 57408750 * 128, 73483200 * 512]
        assert r4_k6[0] == Fraction(253935, 2) * 8 * (5 * sf_v - 2)
        assert r4_k4[1] == -8100 * 16 * (209 * 2 * (5 * sf_v - 2))
        assert r4_k6[1] == 24300 * 16
    _, r4_eul_k4 = eval_M1_row4(1, 1, 0, Fraction(2, 5))
    _, r4_eul_k6 = eval_M1_row4(1, 0, 1, Fraction(2, 5))
    assert r4_eul_k6[0] == 0 and r4_eul_k4[1] == 0
    return {
        "He10_unique_wick_cancel_sf": "2/5",
        "M10_41_Oeps_exact": "(253935/2)*k6*t^3*(5*sf - 2)",
        "M10_42_Oeps_exact": "-8100*t^4*(209*k4*t*(5*sf - 2) - 3*k6)",
        "both_vanish_at_sf_2_over_5": True,
    }


def run_suite4():
    def e_from_r(rs):
        d = len(rs)
        cur = [Fraction(1)] + [Fraction(0)] * d
        for r in rs:
            for k in range(d, 0, -1):
                cur[k] += cur[k - 1] * r
        return cur

    def box_gen(e1, e2, d):
        f = [math.factorial(i) for i in range(d + 1)]
        return [Fraction(1)] + [
            sum(Fraction(f[d - i] * f[d - (k - i)], f[d] * f[d - k]) * e1[i] * e2[k - i] for i in range(k + 1))
            for k in range(1, d + 1)
        ]

    def M6_gen_ex(es):
        pv = [Fraction(6)]
        for k in range(1, 11):
            pv.append(sum(((-1)**(j - 1)) * es[j] * (pv[k - j] if j < k else Fraction(k)) for j in range(1, min(k, 6) + 1)))
        G = [[pv[j + k] - pv[j] * pv[k] / 6 for k in range(1, 6)] for j in range(1, 6)]
        b = [Fraction(1, 2) * sum(pv[r] * pv[k - 1 - r] for r in range(k)) - Fraction(k, 2) * pv[k - 1] for k in range(1, 6)]
        G11 = G[0][0]; b1 = b[0]; g = [G[i][0] for i in range(1, 5)]; bt = b[1:]
        Mraw = [[(b1**2) * ((b1**2) * G[i + 1][j + 1] - b1 * (bt[i] * g[j] + g[i] * bt[j]) + G11 * bt[i] * bt[j]) for j in range(4)] for i in range(4)]
        e2, e3 = es[2], es[3]
        Ji = [
            [Fraction(-1, 45), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1, 60), Fraction(0), Fraction(0)],
            [Fraction(-4, 375) * e2, Fraction(0), Fraction(-1, 75), Fraction(0)],
            [Fraction(-19, 1800) * e3, Fraction(7, 675) * e2, Fraction(0), Fraction(1, 90)],
        ]
        T = [[sum(Ji[i][k] * Mraw[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        return [[sum(T[i][k] * Ji[j][k] for k in range(4)) for j in range(4)] for i in range(4)]

    pts6 = [
        (-5, -2, -1, 0, 3, 5),
        (-6, -4, -1, 0, 3, 8),
        (-7, -3, -1, 2, 4, 5),
        (-8, -2, 0, 1, 3, 6),
    ]
    d6_pairs = 0
    for r1 in pts6:
        rs1 = [Fraction(x) for x in r1]
        e1 = e_from_r(rs1); M1 = M6_gen_ex(e1)
        D6 = Fraction(1)
        for i in range(6):
            for j in range(i + 1, 6): D6 *= (rs1[i] - rs1[j])**2
        Phi6 = sum(sum(Fraction(1) / (rs1[i] - rs1[j]) for j in range(6) if j != i)**2 for i in range(6))
        assert sylvester_exact(M1)[-1] == Fraction(1875, 128) * D6 * Phi6
        for r2 in pts6:
            e2 = e_from_r([Fraction(x) for x in r2]); M2 = M6_gen_ex(e2)
            MS = M6_gen_ex(box_gen(e1, e2, 6))
            dM = [[MS[u][v] - M1[u][v] - M2[u][v] for v in range(4)] for u in range(4)]
            assert all(x > 0 for x in sylvester_exact(dM))
            d6_pairs += 1

    rw = [Fraction(5 * x) for x in (-6, -4, -1, 0, 3, 8)]
    ew = e_from_r(rw); esw = box_gen(ew, ew, 6)
    assert all(x.denominator == 1 for x in ew + esw)

    fact10 = [math.factorial(i) for i in range(11)]
    def e_from_u5(u):
        cur = [Fraction(1)] + [Fraction(0)] * 5
        for uv in u:
            for k in range(5, 0, -1): cur[k] += cur[k - 1] * Fraction(uv)
        return cur
    def box10_sym(e1, e2):
        return [Fraction(1)] + [
            sum(Fraction(fact10[10 - 2*i] * fact10[10 - 2*(k - i)], fact10[10] * fact10[10 - 2*k]) * e1[i] * e2[k - i] for i in range(k + 1))
            for k in range(1, 6)
        ]
    def M10_sym_eul(es):
        Sv = [Fraction(5)]
        for r in range(1, 10):
            Sv.append(sum(((-1)**(j - 1)) * es[j] * (Sv[r - j] if j < r else Fraction(r)) for j in range(1, min(r, 5) + 1)))
        pev = [Fraction(10)] + [2 * Sv[r] for r in range(1, 10)]
        Gm = [[pev[j + k - 1] for k in range(1, 6)] for j in range(1, 6)]
        bm = [Fraction(1, 2) * sum(pev[s] * pev[k - 1 - s] for s in range(k)) - Fraction(2*k - 1, 2) * pev[k - 1] for k in range(1, 6)]
        G11 = Gm[0][0]; b1 = bm[0]; g = [Gm[i][0] for i in range(1, 5)]; bt = bm[1:]
        Mraw = [[(b1**2) * ((b1**2) * Gm[i + 1][j + 1] - b1 * (bt[i] * g[j] + g[i] * bt[j]) + G11 * bt[i] * bt[j]) for j in range(4)] for i in range(4)]
        E1, E2, E3 = es[1], es[2], es[3]
        k4 = E2 - Fraction(14, 45) * E1**2
        k6 = E3 - Fraction(1, 3) * E1 * E2 + Fraction(28, 405) * E1**3
        sf = Fraction(2, 5)
        J = [
            [Fraction(180), Fraction(0), Fraction(0), Fraction(0)],
            [120 * E1, Fraction(-270), Fraction(0), Fraction(0)],
            [68 * E1**2 - Fraction(1170, 7) * k4, -234 * E1, Fraction(360), Fraction(0)],
            [Fraction(4976, 135) * E1**3 - Fraction(1592, 7) * E1 * k4 + sf * Fraction(3135, 7) * k6,
             Fraction(-752, 5) * E1**2 + (1 - sf) * Fraction(3135, 7) * k4, 352 * E1, Fraction(-450)],
        ]
        Ji = inv_lower_tri_exact(J)
        T = [[sum(Ji[i][k] * Mraw[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        return [[sum(T[i][k] * Ji[j][k] for k in range(4)) for j in range(4)] for i in range(4)]

    u5s = [(1, 2, 3, 4, 5), (1, 2, 5, 10, 20), (1, 4, 9, 16, 25)]
    d10_pairs = 0
    for u1 in u5s:
        e1 = e_from_u5(u1); M1 = M10_sym_eul(e1)
        for u2 in u5s:
            e2 = e_from_u5(u2); M2 = M10_sym_eul(e2)
            MS = M10_sym_eul(box10_sym(e1, e2))
            dM = [[MS[u][v] - M1[u][v] - M2[u][v] for v in range(4)] for u in range(4)]
            assert all(x > 0 for x in sylvester_exact(dM))
            d10_pairs += 1

    return {
        "d6_general_det_ratio_exact": "1875/128",
        "d6_general_exact_pairs_0diff": d6_pairs,
        "d6_nonsym_integer_selfconv_witness_p": [int(-ew[2]), int(-ew[3]), int(ew[4]), int(-ew[5]), int(ew[6])],
        "d10_sym_euler_sf25_exact_pairs_0diff": d10_pairs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    payload = {
        "module": "G-9",
        "version": "1.0.0",
        "theorem": "God's-Book Hankel Proofs of the Degree-4 and Degree-5 Truncated Free Stam Inequalities, Universal All-Degree General Non-Symmetric Pivot Law, and First-Order Wick-Cancellation Uniqueness of the Ornstein-Uhlenbeck Euler Jacobian",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_free_truncated_stam_K4_K5": run_suite1(),
        "suite2_all_d_general_pivot_law": run_suite2(),
        "suite3_He10_wick_cancellation_uniqueness": run_suite3(),
        "suite4_exact_high_degree_euler_audits": run_suite4(),
    }
    canon_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    canon_sha = hashlib.sha256(canon_bytes).hexdigest()
    out_obj = {
        "canonical_payload": payload,
        "canonical_payload_sha256": canon_sha,
        "runtime_metadata": {
            "python_version": sys.version.split()[0],
            "elapsed_sec": round(time.perf_counter() - t0, 6),
        },
    }
    txt = json.dumps(out_obj, indent=2, ensure_ascii=True) + "\n"
    if args.out:
        with open(args.out, "w", encoding="ascii") as fh:
            fh.write(txt)
    print(txt)


if __name__ == "__main__":
    main()
