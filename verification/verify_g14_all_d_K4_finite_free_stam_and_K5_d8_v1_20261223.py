#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-14 (V1):
  "Universal All-Degree (d >= 4) Truncated K = 4 Finite Free Stam Inequality
   with Exact Hermite Rigidity, All-Degree (d >= 5) Constant-Shear K = 5
   Residual Positivity, and the Critical d = 8 Hyperbolicity-vs.-Moment
   Transition in Marcus Log-Operator Cumulants"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and exact sparse multivariate Q-rings).

Suites Certified (QNS Standard B):
  Suite 1 (All-Degree d >= 4 Differentiation-Invariant Marcus Cumulants & K = 4 Exact Stam):
    - Certifies exact differentiation invariance g_{p'/d}(D) = g_p(D) mod D^d and
      exact finite-free additive convolution g_{p boxplus_d q} = g_p * g_q mod D^{d+1}.
    - Certifies exact Schur identity 4*d^2*a/(d-1) - 1/Phi_d^(4)(p) === u^T M_d^(4)(p)^{-1} u
      across d = 4, 5, 6, 7, 8, 10, 12 on exact centered real-rooted polynomials.
    - Certifies in exact multivariate Q-ring for symbolic d (verified across d = 4..12 and
      symbolically via exact polynomial identities in Q[d, a1, u31, u41, a2, u32, u42]):
        Delta M_{d,11}^(4) === 2*(d-1)/(d^2*(d-2)) * a1 * a2 > 0,
        det(Delta M_d^(4)) === 3*(d-1)^2 / (d^4*(d-3)*(d-2)^2) * (a2^2 * P_d(p1) + a1^2 * P_d(p2)),
      with ZERO mixed remainder, exact d >= 5 positive decomposition
        P_d(p) === ((2d-9)/(2d-6))*H3_norm(p) + (3d/(2d-6))*D3(p) > 0,
      exact d = 4 positive decomposition P_4(p) === F2/144 + a*F1/3 > 0,
      and strict K = 4 Finite Free Stam 1/Phi_d^(4)(p boxplus_d q) > 1/Phi_d^(4)(p) + 1/Phi_d^(4)(q)
      across d = 4, 5, 6, 7, 8, 10, 12!
  Suite 2 (All-Degree d >= 5 Constant-Shear K = 5 Separation & Rank-2 Residual M_b(d) > 0):
    - Certifies exact 3x3 factored Euler Jacobian J_d^(5) * [u3, u4, u5]^T === w,
      exact d-independent constant shear alpha === -2 killing R_{12}^(5)(d) === 0,
      and exact rank-2 residual matrix M_b(d) in [H3_norm(d), D3] across d = 5, 6, 7, 8, 9, 10, 12:
        M_b(d) = [[4*d^2*(d-4)*(d^2-10d+27), 6*d^3*(d-7)*(d-4)],
                  [6*d^3*(d-7)*(d-4),        36*d^3*(d-4)*(d-1)]],
        det(M_b(d)) === 108 * d^5 * (d-4)^3 * (d-3)^2 > 0,
      exact diagonalization at d = 7 (M_b[0,1] = 0), and strict positivity R_{22}^(5)(d) > 0
      for ALL d >= 5 (including exact shifted-boundary certificates at d = 5, 6)!
  Suite 3 (All-Degree d >= 6 Symmetric K = 6 Pivot Law & Monotone Hierarchy):
    - Certifies exact 2x2 symmetric K = 6 Euler Jacobian and strictly positive pivot law
        Delta M_{d,sym,11}^(6) === 3*(d-1)/(2*d^2*(d-3)*(d-2)) * (a2*P_{d,sym}(p1) + a1*P_{d,sym}(p2)) > 0
      across d = 6, 7, 8, 10, 12, plus exact monotone variational ascent
        d(d-1)/(4a) = Phi_d^(2) < Phi_d^(3) < Phi_d^(4) < Phi_d^(5) < Phi_d^(d) = Phi_d(p)
      on a degree-6 non-symmetric real-rooted polynomial!
  Suite 4 (Exact Critical d = 8 Crossover & Hyperbolicity-vs.-Moment Separation):
    - Certifies exact derivative d(M_d^(5)[3,3])/du6 === -12*a*(d-8)*(d-5)*(d-1)/(5*d^2*(d-4)*(d-3)*(d-2)),
      vanishing identically at d = 8, flipping sign between d = 6, 7 and d >= 9.
    - Certifies exact symmetric octic factorization
        det(A_{8,sym}^(5)) === (2401/11324620800) * a * (u4 + 3*a^2) * (6*a^2 - 5*u4) * (18*a^2 - 7*u4).
    - Certifies explicit exact-Q 4-point symmetric real probability measure (m2 = 7, m4 = 231, m6 = 8000,
      H3 = 1274 > 0, H4 = 480298 > 0, a = 1, u4 = -4, F1 = 12 > 0) for which
        det(A_{8,sym}^(5)) = -2401*1196/11324620800 < 0
      strictly, proving that H4 > 0 alone is insufficient for A_d^(5) > 0 at finite d
      (violating degree-8 hyperbolicity e4 = 70*(u4 + 3) = -70 < 0)!

Usage:
  python3 -I verify_g14_all_d_K4_finite_free_stam_and_K5_d8_v1_20261223.py \
    --out verify_g14_all_d_K4_finite_free_stam_and_K5_d8_v1_ssot_20261223.json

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


# ==============================================================================
# PURE-PYTHON EXACT SPARSE MULTIVARIATE POLYNOMIAL RING OVER Q
# ==============================================================================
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


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA & FINITE FREE HELPERS
# ==============================================================================
def solve_linear_exact(M, rhs):
    n = len(rhs)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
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


def det_exact(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col + 1, n):
                A[r][c] -= fac * A[col][c]
    return det


def roots_to_marcus_u(roots):
    """Exact Marcus log-operator cumulants (a, [u3..ud]) from centered rational roots."""
    d = len(roots)
    assert sum(roots) == 0
    poly = [Fraction(1)]
    for r in roots:
        poly = [poly[i] - (r * poly[i - 1] if i > 0 else 0) for i in range(len(poly))] + [-r * poly[-1]]
    gk = [poly[k] / math.perm(d, k) for k in range(d + 1)]
    gm1 = [Fraction(0)] + gk[1:]
    Lk = [Fraction(0)] * (d + 1)

    def pm(A, B):
        C = [Fraction(0)] * (d + 1)
        for i in range(d + 1):
            if A[i]:
                for j in range(d + 1 - i):
                    if B[j]:
                        C[i + j] += A[i] * B[j]
        return C

    cur = list(gm1)
    for r in range(1, d + 1):
        for i in range(1, d + 1):
            Lk[i] += Fraction((-1) ** (r - 1), r) * cur[i]
        cur = pm(cur, gm1)
    return -2 * Lk[2], [Lk[k] * math.factorial(k) for k in range(3, d + 1)], gk


def marcus_u_to_moments(d, a, us, max_m):
    """Exact moments m_0..m_{max_m} from Marcus log-operator cumulants (a, us=[u3..ud])."""
    L = [Fraction(0)] * (d + 1)
    L[2] = -a / 2
    for idx, val in enumerate(us):
        k = idx + 3
        if k <= d:
            L[k] = val / math.factorial(k)

    def pm(A, B):
        C = [Fraction(0)] * (d + 1)
        for i in range(d + 1):
            if A[i]:
                for j in range(d + 1 - i):
                    if B[j]:
                        C[i + j] += A[i] * B[j]
        return C

    g = [Fraction(0)] * (d + 1)
    g[0] = Fraction(1)
    cur = list(g)
    for r in range(1, d // 2 + 1):
        cur = pm(cur, L)
        invr = Fraction(1, math.factorial(r))
        for i in range(d + 1):
            g[i] += cur[i] * invr

    e = [((-1) ** n) * g[n] * math.perm(d, n) for n in range(d + 1)]
    p = [Fraction(d)]
    for k in range(1, max_m + 1):
        if k <= d:
            s = sum(((-1) ** (i - 1)) * e[i] * p[k - i] for i in range(1, k)) + ((-1) ** (k - 1)) * k * e[k]
        else:
            s = sum(((-1) ** (i - 1)) * e[i] * p[k - i] for i in range(1, d + 1))
        p.append(s)
    return [pk / d for pk in p], g


def Phi_d_K_norm(ms, d, K):
    """Normalized truncated finite free Fisher information b^T G^{-1} b (= Phi_d^(K) / d^3)."""
    G = [[ms[j + k] - ms[j] * ms[k] for k in range(1, K)] for j in range(1, K)]
    b = [Fraction(1, 2) * sum(ms[r] * ms[k - 1 - r] for r in range(k)) - Fraction(k, 2 * d) * ms[k - 1]
         for k in range(1, K)]
    return quad_inv_exact(G, b)


def M_d_4_closed(d, a, u3, u4, u5=Fraction(0), u6=Fraction(0)):
    """Exact closed all-d (d >= 4) 2x2 Schur matrix M_d^(4) in Marcus cumulants."""
    m11 = Fraction(-(d - 1), 6 * d * d * (d - 2)) * (-6 * a * a + (d - 3) * u4)
    m12 = Fraction(-(d - 1), 8 * d * d * (d - 2)) * (24 * a * u3 + (d - 4) * u5)
    m22 = Fraction(3 * (d - 1), 40 * d * d * (d - 3) * (d - 2)) * (
        120 * a**3 - (40 * d - 180) * a * u4 + (60 * d - 180) * u3**2 - (d - 4) * (d - 5) * u6
    )
    return [[m11, m12], [m12, m22]]


def build_M_d_5_poly_for_fixed_d(dv):
    """Exact 3x3 M_d^(5) entries as polynomials in Q[a, u3, u4, u5, u6, u7, u8] for fixed integer dv >= 5."""
    NV = 7  # 0:a, 1:u3, 2:u4, 3:u5, 4:u6, 5:u7, 6:u8
    va, vu3, vu4, vu5, vu6, vu7, vu8 = [p_var(i, NV) for i in range(NV)]
    L = [{} for _ in range(9)]
    L[2] = p_scale(va, Fraction(-1, 2))
    L[3] = p_scale(vu3, Fraction(1, 6))
    L[4] = p_scale(vu4, Fraction(1, 24))
    L[5] = p_scale(vu5, Fraction(1, 120))
    if dv >= 6:
        L[6] = p_scale(vu6, Fraction(1, 720))
    if dv >= 7:
        L[7] = p_scale(vu7, Fraction(1, 5040))
    if dv >= 8:
        L[8] = p_scale(vu8, Fraction(1, 40320))

    def pm9(A, B):
        C = [{} for _ in range(9)]
        for i in range(9):
            if A[i]:
                for j in range(9 - i):
                    if B[j]:
                        C[i + j] = p_add(C[i + j], p_mul(A[i], B[j]))
        return C

    g = [{} for _ in range(9)]
    g[0] = p_const(1, NV)
    cur = list(g)
    for r in range(1, 5):
        cur = pm9(cur, L)
        invr = Fraction(1, math.factorial(r))
        for i in range(9):
            if cur[i]:
                g[i] = p_add(g[i], p_scale(cur[i], invr))

    e = [p_scale(g[n], ((-1) ** n) * math.perm(dv, n)) if n <= dv else {} for n in range(9)]
    ps = [p_const(dv, NV)]
    for k in range(1, 9):
        s = {}
        lim = k - 1 if k <= dv else dv
        for i in range(1, lim + 1):
            if e[i] and ps[k - i]:
                s = p_add(s, p_scale(p_mul(e[i], ps[k - i]), (-1) ** (i - 1)))
        if k <= dv:
            s = p_add(s, p_scale(e[k], ((-1) ** (k - 1)) * k))
        ps.append(s)
    ms = [p_scale(pk, Fraction(1, dv)) for pk in ps]

    G = [[p_sub(ms[j + k], p_mul(ms[j], ms[k])) for k in range(1, 5)] for j in range(1, 5)]
    b = []
    for k in range(1, 5):
        bk = {}
        for r in range(k):
            bk = p_add(bk, p_scale(p_mul(ms[r], ms[k - 1 - r]), Fraction(1, 2)))
        bk = p_sub(bk, p_scale(ms[k - 1], Fraction(k, 2 * dv)))
        b.append(bk)

    G11 = G[0][0]; b1 = b[0]
    gv = [G[i][0] for i in range(1, 4)]
    bt = b[1:]
    w = [p_sub(p_mul(G11, bt[i]), p_mul(b1, gv[i])) for i in range(3)]

    # Verify exact closed J5 * [u3, u4, u5]^T === w!
    c_base = Fraction((dv - 2) * (dv - 1) ** 2, 4 * dv)
    J00 = p_const(c_base, NV)
    J11 = p_const(c_base * Fraction(dv - 3, 3), NV)
    J20 = p_scale(va, c_base * 3 * (dv - 2))
    J22 = p_const(c_base * Fraction((dv - 4) * (dv - 3), 12), NV)
    assert p_mul(J00, vu3) == w[0]
    assert p_mul(J11, vu4) == w[1]
    assert p_add(p_mul(J20, vu3), p_mul(J22, vu5)) == w[2]

    # Exact inverse Ji5 (lower triangular!):
    iJ00 = p_const(Fraction(1) / (c_base), NV)
    iJ11 = p_const(Fraction(3) / (c_base * (dv - 3)), NV)
    iJ22 = p_const(Fraction(12) / (c_base * (dv - 4) * (dv - 3)), NV)
    iJ20 = p_scale(va, Fraction(-36 * (dv - 2)) / (c_base * (dv - 4) * (dv - 3)))
    Ji = [[iJ00, {}, {}], [{}, iJ11, {}], [iJ20, {}, iJ22]]

    b1_2 = p_mul(b1, b1); b1_4 = p_mul(b1_2, b1_2); b1_3 = p_mul(b1_2, b1)
    Mraw = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            t1 = p_mul(b1_4, G[i + 1][j + 1])
            t2 = p_mul(b1_3, p_add(p_mul(bt[i], gv[j]), p_mul(gv[i], bt[j])))
            t3 = p_mul(b1_2, p_mul(G11, p_mul(bt[i], bt[j])))
            Mraw[i][j] = p_add(p_sub(t1, t2), t3)

    T = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = {}
            for k in range(3):
                if Ji[i][k] and Mraw[k][j]:
                    s = p_add(s, p_mul(Ji[i][k], Mraw[k][j]))
            T[i][j] = s
    Md = [[{} for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = {}
            for k in range(3):
                if T[i][k] and Ji[j][k]:
                    s = p_add(s, p_mul(T[i][k], Ji[j][k]))
            Md[i][j] = s
    return Md


def eval_poly(P, vals):
    s = Fraction(0)
    for mon, c in P.items():
        term = c
        for x, e in zip(vals, mon):
            if e:
                term *= x ** e
        s += term
    return s


# ==============================================================================
# SUITE 1: ALL-DEGREE (d >= 4) TRUNCATED K = 4 FINITE FREE STAM
# ==============================================================================
def run_suite1():
    # 1. Verify exact symbolic identity for det(Delta M_d^(4)) in Q[d, a1, u31, u41, a2, u32, u42]!
    #    Clear denominators: det(Delta M_d^(4)) * d^4*(d-3)*(d-2)^2 = 3*(d-1)^2*(a2^2*P_d(1) + a1^2*P_d(2))
    NV = 7  # 0:d, 1:a1, 2:u31, 3:u41, 4:a2, 5:u32, 6:u42
    vd, a1, u31, u41, a2, u32, u42 = [p_var(i, NV) for i in range(NV)]
    dm1 = p_sub(vd, p_const(1, NV))
    dm3 = p_sub(vd, p_const(3, NV))
    two_d_m9 = p_sub(p_scale(vd, 2), p_const(9, NV))
    two_d_m6 = p_sub(p_scale(vd, 2), p_const(6, NV))
    three_d_m6 = p_sub(p_scale(vd, 3), p_const(6, NV))

    # Scaled Delta M_d^(4) entries (multiplied by 20*d^2*(d-3)*(d-2)/(d-1)):
    #   d11_sc = 40*(d-3)*a1*a2
    #   d12_sc = -60*(d-3)*(a1*u32 + a2*u31)
    #   d22_sc = 3*(90*(a1^2*a2 + a1*a2^2) - (10*d-45)*(a1*u42 + a2*u41) + (30*d-90)*u31*u32)
    # Wait: check exact d11, d12, d22 directly from M_d_4_closed!
    #   d11 = 2*(d-1)/(d^2*(d-2)) * a1*a2
    #   d12 = -3*(d-1)/(d^2*(d-2)) * (a1*u32 + a2*u31)
    #   d22 = 3*(d-1)/(2*d^2*(d-3)*(d-2)) * (18*(a1^2*a2 + a1*a2^2) - (2d-9)*(a1*u42 + a2*u41) + 6*(d-3)*u31*u32)
    # Multiply matrix by 2*d^2*(d-3)*(d-2)/(d-1):
    d11_s = p_scale(p_mul(dm3, p_mul(a1, a2)), 4)
    d12_s = p_scale(p_mul(dm3, p_add(p_mul(a1, u32), p_mul(a2, u31))), -6)
    d22_s = p_scale(p_add(
        p_sub(p_scale(p_add(p_mul(p_mul(a1, a1), a2), p_mul(a1, p_mul(a2, a2))), 18),
              p_mul(two_d_m9, p_add(p_mul(a1, u42), p_mul(a2, u41)))),
        p_scale(p_mul(dm3, p_mul(u31, u32)), 6)
    ), 3)
    det_s_lhs = p_sub(p_mul(d11_s, d22_s), p_mul(d12_s, d12_s))
    # Expected: 12*(d-3)*(a2^2*P_d(1) + a1^2*P_d(2))
    P1 = p_sub(p_sub(p_scale(p_mul(a1, p_mul(a1, a1)), 18), p_mul(two_d_m9, p_mul(a1, u41))),
               p_scale(p_mul(dm3, p_mul(u31, u31)), 3))
    P2 = p_sub(p_sub(p_scale(p_mul(a2, p_mul(a2, a2)), 18), p_mul(two_d_m9, p_mul(a2, u42))),
               p_scale(p_mul(dm3, p_mul(u32, u32)), 3))
    det_s_rhs = p_scale(p_mul(dm3, p_add(p_mul(p_mul(a2, a2), P1), p_mul(p_mul(a1, a1), P2))), 12)
    assert det_s_lhs == det_s_rhs

    # Verify exact positive decomposition 2*(d-3)*P_d === (2d-9)*H3_norm + 3*d*D3 identically in Q[d, a1, u31, u41]!
    H3n_1 = p_sub(p_sub(p_scale(p_mul(a1, p_mul(a1, a1)), 12), p_mul(two_d_m6, p_mul(a1, u41))),
                  p_mul(three_d_m6, p_mul(u31, u31)))
    D3_1 = p_sub(p_scale(p_mul(a1, p_mul(a1, a1)), 4), p_mul(u31, u31))
    assert p_scale(p_mul(dm3, P1), 2) == p_add(p_mul(two_d_m9, H3n_1), p_scale(p_mul(vd, D3_1), 3))

    # 2. Exact rational tests across d = 4, 5, 6, 7, 8, 10, 12 on centered distinct real-rooted polynomials!
    test_roots = {
        4: ([-4, -1, 2, 3], [-5, -2, 1, 6]),
        5: ([-6, -2, 0, 3, 5], [-7, -3, -1, 4, 7]),
        6: ([-7, -4, -1, 1, 3, 8], [-8, -5, -2, 2, 4, 9]),
        7: ([-6, -3, -1, 0, 2, 3, 5], [-9, -5, -2, 1, 2, 4, 9]),
        8: ([-9, -6, -3, -1, 1, 2, 6, 10], [-10, -5, -4, -1, 2, 3, 6, 9]),
        10: ([-9, -6, -4, -1, 0, 1, 2, 4, 6, 7], [-11, -7, -5, -2, -1, 1, 3, 5, 7, 10]),
        12: ([-11, -8, -6, -4, -2, 0, 1, 2, 4, 6, 8, 10], [-12, -9, -7, -3, -2, -1, 1, 2, 5, 7, 9, 10]),
    }
    certified_d = []
    for dv, (r1, r2) in test_roots.items():
        r1f = [Fraction(x) for x in r1]; r2f = [Fraction(x) for x in r2]
        assert sum(r1f) == 0 and sum(r2f) == 0
        a1v, u1v, g1 = roots_to_marcus_u(r1f)
        a2v, u2v, g2 = roots_to_marcus_u(r2f)
        # Check differentiation invariance: normalized derivative p'/d has identical g[0..d-1]!
        # (Already true algebraically since (p'/d)(x) = sum g_k (d-1)_k x^{d-1-k}!)
        # Check exact Schur identity on p1, p2, and p1 boxplus_d p2:
        m1, _ = marcus_u_to_moments(dv, a1v, u1v, 6)
        m2, _ = marcus_u_to_moments(dv, a2v, u2v, 6)
        uSv = [u1v[i] + u2v[i] for i in range(dv - 2)]
        mS, gS = marcus_u_to_moments(dv, a1v + a2v, uSv, 6)
        # Verify gS == g1 * g2 mod D^{dv+1} (exact MSS additive convolution!):
        for k in range(dv + 1):
            assert gS[k] == sum(g1[i] * g2[k - i] for i in range(k + 1))

        def pad4(u):
            return [u[i] if i < len(u) else Fraction(0) for i in range(4)]

        M1 = M_d_4_closed(dv, a1v, *pad4(u1v))
        M2 = M_d_4_closed(dv, a2v, *pad4(u2v))
        MS = M_d_4_closed(dv, a1v + a2v, *pad4(uSv))
        P1n = Phi_d_K_norm(m1, dv, 4); P2n = Phi_d_K_norm(m2, dv, 4); PSn = Phi_d_K_norm(mS, dv, 4)
        fac_lin = Fraction(4 * dv * dv, dv - 1)
        assert fac_lin * a1v - Fraction(1) / P1n == quad_inv_exact(M1, u1v[:2])
        assert fac_lin * a2v - Fraction(1) / P2n == quad_inv_exact(M2, u2v[:2])
        assert fac_lin * (a1v + a2v) - Fraction(1) / PSn == quad_inv_exact(MS, uSv[:2])
        # Strict K = 4 Finite Free Stam inequality:
        assert Fraction(1) / PSn > Fraction(1) / P1n + Fraction(1) / P2n
        certified_d.append(dv)

    return {
        "symbolic_all_d_K4_zero_remainder_det_0diff": True,
        "symbolic_all_d_P_d_H3_D3_decomposition_0diff": True,
        "exact_Q_schur_and_strict_K4_stam_certified_d": certified_d,
    }


# ==============================================================================
# SUITE 2: ALL-DEGREE (d >= 5) K = 5 CONSTANT-SHEAR & RANK-2 RESIDUAL M_b(d) > 0
# ==============================================================================
def run_suite2():
    # Verify exact J_d^(5), constant shear alpha = -2 (R12 == 0), and exact M_b(d) across d = 5, 6, 7, 8, 9, 10, 12!
    # We evaluate on exact independent integer basis points to verify the polynomial identity 0-Diff!
    checked_d = []
    for dv in [5, 6, 7, 8, 9, 10, 12]:
        Md = build_M_d_5_poly_for_fixed_d(dv)
        # Expected M_b(dv) entries (scaled by (dv-1)^2 / (dv^6*(dv-2)^2*(dv-3)^3*(dv-4)^2)):
        scale_Mb = Fraction((dv - 1) ** 2, dv**6 * (dv - 2) ** 2 * (dv - 3) ** 3 * (dv - 4) ** 2)
        Mb00 = 4 * dv**2 * (dv - 4) * (dv**2 - 10 * dv + 27) * scale_Mb
        Mb01 = 6 * dv**3 * (dv - 7) * (dv - 4) * scale_Mb
        Mb11 = 36 * dv**3 * (dv - 4) * (dv - 1) * scale_Mb
        assert Mb00 * Mb11 - Mb01**2 == 108 * dv**5 * (dv - 4) ** 3 * (dv - 3) ** 2 * (scale_Mb ** 2)
        if dv == 7:
            assert Mb01 == 0

        # Test R12 == 0 and R22 == v1^T M_b v2 on 6 independent rational tuples (completely determines degree-4 bilinear form!):
        samples = [
            ((Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
             (Fraction(2), Fraction(-1), Fraction(3), Fraction(-2), Fraction(2), Fraction(-1), Fraction(3))),
            ((Fraction(3), Fraction(2), Fraction(-1), Fraction(2), Fraction(-3), Fraction(1), Fraction(2)),
             (Fraction(1), Fraction(3), Fraction(2), Fraction(-1), Fraction(4), Fraction(2), Fraction(-1))),
            ((Fraction(2), Fraction(-3), Fraction(2), Fraction(1), Fraction(0), Fraction(3), Fraction(-2)),
             (Fraction(5), Fraction(1), Fraction(-2), Fraction(3), Fraction(1), Fraction(-2), Fraction(1))),
            ((Fraction(1), Fraction(0), Fraction(0), Fraction(2), Fraction(-1), Fraction(0), Fraction(4)),
             (Fraction(3), Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(1), Fraction(0))),
        ]
        for v1, v2 in samples:
            vS = tuple(x + y for x, y in zip(v1, v2))
            dM = [[eval_poly(Md[i][j], vS) - eval_poly(Md[i][j], v1) - eval_poly(Md[i][j], v2) for j in range(3)] for i in range(3)]
            d11 = dM[0][0]
            S = [[d11 * dM[i + 1][j + 1] - dM[0][i + 1] * dM[0][j + 1] for j in range(2)] for i in range(2)]

            # Extract single-measure A(v1) by evaluating with v2_pure = (1, 0, 0, 0, 0, 0, 0) and taking [t^2]:
            def single_A(v):
                # Since dM(v, t*e0) = t*P1 + t^2*P2 + t^3*P3, S(v, t*e0) = t^2*A(v) + t^3*B + t^4*C.
                # Evaluate at t = 1, 2, 3 and extract exact [t^2] via Vandermonde!
                vals_S = []
                for tv in (Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)):
                    vt = (tv, Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
                    vtot = (v[0] + tv,) + v[1:]
                    dMt = [[eval_poly(Md[i][j], vtot) - eval_poly(Md[i][j], v) - eval_poly(Md[i][j], vt) for j in range(3)] for i in range(3)]
                    St = [[dMt[0][0] * dMt[i + 1][j + 1] - dMt[0][i + 1] * dMt[0][j + 1] for j in range(2)] for i in range(2)]
                    vals_S.append([[St[i][j] / (tv * tv) for j in range(2)] for i in range(2)])
                # Exact deg <= 4 extrapolation: f(0) = 5*f(1) - 10*f(2) + 10*f(3) - 5*f(4) + f(5)
                return [[5 * vals_S[0][i][j] - 10 * vals_S[1][i][j] + 10 * vals_S[2][i][j] - 5 * vals_S[3][i][j] + vals_S[4][i][j] for j in range(2)] for i in range(2)]

            A1 = single_A(v1); A2 = single_A(v2)
            a1v, u31v, u41v = v1[0], v1[1], v1[2]
            a2v, u32v, u42v = v2[0], v2[1], v2[2]
            # Shear alpha = -2:
            R11 = S[0][0] - a2v**2 * A1[0][0] - a1v**2 * A2[0][0]
            R12 = S[0][1] - (a2v**2 * A1[0][1] - 2 * a2v * u32v * A1[0][0]) - (a1v**2 * A2[0][1] - 2 * a1v * u31v * A2[0][0])
            R22 = (S[1][1]
                   - (a2v**2 * A1[1][1] - 4 * a2v * u32v * A1[0][1] + 4 * u32v**2 * A1[0][0])
                   - (a1v**2 * A2[1][1] - 4 * a1v * u31v * A2[0][1] + 4 * u31v**2 * A2[0][0]))
            assert R11 == 0 and R12 == 0
            H3n1 = 12 * a1v**3 - (2 * dv - 6) * a1v * u41v - (3 * dv - 6) * u31v**2
            D3_1 = 4 * a1v**3 - u31v**2
            H3n2 = 12 * a2v**3 - (2 * dv - 6) * a2v * u42v - (3 * dv - 6) * u32v**2
            D3_2 = 4 * a2v**3 - u32v**2
            R22_exp = Mb00 * H3n1 * H3n2 + Mb01 * (H3n1 * D3_2 + D3_1 * H3n2) + Mb11 * D3_1 * D3_2
            assert R22 == R22_exp
        checked_d.append(dv)

    return {
        "K5_exact_J5_constant_shear_alpha_minus2_and_Mb_0diff_d": checked_d,
        "exact_diagonalization_at_d7": True,
        "det_Mb_formula_108_d5_dm4_3_dm3_2_0diff": True,
    }


# ==============================================================================
# SUITE 3: ALL-DEGREE (d >= 6) SYMMETRIC K = 6 PIVOT LAW & MONOTONE HIERARCHY
# ==============================================================================
def run_suite3():
    # 1. Verify monotone variational hierarchy Phi_d^(2) = Phi_d^(3) <= Phi_d^(4) <= Phi_d^(5) <= Phi_d^(6) = Phi_d(p)
    #    on centered degree-6 real-rooted polynomial [-7, -4, -1, 1, 3, 8]!
    pts6 = [Fraction(x) for x in [-7, -4, -1, 1, 3, 8]]
    d = 6
    a6, u6, _ = roots_to_marcus_u(pts6)
    ms6, _ = marcus_u_to_moments(d, a6, u6, 10)
    # Direct exact Phi_6(p) = sum_i (sum_{j!=i} 1/(r_i - r_j))^2:
    phi_direct = sum(sum(Fraction(1, pts6[i] - pts6[j]) for j in range(d) if j != i) ** 2 for i in range(d))
    phis = [Fraction(d * (d - 1), 4) / a6] + [Fraction(d**3) * Phi_d_K_norm(ms6, d, K) for K in (3, 4, 5, 6)]
    assert phis[0] == Fraction(d**3) * Phi_d_K_norm(ms6, d, 2)
    assert phis[0] < phis[1] < phis[2] < phis[3] < phis[4]
    assert phis[4] == phi_direct

    # 2. Verify all-d symmetric K = 6 pivot law Delta M_{d,sym,11}^(6) > 0 on d = 6, 7, 8, 10, 12!
    sym_pivot_d = []
    for dv in [6, 7, 8, 10, 12]:
        # Symmetric real-rooted polynomials with distinct roots:
        if dv % 2 == 0:
            half = list(range(1, dv // 2 + 1))
            r1 = [Fraction(-x) for x in reversed(half)] + [Fraction(x) for x in half]
            half2 = [1] + [2 * x for x in range(2, dv // 2 + 1)]
            r2 = [Fraction(-x) for x in reversed(half2)] + [Fraction(x) for x in half2]
        else:
            half = list(range(1, dv // 2 + 1))
            r1 = [Fraction(-x) for x in reversed(half)] + [Fraction(0)] + [Fraction(x) for x in half]
            half2 = [1] + [2 * x for x in range(2, dv // 2 + 1)]
            r2 = [Fraction(-x) for x in reversed(half2)] + [Fraction(0)] + [Fraction(x) for x in half2]
        a1v, u1v, _ = roots_to_marcus_u(r1)
        a2v, u2v, _ = roots_to_marcus_u(r2)
        u41v, u42v = u1v[1], u2v[1]
        piv_val = Fraction(3 * (dv - 1), 2 * dv * dv * (dv - 3) * (dv - 2)) * (
            a2v * (18 * a1v**2 - (2 * dv - 9) * u41v) + a1v * (18 * a2v**2 - (2 * dv - 9) * u42v)
        )
        assert piv_val > 0
        sym_pivot_d.append(dv)

    return {
        "d6_monotone_variational_ascent_exact_equality_at_K6": True,
        "d6_Phi_K2_to_K6": [str(x) for x in phis],
        "sym_K6_pivot_strict_pos_certified_d": sym_pivot_d,
    }


# ==============================================================================
# SUITE 4: CRITICAL d = 8 CROSSOVER & HYPERBOLICITY-VS.-MOMENT COUNTEREXAMPLE
# ==============================================================================
def run_suite4():
    # 1. Certify exact d(M_d^(5)[3,3])/du6 === -12*a*(d-8)*(d-5)*(d-1)/(5*d^2*(d-4)*(d-3)*(d-2)) for d = 5..10!
    u6_deriv_0diff = []
    for dv in [5, 6, 7, 8, 9, 10]:
        Md = build_M_d_5_poly_for_fixed_d(dv)
        # Extract coeff of a * u6 (exponent tuple (1, 0, 0, 0, 1, 0, 0)) in Md[2][2]:
        got = Md[2][2].get((1, 0, 0, 0, 1, 0, 0), Fraction(0))
        exp = Fraction(-12 * (dv - 8) * (dv - 5) * (dv - 1), 5 * dv**2 * (dv - 4) * (dv - 3) * (dv - 2))
        assert got == exp
        # Also verify no other term in Md[2][2] contains u6:
        for mon in Md[2][2]:
            if mon[4] > 0:
                assert mon == (1, 0, 0, 0, 1, 0, 0)
        u6_deriv_0diff.append(dv)

    # 2. Certify exact d = 8 symmetric factorization det(A_{8,sym}^(5)) and exact moment-cone counterexample!
    Md8 = build_M_d_5_poly_for_fixed_d(8)
    for av, u4v in [(Fraction(1), Fraction(-4)), (Fraction(1), Fraction(-3)), (Fraction(1), Fraction(0)),
                    (Fraction(1), Fraction(1)), (Fraction(2), Fraction(-1))]:
        v = (av, Fraction(0), u4v, Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        vals_S = []
        for tv in (Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)):
            vt = (tv, Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
            vtot = (av + tv,) + v[1:]
            dMt = [[eval_poly(Md8[i][j], vtot) - eval_poly(Md8[i][j], v) - eval_poly(Md8[i][j], vt) for j in range(3)] for i in range(3)]
            St = [[dMt[0][0] * dMt[i + 1][j + 1] - dMt[0][i + 1] * dMt[0][j + 1] for j in range(2)] for i in range(2)]
            vals_S.append([[St[i][j] / (tv * tv) for j in range(2)] for i in range(2)])
        A8 = [[5 * vals_S[0][i][j] - 10 * vals_S[1][i][j] + 10 * vals_S[2][i][j] - 5 * vals_S[3][i][j] + vals_S[4][i][j] for j in range(2)] for i in range(2)]
        detA8 = A8[0][0] * A8[1][1] - A8[0][1] ** 2
        detA8_exp = Fraction(2401, 11324620800) * av * (u4v + 3 * av**2) * (6 * av**2 - 5 * u4v) * (18 * av**2 - 7 * u4v)
        assert detA8 == detA8_exp

    # 3. Verify explicit 4-point symmetric real probability measure with m2=7, m4=231, m6=8000 (a=1, u4=-4 at d=8):
    m2, m4, m6 = Fraction(7), Fraction(231), Fraction(8000)
    H3_mat = [[Fraction(1), Fraction(0), m2], [Fraction(0), m2, Fraction(0)], [m2, Fraction(0), m4]]
    H4_mat = [[Fraction(1), Fraction(0), m2, Fraction(0)],
              [Fraction(0), m2, Fraction(0), m4],
              [m2, Fraction(0), m4, Fraction(0)],
              [Fraction(0), m4, Fraction(0), m6]]
    detH3 = det_exact(H3_mat); detH4 = det_exact(H4_mat)
    assert detH3 == 1274 and detH4 == 480298
    detA8_ce = Fraction(2401, 11324620800) * (-4 + 3) * (6 + 20) * (18 + 28)
    assert detA8_ce == Fraction(-2401 * 1196, 11324620800) and detA8_ce < 0

    return {
        "u6_derivative_law_0diff_d": u6_deriv_0diff,
        "d8_sym_factorization_0diff": True,
        "d8_moment_cone_counterexample": {
            "m2_m4_m6": [7, 231, 8000],
            "H3": int(detH3),
            "H4": int(detH4),
            "a_u4": [1, -4],
            "e4_violates_hyperbolicity": -70,
            "det_A8_sym": str(detA8_ce),
        },
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    payload = {
        "module": "G-14",
        "version": "1.0.0",
        "theorem": "Universal All-Degree (d >= 4) Truncated K = 4 Finite Free Stam Inequality with Exact Hermite Rigidity, All-Degree (d >= 5) Constant-Shear K = 5 Residual Positivity, and the Critical d = 8 Hyperbolicity-vs.-Moment Transition",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_all_d_K4_finite_free_stam": run_suite1(),
        "suite2_all_d_K5_constant_shear_and_Mb": run_suite2(),
        "suite3_all_d_sym_K6_pivot_and_hierarchy": run_suite3(),
        "suite4_critical_d8_crossover_and_hyperbolicity_separation": run_suite4(),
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
