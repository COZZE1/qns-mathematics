#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-11 (V1):
  "Closed Exponential Master Generating Function of the Infinite Classical
   Gram-Woodbury Schur Operator M_cl(mu), Unconditional All-Order (K >= 3)
   Truncated Classical Stam Inequality on ID(*) via (exp(L_1)-1)(exp(L_2)-1),
   and Exact Pure-Hankel Proofs for All Real Probability Measures at K = 4, 5"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and sparse multivariate Q-rings).

Suites Certified (QNS Standard B):
  Suite 1 (Pascal-Bell Equivalence & Closed Exponential Master EGF):
    - Certifies (-J_cl^Euler)_{ij} === C(i+2, j+2) * m_{i-j} and exact 0-Diff
      agreement between direct Gram-Woodbury inversion M_cl^(K) and the closed
      master bivariate exponential generating function:
        sum_{i,j>=0} M_cl[i+1,j+1] u^{i+2}/(i+2)! v^{j+2}/(j+2)!
          === H_4^cl(u,v) + exp(L_mu(u,v)) - 1 - L_mu(u,v)
      through K = 9 (7x7), plus exact convolution factorization:
        Delta M_cl(mu1, mu2; u, v) === (exp(L_1(u,v)) - 1) * (exp(L_2(u,v)) - 1).
  Suite 2 (All-Order K = 4..9 Truncated Classical Stam on ID(*)):
    - Explicit classical compound Poisson mixtures (mu1, mu2 in ID(*), with
      PSD classical cumulant Hankel matrices k_{a+b} = sigma^2 1_{a=b=1} + int x^{a+b} dnu):
      verifies exact Gram-Woodbury identity k2 - 1/I^(K)(mu) === k^T M_cl^{-1} k,
      Delta M_cl^(K) > 0 strictly, and strict Truncated Classical Stam
      1/I^(K)(mu1 * mu2) > 1/I^(K)(mu1) + 1/I^(K)(mu2) for ALL K = 4..9 (up to 7x7),
      plus Gaussian diagonalization M_cl^(K)(N(0,t)) = diag(2! t^2, ..., (K-1)! t^{K-1}).
  Suite 3 (Pure-Hankel God's-Book Proofs for ALL Real Probability Measures at K = 4, 5):
    - Exact symbolic 0-Diff verification in Q[a2..a8, b2..b8] of:
      (a) K = 4 (2x2):
            Delta M_cl,11 = 4*a2*b2 > 0,
            det(Delta M_cl^(4)) === 36*b2^2*H3(mu1) + 36*a2^2*H3(mu2) > 0.
      (b) K = 5 (3x3) shear separation (alpha = 2, T_2 = [[1,0],[2*b3/b2,1]]):
            S(Delta M_cl^(5)) === b2^2*T_2 A_cl^(5)(mu1) T_2^T
                                + a2^2*T_1 A_cl^(5)(mu2) T_1^T + diag(0, R_22^cl),
          where:
            A_cl,11^(5)(mu) === 36*H3(mu) > 0,
            det(A_cl^(5)(mu)) === 2304*k2*H4(mu) > 0  (EXACT PURE H4, ZERO REMAINDER!),
            R_22^cl(mu1, mu2) === 144*H3(mu1)*H3(mu2) > 0 (EXACT PURE H3*H3!).
    - Pairwise 36/36 non-ID(*) discrete real probability measure checks (including
      kappa_4 < 0!) at BOTH K = 4 and K = 5.
  Suite 4 (Monotone Ascent of Classical Truncated Fisher Information I^(K)):
    - Exact rational verification of strict monotone ascent
      1/k2 = I^(2) <= I^(3) <= I^(4) <= ... <= I^(9) <= I(mu) on an explicit
      non-Gaussian distribution, plus exact classical-vs-free Gaussian/semicircle table.

Usage:
  python3 -I verify_g11_all_order_classical_stam_id_and_K45_hankel_v1_20261223.py \
    --out verify_g11_all_order_classical_stam_id_and_K45_hankel_v1_ssot_20261223.json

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


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA & CLASSICAL CUMULANT HELPERS
# ==============================================================================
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


def cl_m_from_k_scalar(ks, max_n):
    ms = [Fraction(1), Fraction(0)]
    for n in range(2, max_n + 1):
        ms.append(sum(math.comb(n - 1, j - 1) * ks[j] * ms[n - j] for j in range(2, n + 1)))
    return ms


def cl_k_from_m_scalar(ms, max_n):
    ks = [Fraction(0), Fraction(0)]
    for n in range(2, max_n + 1):
        val = ms[n]
        for j in range(2, n):
            val -= math.comb(n - 1, j - 1) * ks[j] * ms[n - j]
        ks.append(val)
    return ks


def I_cl_K_scalar(ms, K):
    G = [[ms[j + k] - ms[j] * ms[k] for k in range(1, K)] for j in range(1, K)]
    b = [Fraction(k) * ms[k - 1] for k in range(1, K)]
    return quad_inv_exact(G, b)


def M_cl_direct_gw(ks, K):
    max_m = 2 * K - 2
    ms = cl_m_from_k_scalar(ks, max_m)
    G = [[ms[j + k] - ms[j] * ms[k] for k in range(1, K)] for j in range(1, K)]
    b = [Fraction(k) * ms[k - 1] for k in range(1, K)]
    G11 = G[0][0]; b1 = b[0]; g = [G[i][0] for i in range(1, K - 1)]; bt = b[1:]
    sz = K - 2
    Mraw = [[(b1**2) * ((b1**2) * G[i + 1][j + 1] - b1 * (bt[i] * g[j] + g[i] * bt[j]) + G11 * bt[i] * bt[j]) for j in range(sz)] for i in range(sz)]
    J = [[Fraction(-math.comb(i + 2, j + 2)) * ms[i - j] if i >= j else Fraction(0) for j in range(sz)] for i in range(sz)]
    Ji = inv_lower_tri_exact(J)
    T = [[sum(Ji[i][k] * Mraw[k][j] for k in range(sz)) for j in range(sz)] for i in range(sz)]
    return [[sum(T[i][k] * Ji[j][k] for k in range(sz)) for j in range(sz)] for i in range(sz)]


def bmul_exact(A, B, deg):
    C = [[Fraction(0)] * deg for _ in range(deg)]
    for i in range(deg):
        for j in range(deg):
            s = Fraction(0)
            for p in range(i + 1):
                if not any(A[p]):
                    continue
                for q in range(j + 1):
                    if A[p][q] and B[i - p][j - q]:
                        s += A[p][q] * B[i - p][j - q]
            C[i][j] = s
    return C


def exp_minus_1_L(ks, deg):
    L = [[Fraction(0)] * deg for _ in range(deg)]
    for a in range(1, deg):
        for b in range(1, deg):
            L[a][b] = ks[a + b] / (math.factorial(a) * math.factorial(b))
    E = [[L[i][j] for j in range(deg)] for i in range(deg)]
    cur = L
    for n in range(2, deg):
        cur = bmul_exact(cur, L, deg)
        inv_fn = Fraction(1, math.factorial(n))
        for i in range(deg):
            for j in range(deg):
                E[i][j] += cur[i][j] * inv_fn
    return L, E


def M_cl_from_master_egf(ks, K):
    deg = K
    L, E = exp_minus_1_L(ks, deg)
    sz = K - 2
    M = [[Fraction(0)] * sz for _ in range(sz)]
    for i in range(sz):
        for j in range(sz):
            a, b = i + 2, j + 2
            # H4 + exp(L) - 1 - L = E[a][b] (since H4 = L on a>=2, b>=2!)
            M[i][j] = E[a][b] * math.factorial(a) * math.factorial(b)
    return M


# ==============================================================================
# SUITE 1: PASCAL-BELL EQUIVALENCE & CLOSED EXPONENTIAL MASTER EGF (K = 4..9)
# ==============================================================================
def run_suite1():
    ks_a = [Fraction(0), Fraction(0), Fraction(3), Fraction(-2), Fraction(5), Fraction(-7), Fraction(11),
            Fraction(-13), Fraction(17), Fraction(-19), Fraction(23), Fraction(-29), Fraction(31),
            Fraction(-37), Fraction(41), Fraction(-43), Fraction(47)]
    ks_b = [Fraction(0), Fraction(0), Fraction(2), Fraction(1), Fraction(4), Fraction(3), Fraction(6),
            Fraction(-5), Fraction(8), Fraction(7), Fraction(10), Fraction(-9), Fraction(12),
            Fraction(11), Fraction(14), Fraction(-13), Fraction(16)]
    ks_s = [ks_a[i] + ks_b[i] for i in range(len(ks_a))]
    verified_K = []
    for K in range(4, 10):
        Ma_gw = M_cl_direct_gw(ks_a, K)
        Ma_gf = M_cl_from_master_egf(ks_a, K)
        assert Ma_gw == Ma_gf
        # Verify exact convolution factorization Delta M_cl <-> (exp(L_1)-1)*(exp(L_2)-1)!
        Mb_gf = M_cl_from_master_egf(ks_b, K)
        Ms_gf = M_cl_from_master_egf(ks_s, K)
        dM_gf = [[Ms_gf[i][j] - Ma_gf[i][j] - Mb_gf[i][j] for j in range(K - 2)] for i in range(K - 2)]
        _, E1 = exp_minus_1_L(ks_a, K)
        _, E2 = exp_minus_1_L(ks_b, K)
        P12 = bmul_exact(E1, E2, K)
        for i in range(K - 2):
            for j in range(K - 2):
                assert dM_gf[i][j] == P12[i + 2][j + 2] * math.factorial(i + 2) * math.factorial(j + 2)
        verified_K.append(K)
    return {
        "master_egf_and_pascal_bell_0diff_K": verified_K,
        "convolution_factorization_expL1m1_expL2m1_0diff_K": verified_K,
    }


# ==============================================================================
# SUITE 2: ALL-ORDER K = 4..9 TRUNCATED CLASSICAL STAM ON ID(*)
# ==============================================================================
def run_suite2():
    # Classical compound Poisson mixtures (mu1, mu2 in ID(*)):
    # k_n = sigma^2 * 1_{n=2} + sum_i w_i * x_i^n  (for n >= 2), with w_i > 0 -> C_mu >= 0!
    def cp_cumulants(sig2, atoms, max_n):
        ks = [Fraction(0), Fraction(0)]
        for n in range(2, max_n + 1):
            val = (Fraction(sig2) if n == 2 else Fraction(0)) + sum(Fraction(w) * (Fraction(x) ** n) for w, x in atoms)
            ks.append(val)
        return ks

    k1 = cp_cumulants(1, [(1, -2), (2, 1), (1, 3)], 16)
    k2 = cp_cumulants(2, [(1, -3), (1, -1), (2, 2)], 16)
    kS = [k1[n] + k2[n] for n in range(17)]
    m1 = cl_m_from_k_scalar(k1, 16)
    m2 = cl_m_from_k_scalar(k2, 16)
    mS = cl_m_from_k_scalar(kS, 16)

    orders_ok = []
    for K in range(4, 10):
        M1 = M_cl_from_master_egf(k1, K)
        M2 = M_cl_from_master_egf(k2, K)
        MS = M_cl_from_master_egf(kS, K)
        dM = [[MS[i][j] - M1[i][j] - M2[i][j] for j in range(K - 2)] for i in range(K - 2)]
        assert all(x > 0 for x in sylvester_exact(dM))
        I1 = I_cl_K_scalar(m1, K); I2 = I_cl_K_scalar(m2, K); IS = I_cl_K_scalar(mS, K)
        assert k1[2] - Fraction(1) / I1 == quad_inv_exact(M1, k1[3:K + 1])
        assert k2[2] - Fraction(1) / I2 == quad_inv_exact(M2, k2[3:K + 1])
        assert kS[2] - Fraction(1) / IS == quad_inv_exact(MS, kS[3:K + 1])
        assert Fraction(1) / IS > Fraction(1) / I1 + Fraction(1) / I2
        orders_ok.append(K)

    # Gaussian diagonalization M_cl^(K)(N(0, t)) = diag(2! t^2, ..., (K-1)! t^{K-1}) at t = 2:
    kg = [Fraction(0), Fraction(0), Fraction(2)] + [Fraction(0)] * 14
    Mg = M_cl_from_master_egf(kg, 8)
    diag_g = [str(Mg[i][i]) for i in range(6)]
    assert diag_g == [str(math.factorial(i + 2) * (2 ** (i + 2))) for i in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j:
                assert Mg[i][j] == 0

    return {
        "id_classical_all_orders_K_0diff": orders_ok,
        "gaussian_diagonal_t2_K8_exact": diag_g,
    }


# ==============================================================================
# SUITE 3: EXACT PURE-HANKEL GOD'S-BOOK PROOFS AT K = 4, 5 (ALL REAL MEASURES!)
# ==============================================================================
def run_suite3():
    # Symbolic 14-variable Q-ring: 0..6 = a2..a8, 7..13 = b2..b8
    NV = 14
    a = [None, None] + [p_var(i, NV) for i in range(7)]
    b = [None, None] + [p_var(7 + i, NV) for i in range(7)]
    s = [None, None] + [p_add(a[k], b[k]) for k in range(2, 9)]

    def M5_cl_poly(kv):
        k2, k3, k4, k5, k6, k7, k8 = kv[2:9]
        k2_2 = p_mul(k2, k2); k2_3 = p_mul(k2_2, k2); k2_4 = p_mul(k2_2, k2_2)
        k3_2 = p_mul(k3, k3); k4_2 = p_mul(k4, k4)
        m11 = p_add(p_scale(k2_2, 2), k4)
        m12 = p_add(p_scale(p_mul(k2, k3), 6), k5)
        m13 = p_add(p_add(p_scale(p_mul(k2, k4), 8), p_scale(k3_2, 6)), k6)
        m22 = p_add(p_add(p_add(p_scale(k2_3, 6), p_scale(p_mul(k2, k4), 9)), p_scale(k3_2, 9)), k6)
        m23 = p_add(p_add(p_add(p_scale(p_mul(k2_2, k3), 36), p_scale(p_mul(k2, k5), 12)),
                          p_scale(p_mul(k3, k4), 30)), k7)
        m33 = p_add(p_add(p_add(p_add(p_add(p_add(p_scale(k2_4, 24), p_scale(p_mul(k2_2, k4), 72)),
                                            p_scale(p_mul(k2, k3_2), 144)), p_scale(p_mul(k2, k6), 16)),
                                p_scale(p_mul(k3, k5), 48)), p_scale(k4_2, 34)), k8)
        return [[m11, m12, m13], [m12, m22, m23], [m13, m23, m33]]

    M1 = M5_cl_poly(a); M2 = M5_cl_poly(b); MS = M5_cl_poly(s)
    dM = [[p_sub(p_sub(MS[i][j], M1[i][j]), M2[i][j]) for j in range(3)] for i in range(3)]

    assert dM[0][0] == p_scale(p_mul(a[2], b[2]), 4)
    assert dM[0][1] == p_scale(p_add(p_mul(a[2], b[3]), p_mul(a[3], b[2])), 6)

    # Classical H3(mu) = 2*k2^3 + k2*k4 - k3^2
    H3_1 = p_sub(p_add(p_scale(p_pow(a[2], 3, NV), 2), p_mul(a[2], a[4])), p_mul(a[3], a[3]))
    H3_2 = p_sub(p_add(p_scale(p_pow(b[2], 3, NV), 2), p_mul(b[2], b[4])), p_mul(b[3], b[3]))
    a2_2 = p_mul(a[2], a[2]); b2_2 = p_mul(b[2], b[2])

    # 1. Exact K = 4 Pure-Hankel Determinant Identity: det(Delta M_cl^(4)) === 36*b2^2*H3_1 + 36*a2^2*H3_2!
    S11 = p_sub(p_mul(dM[0][0], dM[1][1]), p_mul(dM[0][1], dM[0][1]))
    A11_1 = p_scale(H3_1, 36); A11_2 = p_scale(H3_2, 36)
    assert S11 == p_add(p_mul(b2_2, A11_1), p_mul(a2_2, A11_2))

    # 2. Exact K = 5 Shear Separation (alpha = 2):
    S12 = p_sub(p_mul(dM[0][0], dM[1][2]), p_mul(dM[0][1], dM[0][2]))
    S22 = p_sub(p_mul(dM[0][0], dM[2][2]), p_mul(dM[0][2], dM[0][2]))

    def extract_b2sq(P):
        out = {}
        for k, v in P.items():
            if k[7] == 2 and all(k[j] == 0 for j in range(8, 14)):
                nk = list(k); nk[7] = 0
                out[tuple(nk)] = v
        return out

    def swap_ab(P):
        return {k[7:] + k[:7]: v for k, v in P.items()}

    A12_1 = extract_b2sq(S12); A22_1 = extract_b2sq(S22)
    A12_2 = swap_ab(A12_1)
    # S12 === (b2^2*A12_1 + 2*b2*b3*A11_1) + (swap)
    rhs12 = p_add(
        p_add(p_mul(b2_2, A12_1), p_scale(p_mul(p_mul(b[2], b[3]), A11_1), 2)),
        p_add(p_mul(a2_2, A12_2), p_scale(p_mul(p_mul(a[2], a[3]), A11_2), 2)),
    )
    assert S12 == rhs12

    # S22 === (b2^2*A22_1 + 4*b2*b3*A12_1 + 4*b3^2*A11_1) + (swap) + 144*H3_1*H3_2!
    sh22_1 = p_add(
        p_add(p_mul(b2_2, A22_1), p_scale(p_mul(p_mul(b[2], b[3]), A12_1), 4)),
        p_scale(p_mul(p_mul(b[3], b[3]), A11_1), 4),
    )
    sh22_2 = swap_ab(sh22_1)
    R22 = p_scale(p_mul(H3_1, H3_2), 144)
    assert S22 == p_add(p_add(sh22_1, sh22_2), R22)

    # 3. Exact K = 5 Pure-Hankel Determinant Identity: det(A_cl^(5)) === 2304 * a2 * H4(mu1)!!
    N7 = 7
    av = [None, None] + [p_var(i, N7) for i in range(7)]
    def proj7(P): return {k[:7]: v for k, v in P.items()}
    A11_7 = proj7(A11_1); A12_7 = proj7(A12_1); A22_7 = proj7(A22_1)
    mv = [p_const(1, N7), {}]
    for n in range(2, 7):
        acc = {}
        for j in range(2, n + 1):
            acc = p_add(acc, p_scale(p_mul(av[j], mv[n - j]), math.comb(n - 1, j - 1)))
        mv.append(acc)
    H4_7 = p_det([[mv[i + j] for j in range(4)] for i in range(4)], N7)
    detA_7 = p_sub(p_mul(A11_7, A22_7), p_mul(A12_7, A12_7))
    assert detA_7 == p_scale(p_mul(av[2], H4_7), 2304)

    # 4. Pairwise 36/36 non-ID(*) discrete probability measures (including kappa_4 < 0!) at K = 4, 5:
    measures = [
        [-4, -1, 0, 2, 3], [-5, -2, 0, 1, 6], [-6, -5, -3, 1, 13],
        [-7, -2, 1, 3, 5], [-3, -2, 0, 1, 4], [-8, -1, 0, 3, 6],
    ]
    m_data = []
    neg_k4_cnt = 0
    for pts in measures:
        r = [Fraction(x) for x in pts]
        ms = [Fraction(1)] + [sum(x**n for x in r) / len(r) for n in range(1, 9)]
        ks = cl_k_from_m_scalar(ms, 8)
        if ks[4] < 0:
            neg_k4_cnt += 1
        M5 = M_cl_from_master_egf(ks, 5)
        M4 = [M5[0][:2], M5[1][:2]]
        I4 = I_cl_K_scalar(ms, 4); I5 = I_cl_K_scalar(ms, 5)
        assert ks[2] - Fraction(1) / I4 == quad_inv_exact(M4, ks[3:5])
        assert ks[2] - Fraction(1) / I5 == quad_inv_exact(M5, ks[3:6])
        m_data.append((ks, M4, M5, I4, I5))
    assert neg_k4_cnt >= 4

    pairs_ok = 0
    for i in range(len(m_data)):
        k1, M4_1, M5_1, I4_1, I5_1 = m_data[i]
        for j in range(len(m_data)):
            k2, M4_2, M5_2, I4_2, I5_2 = m_data[j]
            kS = [k1[n] + k2[n] for n in range(9)]
            mS = cl_m_from_k_scalar(kS, 8)
            M5_S = M_cl_from_master_egf(kS, 5)
            M4_S = [M5_S[0][:2], M5_S[1][:2]]
            dM4_sc = [[M4_S[u][v] - M4_1[u][v] - M4_2[u][v] for v in range(2)] for u in range(2)]
            dM5_sc = [[M5_S[u][v] - M5_1[u][v] - M5_2[u][v] for v in range(3)] for u in range(3)]
            assert all(x > 0 for x in sylvester_exact(dM4_sc))
            assert all(x > 0 for x in sylvester_exact(dM5_sc))
            assert Fraction(1) / I_cl_K_scalar(mS, 4) > Fraction(1) / I4_1 + Fraction(1) / I4_2
            assert Fraction(1) / I_cl_K_scalar(mS, 5) > Fraction(1) / I5_1 + Fraction(1) / I5_2
            pairs_ok += 1

    return {
        "K4_pure_H3_det_0diff": True,
        "K5_shear_alpha2_separation_0diff": True,
        "K5_pure_H4_detA_2304k2H4_0diff": True,
        "K5_pure_H3xH3_R22_144H3H3_0diff": True,
        "non_ID_discrete_pairs_strict_K4_K5": pairs_ok,
        "measures_with_negative_kappa4": neg_k4_cnt,
    }


# ==============================================================================
# SUITE 4: MONOTONE ASCENT OF CLASSICAL TRUNCATED FISHER INFORMATION I^(K)
# ==============================================================================
def run_suite4():
    # Compound Poisson measure k_n = 1_{n=2} + 1^n + (-2)^n (n >= 2)
    ks = [Fraction(0), Fraction(0)] + [
        (Fraction(1) if n == 2 else Fraction(0)) + Fraction(1) + (Fraction(-2) ** n)
        for n in range(2, 17)
    ]
    ms = cl_m_from_k_scalar(ks, 16)
    vals = [I_cl_K_scalar(ms, K) for K in range(2, 10)]
    for i in range(len(vals) - 1):
        assert vals[i] <= vals[i + 1]
    assert vals[0] == Fraction(1, ks[2])
    assert vals[0] < vals[-1]
    return {
        "I_cl_2_exact": str(vals[0]),
        "I_cl_3_exact": str(vals[1]),
        "I_cl_4_exact": str(vals[2]),
        "I_cl_5_exact": str(vals[3]),
        "monotone_ascent_K2_to_K9_0diff": True,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    payload = {
        "module": "G-11",
        "version": "1.0.0",
        "theorem": "Closed Exponential Master Generating Function of the Infinite Classical Gram-Woodbury Schur Operator M_cl(mu), Unconditional All-Order (K >= 3) Truncated Classical Stam Inequality on ID(*), and Exact Pure-Hankel Proofs at K = 4, 5 for All Real Probability Measures",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_classical_master_egf_and_factorization": run_suite1(),
        "suite2_all_order_classical_stam_on_ID": run_suite2(),
        "suite3_pure_hankel_K4_K5_all_real_measures": run_suite3(),
        "suite4_monotone_ascent_classical_fisher": run_suite4(),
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
