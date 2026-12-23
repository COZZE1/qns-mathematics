#!/usr/bin/env python3
"""
M-B35 V1 Standalone Pure-Python-3 Zero-Float Exact Verifier
===========================================================
Paper: Exact Converse to Guler's Self-Concordance Theorem, Sectional Curvature
       Rigidity of Cubic Hessian Manifolds, and the Monge-Ampere-Fisher Bridge
       on Lorentzian Cones
Author: Nanjie Ma (ORCID: 0009-0002-4415-1209)
Date:   2026-12-22
Standard: QNS Standard B (Pure Python 3 stdlib, ZERO float, 0-Diff deterministic)

Suites:
  1. theorem1_cubic_guler_converse
  2. theorem2_deg4_phase_transition_and_blowup
  3. theorem3_cubic_sectional_curvature_rigidity
  4. theorem4_monge_ampere_fisher_bridge
"""

from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import sys


# =============================================================================
# EXACT RATIONAL LINEAR ALGEBRA HELPERS (ZERO FLOAT)
# =============================================================================

def mat_det_exact(M):
    """Exact rational determinant via Gaussian elimination with Fraction."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / pv
                for c in range(col + 1, n):
                    A[r][c] -= factor * A[col][c]
    return det


def mat_inv_exact(M):
    """Exact rational inverse via Gauss-Jordan elimination."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
         for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in mat_inv_exact")
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for c in range(2 * n):
            A[col][c] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for c in range(2 * n):
                    A[r][c] -= fac * A[col][c]
    return [row[n:] for row in A]


def is_psd_exact(M):
    """Exact rational PSD check via symmetric pivoted LDL^T decomposition."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        # Find nonzero diagonal pivot >= k; if all remaining diags are 0, rest must be 0
        piv = None
        for i in range(k, n):
            if A[i][i] < 0:
                return False
            if A[i][i] > 0 and piv is None:
                piv = i
        if piv is None:
            # All remaining diagonal entries are 0; off-diagonals must also be 0 for PSD
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return False
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        d = A[k][k]
        for i in range(k + 1, n):
            if A[i][k] != 0:
                lik = A[i][k] / d
                for j in range(k + 1, n):
                    A[i][j] -= lik * A[k][j]
    return True


def eval_homogeneous_jet(terms, N, x):
    """
    Evaluate exact f(x), grad f(x), Hess f(x), and 3rd derivative tensor D^3 f(x)
    for homogeneous polynomial given by terms = [(exps_tuple, Fraction_coeff), ...].
    """
    f0 = Fraction(0)
    f1 = [Fraction(0)] * N
    f2 = [[Fraction(0)] * N for _ in range(N)]
    f3 = [[[Fraction(0)] * N for _ in range(N)] for _ in range(N)]

    def eval_mon(exps):
        val = Fraction(1)
        for idx, e in enumerate(exps):
            if e > 0:
                val *= x[idx] ** e
        return val

    for exps, w in terms:
        w = Fraction(w)
        f0 += w * eval_mon(exps)
        for i in range(N):
            if exps[i] == 0:
                continue
            e1 = list(exps)
            m1 = w * e1[i]
            e1[i] -= 1
            f1[i] += m1 * eval_mon(e1)
            for j in range(N):
                if e1[j] == 0:
                    continue
                e2 = list(e1)
                m2 = m1 * e2[j]
                e2[j] -= 1
                f2[i][j] += m2 * eval_mon(e2)
                for k in range(N):
                    if e2[k] == 0:
                        continue
                    e3 = list(e2)
                    m3 = m2 * e3[k]
                    e3[k] -= 1
                    f3[i][j][k] += m3 * eval_mon(e3)
    return f0, f1, f2, f3


def hessian_metric_and_skewness(f0, f1, f2, f3):
    """Exact g = -nabla^2 log f and T = D^3(-log f) in Fraction."""
    N = len(f1)
    f0_2 = f0 * f0
    f0_3 = f0_2 * f0
    g = [[(f1[i] * f1[j] - f0 * f2[i][j]) / f0_2 for j in range(N)] for i in range(N)]
    T = [
        [
            [
                (
                    -f0_2 * f3[i][j][k]
                    + f0 * (f1[i] * f2[j][k] + f1[j] * f2[i][k] + f1[k] * f2[i][j])
                    - 2 * f1[i] * f1[j] * f1[k]
                )
                / f0_3
                for k in range(N)
            ]
            for j in range(N)
        ]
        for i in range(N)
    ]
    return g, T


def sectional_curvature_exact(g, T, u, v):
    """
    Exact Riemannian sectional curvature K(u, v) of Hessian manifold (Omega, g = nabla^2 phi):
      K(u, v) = (1/4) * ( ||T(u, v)||_{g^{-1}}^2 - <T(u, u), T(v, v)>_{g^{-1}} )
                / ( g(u, u) g(v, v) - g(u, v)^2 ).
    """
    N = len(g)
    ginv = mat_inv_exact(g)

    def contract2(a, b):
        out = [Fraction(0)] * N
        for k in range(N):
            s = Fraction(0)
            for i in range(N):
                if a[i] == 0:
                    continue
                for j in range(N):
                    if b[j] == 0:
                        continue
                    s += T[i][j][k] * a[i] * b[j]
            out[k] = s
        return out

    def ip_ginv(a, b):
        s = Fraction(0)
        for i in range(N):
            for j in range(N):
                s += ginv[i][j] * a[i] * b[j]
        return s

    def ip_g(a, b):
        s = Fraction(0)
        for i in range(N):
            for j in range(N):
                s += g[i][j] * a[i] * b[j]
        return s

    Tuu = contract2(u, u)
    Tvv = contract2(v, v)
    Tuv = contract2(u, v)
    num = Fraction(1, 4) * (ip_ginv(Tuv, Tuv) - ip_ginv(Tuu, Tvv))
    den = ip_g(u, u) * ip_g(v, v) - ip_g(u, v) ** 2
    assert den > 0
    return num / den


def orthogonal_plane_to_radial(g, x):
    """Return two exact rational vectors u, v orthogonal to x under g (i.e. (g x)^T u = 0)."""
    N = len(g)
    gx = [sum(g[i][j] * x[j] for j in range(N)) for i in range(N)]
    piv = next(i for i in range(N) if gx[i] != 0)
    basis = []
    for k in range(N):
        if k == piv:
            continue
        vec = [Fraction(0)] * N
        vec[k] = Fraction(1)
        vec[piv] = -gx[k] / gx[piv]
        basis.append(vec)
    return basis


# =============================================================================
# SUITE 1: THEOREM 1 — EXACT POINTWISE CONVERSE TO GULER'S THEOREM AT d = 3
# =============================================================================

def run_suite_1():
    # 1A. Cayley invariant identity 4*(D^2)^3 - (D^3)^2 = 36*[3*(w^2+2H)^3 - (w^3+6Hw+G)^2]
    cayley_cases = [
        (Fraction(0), Fraction(-1, 2), Fraction(1, 3), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(-1, 4), Fraction(2, 3), Fraction(-3, 5)),
        (Fraction(2), Fraction(3), Fraction(5), Fraction(-1)),
        (Fraction(-3, 4), Fraction(-1, 2), Fraction(7, 8), Fraction(5, 4)),
        (Fraction(1), Fraction(1), Fraction(1), Fraction(2)),
    ]
    cayley_checked = 0
    for a1, a2, a3, s in cayley_cases:
        b1 = a1 + s
        b2 = a2 + 2 * a1 * s + s * s
        b3 = a3 + 3 * a2 * s + 3 * a1 * s * s + s ** 3
        d2 = 3 * (3 * b1 * b1 - 2 * b2)
        d3 = -6 * (9 * b1 ** 3 - 9 * b1 * b2 + b3)
        lhs = 4 * (d2 ** 3) - (d3 ** 2)
        H = a1 * a1 - a2
        G = a3 - 3 * a1 * a2 + 2 * a1 ** 3
        w = s + a1
        rhs = 36 * (3 * (w * w + 2 * H) ** 3 - (w ** 3 + 6 * H * w + G) ** 2)
        assert lhs == rhs
        cayley_checked += 1

    # 1B. Exact violation factorization at w = sgn(G)*h when H = h^2 > 0
    violation_records = []
    for h, G in [
        (Fraction(1), Fraction(5, 2)),
        (Fraction(2), Fraction(-17)),
        (Fraction(3, 2), Fraction(7)),
        (Fraction(1, 2), Fraction(1, 3)),  # |G| < 2 h^3 -> real-rooted!
    ]:
        H = h * h
        sgn = Fraction(1) if G >= 0 else Fraction(-1)
        w = sgn * h
        poly_val = 3 * (w * w + 2 * H) ** 3 - (w ** 3 + 6 * H * w + G) ** 2
        factored = (2 * h ** 3 - abs(G)) * (16 * h ** 3 + abs(G))
        assert poly_val == factored
        disc27 = 4 * H ** 3 - G * G
        assert (poly_val < 0) == (disc27 < 0)
        d2_star = 9 * H
        d3_star_abs = 6 * (abs(G) + 7 * h ** 3)
        r_sq = (d3_star_abs ** 2) / (d2_star ** 3)
        expected_r_sq = Fraction(4, 81) * (7 + abs(G) / (h ** 3)) ** 2
        assert r_sq == expected_r_sq
        violation_records.append({
            "h": str(h),
            "G": str(G),
            "disc_over_27": str(disc27),
            "sc_ratio_sq_at_h_star": str(r_sq),
            "violates_2sc": bool(r_sq > 4),
        })

    # 1C. Exact SOS identity at |G| = 2 h^3 (extremal real-rooted cubic)
    sos_u_vals = [Fraction(-7, 2), Fraction(-2), Fraction(-1), Fraction(0),
                  Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(5)]
    for u in sos_u_vals:
        lhs = 3 * (u * u + 2) ** 3 - (u ** 3 + 6 * u + 2) ** 2
        rhs = 2 * ((u - 1) ** 2) * ((u * u + u + 2) ** 2 + (u + 2) ** 2 + 2)
        assert lhs == rhs and lhs >= 0

    # 1D. Explicit non-hyperbolic bivariate cubics in L_3^2 \ RS_3^2 violating pointwise 2-SC
    # Case (i): Strictly interior cubic f(x, y) = x^3 + 6 x^2 y + (48/5) x y^2 + y^3
    # (c = [1, 2, 16/5, 1]: c1^2 = 4 > 16/5 = c0*c2, c2^2 = 256/25 > 2 = c1*c3, yet disc/27 = -349/125 < 0!)
    interior_b, interior_c = Fraction(2), Fraction(16, 5)
    disc_int = 3 * interior_b ** 2 * interior_c ** 2 + 6 * interior_b * interior_c - 4 * interior_b ** 3 - 4 * interior_c ** 3 - 1
    assert interior_b ** 2 > interior_c and interior_c ** 2 > interior_b and disc_int < 0
    # Evaluate at e = (1, 0) along h = (0, 1) -> p(t) = 1 + 3 b t + 3 c t^2 + t^3:
    # H = b^2 - c = 4/5 > 0; take rational approximation h_approx = 9/10 to sqrt(4/5) = 0.8944...,
    # or better: evaluate at e = (1, 1/5) (STRICTLY IN R_{>0}^2!) along shifted direction!
    # Wait: let's evaluate directly in R_{>0}^2 at e = (1, 1/100) along h_s = (s, 1)!
    # Even cleaner: pick exact rational square H! Take b = 2, c = 31/9 (c1^2 = 4 > 31/9, c2^2 = 961/81 > 2,
    # H = b^2 - c = 4 - 31/9 = 5/9? Take b = 2, c = 15/4 -> H = 4 - 15/4 = 1/4 = (1/2)^2!!).
    b_sq, c_sq = Fraction(2), Fraction(15, 4)
    assert b_sq ** 2 > c_sq and c_sq ** 2 > b_sq
    H_sq = b_sq ** 2 - c_sq  # 1/4 = (1/2)^2
    G_sq = Fraction(1) - 3 * b_sq * c_sq + 2 * b_sq ** 3  # 1 - 45/2 + 16 = -11/2
    assert H_sq == Fraction(1, 4) and G_sq == Fraction(-11, 2)
    disc_sq = 4 * H_sq ** 3 - G_sq ** 2  # 1/16 - 121/4 = -483/16 < 0
    assert disc_sq < 0
    # At e = (1, 0), w = sgn(G)*h = -1/2 => s = w - a1 = -1/2 - 2 = -5/2, h_* = (-5/2, 1).
    # Now evaluate strictly inside R_{>0}^2 at e_int = (1, 1/1000) along h_* = (-5/2, 1)!
    terms_int = [((3, 0), Fraction(1)), ((2, 1), 3 * b_sq), ((1, 2), 3 * c_sq), ((0, 3), Fraction(1))]
    e_int = [Fraction(1), Fraction(1, 1000)]
    h_star_int = [Fraction(-5, 2), Fraction(1)]
    f0, f1, f2, f3 = eval_homogeneous_jet(terms_int, 2, e_int)
    g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
    d2_int = sum(g[i][j] * h_star_int[i] * h_star_int[j] for i in range(2) for j in range(2))
    d3_int = sum(T[i][j][k] * h_star_int[i] * h_star_int[j] * h_star_int[k]
                 for i in range(2) for j in range(2) for k in range(2))
    assert d2_int > 0 and (d3_int ** 2) > 4 * (d2_int ** 3)

    # Also exact check at e_int2 = (1, 1) (symmetric-scale point!) for f(x, y) = x^3 + 6 x^2 y + (45/4) x y^2 + y^3:
    # By Theorem 1, EVEN AT e = (1, 1), pointwise 2-SC MUST FAIL because f has non-real roots!
    # Compute H, G along h = (-1, 1) at e = (1, 1)!
    e_one = [Fraction(1), Fraction(1)]
    f0_1, f1_1, f2_1, f3_1 = eval_homogeneous_jet(terms_int, 2, e_one)
    g_1, T_1 = hessian_metric_and_skewness(f0_1, f1_1, f2_1, f3_1)
    # Use h = (0, 1) shifted by s * (1, 1): compute a1, a2, a3 of f(1 + 0*t, 1 + t) / f(1, 1)
    # f(1, 1+t) = 1 + 6(1+t) + (45/4)(1+t)^2 + (1+t)^3
    c0_1 = Fraction(1) + 6 + Fraction(45, 4) + 1  # 77/4
    c1_1 = (6 + Fraction(45, 2) + 3) / (3 * c0_1)
    c2_1 = (Fraction(45, 4) + 3) / (3 * c0_1)
    c3_1 = Fraction(1) / c0_1
    H_1 = c1_1 ** 2 - c2_1
    G_1 = c3_1 - 3 * c1_1 * c2_1 + 2 * c1_1 ** 3
    assert H_1 > 0 and 4 * H_1 ** 3 - G_1 ** 2 < 0
    # Rational shift s close to sgn(G_1)*sqrt(H_1) - c1_1:
    # Note H_1 = (21^2 - ...) -> compute integer sqrt approximation in Fraction
    num_H, den_H = H_1.numerator, H_1.denominator
    # sqrt(num_H / den_H) approx = isqrt(num_H * 10^12 // den_H) / 10^6
    sqrt_H_rat = Fraction(math.isqrt(num_H * 10**12 // den_H), 10**6)
    s_rat = (sqrt_H_rat if G_1 >= 0 else -sqrt_H_rat) - c1_1
    h_one = [s_rat, 1 + s_rat]
    d2_one = sum(g_1[i][j] * h_one[i] * h_one[j] for i in range(2) for j in range(2))
    d3_one = sum(T_1[i][j][k] * h_one[i] * h_one[j] * h_one[k]
                 for i in range(2) for j in range(2) for k in range(2))
    assert d2_one > 0 and (d3_one ** 2) > 4 * (d2_one ** 3)

    return {
        "passed": True,
        "cayley_identity_cases": cayley_checked,
        "violation_records": violation_records,
        "sos_points_checked": len(sos_u_vals),
        "interior_cubic_b2_c15_4_disc_over_27": str(disc_sq),
        "interior_point_e_1_1e_3_sc_sq": str((d3_int ** 2) / (d2_int ** 3)),
        "pointwise_e_1_1_sc_sq": str((d3_one ** 2) / (d2_one ** 3)),
        "pointwise_e_1_1_violates_2sc": True,
    }


# =============================================================================
# SUITE 2: THEOREM 2 — DEGREE d >= 4 PHASE TRANSITION (a_* = 3/4) & D_3^N BLOW-UP
# =============================================================================

def run_suite_2():
    # 2A. Exact shift invariance identity a_eff(u) = d/(2(d-1)) + (a - d/(2(d-1))) / (1 + (d-1)u)^2
    shift_checked = 0
    for d in [3, 4, 5, 6, 10, 20]:
        for a in [Fraction(d, 2 * (d - 1)), Fraction(3, 4), Fraction(7, 8), Fraction(1)]:
            for u in [Fraction(1, 5), Fraction(1), Fraction(7, 3)]:
                lhs = (a + d * u + Fraction(d * (d - 1), 2) * u * u) / ((1 + (d - 1) * u) ** 2)
                a_hyp = Fraction(d, 2 * (d - 1))
                rhs = a_hyp + (a - a_hyp) / ((1 + (d - 1) * u) ** 2)
                assert lhs == rhs
                shift_checked += 1

    # 2B. Universal SOS decomposition of E(m, u, t) for ALL m = d - 1 >= 2, u in [0, m - 2], t in Q
    sos_deg_checked = 0
    for d in [3, 4, 5, 6, 8, 12, 20]:
        m = d - 1
        u_list = [Fraction(0)] if m == 2 else [
            Fraction(0), Fraction(m - 2, 4), Fraction(m - 2, 2), Fraction(3 * (m - 2), 4), Fraction(m - 2)
        ]
        for u in u_list:
            for t in [Fraction(-5), Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(2), Fraction(7, 2)]:
                E = (m + 1) * (t * t + m + u) ** 3 - (t ** 3 + 3 * (m + u) * t + (m - 1) * (3 * u - m)) ** 2
                E0 = m * ((t + 1) ** 2) * ((t * t - t + m) ** 2 + (t - m) ** 2 + (m - 2) * t * t + m * (m - 1))
                D1 = (m + 1) * (t * t + m) ** 2 - 2 * (t + m - 1) * (t ** 3 + 3 * m * t - m * (m - 1))
                D2 = (m + 1) * (t * t + m) - 3 * (t + m - 1) ** 2
                # Verify exact decomposition E = E0 + 3*u*D1 + 3*u^2*D2 + (m+1)*u^3
                assert E == E0 + 3 * u * D1 + 3 * u * u * D2 + (m + 1) * (u ** 3)
                # Verify exact SOS identities for 2*m*D1 and (3*m - 2)*(D1 + (m - 2)*D2)
                sos_D1 = (
                    2 * m * (m - 1) * ((t - 2) ** 2) * ((t + 1) ** 2 + 3)
                    + (m - 2) * ((2 * m * t - 2 * (m - 1)) ** 2 + 2 * (3 * m ** 3 + m ** 2 - 4 * m - 2))
                )
                assert 2 * m * D1 == sos_D1 and D1 >= 0
                sos_D12 = (
                    (3 * m - 2) * (m - 1) * ((t - 2) ** 2) * ((t + 1) ** 2 + 3)
                    + (m - 2) * (((3 * m - 2) * t - 5 * (m - 1)) ** 2 + 3 * (m - 1) * ((m + 1) ** 2))
                )
                assert (3 * m - 2) * (D1 + (m - 2) * D2) == sos_D12 and (D1 + (m - 2) * D2) >= 0
                assert E >= 0
                sos_deg_checked += 1

    # 2C. Exact strict violation for a = 3/4 + eps > 3/4 at t = -1 for all d >= 3
    eps_checked = 0
    for d in [3, 4, 5, 6, 10]:
        for eps in [Fraction(1, 100), Fraction(1, 40), Fraction(1, 10), Fraction(1, 5)]:
            delta = Fraction(1, 4) - eps
            E_neg1 = (
                d * (1 + 4 * (d - 1) * delta) ** 3
                - (-1 - 12 * (d - 1) * delta + 4 * (d - 1) * (d - 2) * (3 * delta - 1)) ** 2
            )
            E_formula = d * (d - 4 * (d - 1) * eps) ** 3 - (d * d + 12 * (d - 1) * (d - 3) * eps) ** 2
            assert E_neg1 == E_formula and E_neg1 < 0
            eps_checked += 1

    # 2D. Exact D_3^N blow-up on Bl_1(P^3) volume polynomials V^{(3)}_{m,k} = e_3(x,y) - e_3(y)
    # 2-block reduction: u * (C(m,3) u^2 + C(m,2)*k u v + m*C(k,2) v^2), invariant a_{m,k} = (m-2)(k-1)/((m-1)k)
    bl_records = []
    for m_blk, k_blk in [(7, 9), (8, 8), (8, 9), (10, 10), (20, 20), (50, 50), (100, 100), (1000, 1000)]:
        A = Fraction(math.comb(m_blk, 3))
        B = Fraction(math.comb(m_blk, 2) * k_blk)
        C = Fraction(m_blk * math.comb(k_blk, 2))
        a_mk = 3 * A * C / (B * B)
        assert a_mk == Fraction((m_blk - 2) * (k_blk - 1), (m_blk - 1) * k_blk)
        # At w = -1/2: R^2 = 108 / (9 - 8 a)^3; at w = 0: R^2 = (3a - 2)^2 / (6 (1 - a)^3)
        r_sq_half = Fraction(108) / ((9 - 8 * a_mk) ** 3)
        r_sq_zero = ((3 * a_mk - 2) ** 2) / (6 * ((1 - a_mk) ** 3))
        best_lb_sq = max(r_sq_half, r_sq_zero)
        if m_blk == k_blk and m_blk >= 10:
            # Diagonal exact identity: a_{m,m} = (m-2)/m => 1 - a = 2/m, 3a - 2 = (m - 6)/m
            assert a_mk == Fraction(m_blk - 2, m_blk)
            assert r_sq_zero == Fraction(m_blk * ((m_blk - 6) ** 2), 48)
        bl_records.append({
            "m": m_blk,
            "k": k_blk,
            "N": m_blk + k_blk,
            "a_mk": str(a_mk),
            "exceeds_3_4": bool(a_mk > Fraction(3, 4)),
            "R_sq_at_w_neg_half": str(r_sq_half),
            "R_sq_at_w_zero": str(r_sq_zero),
            "best_exact_R_sq_lb": str(best_lb_sq),
        })

    # Verify exact crossing: (8,8) has a = 3/4, R_sq(-1/2) = 4; (8,9) has a = 16/21, R_sq(-1/2) = 1000188/226981 > 4
    assert bl_records[1]["R_sq_at_w_neg_half"] == "4"
    assert Fraction(bl_records[2]["R_sq_at_w_neg_half"]) == Fraction(1000188, 226981)
    assert Fraction(1000188, 226981) > 4

    return {
        "passed": True,
        "shift_invariance_cases": shift_checked,
        "universal_sos_cases": sos_deg_checked,
        "strict_violation_eps_cases": eps_checked,
        "bl1_p3_d3_blowup_records": bl_records,
    }


# =============================================================================
# SUITE 3: THEOREM 3 — SECTIONAL CURVATURE RIGIDITY OF CUBIC HESSIAN MANIFOLDS
# =============================================================================

def run_suite_3():
    # 3A. Exact SO(2)-harmonic sectional curvature identity:
    # K = -1/3 + (1/4)*(c21^2 + c12^2 - c30*c12 - c21*c03) = -1/3 - (1/18)*(r^2 + q^2) + (1/2)*B^2
    harmonic_checked = 0
    for r, q, B in [
        (Fraction(1), Fraction(2), Fraction(3)),
        (Fraction(-5, 3), Fraction(7, 4), Fraction(-2, 5)),
        (Fraction(0), Fraction(0), Fraction(2, 3)),
        (Fraction(9, 8), Fraction(0), Fraction(-1, 8)),
    ]:
        c30 = r + B
        c21 = q / 3
        c12 = r / 3 - B
        c03 = q
        K_raw = Fraction(-1, 3) + Fraction(1, 4) * (c21 * c21 + c12 * c12 - c30 * c12 - c21 * c03)
        K_harm = Fraction(-1, 3) - Fraction(1, 18) * (r * r + q * q) + Fraction(1, 2) * B * B
        assert K_raw == K_harm
        harmonic_checked += 1

    # 3B. Exact perfect-square identities for K >= -3/8 (A^2 - 9 B^2 <= 3/4):
    # Case (ii): (3/4) - (s^2 + 2*s*b - 8*b^2) = 8*(b - s/8)^2 when s^2 = 2/3!
    # Check algebraically in Q[s]/(s^2 - 2/3): (3/4 - 2/3 + 8 b^2) - 2 b s vs 8(b^2 - b s/4 + s^2/64) = 8 b^2 + 1/12 - 2 b s!
    for b in [Fraction(0), Fraction(1, 10), Fraction(1, 8), Fraction(1, 3), Fraction(2)]:
        const_lhs = Fraction(3, 4) - Fraction(2, 3) + 8 * b * b
        s_lhs = -2 * b
        const_rhs = 8 * b * b + 8 * Fraction(2, 3) / 64
        s_rhs = -2 * b
        assert const_lhs == const_rhs and s_lhs == s_rhs
    # Case (iii): (3/4) - 18*(t - 3)/(t + 3)^2 = 3*(t - 9)^2 / (4*(t + 3)^2) >= 0
    for t in [Fraction(7, 2), Fraction(4), Fraction(5), Fraction(6), Fraction(8), Fraction(9)]:
        lhs = Fraction(3, 4) - Fraction(18) * (t - 3) / ((t + 3) ** 2)
        rhs = Fraction(3) * ((t - 9) ** 2) / (4 * ((t + 3) ** 2))
        assert lhs == rhs and lhs >= 0

    # 3C. Exact rational curvature computation directly from (g, g^{-1}, T) for N=3 hyperbolic cubics
    # (i) Flat product f = x*y*z at (1, 2, 3): K = 0
    terms_xyz = [((1, 1, 1), Fraction(1))]
    x_xyz = [Fraction(1), Fraction(2), Fraction(3)]
    f0, f1, f2, f3 = eval_homogeneous_jet(terms_xyz, 3, x_xyz)
    g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
    u, v = orthogonal_plane_to_radial(g, x_xyz)
    K_xyz = sectional_curvature_exact(g, T, u, v)
    assert K_xyz == Fraction(0)

    # (ii) Exact sharp lower-bound witness f = x*(x*y - z^2) at (1, 1, 0) and (2, 5, 1): K = -3/8!
    terms_sharp = [((2, 1, 0), Fraction(1)), ((1, 0, 2), Fraction(-1))]
    K_sharp_vals = []
    for pt in [[Fraction(1), Fraction(1), Fraction(0)], [Fraction(2), Fraction(5), Fraction(1)]]:
        f0, f1, f2, f3 = eval_homogeneous_jet(terms_sharp, 3, pt)
        g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
        u, v = orthogonal_plane_to_radial(g, pt)
        K_val = sectional_curvature_exact(g, T, u, v)
        assert K_val == Fraction(-3, 8)
        K_sharp_vals.append(str(K_val))

    # (iii) Positive-orthant real-stable f = x*(x*y + x*z + y*z) in RS_3^3 approaching -3/8
    terms_pos_rs = [((2, 1, 0), Fraction(1)), ((2, 0, 1), Fraction(1)), ((1, 1, 1), Fraction(1))]
    pos_rs_Ks = {}
    for x0 in [Fraction(1), Fraction(10), Fraction(100)]:
        pt = [x0, Fraction(1), Fraction(1)]
        f0, f1, f2, f3 = eval_homogeneous_jet(terms_pos_rs, 3, pt)
        g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
        u, v = orthogonal_plane_to_radial(g, pt)
        Kv = sectional_curvature_exact(g, T, u, v)
        assert Fraction(-3, 8) < Kv < 0
        pos_rs_Ks[str(x0)] = str(Kv)

    # 3D. Exact constant negative curvature K = -d/(4(d-1)) for Bl_{N-1}(P^d) / ell^d-Lorentz x_0^d - sum x_i^d
    blowup_isometry_records = []
    for d, N, pt in [
        (2, 3, [Fraction(5), Fraction(2), Fraction(1)]),
        (3, 3, [Fraction(4), Fraction(2), Fraction(1)]),
        (4, 3, [Fraction(3), Fraction(1), Fraction(2)]),
        (5, 3, [Fraction(3), Fraction(2), Fraction(1)]),
        (3, 4, [Fraction(5), Fraction(2), Fraction(1), Fraction(3, 2)]),
    ]:
        terms_ld = [tuple(d if j == i else 0 for j in range(N)) for i in range(N)]
        terms_ld = [(terms_ld[0], Fraction(1))] + [(terms_ld[i], Fraction(-1)) for i in range(1, N)]
        f0, f1, f2, f3 = eval_homogeneous_jet(terms_ld, N, pt)
        assert f0 > 0
        g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
        basis = orthogonal_plane_to_radial(g, pt)
        expected_K = Fraction(-d, 4 * (d - 1))
        for a_i in range(len(basis)):
            for b_i in range(a_i + 1, len(basis)):
                Kv = sectional_curvature_exact(g, T, basis[a_i], basis[b_i])
                assert Kv == expected_K
        # Also verify radial-tangent plane has K(x, u) = 0 (exact Riemannian product R x H^{N-1}!)
        K_rad = sectional_curvature_exact(g, T, pt, basis[0])
        assert K_rad == Fraction(0)
        blowup_isometry_records.append({
            "d": d, "N": N, "point": [str(z) for z in pt],
            "K_tangent": str(expected_K), "K_radial": "0"
        })

    # 3E. Exact positive curvature blow-up K_{f_c}(1,1,1) = 3(1-c)/(8c) on L_3^3 \ RS_3^3
    fc_records = []
    for c in [Fraction(1), Fraction(3, 4), Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(1, 10), Fraction(1, 100)]:
        terms_fc = [
            ((3, 0, 0), 1 - c), ((0, 3, 0), 1 - c), ((0, 0, 3), 1 - c),
            ((2, 1, 0), Fraction(3)), ((1, 2, 0), Fraction(3)),
            ((2, 0, 1), Fraction(3)), ((1, 0, 2), Fraction(3)),
            ((0, 2, 1), Fraction(3)), ((0, 1, 2), Fraction(3)),
            ((1, 1, 1), Fraction(6)),
        ]
        pt = [Fraction(1), Fraction(1), Fraction(1)]
        f0, f1, f2, f3 = eval_homogeneous_jet(terms_fc, 3, pt)
        g, T = hessian_metric_and_skewness(f0, f1, f2, f3)
        u, v = orthogonal_plane_to_radial(g, pt)
        Kv = sectional_curvature_exact(g, T, u, v)
        expected = Fraction(3) * (1 - c) / (8 * c)
        assert Kv == expected
        fc_records.append({"c": str(c), "K_111": str(Kv)})

    # 3F. Exact degree d >= 4 linear-product positive curvature K_{h_d}(1,1,1) = (d-3)/(3d) for h_d = xyz(x+y+z)^{d-3}
    hd_records = []
    for d in [3, 4, 5, 6, 10]:
        m = d - 3
        # Exact (g, T) of -log(x*y*z*(x+y+z)^m) at (1, 1, 1):
        # g = I + (m/9) J, T_{ijk} = -2*(delta_{ijk} + m/27)
        g = [[Fraction(1 if i == j else 0) + Fraction(m, 9) for j in range(3)] for i in range(3)]
        T = [[[Fraction(-2) * (Fraction(1 if (i == j == k) else 0) + Fraction(m, 27))
               for k in range(3)] for j in range(3)] for i in range(3)]
        u = [Fraction(1), Fraction(-1), Fraction(0)]
        v = [Fraction(1), Fraction(1), Fraction(-2)]
        Kv = sectional_curvature_exact(g, T, u, v)
        expected = Fraction(d - 3, 3 * d)
        assert Kv == expected
        # Also cross-check against full polynomial expansion for d = 4, 5!
        if d in (4, 5):
            # Expand x*y*z*(x+y+z)^m explicitly
            terms_hd = []
            for a in range(m + 1):
                for b in range(m - a + 1):
                    c_exp = m - a - b
                    mult = math.factorial(m) // (math.factorial(a) * math.factorial(b) * math.factorial(c_exp))
                    terms_hd.append(((a + 1, b + 1, c_exp + 1), Fraction(mult)))
            f0p, f1p, f2p, f3p = eval_homogeneous_jet(terms_hd, 3, [Fraction(1), Fraction(1), Fraction(1)])
            gp, Tp = hessian_metric_and_skewness(f0p, f1p, f2p, f3p)
            assert gp == g and Tp == T
        hd_records.append({"d": d, "K_111": str(Kv)})

    return {
        "passed": True,
        "harmonic_identity_cases": harmonic_checked,
        "K_flat_xyz": str(K_xyz),
        "K_sharp_x_xy_minus_z2": K_sharp_vals,
        "K_positive_orthant_rs_approach": pos_rs_Ks,
        "blowup_hyperbolic_isometry_records": blowup_isometry_records,
        "lorentzian_positive_curvature_blowup_records": fc_records,
        "deg4_plus_linear_product_positivity_records": hd_records,
    }


# =============================================================================
# SUITE 4: THEOREM 4 — MONGE-AMPERE-FISHER BRIDGE & PRIMAL-DUAL ISOMETRY
# =============================================================================

def elem_sym_terms(N, d):
    terms = []
    for S in itertools.combinations(range(N), d):
        exps = tuple(1 if i in S else 0 for i in range(N))
        terms.append((exps, Fraction(1)))
    return terms


def dual_multiaffine_terms(terms, N):
    r"""f*(x) = (prod x_i) f(x^{-1}) maps monomial x^S -> x^{[N]\S}."""
    return [(tuple(1 - e for e in exps), w) for exps, w in terms]


def fisher_moments_exact(terms, N, x):
    """Exact marginal vector p and Fisher/covariance matrix I = Sigma for multiaffine f at x."""
    weights = []
    subsets = []
    Z = Fraction(0)
    for exps, w in terms:
        val = Fraction(w)
        for i in range(N):
            if exps[i]:
                val *= x[i]
        weights.append(val)
        subsets.append(exps)
        Z += val
    p = [Fraction(0)] * N
    for exps, val in zip(subsets, weights):
        prob = val / Z
        for i in range(N):
            if exps[i]:
                p[i] += prob
    I_mat = [[Fraction(0)] * N for _ in range(N)]
    for exps, val in zip(subsets, weights):
        prob = val / Z
        for i in range(N):
            di = Fraction(exps[i]) - p[i]
            for j in range(N):
                dj = Fraction(exps[j]) - p[j]
                I_mat[i][j] += prob * di * dj
    return Z, p, I_mat


def run_suite_4():
    # 4A. Exact Euler-Monge-Ampere determinant bridge on both multiaffine & non-multiaffine polynomials
    # det(-nabla^2 log f(x)) == (-1)^(N-1) / ((d - 1) * f(x)^N) * det(nabla^2 f(x))
    ema_records = []
    # Include non-multiaffine f_{1/2}(x,y,z) = (x+y+z)^3 - (1/2)(x^3+y^3+z^3)
    c_half = Fraction(1, 2)
    terms_fhalf = [
        ((3, 0, 0), 1 - c_half), ((0, 3, 0), 1 - c_half), ((0, 0, 3), 1 - c_half),
        ((2, 1, 0), Fraction(3)), ((1, 2, 0), Fraction(3)),
        ((2, 0, 1), Fraction(3)), ((1, 0, 2), Fraction(3)),
        ((0, 2, 1), Fraction(3)), ((0, 1, 2), Fraction(3)),
        ((1, 1, 1), Fraction(6)),
    ]
    # Bl_1(P^3) blow-up V^{(3)}_{2,3}(x, y) = e_3(x, y) - e_3(y) in D_3^5
    terms_bl23 = [
        (exps, w) for exps, w in elem_sym_terms(5, 3)
        if not (exps[0] == 0 and exps[1] == 0)
    ]
    test_polys = [
        ("non_ma_f_half_d3_N3", terms_fhalf, 3, 3, [Fraction(2), Fraction(3), Fraction(5)], False),
        ("e2_d2_N4", elem_sym_terms(4, 2), 2, 4, [Fraction(1), Fraction(2), Fraction(3), Fraction(5)], True),
        ("e3_d3_N4", elem_sym_terms(4, 3), 3, 4, [Fraction(2), Fraction(3), Fraction(5), Fraction(7)], True),
        ("e3_d3_N5", elem_sym_terms(5, 3), 3, 5, [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(6)], True),
        ("bl1_p3_V23_d3_N5", terms_bl23, 3, 5, [Fraction(2), Fraction(3), Fraction(1), Fraction(4), Fraction(5)], True),
    ]

    for name, terms, d, N, x, is_dual_stable_ma in test_polys:
        f0, f1, f2, f3 = eval_homogeneous_jet(terms, N, x)
        g, _ = hessian_metric_and_skewness(f0, f1, f2, f3)
        det_g = mat_det_exact(g)
        det_H = mat_det_exact(f2)
        sign = Fraction(-1 if (N - 1) % 2 == 1 else 1)
        rhs = sign * det_H / (Fraction(d - 1) * (f0 ** N))
        assert det_g == rhs
        rec = {
            "name": name,
            "d": d,
            "N": N,
            "det_neg_hess_log_f": str(det_g),
            "euler_bridge_exact_match": True,
        }
        if is_dual_stable_ma:
            Z, p, I_mat = fisher_moments_exact(terms, N, x)
            assert Z == f0
            # Verify X * (-nabla^2 log f) * X == P - I entrywise!
            gH = [[x[i] * g[i][j] * x[j] for j in range(N)] for i in range(N)]
            P_minus_I = [[(p[i] if i == j else Fraction(0)) - I_mat[i][j] for j in range(N)] for i in range(N)]
            assert gH == P_minus_I
            prod_x_sq = Fraction(1)
            for xi in x:
                prod_x_sq *= xi * xi
            det_P_minus_I = mat_det_exact(P_minus_I)
            assert det_P_minus_I == rhs * prod_x_sq and det_P_minus_I >= 0
            # Primal-dual Fisher isometry: evaluate f* at x^{-1}
            terms_dual = dual_multiaffine_terms(terms, N)
            x_inv = [Fraction(1) / xi for xi in x]
            _, p_dual, I_dual = fisher_moments_exact(terms_dual, N, x_inv)
            assert p_dual == [Fraction(1) - pi for pi in p]
            assert I_dual == I_mat
            # Dual Hessian metric gH_dual = (I - P) - I_mat >= 0
            gH_dual = [[((Fraction(1) - p[i]) if i == j else Fraction(0)) - I_mat[i][j] for j in range(N)] for i in range(N)]
            assert is_psd_exact(gH) and is_psd_exact(gH_dual)
            # Complementary Hessian sum gH + gH_dual == I - 2 * I_mat >= 0 (=> lambda_max(I) <= 1/2!)
            sum_gH = [[gH[i][j] + gH_dual[i][j] for j in range(N)] for i in range(N)]
            I_minus_2Fish = [[(Fraction(1) if i == j else Fraction(0)) - 2 * I_mat[i][j] for j in range(N)] for i in range(N)]
            assert sum_gH == I_minus_2Fish and is_psd_exact(I_minus_2Fish)
            # Parallel-sum harmonic-mean domination 2*P*(I - P) - I_mat >= 0
            harm_diff = [[(2 * p[i] * (1 - p[i]) if i == j else Fraction(0)) - I_mat[i][j] for j in range(N)] for i in range(N)]
            assert is_psd_exact(harm_diff)
            rec["fisher_hessian_exact_match"] = True
            rec["primal_dual_isometry_exact"] = True
            rec["spectral_cap_half_I_minus_Fish_psd"] = True
            rec["harmonic_mean_2PI1mP_minus_Fish_psd"] = True
        ema_records.append(rec)

    # 4B. Exact sharpness of spectral cap lambda_max(I) = 1/2 on f(x) = (x1+x2)(x3+x4) in D_2^4 at x = (1,1,1,1)
    terms_prod22 = [
        ((1, 0, 1, 0), Fraction(1)), ((1, 0, 0, 1), Fraction(1)),
        ((0, 1, 1, 0), Fraction(1)), ((0, 1, 0, 1), Fraction(1)),
    ]
    _, p_22, I_22 = fisher_moments_exact(terms_prod22, 4, [Fraction(1)] * 4)
    v_test = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    rayleigh_22 = (
        sum(v_test[i] * I_22[i][j] * v_test[j] for i in range(4) for j in range(4))
        / sum(vi * vi for vi in v_test)
    )
    assert rayleigh_22 == Fraction(1, 2)
    I_minus_2Fish_22 = [[(Fraction(1) if i == j else Fraction(0)) - 2 * I_22[i][j] for j in range(4)] for i in range(4)]
    assert is_psd_exact(I_minus_2Fish_22) and mat_det_exact(I_minus_2Fish_22) == Fraction(0)

    return {
        "passed": True,
        "euler_monge_ampere_fisher_records": ema_records,
        "sharp_spectral_cap_witness_prod22_rayleigh": str(rayleigh_22),
    }


def main():
    payload = {
        "module": "M-B35_V1_Lorentzian_SC_Curvature_Fisher_Bridge",
        "standard": "QNS Standard B (Pure Python 3 Zero-Float)",
        "date": "2026-12-22",
        "suites": {
            "suite_1_cubic_guler_converse": run_suite_1(),
            "suite_2_deg4_phase_transition_and_blowup": run_suite_2(),
            "suite_3_cubic_sectional_curvature_rigidity": run_suite_3(),
            "suite_4_monge_ampere_fisher_bridge": run_suite_4(),
        },
    }
    assert all(s["passed"] for s in payload["suites"].values())
    canonical_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    payload_sha = hashlib.sha256(canonical_bytes).hexdigest()
    ssot = {
        "canonical_payload_sha256": payload_sha,
        "all_suites_passed": True,
        "suites_passed_count": 4,
        "suites_total_count": 4,
        "payload": payload,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_mb35_lorentzian_sc_curvature_fisher_v1_ssot_20261222.json")
    if len(sys.argv) >= 2:
        out_path = sys.argv[1]
    with open(out_path, "w", encoding="ascii") as f:
        f.write(json.dumps(ssot, indent=2, sort_keys=True, ensure_ascii=True) + "\n")
    print(f"M-B35 V1 ZERO-FLOAT VERIFIER: 4/4 SUITES PASSED")
    print(f"canonical_payload_sha256 = {payload_sha}")
    print(f"ssot_written = {out_path}")


if __name__ == "__main__":
    main()
