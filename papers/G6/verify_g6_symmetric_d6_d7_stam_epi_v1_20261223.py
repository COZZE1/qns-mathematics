#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-6 (V1):
  "Exact 2x2 Schur-Matrix Proofs of the Symmetric Degree-6 and Degree-7
   Finite Free Stam and Entropy Power Inequalities via Ordered-Root
   Simplex Positivity (888/888 Strictly Positive Monomials)"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact multivariate polynomial rings over `fractions.Fraction` and
exact `int` / `Fraction` certifications).

Main Theorems Certified (QNS Standard B):
  Suite 1 (Exact Symbolic 2x2 Schur Identities & Positive Definiteness at d = 6, 7):
    - Exact multivariate polynomial 0-Diff verification of:
        2*a/225 - 1/Phi_6(p) === (k4, k6) M_6^{-1} (k4, k6)^T
        2*a/441 - 1/Phi_7(p) === (k4, k6) M_7^{-1} (k4, k6)^T
      with det(M_6) === (25/16) * N_6_pos and det(M_7) === (49/16) * N_7_pos!
    - Exact 1-line Schur-inequality positivity identities for M_11^(6) and M_11^(7).
    - Exact He_6 and He_7 zero-cumulant rigidity.
  Suite 2 (Exact Symbolic Ordered-Root Simplex Positivity: Delta M_6 > 0 & Delta M_7 > 0):
    In ordered-root simplex coordinates u1=x1, u2=x1+y1, u3=x1+y1+z1 and
    v1=x2, v2=x2+y2, v3=x2+y2+z2 (x_i, y_i, z_i > 0):
    - Delta M_11^(6): 36 / 36 strictly positive monomials (0 negative!)
    - det(Delta M_6): 888 / 888 strictly positive monomials (min = 15/8, max = 34344, 0 negative!)
    - Delta M_11^(7): 36 / 36 strictly positive monomials (0 negative!)
    - det(Delta M_7): 888 / 888 strictly positive monomials (min = 385/24, max = 72252, 0 negative!)
  Suite 3 (Pairwise Symmetric Degree-6 & Degree-7 Stam Verification, 36 + 36 Pairs):
    Zero-float exact Fraction verification of 1/Phi_d(p +_d q) > 1/Phi_d(p) + 1/Phi_d(q)
    across 36 non-Hermite pairs at d = 6 and 36 pairs at d = 7, plus exact equality on He_6, He_7.
  Suite 4 (Zero-Float Exact Rational/Integer Symmetric Degree-6 & Degree-7 EPI):
    Certifies Delta_6(p +_6 p) > 2^15 Delta_6(p) and Delta_7(p +_7 p) > 2^21 Delta_7(p)
    across 6 non-Hermite sextics and 6 non-Hermite septics (including pure-integer witnesses
    u=(1,4,10) at d=6 and u=(1,4,16) at d=7), plus exact equality on He_6, He_7.

Usage:
  python3 -I verify_g6_symmetric_d6_d7_stam_epi_v1_20261223.py \
    --out verify_g6_symmetric_d6_d7_stam_epi_v1_ssot_20261223.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-23
"""

import argparse
import hashlib
import json
import sys
import time
from fractions import Fraction


# ==============================================================================
# PURE-PYTHON EXACT MULTIVARIATE POLYNOMIAL RING OVER Q (Fraction)
# ==============================================================================
def p_zero():
    return {}


def p_const(c, nvars):
    c = Fraction(c)
    return {(0,) * nvars: c} if c != 0 else {}


def p_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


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
    if c == 0:
        return {}
    return {k: v * c for k, v in A.items()}


def p_mul(A, B):
    if not A or not B:
        return {}
    R = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            R[k] = R.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in R.items() if v != 0}


def p_pow(A, n, nvars):
    R = p_const(1, nvars)
    B = A
    while n > 0:
        if n & 1:
            R = p_mul(R, B)
        B = p_mul(B, B)
        n >>= 1
    return R


# ==============================================================================
# EXACT SCALAR HELPERS FOR d = 6 AND d = 7 SYMMETRIC POLYNOMIALS
# ==============================================================================
def ace_from_u(u1, u2, u3):
    u1, u2, u3 = Fraction(u1), Fraction(u2), Fraction(u3)
    return u1 + u2 + u3, u1*u2 + u2*u3 + u3*u1, u1*u2*u3


def delta3_ace(a, c, e):
    return a*a*c*c + 18*a*c*e - 4*a**3*e - 4*c**3 - 27*e*e


def N6_pos_ace(a, c, e):
    return 12*a**3*c*e + a*a*c**3 - 144*a*a*e*e - 30*a*c*c*e - 4*c**4 + 405*c*e*e


def Phi6_ace(a, c, e):
    return N6_pos_ace(a, c, e) / (2 * e * delta3_ace(a, c, e))


def N7_pos_ace(a, c, e):
    return -(20*a**3*c*e - 9*a*a*c**3 + 144*a*a*e*e - 114*a*c*c*e + 36*c**4 - 189*c*e*e)


def Phi7_ace(a, c, e):
    return N7_pos_ace(a, c, e) / (2 * e * delta3_ace(a, c, e))


def boxplus6_ace(p1, p2):
    a1, c1, e1 = p1; a2, c2, e2 = p2
    return (a1 + a2, c1 + c2 + Fraction(2, 5)*a1*a2, e1 + e2 + Fraction(1, 15)*(a1*c2 + c1*a2))


def boxplus7_ace(p1, p2):
    a1, c1, e1 = p1; a2, c2, e2 = p2
    return (a1 + a2, c1 + c2 + Fraction(10, 21)*a1*a2, e1 + e2 + Fraction(1, 7)*(a1*c2 + c1*a2))


# ==============================================================================
# SUITE 1: EXACT SYMBOLIC 2x2 SCHUR IDENTITIES & POSITIVITY FOR d = 6 AND d = 7
# ==============================================================================
def M6_poly(a, c, e):
    a2 = p_mul(a, a); a3 = p_mul(a2, a); a4 = p_mul(a2, a2); a5 = p_mul(a4, a)
    c2 = p_mul(c, c)
    M11 = p_scale(p_add(p_sub(p_scale(a3, 4), p_scale(p_mul(a, c), 15)), p_scale(e, 75)), Fraction(9, 8))
    M12 = p_scale(
        p_add(
            p_sub(p_sub(p_scale(a4, 4), p_scale(p_mul(a2, c), 25)), p_scale(p_mul(a, e), 225)),
            p_scale(c2, 50)
        ),
        Fraction(-1, 20)
    )
    M22 = p_scale(
        p_add(
            p_add(
                p_sub(p_sub(p_scale(a5, 4), p_scale(p_mul(a3, c), 35)), p_scale(p_mul(a2, e), 525)),
                p_scale(p_mul(a, c2), 125)
            ),
            p_scale(p_mul(c, e), 3375)
        ),
        Fraction(1, 450)
    )
    return M11, M12, M22


def M7_poly(a, c, e):
    a2 = p_mul(a, a); a3 = p_mul(a2, a); a4 = p_mul(a2, a2); a5 = p_mul(a4, a)
    c2 = p_mul(c, c)
    M11 = p_scale(p_add(p_sub(p_scale(a3, 100), p_scale(p_mul(a, c), 399)), p_scale(e, 1323)), Fraction(1, 8))
    M12 = p_scale(
        p_add(
            p_sub(p_sub(p_scale(a4, 100), p_scale(p_mul(a2, c), 609)), p_scale(p_mul(a, e), 441)),
            p_scale(c2, 882)
        ),
        Fraction(-1, 84)
    )
    M22 = p_scale(
        p_add(
            p_add(
                p_sub(p_sub(p_scale(a5, 100), p_scale(p_mul(a3, c), 819)), p_scale(p_mul(a2, e), 2205)),
                p_scale(p_mul(a, c2), 2205)
            ),
            p_scale(p_mul(c, e), 3087)
        ),
        Fraction(1, 882)
    )
    return M11, M12, M22


def run_suite1():
    # Exact symbolic 3-variable ring Q[a, c, e]
    a = p_var(0, 3); c = p_var(1, 3); e = p_var(2, 3)
    a2 = p_mul(a, a); a3 = p_mul(a2, a)
    c2 = p_mul(c, c); c3 = p_mul(c2, c); c4 = p_mul(c2, c2)
    e2 = p_mul(e, e)

    # Delta_3(q) = a^2 c^2 + 18 a c e - 4 a^3 e - 4 c^3 - 27 e^2
    D3 = p_sub(p_sub(p_sub(p_add(p_mul(a2, c2), p_scale(p_mul(p_mul(a, c), e), 18)),
                           p_scale(p_mul(a3, e), 4)), p_scale(c3, 4)), p_scale(e2, 27))
    two_e_D3 = p_scale(p_mul(e, D3), 2)

    # --- d = 6 symbolic identity ---
    N6 = p_add(p_sub(p_sub(p_sub(p_add(p_scale(p_mul(p_mul(a3, c), e), 12), p_mul(a2, c3)),
                                 p_scale(p_mul(a2, e2), 144)),
                           p_scale(p_mul(p_mul(a, c2), e), 30)),
                     p_scale(c4, 4)),
               p_scale(p_mul(c, e2), 405))
    M11_6, M12_6, M22_6 = M6_poly(a, c, e)
    detM6 = p_sub(p_mul(M11_6, M22_6), p_mul(M12_6, M12_6))
    assert detM6 == p_scale(N6, Fraction(25, 16))
    k4_6 = p_sub(c, p_scale(a2, Fraction(1, 5)))
    k6_6 = p_add(p_sub(e, p_scale(p_mul(a, c), Fraction(1, 15))), p_scale(a3, Fraction(2, 225)))
    # Check: (2a/225 - 2*e*D3/N6) * detM6 == M22*k4^2 - 2*M12*k4*k6 + M11*k6^2
    # Multiply through: (2a/225)*detM6 - (25/16)*two_e_D3 == quad6!
    lhs6 = p_sub(p_mul(p_scale(a, Fraction(2, 225)), detM6), p_scale(two_e_D3, Fraction(25, 16)))
    rhs6 = p_add(p_sub(p_mul(M22_6, p_mul(k4_6, k4_6)), p_scale(p_mul(M12_6, p_mul(k4_6, k6_6)), 2)),
                 p_mul(M11_6, p_mul(k6_6, k6_6)))
    assert lhs6 == rhs6

    # --- d = 7 symbolic identity ---
    N7 = p_scale(
        p_sub(p_add(p_sub(p_add(p_sub(p_scale(p_mul(p_mul(a3, c), e), 20), p_scale(p_mul(a2, c3), 9)),
                                p_scale(p_mul(a2, e2), 144)),
                          p_scale(p_mul(p_mul(a, c2), e), 114)),
                    p_scale(c4, 36)),
              p_scale(p_mul(c, e2), 189)),
        -1
    )
    M11_7, M12_7, M22_7 = M7_poly(a, c, e)
    detM7 = p_sub(p_mul(M11_7, M22_7), p_mul(M12_7, M12_7))
    assert detM7 == p_scale(N7, Fraction(49, 16))
    k4_7 = p_sub(c, p_scale(a2, Fraction(5, 21)))
    k6_7 = p_add(p_sub(e, p_scale(p_mul(a, c), Fraction(1, 7))), p_scale(a3, Fraction(10, 441)))
    lhs7 = p_sub(p_mul(p_scale(a, Fraction(2, 441)), detM7), p_scale(two_e_D3, Fraction(49, 16)))
    rhs7 = p_add(p_sub(p_mul(M22_7, p_mul(k4_7, k4_7)), p_scale(p_mul(M12_7, p_mul(k4_7, k6_7)), 2)),
                 p_mul(M11_7, p_mul(k6_7, k6_7)))
    assert lhs7 == rhs7

    # Schur-inequality decompositions for M11_6 and M11_7:
    S3 = p_add(p_sub(a3, p_scale(p_mul(a, c), 4)), p_scale(e, 9))
    assert M11_6 == p_scale(p_add(p_add(p_scale(S3, Fraction(15, 4)), p_scale(a3, Fraction(1, 4))),
                                  p_scale(e, Fraction(165, 4))), Fraction(9, 8))
    assert M11_7 == p_scale(p_add(p_add(p_scale(S3, Fraction(399, 4)), p_scale(a3, Fraction(1, 4))),
                                  p_scale(e, Fraction(1701, 4))), Fraction(1, 8))

    # He_6 (a=15,c=45,e=15) and He_7 (a=21,c=105,e=105) exact rigidity:
    assert Phi6_ace(Fraction(15), Fraction(45), Fraction(15)) == Fraction(15, 2)
    assert Phi7_ace(Fraction(21), Fraction(105), Fraction(105)) == Fraction(21, 2)

    return {
        "d6_exact_2x2_schur_identity_0diff": True,
        "d6_detM_over_N6_exact": "25/16",
        "d7_exact_2x2_schur_identity_0diff": True,
        "d7_detM_over_N7_exact": "49/16",
        "M11_6_and_M11_7_schur_positivity_0diff": True,
        "He6_and_He7_exact_fisher_rigidity": True,
    }


# ==============================================================================
# SUITE 2: EXACT SYMBOLIC ORDERED-ROOT SIMPLEX POSITIVITY OF Delta M_6 & Delta M_7
# ==============================================================================
def run_suite2():
    # 6-variable polynomial ring Q[x1, y1, z1, x2, y2, z2]
    x1, y1, z1, x2, y2, z2 = [p_var(i, 6) for i in range(6)]
    u1 = x1; u2 = p_add(x1, y1); u3 = p_add(u2, z1)
    v1 = x2; v2 = p_add(x2, y2); v3 = p_add(v2, z2)

    a1 = p_add(p_add(u1, u2), u3)
    c1 = p_add(p_add(p_mul(u1, u2), p_mul(u2, u3)), p_mul(u3, u1))
    e1 = p_mul(p_mul(u1, u2), u3)
    a2 = p_add(p_add(v1, v2), v3)
    c2 = p_add(p_add(p_mul(v1, v2), p_mul(v2, v3)), p_mul(v3, v1))
    e2 = p_mul(p_mul(v1, v2), v3)

    # --- d = 6: boxplus_6 ---
    aS6 = p_add(a1, a2)
    cS6 = p_add(p_add(c1, c2), p_scale(p_mul(a1, a2), Fraction(2, 5)))
    eS6 = p_add(p_add(e1, e2), p_scale(p_add(p_mul(a1, c2), p_mul(c1, a2)), Fraction(1, 15)))
    M11_6_1, M12_6_1, M22_6_1 = M6_poly(a1, c1, e1)
    M11_6_2, M12_6_2, M22_6_2 = M6_poly(a2, c2, e2)
    M11_6_S, M12_6_S, M22_6_S = M6_poly(aS6, cS6, eS6)
    d11_6 = p_sub(p_sub(M11_6_S, M11_6_1), M11_6_2)
    d12_6 = p_sub(p_sub(M12_6_S, M12_6_1), M12_6_2)
    d22_6 = p_sub(p_sub(M22_6_S, M22_6_1), M22_6_2)
    det_d6 = p_sub(p_mul(d11_6, d22_6), p_mul(d12_6, d12_6))

    assert len(d11_6) == 36 and all(v > 0 for v in d11_6.values())
    assert len(det_d6) == 888 and all(v > 0 for v in det_d6.values())

    # --- d = 7: boxplus_7 ---
    aS7 = p_add(a1, a2)
    cS7 = p_add(p_add(c1, c2), p_scale(p_mul(a1, a2), Fraction(10, 21)))
    eS7 = p_add(p_add(e1, e2), p_scale(p_add(p_mul(a1, c2), p_mul(c1, a2)), Fraction(1, 7)))
    M11_7_1, M12_7_1, M22_7_1 = M7_poly(a1, c1, e1)
    M11_7_2, M12_7_2, M22_7_2 = M7_poly(a2, c2, e2)
    M11_7_S, M12_7_S, M22_7_S = M7_poly(aS7, cS7, eS7)
    d11_7 = p_sub(p_sub(M11_7_S, M11_7_1), M11_7_2)
    d12_7 = p_sub(p_sub(M12_7_S, M12_7_1), M12_7_2)
    d22_7 = p_sub(p_sub(M22_7_S, M22_7_1), M22_7_2)
    det_d7 = p_sub(p_mul(d11_7, d22_7), p_mul(d12_7, d12_7))

    assert len(d11_7) == 36 and all(v > 0 for v in d11_7.values())
    assert len(det_d7) == 888 and all(v > 0 for v in det_d7.values())

    return {
        "d6_DeltaM11_monomials_all_positive": len(d11_6),
        "d6_detDeltaM_monomials_all_positive": len(det_d6),
        "d6_detDeltaM_min_coeff": str(min(det_d6.values())),
        "d6_detDeltaM_max_coeff": str(max(det_d6.values())),
        "d7_DeltaM11_monomials_all_positive": len(d11_7),
        "d7_detDeltaM_monomials_all_positive": len(det_d7),
        "d7_detDeltaM_min_coeff": str(min(det_d7.values())),
        "d7_detDeltaM_max_coeff": str(max(det_d7.values())),
    }


# ==============================================================================
# SUITE 3 & 4: PAIRWISE STAM (36+36 PAIRS) & EXACT ZERO-FLOAT EPI WITNESSES
# ==============================================================================
def run_suite3_and_4():
    sextic_u = [(1, 4, 10), (1, 4, 9), (1, 2, 5), (1, 5, 20), (2, 7, 15), (1, 10, 100)]
    septic_u = [(1, 4, 16), (1, 4, 9), (1, 2, 5), (1, 5, 20), (2, 7, 15), (1, 10, 100)]

    # Pairwise Stam at d = 6 (36 pairs)
    d6_pairs = 0
    for u_p in sextic_u:
        p = ace_from_u(*u_p)
        ip = Fraction(1) / Phi6_ace(*p)
        for u_q in sextic_u:
            q = ace_from_u(*u_q)
            iq = Fraction(1) / Phi6_ace(*q)
            s = boxplus6_ace(p, q)
            isum = Fraction(1) / Phi6_ace(*s)
            assert isum > ip + iq
            d6_pairs += 1
    # Exact He_6 equality
    he6 = (Fraction(15), Fraction(45), Fraction(15))
    assert Fraction(1) / Phi6_ace(*boxplus6_ace(he6, he6)) == Fraction(2) / Phi6_ace(*he6)

    # Pairwise Stam at d = 7 (36 pairs)
    d7_pairs = 0
    for u_p in septic_u:
        p = ace_from_u(*u_p)
        ip = Fraction(1) / Phi7_ace(*p)
        for u_q in septic_u:
            q = ace_from_u(*u_q)
            iq = Fraction(1) / Phi7_ace(*q)
            s = boxplus7_ace(p, q)
            isum = Fraction(1) / Phi7_ace(*s)
            assert isum > ip + iq
            d7_pairs += 1
    # Exact He_7 equality
    he7 = (Fraction(21), Fraction(105), Fraction(105))
    assert Fraction(1) / Phi7_ace(*boxplus7_ace(he7, he7)) == Fraction(2) / Phi7_ace(*he7)

    # Zero-Float EPI self-convolution checks: Delta_6(p +_6 p) > 2^15 Delta_6(p), Delta_7(p +_7 p) > 2^21 Delta_7(p)
    epi6_ok = 0
    for u_p in sextic_u:
        p = ace_from_u(*u_p)
        s = boxplus6_ace(p, p)
        D_p = 64 * p[2] * delta3_ace(*p)**2
        D_s = 64 * s[2] * delta3_ace(*s)**2
        assert D_s > (1 << 15) * D_p
        epi6_ok += 1
    # Exact He_6 EPI equality
    he6_s = boxplus6_ace(he6, he6)
    assert 64 * he6_s[2] * delta3_ace(*he6_s)**2 == (1 << 15) * (64 * he6[2] * delta3_ace(*he6)**2)

    epi7_ok = 0
    for u_p in septic_u:
        p = ace_from_u(*u_p)
        s = boxplus7_ace(p, p)
        D_p = 64 * (p[2]**3) * delta3_ace(*p)**2
        D_s = 64 * (s[2]**3) * delta3_ace(*s)**2
        assert D_s > (1 << 21) * D_p
        epi7_ok += 1
    # Exact He_7 EPI equality
    he7_s = boxplus7_ace(he7, he7)
    assert 64 * (he7_s[2]**3) * delta3_ace(*he7_s)**2 == (1 << 21) * (64 * (he7[2]**3) * delta3_ace(*he7)**2)

    # Record integer witnesses u=(1,4,10) at d=6 and u=(1,4,16) at d=7
    p6w = ace_from_u(1, 4, 10); s6w = boxplus6_ace(p6w, p6w)
    D6w = int(64 * p6w[2] * delta3_ace(*p6w)**2)
    D6ws = int(64 * s6w[2] * delta3_ace(*s6w)**2)
    p7w = ace_from_u(1, 4, 16); s7w = boxplus7_ace(p7w, p7w)
    D7w = int(64 * (p7w[2]**3) * delta3_ace(*p7w)**2)
    D7ws = int(64 * (s7w[2]**3) * delta3_ace(*s7w)**2)

    return {
        "suite3": {
            "d6_stam_pairs_strict_0diff": d6_pairs,
            "d7_stam_pairs_strict_0diff": d7_pairs,
            "He6_and_He7_stam_exact_equality": True,
        },
        "suite4": {
            "d6_epi_self_conv_strict_gt_2p15": epi6_ok,
            "d7_epi_self_conv_strict_gt_2p21": epi7_ok,
            "He6_and_He7_epi_exact_equality": True,
            "witness_d6_u1_4_10_Delta6": D6w,
            "witness_d6_u1_4_10_Delta6_selfconv": D6ws,
            "witness_d7_u1_4_16_Delta7": D7w,
            "witness_d7_u1_4_16_Delta7_selfconv": D7ws,
        },
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    s1 = run_suite1()
    s2 = run_suite2()
    s34 = run_suite3_and_4()
    payload = {
        "module": "G-6",
        "version": "1.0.0",
        "theorem": "Exact 2x2 Schur-Matrix Proofs of the Symmetric Degree-6 and Degree-7 Finite Free Stam and Entropy Power Inequalities via Ordered-Root Simplex Positivity (888/888 Strictly Positive Monomials)",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_symbolic_2x2_schur_and_positivity": s1,
        "suite2_ordered_root_simplex_positivity": s2,
        "suite3_pairwise_d6_d7_stam": s34["suite3"],
        "suite4_exact_d6_d7_epi_zero_float": s34["suite4"],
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
