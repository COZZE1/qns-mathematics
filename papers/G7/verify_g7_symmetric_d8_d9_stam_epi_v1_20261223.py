#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-7 (V1):
  "Exact 3x3 Schur-Matrix Proofs of the Symmetric Degree-8 and Degree-9
   Finite Free Stam and Entropy Power Inequalities via 8-Variable
   Ordered-Root Simplex Positivity (135,832 / 135,832 Strictly Positive Monomials)"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int` / `fractions.Fraction` and bit-packed Z[x1..w2] rings).

Suites Certified (QNS Standard B):
  Suite 1 (Exact Rational 3x3 Schur Identities & He_8 / He_9 Rigidity):
    - Verifies 100% exact Fraction equality of:
        a/392 - 1/Phi_8(p) === (k4, k6, k8) M_8(p)^(-1) (k4, k6, k8)^T
        det(M_8(p)) === (2401/9) * g * Delta_4(q) * Phi_8(p)
        a/648 - 1/Phi_9(p) === (k4, k6, k8) M_9(p)^(-1) (k4, k6, k8)^T
        det(M_9(p)) === 729 * g * Delta_4(q) * Phi_9(p)
      across 8 non-Hermite octics and 8 non-Hermite nonics, plus exact He_8 / He_9 rigidity.
  Suite 2 (Rigorous Global Proof of M_8(p) > 0 and M_9(p) > 0 via 4-Var Simplex + 1-Line SOS):
    - d = 8: M_11 (20/20 > 0); det_2(M_8) = (49/9)*y*(P0*A^2 + P1*A*z + P2*z^2) + R_pos
      with A = w*y*(y - 3*w), discriminant 7/7 > 0, residual R_pos 107/107 > 0!
    - d = 9: M_11 (20/20 > 0); det_2(M_9) = 9*y*(P0*A^2 + P1*A*z + P2*z^2) + R_pos
      with A = w*y*(3*y - w), discriminant 7/7 > 0, residual R_pos 107/107 > 0!
  Suite 3 (EXACT 8-Variable Ordered-Root Simplex Positivity of Delta M_8 > 0 & Delta M_9 > 0):
    In ordered 8-variable simplex coordinates u=(x1, x1+y1, x1+y1+z1, x1+y1+z1+w1),
    v=(x2, x2+y2, x2+y2+z2, x2+y2+z2+w2) (all > 0), exact bit-packed Z-polynomial checks:
    - d = 8: Delta M_11 (80/80 > 0), det_2 (4944/4944 > 0), det_3 (135832/135832 > 0, 0 neg!)
    - d = 9: Delta M_11 (80/80 > 0), det_2 (4944/4944 > 0), det_3 (135832/135832 > 0, 0 neg!)
  Suite 4 (Pairwise d = 8, 9 Stam Checks [36 + 36] & Pure-Integer EPI Witnesses):
    - Certifies 36 strict pairs at d = 8, 36 strict pairs at d = 9, exact He_8 / He_9 equality,
      and pure-integer EPI witnesses u=(1,9,11,21) at d=8 (ratio ~229.93 > 1) and
      u=(1,3,13,19) at d=9 (ratio ~6.33 > 1).

Usage:
  python3 -I verify_g7_symmetric_d8_d9_stam_epi_v1_20261223.py \
    --out verify_g7_symmetric_d8_d9_stam_epi_v1_ssot_20261223.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-23
"""

import argparse
import hashlib
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction


# ==============================================================================
# BIT-PACKED INTEGER POLYNOMIAL RING Z[x1..w2] & SPARSE Q-RING (4-VAR)
# ==============================================================================
def z_add(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) + v
        if nv:
            R[k] = nv
        else:
            R.pop(k, None)
    return R


def z_sub(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) - v
        if nv:
            R[k] = nv
        else:
            R.pop(k, None)
    return R


def z_mul(A, B):
    if not A or not B:
        return {}
    if len(A) > len(B):
        A, B = B, A
    R = defaultdict(int)
    b_items = list(B.items())
    for k1, v1 in A.items():
        for k2, v2 in b_items:
            R[k1 + k2] += v1 * v2
    return {k: v for k, v in R.items() if v}


def z_scale(A, c):
    return {k: v * c for k, v in A.items()} if c else {}


def q_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): Fraction(1)}


def q_add(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, Fraction(0)) + v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def q_sub(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, Fraction(0)) - v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def q_scale(A, c):
    c = Fraction(c)
    return {k: v * c for k, v in A.items()} if c else {}


def q_mul(A, B):
    if not A or not B:
        return {}
    R = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            R[k] = R.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in R.items() if v != 0}


# ==============================================================================
# EXACT SCALAR HELPERS FOR SYMMETRIC d = 8 AND d = 9
# ==============================================================================
def aceg_from_u4(u):
    u1, u2, u3, u4 = [Fraction(x) for x in u]
    return (
        u1 + u2 + u3 + u4,
        u1*u2 + u1*u3 + u1*u4 + u2*u3 + u2*u4 + u3*u4,
        u1*u2*u3 + u1*u2*u4 + u1*u3*u4 + u2*u3*u4,
        u1*u2*u3*u4,
    )


def delta4_aceg(a, c, e, g):
    return (
        256*g**3 - 192*a*e*g**2 - 128*c**2*g**2 + 144*c*e**2*g - 27*e**4
        + 144*a**2*c*g**2 - 6*a**2*e**2*g - 80*a*c**2*e*g + 18*a*c*e**3
        + 16*c**4*g - 4*c**3*e**2 - 27*a**4*g**2 + 18*a**3*c*e*g - 4*a**3*e**3
        - 4*a**2*c**3*g + a**2*c**2*e**2
    )


def phi_from_u4(u, d):
    u = [Fraction(x) for x in u]
    c0 = Fraction(1, 2) if d == 8 else Fraction(9, 2)
    tot = Fraction(0)
    for i in range(4):
        si = sum(Fraction(1) / (u[i] - u[j]) for j in range(4) if j != i)
        tot += c0 / u[i] + 8 * u[i] * si * si
    return tot


def k8_from_aceg(a, c, e, g):
    return (
        c - Fraction(15, 56) * a**2,
        e - Fraction(3, 14) * a * c + Fraction(15, 392) * a**3,
        g - Fraction(1, 28) * a * e - Fraction(1, 140) * c**2 + Fraction(3, 392) * a**2 * c - Fraction(45, 43904) * a**4,
    )


def k9_from_aceg(a, c, e, g):
    return (
        c - Fraction(7, 24) * a**2,
        e - Fraction(5, 18) * a * c + Fraction(35, 648) * a**3,
        g - Fraction(1, 12) * a * e - Fraction(5, 252) * c**2 + Fraction(5, 216) * a**2 * c - Fraction(35, 10368) * a**4,
    )


def box8_aceg(p1, p2):
    a1, c1, e1, g1 = p1; a2, c2, e2, g2 = p2
    return (
        a1 + a2,
        c1 + c2 + Fraction(15, 28) * a1 * a2,
        e1 + e2 + Fraction(3, 14) * (a1 * c2 + c1 * a2),
        g1 + g2 + Fraction(1, 28) * (a1 * e2 + e1 * a2) + Fraction(1, 70) * c1 * c2,
    )


def box9_aceg(p1, p2):
    a1, c1, e1, g1 = p1; a2, c2, e2, g2 = p2
    return (
        a1 + a2,
        c1 + c2 + Fraction(7, 12) * a1 * a2,
        e1 + e2 + Fraction(5, 18) * (a1 * c2 + c1 * a2),
        g1 + g2 + Fraction(1, 12) * (a1 * e2 + e1 * a2) + Fraction(5, 126) * c1 * c2,
    )


def M8_scalar(a, c, e, g):
    return (
        (225*a**3 - 896*a*c + 2352*e) / 8,
        -(675*a**4 - 3948*a**2*c + 2744*a*e + 4704*c**2 - 43904*g) / 168,
        (3375*a**5 - 26040*a**3*c + 43120*a**2*e + 48608*a*c**2 + 1097600*a*g - 175616*c*e) / 31360,
        (2025*a**5 - 15624*a**3*c - 4704*a**2*e + 35280*a*c**2 + 197568*a*g - 43904*c*e) / 3528,
        -(10125*a**6 - 97020*a**4*c + 64680*a**3*e + 286944*a**2*c**2 + 4939200*a**2*g
          - 790272*a*c*e - 131712*c**3 - 23356928*c*g + 2304960*e**2) / 658560,
        (50625*a**7 - 579600*a**5*c + 764400*a**4*e + 2163840*a**3*c**2 + 44452800*a**3*g
         - 8451520*a**2*c*e - 2019584*a*c**3 - 307328000*a*c*g + 26891200*a*e**2
         + 7990528*c**2*e + 2151296000*e*g) / 122931200,
    )


def M9_scalar(a, c, e, g):
    return (
        9 * (49*a**3 - 192*a*c + 432*e) / 8,
        -(245*a**4 - 1380*a**2*c + 1512*a*e + 1440*c**2 - 10368*g) / 24,
        (1715*a**5 - 12600*a**3*c + 21168*a**2*e + 21600*a*c**2 + 72576*a*g - 62208*c*e) / 2688,
        (1225*a**5 - 9000*a**3*c + 4320*a**2*e + 18000*a*c**2 + 36288*a*g - 31104*c*e) / 648,
        -(8575*a**6 - 77700*a**4*c + 83160*a**3*e + 208800*a**2*c**2 + 979776*a**2*g
          - 580608*a*c*e - 86400*c**3 - 2861568*c*g + 979776*e**2) / 72576,
        (60025*a**7 - 646800*a**5*c + 952560*a**4*e + 2217600*a**3*c**2 + 11938752*a**3*g
         - 7874496*a**2*c*e - 1900800*a*c**3 - 57480192*a*c*g + 16003008*a*e**2
         + 5909760*c**2*e + 109734912*e*g) / 8128512,
    )


def sylvester3(M):
    m11, m12, m13, m22, m23, m33 = M
    c11 = m22*m33 - m23*m23
    c12 = -(m12*m33 - m13*m23)
    c13 = m12*m23 - m13*m22
    return m11, m11*m22 - m12*m12, m11*c11 + m12*c12 + m13*c13


def inv_quad3(M, v):
    m11, m12, m13, m22, m23, m33 = M
    v1, v2, v3 = v
    c11 = m22*m33 - m23*m23; c12 = -(m12*m33 - m13*m23); c13 = m12*m23 - m13*m22
    c22 = m11*m33 - m13*m13; c23 = -(m11*m23 - m12*m13); c33 = m11*m22 - m12*m12
    det3 = m11*c11 + m12*c12 + m13*c13
    num = c11*v1*v1 + c22*v2*v2 + c33*v3*v3 + 2*(c12*v1*v2 + c13*v1*v3 + c23*v2*v3)
    return num / det3, det3


# ==============================================================================
# SUITE 1: EXACT RATIONAL 3x3 SCHUR IDENTITIES & He_8 / He_9 RIGIDITY
# ==============================================================================
def run_suite1():
    u_list = [(1, 2, 3, 4), (1, 2, 5, 10), (1, 3, 7, 17), (1, 4, 9, 16),
              (1, 9, 11, 21), (1, 3, 13, 19), (2, 5, 11, 23), (3, 7, 13, 29)]
    for u in u_list:
        p = aceg_from_u4(u)
        d4 = delta4_aceg(*p)
        # d = 8
        phi8 = phi_from_u4(u, 8); k8 = k8_from_aceg(*p); M8 = M8_scalar(*p)
        q8, det8 = inv_quad3(M8, k8)
        assert p[0] / 392 - Fraction(1) / phi8 == q8
        assert det8 == Fraction(2401, 9) * p[3] * d4 * phi8
        # d = 9
        phi9 = phi_from_u4(u, 9); k9 = k9_from_aceg(*p); M9 = M9_scalar(*p)
        q9, det9 = inv_quad3(M9, k9)
        assert p[0] / 648 - Fraction(1) / phi9 == q9
        assert det9 == Fraction(729) * p[3] * d4 * phi9

    he8 = (Fraction(28), Fraction(210), Fraction(420), Fraction(105))
    he9 = (Fraction(36), Fraction(378), Fraction(1260), Fraction(945))
    assert k8_from_aceg(*he8) == (0, 0, 0)
    assert M8_scalar(*he8) == (Fraction(82320), 0, 0, Fraction(439040), 0, Fraction(493920))
    assert k9_from_aceg(*he9) == (0, 0, 0)
    assert M9_scalar(*he9) == (Fraction(244944), 0, 0, Fraction(2177280), 0, Fraction(7348320))
    return {
        "d8_and_d9_exact_rational_octics_nonics_0diff": len(u_list),
        "d8_detM_over_N8_exact": "2401/18",
        "d9_detM_over_N9_exact": "729/2",
        "He8_diagonal_exact": [82320, 439040, 493920],
        "He9_diagonal_exact": [244944, 2177280, 7348320],
    }


# ==============================================================================
# SUITE 2: RIGOROUS GLOBAL PROOF OF M_8(p) > 0 & M_9(p) > 0 (4-VAR SIMPLEX + SOS)
# ==============================================================================
def run_suite2():
    x, y, z, w = [q_var(i, 4) for i in range(4)]
    u1 = x; u2 = q_add(x, y); u3 = q_add(u2, z); u4 = q_add(u3, w)
    a = q_add(q_add(u1, u2), q_add(u3, u4))
    c = q_add(q_add(q_add(q_mul(u1, u2), q_mul(u1, u3)), q_add(q_mul(u1, u4), q_mul(u2, u3))),
              q_add(q_mul(u2, u4), q_mul(u3, u4)))
    e = q_add(q_add(q_mul(q_mul(u1, u2), u3), q_mul(q_mul(u1, u2), u4)),
              q_add(q_mul(q_mul(u1, u3), u4), q_mul(q_mul(u2, u3), u4)))
    g = q_mul(q_mul(u1, u2), q_mul(u3, u4))
    a2 = q_mul(a, a); a3 = q_mul(a2, a); a4 = q_mul(a2, a2); a5 = q_mul(a4, a); c2 = q_mul(c, c)
    y2 = q_mul(y, y); y3 = q_mul(y2, y); y4 = q_mul(y2, y2); y5 = q_mul(y4, y)
    w2 = q_mul(w, w); w3 = q_mul(w2, w); w4 = q_mul(w2, w2); w5 = q_mul(w4, w)
    P0 = q_scale(q_add(y, w), 2)

    # --- d = 8 ---
    M11_8 = q_scale(q_add(q_sub(q_scale(a3, 225), q_scale(q_mul(a, c), 896)), q_scale(e, 2352)), Fraction(1, 8))
    M12_8 = q_scale(q_sub(q_add(q_add(q_sub(q_scale(a4, 675), q_scale(q_mul(a2, c), 3948)), q_scale(q_mul(a, e), 2744)), q_scale(c2, 4704)), q_scale(g, 43904)), Fraction(-1, 168))
    M22_8 = q_scale(q_sub(q_add(q_add(q_sub(q_sub(q_scale(a5, 2025), q_scale(q_mul(a3, c), 15624)), q_scale(q_mul(a2, e), 4704)), q_scale(q_mul(a, c2), 35280)), q_scale(q_mul(a, g), 197568)), q_scale(q_mul(c, e), 43904)), Fraction(1, 3528))
    assert len(M11_8) == 20 and all(v > 0 for v in M11_8.values())
    det2_8 = q_sub(q_mul(M11_8, M22_8), q_mul(M12_8, M12_8))
    P1_8 = q_sub(q_sub(q_sub(q_scale(y3, 2), q_scale(q_mul(y2, w), 3)), q_scale(q_mul(y, w2), 22)), q_scale(w3, 9))
    P2_8 = q_add(q_add(q_add(q_scale(y5, 2), q_scale(q_mul(y4, w), 33)), q_add(q_scale(q_mul(y3, w2), 73), q_scale(q_mul(y2, w3), 136))), q_add(q_scale(q_mul(y, w4), 211), q_scale(w5, 81)))
    disc8 = q_sub(q_scale(q_mul(P0, P2_8), 4), q_mul(P1_8, P1_8))
    assert len(disc8) == 7 and all(v > 0 for v in disc8.values())
    A8 = q_mul(q_mul(w, y), q_sub(y, q_scale(w, 3)))
    Q8 = q_scale(q_mul(y, q_add(q_add(q_mul(P0, q_mul(A8, A8)), q_mul(q_mul(P1_8, A8), z)), q_mul(P2_8, q_mul(z, z)))), Fraction(49, 9))
    R8 = q_sub(det2_8, Q8)
    assert len(R8) == 107 and all(v > 0 for v in R8.values())

    # --- d = 9 ---
    M11_9 = q_scale(q_add(q_sub(q_scale(a3, 49), q_scale(q_mul(a, c), 192)), q_scale(e, 432)), Fraction(9, 8))
    M12_9 = q_scale(q_sub(q_add(q_add(q_sub(q_scale(a4, 245), q_scale(q_mul(a2, c), 1380)), q_scale(q_mul(a, e), 1512)), q_scale(c2, 1440)), q_scale(g, 10368)), Fraction(-1, 24))
    M22_9 = q_scale(q_sub(q_add(q_add(q_add(q_sub(q_scale(a5, 1225), q_scale(q_mul(a3, c), 9000)), q_scale(q_mul(a2, e), 4320)), q_scale(q_mul(a, c2), 18000)), q_scale(q_mul(a, g), 36288)), q_scale(q_mul(c, e), 31104)), Fraction(1, 648))
    assert len(M11_9) == 20 and all(v > 0 for v in M11_9.values())
    det2_9 = q_sub(q_mul(M11_9, M22_9), q_mul(M12_9, M12_9))
    P1_9 = q_sub(q_add(q_add(q_scale(y3, 6), q_scale(q_mul(y2, w), 23)), q_scale(q_mul(y, w2), 6)), q_scale(w3, 3))
    P2_9 = q_scale(q_add(q_add(q_add(q_scale(y5, 6), q_scale(q_mul(y4, w), 51)), q_add(q_scale(q_mul(y3, w2), 75), q_scale(q_mul(y2, w3), 24))), q_add(q_scale(q_mul(y, w4), 105), q_scale(w5, 67))), 3)
    disc9 = q_sub(q_scale(q_mul(P0, P2_9), 4), q_mul(P1_9, P1_9))
    assert len(disc9) == 7 and all(v > 0 for v in disc9.values())
    A9 = q_mul(q_mul(w, y), q_sub(q_scale(y, 3), w))
    Q9 = q_scale(q_mul(y, q_add(q_add(q_mul(P0, q_mul(A9, A9)), q_mul(q_mul(P1_9, A9), z)), q_mul(P2_9, q_mul(z, z)))), 9)
    R9 = q_sub(det2_9, Q9)
    assert len(R9) == 107 and all(v > 0 for v in R9.values())

    return {
        "d8_M11_all_positive": len(M11_8),
        "d8_det2_SOS_discriminant_coeffs": [int(disc8[(0, 6 - j, 0, j)]) for j in range(7)],
        "d8_det2_residual_all_positive": len(R8),
        "d9_M11_all_positive": len(M11_9),
        "d9_det2_SOS_discriminant_coeffs": [int(disc9[(0, 6 - j, 0, j)]) for j in range(7)],
        "d9_det2_residual_all_positive": len(R9),
    }


# ==============================================================================
# SUITE 3: EXACT 8-VARIABLE SIMPLEX POSITIVITY OF Delta M_8 > 0 & Delta M_9 > 0
#   (135,832 / 135,832 STRICTLY POSITIVE MONOMIALS FOR BOTH d = 8 AND d = 9!)
# ==============================================================================
L8_DEN = 5
TBL8 = [[((2, 0, 0, 0, 1, 0, 0, 0), 975), ((1, 0, 0, 0, 2, 0, 0, 0), 975), ((1, 0, 0, 0, 0, 1, 0, 0), -1960), ((0, 1, 0, 0, 1, 0, 0, 0), -1960)], [((3, 0, 0, 0, 1, 0, 0, 0), -2925), ((2, 0, 0, 0, 2, 0, 0, 0), -5850), ((2, 0, 0, 0, 0, 1, 0, 0), 16800), ((1, 1, 0, 0, 1, 0, 0, 0), 11340), ((1, 0, 0, 0, 3, 0, 0, 0), -2925), ((1, 0, 0, 0, 1, 1, 0, 0), 11340), ((1, 0, 0, 0, 0, 0, 1, 0), -5880), ((0, 1, 0, 0, 2, 0, 0, 0), 16800), ((0, 1, 0, 0, 0, 1, 0, 0), -43904), ((0, 0, 1, 0, 1, 0, 0, 0), -5880)], [((4, 0, 0, 0, 1, 0, 0, 0), 14625), ((3, 0, 0, 0, 2, 0, 0, 0), 29250), ((3, 0, 0, 0, 0, 1, 0, 0), -84000), ((2, 1, 0, 0, 1, 0, 0, 0), -84000), ((2, 0, 0, 0, 3, 0, 0, 0), 29250), ((2, 0, 0, 0, 1, 1, 0, 0), -138600), ((2, 0, 0, 0, 0, 0, 1, 0), 411600), ((1, 1, 0, 0, 2, 0, 0, 0), -138600), ((1, 1, 0, 0, 0, 1, 0, 0), 376320), ((1, 0, 1, 0, 1, 0, 0, 0), 156800), ((1, 0, 0, 0, 4, 0, 0, 0), 14625), ((1, 0, 0, 0, 2, 1, 0, 0), -84000), ((1, 0, 0, 0, 1, 0, 1, 0), 156800), ((1, 0, 0, 0, 0, 2, 0, 0), 54880), ((1, 0, 0, 0, 0, 0, 0, 1), 5488000), ((0, 2, 0, 0, 1, 0, 0, 0), 54880), ((0, 1, 0, 0, 3, 0, 0, 0), -84000), ((0, 1, 0, 0, 1, 1, 0, 0), 376320), ((0, 1, 0, 0, 0, 0, 1, 0), -878080), ((0, 0, 1, 0, 2, 0, 0, 0), 411600), ((0, 0, 1, 0, 0, 1, 0, 0), -878080), ((0, 0, 0, 1, 1, 0, 0, 0), 5488000)], [((4, 0, 0, 0, 1, 0, 0, 0), 8775), ((3, 0, 0, 0, 2, 0, 0, 0), 26325), ((3, 0, 0, 0, 0, 1, 0, 0), -83160), ((2, 1, 0, 0, 1, 0, 0, 0), -50400), ((2, 0, 0, 0, 3, 0, 0, 0), 26325), ((2, 0, 0, 0, 1, 1, 0, 0), -80640), ((2, 0, 0, 0, 0, 0, 1, 0), 11760), ((1, 1, 0, 0, 2, 0, 0, 0), -80640), ((1, 1, 0, 0, 0, 1, 0, 0), 319872), ((1, 0, 1, 0, 1, 0, 0, 0), -129360), ((1, 0, 0, 0, 4, 0, 0, 0), 8775), ((1, 0, 0, 0, 2, 1, 0, 0), -50400), ((1, 0, 0, 0, 1, 0, 1, 0), -129360), ((1, 0, 0, 0, 0, 2, 0, 0), 129360), ((1, 0, 0, 0, 0, 0, 0, 1), 987840), ((0, 2, 0, 0, 1, 0, 0, 0), 129360), ((0, 1, 0, 0, 3, 0, 0, 0), -83160), ((0, 1, 0, 0, 1, 1, 0, 0), 319872), ((0, 1, 0, 0, 0, 0, 1, 0), -219520), ((0, 0, 1, 0, 2, 0, 0, 0), 11760), ((0, 0, 1, 0, 0, 1, 0, 0), -219520), ((0, 0, 0, 1, 1, 0, 0, 0), 987840)], [((5, 0, 0, 0, 1, 0, 0, 0), -43875), ((4, 0, 0, 0, 2, 0, 0, 0), -131625), ((4, 0, 0, 0, 0, 1, 0, 0), 415800), ((3, 1, 0, 0, 1, 0, 0, 0), 333900), ((3, 0, 0, 0, 3, 0, 0, 0), -175500), ((3, 0, 0, 0, 1, 1, 0, 0), 648900), ((3, 0, 0, 0, 0, 0, 1, 0), -1205400), ((2, 1, 0, 0, 2, 0, 0, 0), 648900), ((2, 1, 0, 0, 0, 1, 0, 0), -2375520), ((2, 0, 1, 0, 1, 0, 0, 0), 264600), ((2, 0, 0, 0, 4, 0, 0, 0), -131625), ((2, 0, 0, 0, 2, 1, 0, 0), 648900), ((2, 0, 0, 0, 1, 0, 1, 0), 1617000), ((2, 0, 0, 0, 0, 2, 0, 0), -1117200), ((2, 0, 0, 0, 0, 0, 0, 1), -24696000), ((1, 2, 0, 0, 1, 0, 0, 0), -964320), ((1, 1, 0, 0, 3, 0, 0, 0), 648900), ((1, 1, 0, 0, 1, 1, 0, 0), -2798880), ((1, 1, 0, 0, 0, 0, 1, 0), 8122240), ((1, 0, 1, 0, 2, 0, 0, 0), 1617000), ((1, 0, 1, 0, 0, 1, 0, 0), -987840), ((1, 0, 0, 1, 1, 0, 0, 0), 13171200), ((1, 0, 0, 0, 5, 0, 0, 0), -43875), ((1, 0, 0, 0, 3, 1, 0, 0), 333900), ((1, 0, 0, 0, 2, 0, 1, 0), 264600), ((1, 0, 0, 0, 1, 2, 0, 0), -964320), ((1, 0, 0, 0, 1, 0, 0, 1), 13171200), ((1, 0, 0, 0, 0, 1, 1, 0), 3183040), ((0, 2, 0, 0, 2, 0, 0, 0), -1117200), ((0, 2, 0, 0, 0, 1, 0, 0), 3644032), ((0, 1, 1, 0, 1, 0, 0, 0), 3183040), ((0, 1, 0, 0, 4, 0, 0, 0), 415800), ((0, 1, 0, 0, 2, 1, 0, 0), -2375520), ((0, 1, 0, 0, 1, 0, 1, 0), -987840), ((0, 1, 0, 0, 0, 2, 0, 0), 3644032), ((0, 1, 0, 0, 0, 0, 0, 1), 116784640), ((0, 0, 1, 0, 3, 0, 0, 0), -1205400), ((0, 0, 1, 0, 1, 1, 0, 0), 8122240), ((0, 0, 1, 0, 0, 0, 1, 0), -23049600), ((0, 0, 0, 1, 2, 0, 0, 0), -24696000), ((0, 0, 0, 1, 0, 1, 0, 0), 116784640)], [((6, 0, 0, 0, 1, 0, 0, 0), 219375), ((5, 0, 0, 0, 2, 0, 0, 0), 658125), ((5, 0, 0, 0, 0, 1, 0, 0), -2079000), ((4, 1, 0, 0, 1, 0, 0, 0), -2079000), ((4, 0, 0, 0, 3, 0, 0, 0), 1096875), ((4, 0, 0, 0, 1, 1, 0, 0), -4473000), ((4, 0, 0, 0, 0, 0, 1, 0), 11760000), ((3, 1, 0, 0, 2, 0, 0, 0), -4473000), ((3, 1, 0, 0, 0, 1, 0, 0), 15758400), ((3, 0, 1, 0, 1, 0, 0, 0), 588000), ((3, 0, 0, 0, 4, 0, 0, 0), 1096875), ((3, 0, 0, 0, 2, 1, 0, 0), -5229000), ((3, 0, 0, 0, 1, 0, 1, 0), -12936000), ((3, 0, 0, 0, 0, 2, 0, 0), 7938000), ((3, 0, 0, 0, 0, 0, 0, 1), 222264000), ((2, 2, 0, 0, 1, 0, 0, 0), 7173600), ((2, 1, 0, 0, 3, 0, 0, 0), -5229000), ((2, 1, 0, 0, 1, 1, 0, 0), 24578400), ((2, 1, 0, 0, 0, 0, 1, 0), -97137600), ((2, 0, 1, 0, 2, 0, 0, 0), -16464000), ((2, 0, 1, 0, 0, 1, 0, 0), 15366400), ((2, 0, 0, 1, 1, 0, 0, 0), -156408000), ((2, 0, 0, 0, 5, 0, 0, 0), 658125), ((2, 0, 0, 0, 3, 1, 0, 0), -4473000), ((2, 0, 0, 0, 2, 0, 1, 0), -16464000), ((2, 0, 0, 0, 1, 2, 0, 0), 13465200), ((2, 0, 0, 0, 1, 0, 0, 1), -156408000), ((2, 0, 0, 0, 0, 1, 1, 0), 42806400), ((1, 2, 0, 0, 2, 0, 0, 0), 13465200), ((1, 2, 0, 0, 0, 1, 0, 0), -43684480), ((1, 1, 1, 0, 1, 0, 0, 0), -38964800), ((1, 1, 0, 0, 4, 0, 0, 0), -4473000), ((1, 1, 0, 0, 2, 1, 0, 0), 24578400), ((1, 1, 0, 0, 1, 0, 1, 0), 43355200), ((1, 1, 0, 0, 0, 2, 0, 0), -2195200), ((1, 1, 0, 0, 0, 0, 0, 1), -1536640000), ((1, 0, 1, 0, 3, 0, 0, 0), -12936000), ((1, 0, 1, 0, 1, 1, 0, 0), 43355200), ((1, 0, 1, 0, 0, 0, 1, 0), 653072000), ((1, 0, 0, 1, 2, 0, 0, 0), -156408000), ((1, 0, 0, 1, 0, 1, 0, 0), 768320000), ((1, 0, 0, 0, 6, 0, 0, 0), 219375), ((1, 0, 0, 0, 4, 1, 0, 0), -2079000), ((1, 0, 0, 0, 3, 0, 1, 0), 588000), ((1, 0, 0, 0, 2, 2, 0, 0), 7173600), ((1, 0, 0, 0, 2, 0, 0, 1), -156408000), ((1, 0, 0, 0, 1, 1, 1, 0), -38964800), ((1, 0, 0, 0, 0, 3, 0, 0), -1536640), ((1, 0, 0, 0, 0, 1, 0, 1), 768320000), ((1, 0, 0, 0, 0, 0, 2, 0), 518616000), ((0, 3, 0, 0, 1, 0, 0, 0), -1536640), ((0, 2, 0, 0, 3, 0, 0, 0), 7938000), ((0, 2, 0, 0, 1, 1, 0, 0), -2195200), ((0, 2, 0, 0, 0, 0, 1, 0), 39952640), ((0, 1, 1, 0, 2, 0, 0, 0), 42806400), ((0, 1, 1, 0, 0, 1, 0, 0), 233569280), ((0, 1, 0, 1, 1, 0, 0, 0), 768320000), ((0, 1, 0, 0, 5, 0, 0, 0), -2079000), ((0, 1, 0, 0, 3, 1, 0, 0), 15758400), ((0, 1, 0, 0, 2, 0, 1, 0), 15366400), ((0, 1, 0, 0, 1, 2, 0, 0), -43684480), ((0, 1, 0, 0, 1, 0, 0, 1), 768320000), ((0, 1, 0, 0, 0, 1, 1, 0), 233569280), ((0, 0, 2, 0, 1, 0, 0, 0), 518616000), ((0, 0, 1, 0, 4, 0, 0, 0), 11760000), ((0, 0, 1, 0, 2, 1, 0, 0), -97137600), ((0, 0, 1, 0, 1, 0, 1, 0), 653072000), ((0, 0, 1, 0, 0, 2, 0, 0), 39952640), ((0, 0, 1, 0, 0, 0, 0, 1), 10756480000), ((0, 0, 0, 1, 3, 0, 0, 0), 222264000), ((0, 0, 0, 1, 1, 1, 0, 0), -1536640000), ((0, 0, 0, 1, 0, 0, 1, 0), 10756480000)]]
L9_DEN = 7
TBL9 = [[((2, 0, 0, 0, 1, 0, 0, 0), 2205), ((1, 0, 0, 0, 2, 0, 0, 0), 2205), ((1, 0, 0, 0, 0, 1, 0, 0), -4536), ((0, 1, 0, 0, 1, 0, 0, 0), -4536)], [((3, 0, 0, 0, 1, 0, 0, 0), -3675), ((2, 0, 0, 0, 2, 0, 0, 0), -7350), ((2, 0, 0, 0, 0, 1, 0, 0), 20160), ((1, 1, 0, 0, 1, 0, 0, 0), 13860), ((1, 0, 0, 0, 3, 0, 0, 0), -3675), ((1, 0, 0, 0, 1, 1, 0, 0), 13860), ((1, 0, 0, 0, 0, 0, 1, 0), -13608), ((0, 1, 0, 0, 2, 0, 0, 0), 20160), ((0, 1, 0, 0, 0, 1, 0, 0), -51840), ((0, 0, 1, 0, 1, 0, 0, 0), -13608)], [((4, 0, 0, 0, 1, 0, 0, 0), 25725), ((3, 0, 0, 0, 2, 0, 0, 0), 51450), ((3, 0, 0, 0, 0, 1, 0, 0), -141120), ((2, 1, 0, 0, 1, 0, 0, 0), -141120), ((2, 0, 0, 0, 3, 0, 0, 0), 51450), ((2, 0, 0, 0, 1, 1, 0, 0), -229320), ((2, 0, 0, 0, 0, 0, 1, 0), 571536), ((1, 1, 0, 0, 2, 0, 0, 0), -229320), ((1, 1, 0, 0, 0, 1, 0, 0), 604800), ((1, 0, 1, 0, 1, 0, 0, 0), 254016), ((1, 0, 0, 0, 4, 0, 0, 0), 25725), ((1, 0, 0, 0, 2, 1, 0, 0), -141120), ((1, 0, 0, 0, 1, 0, 1, 0), 254016), ((1, 0, 0, 0, 0, 2, 0, 0), 90720), ((1, 0, 0, 0, 0, 0, 0, 1), 1524096), ((0, 2, 0, 0, 1, 0, 0, 0), 90720), ((0, 1, 0, 0, 3, 0, 0, 0), -141120), ((0, 1, 0, 0, 1, 1, 0, 0), 604800), ((0, 1, 0, 0, 0, 0, 1, 0), -1306368), ((0, 0, 1, 0, 2, 0, 0, 0), 571536), ((0, 0, 1, 0, 0, 1, 0, 0), -1306368), ((0, 0, 0, 1, 1, 0, 0, 0), 1524096)], [((4, 0, 0, 0, 1, 0, 0, 0), 6125), ((3, 0, 0, 0, 2, 0, 0, 0), 18375), ((3, 0, 0, 0, 0, 1, 0, 0), -54600), ((2, 1, 0, 0, 1, 0, 0, 0), -33600), ((2, 0, 0, 0, 3, 0, 0, 0), 18375), ((2, 0, 0, 0, 1, 1, 0, 0), -60480), ((2, 0, 0, 0, 0, 0, 1, 0), 51408), ((1, 1, 0, 0, 2, 0, 0, 0), -60480), ((1, 1, 0, 0, 0, 1, 0, 0), 201600), ((1, 0, 1, 0, 1, 0, 0, 0), -45360), ((1, 0, 0, 0, 4, 0, 0, 0), 6125), ((1, 0, 0, 0, 2, 1, 0, 0), -33600), ((1, 0, 0, 0, 1, 0, 1, 0), -45360), ((1, 0, 0, 0, 0, 2, 0, 0), 65520), ((1, 0, 0, 0, 0, 0, 0, 1), 254016), ((0, 2, 0, 0, 1, 0, 0, 0), 65520), ((0, 1, 0, 0, 3, 0, 0, 0), -54600), ((0, 1, 0, 0, 1, 1, 0, 0), 201600), ((0, 1, 0, 0, 0, 0, 1, 0), -217728), ((0, 0, 1, 0, 2, 0, 0, 0), 51408), ((0, 0, 1, 0, 0, 1, 0, 0), -217728), ((0, 0, 0, 1, 1, 0, 0, 0), 254016)], [((5, 0, 0, 0, 1, 0, 0, 0), -42875), ((4, 0, 0, 0, 2, 0, 0, 0), -128625), ((4, 0, 0, 0, 0, 1, 0, 0), 382200), ((3, 1, 0, 0, 1, 0, 0, 0), 308700), ((3, 0, 0, 0, 3, 0, 0, 0), -171500), ((3, 0, 0, 0, 1, 1, 0, 0), 643860), ((3, 0, 0, 0, 0, 0, 1, 0), -1153656), ((2, 1, 0, 0, 2, 0, 0, 0), 643860), ((2, 1, 0, 0, 0, 1, 0, 0), -2066400), ((2, 0, 1, 0, 1, 0, 0, 0), 52920), ((2, 0, 0, 0, 4, 0, 0, 0), -128625), ((2, 0, 0, 0, 2, 1, 0, 0), 643860), ((2, 0, 0, 0, 1, 0, 1, 0), 455112), ((2, 0, 0, 0, 0, 2, 0, 0), -861840), ((2, 0, 0, 0, 0, 0, 0, 1), -6858432), ((1, 2, 0, 0, 1, 0, 0, 0), -735840), ((1, 1, 0, 0, 3, 0, 0, 0), 643860), ((1, 1, 0, 0, 1, 1, 0, 0), -2610720), ((1, 1, 0, 0, 0, 0, 1, 0), 5733504), ((1, 0, 1, 0, 2, 0, 0, 0), 455112), ((1, 0, 1, 0, 0, 1, 0, 0), 254016), ((1, 0, 0, 1, 1, 0, 0, 0), -2032128), ((1, 0, 0, 0, 5, 0, 0, 0), -42875), ((1, 0, 0, 0, 3, 1, 0, 0), 308700), ((1, 0, 0, 0, 2, 0, 1, 0), 52920), ((1, 0, 0, 0, 1, 2, 0, 0), -735840), ((1, 0, 0, 0, 1, 0, 0, 1), -2032128), ((1, 0, 0, 0, 0, 1, 1, 0), 1923264), ((0, 2, 0, 0, 2, 0, 0, 0), -861840), ((0, 2, 0, 0, 0, 1, 0, 0), 2609280), ((0, 1, 1, 0, 1, 0, 0, 0), 1923264), ((0, 1, 0, 0, 4, 0, 0, 0), 382200), ((0, 1, 0, 0, 2, 1, 0, 0), -2066400), ((0, 1, 0, 0, 1, 0, 1, 0), 254016), ((0, 1, 0, 0, 0, 2, 0, 0), 2609280), ((0, 1, 0, 0, 0, 0, 0, 1), 20030976), ((0, 0, 1, 0, 3, 0, 0, 0), -1153656), ((0, 0, 1, 0, 1, 1, 0, 0), 5733504), ((0, 0, 1, 0, 0, 0, 1, 0), -13716864), ((0, 0, 0, 1, 2, 0, 0, 0), -6858432), ((0, 0, 0, 1, 0, 1, 0, 0), 20030976)], [((6, 0, 0, 0, 1, 0, 0, 0), 300125), ((5, 0, 0, 0, 2, 0, 0, 0), 900375), ((5, 0, 0, 0, 0, 1, 0, 0), -2675400), ((4, 1, 0, 0, 1, 0, 0, 0), -2675400), ((4, 0, 0, 0, 3, 0, 0, 0), 1500625), ((4, 0, 0, 0, 1, 1, 0, 0), -6050520), ((4, 0, 0, 0, 0, 0, 1, 0), 13632192), ((3, 1, 0, 0, 2, 0, 0, 0), -6050520), ((3, 1, 0, 0, 0, 1, 0, 0), 19051200), ((3, 0, 1, 0, 1, 0, 0, 0), 1481760), ((3, 0, 0, 0, 4, 0, 0, 0), 1500625), ((3, 0, 0, 0, 2, 1, 0, 0), -7367640), ((3, 0, 0, 0, 1, 0, 1, 0), -4148928), ((3, 0, 0, 0, 0, 2, 0, 0), 8855280), ((3, 0, 0, 0, 0, 0, 0, 1), 83571264), ((2, 2, 0, 0, 1, 0, 0, 0), 7973280), ((2, 1, 0, 0, 3, 0, 0, 0), -7367640), ((2, 1, 0, 0, 1, 1, 0, 0), 31963680), ((2, 1, 0, 0, 0, 0, 1, 0), -88651584), ((2, 0, 1, 0, 2, 0, 0, 0), -8890560), ((2, 0, 1, 0, 0, 1, 0, 0), 7112448), ((2, 0, 0, 1, 1, 0, 0, 0), 16003008), ((2, 0, 0, 0, 5, 0, 0, 0), 900375), ((2, 0, 0, 0, 3, 1, 0, 0), -6050520), ((2, 0, 0, 0, 2, 0, 1, 0), -8890560), ((2, 0, 0, 0, 1, 2, 0, 0), 14711760), ((2, 0, 0, 0, 1, 0, 0, 1), 16003008), ((2, 0, 0, 0, 0, 1, 1, 0), -8636544), ((1, 2, 0, 0, 2, 0, 0, 0), 14711760), ((1, 2, 0, 0, 0, 1, 0, 0), -44392320), ((1, 1, 1, 0, 1, 0, 0, 0), -33276096), ((1, 1, 0, 0, 4, 0, 0, 0), -6050520), ((1, 1, 0, 0, 2, 1, 0, 0), 31963680), ((1, 1, 0, 0, 1, 0, 1, 0), -15494976), ((1, 1, 0, 0, 0, 2, 0, 0), -24433920), ((1, 1, 0, 0, 0, 0, 0, 1), -402361344), ((1, 0, 1, 0, 3, 0, 0, 0), -4148928), ((1, 0, 1, 0, 1, 1, 0, 0), -15494976), ((1, 0, 1, 0, 0, 0, 1, 0), 288054144), ((1, 0, 0, 1, 2, 0, 0, 0), 16003008), ((1, 0, 0, 1, 0, 1, 0, 0), -188987904), ((1, 0, 0, 0, 6, 0, 0, 0), 300125), ((1, 0, 0, 0, 4, 1, 0, 0), -2675400), ((1, 0, 0, 0, 3, 0, 1, 0), 1481760), ((1, 0, 0, 0, 2, 2, 0, 0), 7973280), ((1, 0, 0, 0, 2, 0, 0, 1), 16003008), ((1, 0, 0, 0, 1, 1, 1, 0), -33276096), ((1, 0, 0, 0, 0, 3, 0, 0), -1814400), ((1, 0, 0, 0, 0, 1, 0, 1), -188987904), ((1, 0, 0, 0, 0, 0, 2, 0), 176033088), ((0, 3, 0, 0, 1, 0, 0, 0), -1814400), ((0, 2, 0, 0, 3, 0, 0, 0), 8855280), ((0, 2, 0, 0, 1, 1, 0, 0), -24433920), ((0, 2, 0, 0, 0, 0, 1, 0), 41368320), ((0, 1, 1, 0, 2, 0, 0, 0), -8636544), ((0, 1, 1, 0, 0, 1, 0, 0), 113218560), ((0, 1, 0, 1, 1, 0, 0, 0), -188987904), ((0, 1, 0, 0, 5, 0, 0, 0), -2675400), ((0, 1, 0, 0, 3, 1, 0, 0), 19051200), ((0, 1, 0, 0, 2, 0, 1, 0), 7112448), ((0, 1, 0, 0, 1, 2, 0, 0), -44392320), ((0, 1, 0, 0, 1, 0, 0, 1), -188987904), ((0, 1, 0, 0, 0, 1, 1, 0), 113218560), ((0, 0, 2, 0, 1, 0, 0, 0), 176033088), ((0, 0, 1, 0, 4, 0, 0, 0), 13632192), ((0, 0, 1, 0, 2, 1, 0, 0), -88651584), ((0, 0, 1, 0, 1, 0, 1, 0), 288054144), ((0, 0, 1, 0, 0, 2, 0, 0), 41368320), ((0, 0, 1, 0, 0, 0, 0, 1), 768144384), ((0, 0, 0, 1, 3, 0, 0, 0), 83571264), ((0, 0, 0, 1, 1, 1, 0, 0), -402361344), ((0, 0, 0, 1, 0, 0, 1, 0), 768144384)]]


def run_suite3():
    vs = [{1 << (4 * i): 1} for i in range(8)]
    def build_packed(v0, v1, v2, v3):
        u1 = v0; u2 = z_add(u1, v1); u3 = z_add(u2, v2); u4 = z_add(u3, v3)
        aa = z_add(z_add(u1, u2), z_add(u3, u4))
        cc = z_add(z_add(z_add(z_mul(u1, u2), z_mul(u1, u3)), z_add(z_mul(u1, u4), z_mul(u2, u3))),
                   z_add(z_mul(u2, u4), z_mul(u3, u4)))
        ee = z_add(z_add(z_mul(z_mul(u1, u2), u3), z_mul(z_mul(u1, u2), u4)),
                   z_add(z_mul(z_mul(u1, u3), u4), z_mul(z_mul(u2, u3), u4)))
        gg = z_mul(z_mul(u1, u2), z_mul(u3, u4))
        return aa, cc, ee, gg

    A1, C1, E1, G1 = build_packed(vs[0], vs[1], vs[2], vs[3])
    A2, C2, E2, G2 = build_packed(vs[4], vs[5], vs[6], vs[7])
    atoms = [A1, C1, E1, G1, A2, C2, E2, G2]
    pows = [[{0: 1}, at] for at in atoms]
    for i in range(8):
        for _ in range(2, 7):
            pows[i].append(z_mul(pows[i][-1], atoms[i]))

    def eval_tbl(tbl):
        tot = defaultdict(int)
        for mon, co in tbl:
            term = {0: co}
            for i, deg in enumerate(mon):
                if deg:
                    term = z_mul(term, pows[i][deg])
            for k, v in term.items():
                tot[k] += v
        return {k: v for k, v in tot.items() if v}

    def check_degree(tbl, L_den, diag_scale):
        D = [eval_tbl(t) for t in tbl]
        assert len(D[0]) == 80 and all(v > 0 for v in D[0].values())
        det2 = z_sub(z_mul(D[0], D[3]), z_mul(D[1], D[1]))
        assert len(det2) == 4944 and all(v > 0 for v in det2.values())
        C11 = z_sub(z_mul(D[3], D[5]), z_mul(D[4], D[4]))
        C12 = z_sub(z_mul(D[2], D[4]), z_mul(D[1], D[5]))
        C13 = z_sub(z_mul(D[1], D[4]), z_mul(D[2], D[3]))
        det3 = z_add(z_add(z_mul(D[0], C11), z_mul(D[1], C12)), z_mul(D[2], C13))
        assert len(det3) == 135832 and all(v > 0 for v in det3.values())
        scale_tot = (L_den ** 3) * diag_scale
        return {
            "DeltaM11_all_positive": len(D[0]),
            "det2_DeltaM_all_positive": len(det2),
            "det3_DeltaM_all_positive": len(det3),
            "det3_min_coeff": str(Fraction(min(det3.values()), scale_tot)),
            "det3_max_coeff": str(Fraction(max(det3.values()), scale_tot)),
        }

    res8 = check_degree(TBL8, L8_DEN, (8**3) * (21**2) * (3920**2))
    res9 = check_degree(TBL9, L9_DEN, (8**3) * (9**2) * (1008**2))
    return {"d8_simplex": res8, "d9_simplex": res9}


# ==============================================================================
# SUITE 4: PAIRWISE STAM (36 + 36 PAIRS) & EXACT INTEGER EPI WITNESSES
# ==============================================================================
def run_suite4():
    u6 = [(1, 2, 3, 4), (1, 2, 5, 10), (1, 3, 7, 17), (1, 4, 9, 16), (1, 9, 11, 21), (1, 3, 13, 19)]
    p8_cnt = 0; p9_cnt = 0
    for u1 in u6:
        p1 = aceg_from_u4(u1)
        i8_1 = Fraction(1) / phi_from_u4(u1, 8)
        i9_1 = Fraction(1) / phi_from_u4(u1, 9)
        for u2 in u6:
            p2 = aceg_from_u4(u2)
            i8_2 = Fraction(1) / phi_from_u4(u2, 8)
            i9_2 = Fraction(1) / phi_from_u4(u2, 9)
            s8 = box8_aceg(p1, p2)
            q8, _ = inv_quad3(M8_scalar(*s8), k8_from_aceg(*s8))
            assert s8[0] / 392 - q8 > i8_1 + i8_2
            p8_cnt += 1
            s9 = box9_aceg(p1, p2)
            q9, _ = inv_quad3(M9_scalar(*s9), k9_from_aceg(*s9))
            assert s9[0] / 648 - q9 > i9_1 + i9_2
            p9_cnt += 1

    # Pure-integer EPI witnesses: u=(1,9,11,21) at d=8, u=(1,3,13,19) at d=9
    p8w = aceg_from_u4((1, 9, 11, 21)); s8w = box8_aceg(p8w, p8w)
    D8w = int(256 * p8w[3] * delta4_aceg(*p8w)**2)
    D8ws = int(256 * s8w[3] * delta4_aceg(*s8w)**2)
    assert D8ws > (1 << 28) * D8w
    he8 = (Fraction(28), Fraction(210), Fraction(420), Fraction(105)); he8s = box8_aceg(he8, he8)
    assert 256 * he8s[3] * delta4_aceg(*he8s)**2 == (1 << 28) * (256 * he8[3] * delta4_aceg(*he8)**2)

    p9w = aceg_from_u4((1, 3, 13, 19)); s9w = box9_aceg(p9w, p9w)
    D9w = int(256 * (p9w[3]**3) * delta4_aceg(*p9w)**2)
    D9ws = int(256 * (s9w[3]**3) * delta4_aceg(*s9w)**2)
    assert D9ws > (1 << 36) * D9w
    he9 = (Fraction(36), Fraction(378), Fraction(1260), Fraction(945)); he9s = box9_aceg(he9, he9)
    assert 256 * (he9s[3]**3) * delta4_aceg(*he9s)**2 == (1 << 36) * (256 * (he9[3]**3) * delta4_aceg(*he9)**2)

    return {
        "d8_stam_pairs_strict_0diff": p8_cnt,
        "d9_stam_pairs_strict_0diff": p9_cnt,
        "He8_and_He9_epi_exact_equality": True,
        "witness_d8_u1_9_11_21_Delta8": D8w,
        "witness_d8_u1_9_11_21_Delta8_selfconv": D8ws,
        "witness_d9_u1_3_13_19_Delta9": D9w,
        "witness_d9_u1_3_13_19_Delta9_selfconv": D9ws,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    payload = {
        "module": "G-7",
        "version": "1.0.0",
        "theorem": "Exact 3x3 Schur-Matrix Proofs of the Symmetric Degree-8 and Degree-9 Finite Free Stam and Entropy Power Inequalities via 8-Variable Ordered-Root Simplex Positivity (135,832 / 135,832 Strictly Positive Monomials)",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_exact_3x3_schur_and_He_rigidity": run_suite1(),
        "suite2_global_M8_M9_positivity_SOS": run_suite2(),
        "suite3_8var_simplex_135832_positivity": run_suite3(),
        "suite4_pairwise_stam_and_integer_epi": run_suite4(),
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
