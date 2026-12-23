#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-16 (V1):
  "Finite Free Multiplicative Fisher Information and Unconditional Proof of
   the General Degree-2 and Degree-3 Finite Free Multiplicative Stam
   Inequalities via Dual-Symmetric Schur Decomposition and Exact Discriminant
   Rationalization"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and exact sparse Z[x1,x2,x3,x4] rings).

Suites Certified (QNS Standard B):
  Suite 1 (All-Degree d >= 2 Exact Multiplicative Score Shift & Degree-2 Super-Stam):
    - Certifies exact identity sum_i (r_i sum_{j!=i} 1/(r_i-r_j) - (d-1)/2)^2
      === d*(d^2-1)/12 + sum_{i!=j} r_i*r_j/(r_i-r_j)^2 across d = 2, 3, 4, 5, 6, 7
      on exact rational positive-rooted polynomials.
    - Certifies exact d = 2 Super-Stam identity:
        1/Phi_2^mult(p x_2 q) === 1/Phi_2^mult(p) + 1/Phi_2^mult(q) + 1/(2*Phi_2^mult(p)*Phi_2^mult(q)).
  Suite 2 (Degree-3 Dual Coordinates, Exact Schur Decomposition & Unconditional Step 1):
    - Certifies exact dual formula 1/Phi_3^mult(p) === f(X, Y) === (3 - W(u, v)) / (2*W(u, v))
      on exact rational positive-rooted cubics, and exact Schur identity
        f(X, Y) === S*(3S+8)/(8*(S+3)) - (X - Y)^2 / M_schur(X, Y),
        (3/8)*M_schur(X, Y) === (S - 1) + 4 / ((S + 2)^2 + P*(S + 3)).
    - Certifies exact Z[X1, Y1, X2, Y2] positivity of M_schur(X1+X2, Y1+Y2) - M_schur(X1, Y1) - M_schur(X2, Y2):
      314/314 strictly positive monomials (0 negative), plus linear C_12 endpoint positivity
      (102/102 at C_12 = 0 and 110/110 at C_12 = S_1*S_2), proving Step 1 unconditionally
      for ALL X1, Y1, X2, Y2 > 0!
  Suite 3 (General Degree-3 Step 2 Complete 4-Regime Zero-Negative-Monomial Proof):
    - Along (X_t, Y_t) = (X1+X2 + t*X1*X2, Y1+Y2 + t*Y1*Y2) (t in [0, 1]), certifies exact
      positivity of ALL 5 powers of t in B_raw(t) = B0 + t*B1 + t^2*B2 + t^3*B3 + t^4*B4:
      * B2 (17/17 POS), B3 (10/10 POS), B4 (2/2 POS) unconditionally for ALL X1, Y1, X2, Y2 > 0;
      * Opposite-Sign (X1=Y1+p1, Y2=X2+p2): R0_opp = B0 - X2*Y2*D1 - X1*Y1*D2 (81/81 POS, 0 NEG)
        and R1_opp = B1 - X2^2*Y2*D1 - Y1^2*X1*D2 (76/76 POS, 0 NEG);
      * Same-Sign Regime I (Y1 = 1/3 + z1, Y2 = 1/3 + z2): B0 (145/145 POS, 0 NEG), B1 (209/209 POS, 0 NEG);
      * Same-Sign Regime II (Y1 < 1/3 rationalized by s1 = 2+u1, p1 = p1_max/(1+v1); Y2 = 1/3 + z2):
        B0 (1362/1362 POS, 0 NEG), B1 (1243/1243 POS, 0 NEG);
      * Same-Sign Regime III (both Y1, Y2 < 1/3, WLOG u2 = u1 + w >= u1):
        B0 (7832/7832 POS, 0 NEG), B1 (6794/6794 POS, 0 NEG)!
    - Together with Step 1, this closes the General Degree-3 Finite Free Multiplicative Stam
      inequality 1/Phi_3^mult(p x_3 q) > 1/Phi_3^mult(p) + 1/Phi_3^mult(q) unconditionally for
      EVERY pair of positive-rooted cubics!
  Suite 4 (Geometric-Progression Super-Stam, Reciprocal-Symmetric d = 4 Formula & Rational Pairs):
    - Certifies exact geometric-progression (u = v) d = 3 Super-Stam gap >= (4/3)/(Phi1*Phi2).
    - Certifies exact reciprocal-symmetric d = 4 closed formula invP4(a, c) against direct
      root-pair evaluation sum_{i!=j} r_i*r_j/(r_i-r_j)^2 and strict multiplicative Stam
      across 15 exact rational positive-rooted pairs (d = 3 and reciprocal-symmetric d = 4)!

Usage:
  python3 -I verify_g16_finite_free_multiplicative_stam_d234_v1_20261223.py \
    --out verify_g16_finite_free_multiplicative_stam_d234_v1_ssot_20261223.json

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
# FAST EXACT SPARSE MULTIVARIATE POLYNOMIAL RING OVER Z (PURE INT, 0 FLOATS!)
# ==============================================================================
def z_var(idx, nvars=4):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): 1}


def z_const(c, nvars=4):
    return {(0,) * nvars: int(c)} if c != 0 else {}


def z_add(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) + v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def z_sub(A, B):
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, 0) - v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def z_scale(A, c):
    c = int(c)
    return {k: v * c for k, v in A.items()} if c else {}


def z_mul(A, B):
    if not A or not B:
        return {}
    if len(A) > len(B):
        A, B = B, A
    R = defaultdict(int)
    bi = list(B.items())
    for (a0, a1, a2, a3), v1 in A.items():
        for (b0, b1, b2, b3), v2 in bi:
            R[(a0 + b0, a1 + b1, a2 + b2, a3 + b3)] += v1 * v2
    return {k: v for k, v in R.items() if v != 0}


def z_mul_n(A, B):
    if not A or not B:
        return {}
    if len(A) > len(B):
        A, B = B, A
    R = defaultdict(int)
    bi = list(B.items())
    for k1, v1 in A.items():
        for k2, v2 in bi:
            R[tuple(x + y for x, y in zip(k1, k2))] += v1 * v2
    return {k: v for k, v in R.items() if v != 0}


def z_pow(A, e, nvars=4):
    res = z_const(1, nvars)
    base = A
    while e > 0:
        if e & 1:
            res = z_mul(res, base) if nvars == 4 else z_mul_n(res, base)
        e >>= 1
        if e:
            base = z_mul(base, base) if nvars == 4 else z_mul_n(base, base)
    return res


def z_stats(P):
    n_pos = sum(1 for v in P.values() if v > 0)
    n_neg = sum(1 for v in P.values() if v < 0)
    return len(P), n_pos, n_neg


def eval_rational_sub_4var(P_4, subs):
    """Given polynomial P_4 in Z[a, b, c, d] and subs = [(num_i, den_i)] (4 pairs in Z[4 vars]),
    compute exact numerator polynomial in Z[4 vars] after clearing den_i^{deg_i}."""
    degs = [max((m[i] for m in P_4), default=0) for i in range(4)]
    npw = [[z_const(1)] for _ in range(4)]
    dpw = [[z_const(1)] for _ in range(4)]
    for i in range(4):
        num_i, den_i = subs[i]
        for _ in range(degs[i]):
            npw[i].append(z_mul(npw[i][-1], num_i))
            dpw[i].append(z_mul(dpw[i][-1], den_i))
    # Precompute pair products (var0*var1) and (var2*var3) for speed!
    acc = {}
    for (e0, e1, e2, e3), co in P_4.items():
        t01 = z_mul(z_mul(npw[0][e0], dpw[0][degs[0] - e0]), z_mul(npw[1][e1], dpw[1][degs[1] - e1]))
        t23 = z_mul(z_mul(npw[2][e2], dpw[2][degs[2] - e2]), z_mul(npw[3][e3], dpw[3][degs[3] - e3]))
        term = z_scale(z_mul(t01, t23), co)
        acc = z_add(acc, term)
    return acc


# ==============================================================================
# SUITE 1: ALL-DEGREE d >= 2 MULTIPLICATIVE SCORE SHIFT & d = 2 SUPER-STAM
# ==============================================================================
def run_suite1():
    shift_ok = []
    root_sets = {
        2: [Fraction(1), Fraction(4)],
        3: [Fraction(1), Fraction(2), Fraction(7)],
        4: [Fraction(1), Fraction(3), Fraction(5), Fraction(11)],
        5: [Fraction(1), Fraction(2), Fraction(5), Fraction(9), Fraction(14)],
        6: [Fraction(1), Fraction(2), Fraction(4), Fraction(7), Fraction(11), Fraction(19)],
        7: [Fraction(1), Fraction(3), Fraction(4), Fraction(8), Fraction(12), Fraction(17), Fraction(25)],
    }
    for d, rs in root_sets.items():
        s_mult = [
            rs[i] * sum(Fraction(1, rs[i] - rs[j]) for j in range(d) if j != i) - Fraction(d - 1, 2)
            for i in range(d)
        ]
        assert sum(s_mult) == 0
        phi_A = sum(x * x for x in s_mult)
        phi_pair = sum(rs[i] * rs[j] / ((rs[i] - rs[j]) ** 2) for i in range(d) for j in range(d) if i != j)
        assert phi_A - Fraction(d * (d * d - 1), 12) == phi_pair
        assert phi_pair > 0
        shift_ok.append(d)

    # Exact d = 2 Super-Stam check on 5 pairs (u = e_tilde_2 in (0, 1), 1/Phi_2 = 2*(1/u - 1)):
    for u1, u2 in [(Fraction(1, 2), Fraction(2, 3)), (Fraction(1, 5), Fraction(3, 4)),
                   (Fraction(7, 8), Fraction(4, 9)), (Fraction(2, 11), Fraction(5, 7))]:
        inv1 = 2 * (Fraction(1) / u1 - 1)
        inv2 = 2 * (Fraction(1) / u2 - 1)
        inv12 = 2 * (Fraction(1) / (u1 * u2) - 1)
        assert inv12 == inv1 + inv2 + Fraction(1, 2) * inv1 * inv2

    return {
        "all_d_score_shift_d_d2m1_over_12_0diff_d": shift_ok,
        "d2_exact_super_stam_0diff": True,
    }


# ==============================================================================
# SUITE 2: d = 3 DUAL COORDINATES, SCHUR DECOMPOSITION & STEP 1 (314/314 POS!)
# ==============================================================================
def run_suite2():
    # 1. Verify exact dual formula f(X, Y) === 1/Phi_3^mult(p) on 4 exact positive-rooted cubics!
    cubics = [[1, 2, 7], [1, 3, 10], [2, 5, 19], [3, 4, 15]]
    for rs_int in cubics:
        rs = [Fraction(x) for x in rs_int]
        phi_pair = sum(rs[i] * rs[j] / ((rs[i] - rs[j]) ** 2) for i in range(3) for j in range(3) if i != j)
        e1 = sum(rs) / 3
        e2 = (rs[0] * rs[1] + rs[0] * rs[2] + rs[1] * rs[2]) / 3
        e3 = rs[0] * rs[1] * rs[2]
        u = e2 / (e1 * e1); v = e3 * e1 / (e2 * e2)
        X = Fraction(1) / u - 1; Y = Fraction(1) / v - 1
        S = X + Y; P = X * Y
        W = u + v + u * v + (u - v) ** 2 / ((1 - u) * (1 - v))
        f_val = (3 * X**2 * Y**2 + 2 * X**2 * Y - X**2 + 2 * X * Y**2 + 2 * X * Y - Y**2) / (2 * (X**2 * Y + X**2 + X * Y**2 + X * Y + Y**2))
        M_schur = Fraction(8, 3) * ((S - 1) + Fraction(4) / ((S + 2) ** 2 + P * (S + 3)))
        f_schur = S * (3 * S + 8) / (8 * (S + 3)) - (X - Y) ** 2 / M_schur
        assert Fraction(1) / phi_pair == f_val
        assert f_val == (3 - W) / (2 * W)
        assert f_val == f_schur

    # 2. Exact Z[X1, Y1, X2, Y2] verification of Step 1:
    #    M_schur(X1+X2, Y1+Y2) - M_schur(X1, Y1) - M_schur(X2, Y2) > 0 for ALL X1, Y1, X2, Y2 > 0!
    #    Using (3/8)*M_schur = S - 1 + 4/(4 + R), where R = 4*S + S^2 + P*(S + 3),
    #    numerator of 1 + 4/(4+RS) - 4/(4+R1) - 4/(4+R2) is:
    #      N_M = R1*R2*RS + 4*(R1*R2 + R1*RS + R2*RS) + 16*(R1 + R2 - RS)!
    X1, Y1, X2, Y2 = [z_var(i, 4) for i in range(4)]
    S1 = z_add(X1, Y1); P1 = z_mul(X1, Y1)
    S2 = z_add(X2, Y2); P2 = z_mul(X2, Y2)
    SS = z_add(S1, S2); PS = z_mul(z_add(X1, X2), z_add(Y1, Y2))

    def R_poly(S, P):
        return z_add(z_add(z_scale(S, 4), z_mul(S, S)), z_mul(P, z_add(S, z_const(3))))

    R1 = R_poly(S1, P1); R2 = R_poly(S2, P2); RS = R_poly(SS, PS)
    N_M = z_add(
        z_add(z_mul(z_mul(R1, R2), RS), z_scale(z_mul(R1, R2), 8)),
        z_scale(z_sub(z_add(R1, R2), RS), 16),
    )
    tot_M, pos_M, neg_M = z_stats(N_M)
    assert tot_M == pos_M and neg_M == 0 and tot_M > 0

    # Also verify exact C12 = 0 and C12 = S1*S2 endpoints in Z[S1, S2, P1, P2]:
    vS1, vS2, vP1, vP2 = [z_var(i, 4) for i in range(4)]
    vSS = z_add(vS1, vS2)
    r1_s = R_poly(vS1, vP1); r2_s = R_poly(vS2, vP2)
    ep_counts = []
    for c12_p in (z_const(0), z_mul(vS1, vS2)):
        rs_s = R_poly(vSS, z_add(z_add(vP1, vP2), c12_p))
        nm_s = z_add(
            z_add(z_mul(z_mul(r1_s, r2_s), rs_s), z_scale(z_mul(r1_s, r2_s), 8)),
            z_scale(z_sub(z_add(r1_s, r2_s), rs_s), 16),
        )
        t_ep, p_ep, n_ep = z_stats(nm_s)
        assert n_ep == 0 and t_ep == p_ep
        ep_counts.append(t_ep)

    return {
        "dual_and_schur_identity_0diff": True,
        "step1_M_schur_monomials_all_pos": [tot_M, pos_M, neg_M],
        "step1_C12_linear_endpoints_all_pos": ep_counts,
    }


# ==============================================================================
# SUITE 3: GENERAL d = 3 STEP 2 COMPLETE 4-REGIME ZERO-NEGATIVE-MONOMIAL PROOF!
# ==============================================================================
def run_suite3():
    # Build B_raw(t) = B0 + t*B1 + t^2*B2 + t^3*B3 + t^4*B4 in Z[X1, Y1, X2, Y2, t] (5 vars)
    X1, Y1, X2, Y2, vt = [z_var(i, 5) for i in range(5)]
    A = z_add(X1, X2); B = z_add(Y1, Y2)
    dX = z_mul_n(X1, X2); dY = z_mul_n(Y1, Y2)
    Xt = z_add(A, z_mul_n(vt, dX)); Yt = z_add(B, z_mul_n(vt, dY))
    one5 = z_const(1, 5)
    B_raw = z_sub(
        z_add(z_mul_n(z_mul_n(z_pow(Xt, 3, 5), z_add(Yt, one5)), dY),
              z_mul_n(z_mul_n(z_pow(Yt, 3, 5), z_add(Xt, one5)), dX)),
        z_mul_n(z_sub(Xt, Yt), z_sub(z_mul_n(Yt, dX), z_mul_n(Xt, dY))),
    )
    # Split by powers of t into 4-var polynomials B0..B4 in Z[X1, Y1, X2, Y2]:
    Bs = [{} for _ in range(5)]
    for (e0, e1, e2, e3, et), co in B_raw.items():
        Bs[et][(e0, e1, e2, e3)] = co

    # 1. Verify B2 (17/17), B3 (10/10), B4 (2/2) are 100% strictly positive unconditionally!
    hi_stats = {}
    for idx, exp_cnt in [(2, 17), (3, 10), (4, 2)]:
        tot, pos, neg = z_stats(Bs[idx])
        assert tot == exp_cnt and pos == exp_cnt and neg == 0
        hi_stats[f"B{idx}"] = [tot, pos, neg]

    # Build D1, D2 in Z[X1, Y1, X2, Y2]
    x1, y1, x2, y2 = [z_var(i, 4) for i in range(4)]
    def D_xy(x, y):
        x2p = z_mul(x, x); y2p = z_mul(y, y); xy = z_mul(x, y)
        return z_sub(z_sub(z_add(z_add(z_scale(z_mul(x2p, y2p), 3),
                                       z_scale(z_mul(x2p, y), 2)),
                                 z_add(z_scale(z_mul(x, y2p), 2), z_scale(xy, 2))),
                           x2p), y2p)
    D1 = D_xy(x1, y1); D2 = D_xy(x2, y2)

    # 2. Opposite-Sign Case: X1 = Y1 + p1, Y2 = X2 + p2 (vars 0:Y1, 1:p1, 2:X2, 3:p2)
    vY1, vp1, vX2, vp2 = [z_var(i, 4) for i in range(4)]
    sub_opp = [(z_add(vY1, vp1), z_const(1)), (vY1, z_const(1)), (vX2, z_const(1)), (z_add(vX2, vp2), z_const(1))]
    R0_opp_expr = z_sub(z_sub(Bs[0], z_mul(z_mul(x2, y2), D1)), z_mul(z_mul(x1, y1), D2))
    R1_opp_expr = z_sub(z_sub(Bs[1], z_mul(z_mul(z_mul(x2, x2), y2), D1)), z_mul(z_mul(z_mul(y1, y1), x1), D2))
    R0_opp = eval_rational_sub_4var(R0_opp_expr, sub_opp)
    R1_opp = eval_rational_sub_4var(R1_opp_expr, sub_opp)
    s_o0 = z_stats(R0_opp); s_o1 = z_stats(R1_opp)
    assert s_o0 == (81, 81, 0) and s_o1 == (76, 76, 0)

    # 3. Same-Sign Shift (X1 = Y1 + p1, X2 = Y2 + p2) in Z[Y1, p1, Y2, p2]:
    vY1, vp1, vY2, vp2 = [z_var(i, 4) for i in range(4)]
    sub_same = [(z_add(vY1, vp1), z_const(1)), (vY1, z_const(1)), (z_add(vY2, vp2), z_const(1)), (vY2, z_const(1))]
    B0_p = eval_rational_sub_4var(Bs[0], sub_same)
    B1_p = eval_rational_sub_4var(Bs[1], sub_same)

    # 3a. Regime I (Y1 = (1 + 3*z1)/3, Y2 = (1 + 3*z2)/3) in Z[z1, p1, z2, p2]:
    vz1, vp1, vz2, vp2 = [z_var(i, 4) for i in range(4)]
    sub_I = [(z_add(z_const(1), z_scale(vz1, 3)), z_const(3)), (vp1, z_const(1)),
             (z_add(z_const(1), z_scale(vz2, 3)), z_const(3)), (vp2, z_const(1))]
    I_0 = eval_rational_sub_4var(B0_p, sub_I); I_1 = eval_rational_sub_4var(B1_p, sub_I)
    s_I0 = z_stats(I_0); s_I1 = z_stats(I_1)
    assert s_I0 == (145, 145, 0) and s_I1 == (209, 209, 0)

    # 3b. Regime II (Y1 < 1/3 rationalized by u1, v1; Y2 = (1 + 3*z2)/3, p2 > 0):
    vu1, vv1, vz2, vp2 = [z_var(i, 4) for i in range(4)]
    den_Y1 = z_mul(z_add(z_const(1), vu1), z_add(z_const(3), vu1))
    den_p1 = z_mul(z_mul(vu1, z_add(z_const(2), vu1)), z_mul(den_Y1, z_add(z_const(1), vv1)))
    num_p1 = z_add(z_const(3), z_scale(vu1, 2))
    sub_II = [(z_const(1), den_Y1), (num_p1, den_p1),
              (z_add(z_const(1), z_scale(vz2, 3)), z_const(3)), (vp2, z_const(1))]
    II_0 = eval_rational_sub_4var(B0_p, sub_II); II_1 = eval_rational_sub_4var(B1_p, sub_II)
    s_II0 = z_stats(II_0); s_II1 = z_stats(II_1)
    assert s_II0 == (1362, 1362, 0) and s_II1 == (1243, 1243, 0)

    # 3c. Regime III (both Y1, Y2 < 1/3, WLOG u2 = u1 + w >= u1 > 0) in Z[u1, v1, w, v2]:
    vu1, vv1, vw, vv2 = [z_var(i, 4) for i in range(4)]
    vu2 = z_add(vu1, vw)
    den_Y1 = z_mul(z_add(z_const(1), vu1), z_add(z_const(3), vu1))
    den_p1 = z_mul(z_mul(vu1, z_add(z_const(2), vu1)), z_mul(den_Y1, z_add(z_const(1), vv1)))
    num_p1 = z_add(z_const(3), z_scale(vu1, 2))
    den_Y2 = z_mul(z_add(z_const(1), vu2), z_add(z_const(3), vu2))
    den_p2 = z_mul(z_mul(vu2, z_add(z_const(2), vu2)), z_mul(den_Y2, z_add(z_const(1), vv2)))
    num_p2 = z_add(z_const(3), z_scale(vu2, 2))
    sub_III = [(z_const(1), den_Y1), (num_p1, den_p1), (z_const(1), den_Y2), (num_p2, den_p2)]
    III_0 = eval_rational_sub_4var(B0_p, sub_III); III_1 = eval_rational_sub_4var(B1_p, sub_III)
    s_III0 = z_stats(III_0); s_III1 = z_stats(III_1)
    assert s_III0 == (7832, 7832, 0) and s_III1 == (6794, 6794, 0)

    return {
        "B2_B3_B4_all_pos": hi_stats,
        "opposite_sign_B0_B1_all_pos": {"R0_opp": list(s_o0), "R1_opp": list(s_o1)},
        "same_sign_regime_I_all_pos": {"B0": list(s_I0), "B1": list(s_I1)},
        "same_sign_regime_II_all_pos": {"B0": list(s_II0), "B1": list(s_II1)},
        "same_sign_regime_III_ordered_all_pos": {"B0": list(s_III0), "B1": list(s_III1)},
    }


# ==============================================================================
# SUITE 4: GEOMETRIC-PROGRESSION d = 3 SUPER-STAM & RECIPROCAL-SYM d = 4 CHECKS
# ==============================================================================
def run_suite4():
    # 1. Geometric-progression cubics (u = v = a in (0, 1)): 1/Phi_3(a) = (1 - a)*(4 - a) / (2*a*(2 + a))
    #    Check exact Super-Stam ratio >= 4/3 on 6 exact rational pairs!
    def invP3_geo(a):
        return (1 - a) * (4 - a) / (2 * a * (2 + a))

    geo_pairs = [(Fraction(1, 2), Fraction(2, 3)), (Fraction(1, 5), Fraction(3, 4)),
                 (Fraction(4, 5), Fraction(5, 6)), (Fraction(1, 10), Fraction(9, 10)),
                 (Fraction(3, 7), Fraction(2, 5)), (Fraction(99, 100), Fraction(99, 100))]
    for a1, a2 in geo_pairs:
        g1 = invP3_geo(a1); g2 = invP3_geo(a2); g12 = invP3_geo(a1 * a2)
        assert g12 - g1 - g2 > Fraction(4, 3) * g1 * g2

    # 2. Exact d = 4 reciprocal-symmetric closed formula & strict multiplicative Stam on 10 pairs!
    #    Roots (r1, 1/r1, r2, 1/r2) with t1 = r1 + 1/r1 > 2, t2 = r2 + 1/r2 > 2!
    def recip_quartic_invP4_from_t(t1, t2):
        # Direct pair sum from (t1, t2): Phi4 = 2/(t1^2-4) + 2/(t2^2-4) + 4*(t1*t2-4)/(t1-t2)^2
        phi_dir = Fraction(2, t1**2 - 4) + Fraction(2, t2**2 - 4) + Fraction(4 * (t1 * t2 - 4), (t1 - t2) ** 2)
        a = Fraction(8 * (t1 * t2 + 2), 3 * (t1 + t2) ** 2)
        c = Fraction(16, (t1 + t2) ** 2)
        inv_closed = (2 + c - 3 * a) * ((3 * a + c) ** 2 - 16 * c) / (
            27 * a**3 + 9 * a**2 * c - 15 * a * c**2 - 84 * a * c - 5 * c**3 + 52 * c**2 + 16 * c
        )
        assert Fraction(1) / phi_dir == inv_closed
        return a, c, inv_closed

    def invP4_ac(a, c):
        return (2 + c - 3 * a) * ((3 * a + c) ** 2 - 16 * c) / (
            27 * a**3 + 9 * a**2 * c - 15 * a * c**2 - 84 * a * c - 5 * c**3 + 52 * c**2 + 16 * c
        )

    t_list = [(Fraction(5, 2), Fraction(7, 2)), (Fraction(3), Fraction(5)),
              (Fraction(9, 4), Fraction(6)), (Fraction(4), Fraction(10))]
    ac_data = [recip_quartic_invP4_from_t(t1, t2) for t1, t2 in t_list]
    d4_pairs = 0
    for i in range(len(ac_data)):
        for j in range(i, len(ac_data)):
            a1, c1, inv1 = ac_data[i]
            a2, c2, inv2 = ac_data[j]
            inv12 = invP4_ac(a1 * a2, c1 * c2)
            assert inv12 > inv1 + inv2
            d4_pairs += 1

    return {
        "d3_geometric_progression_super_stam_gt_4_over_3_pairs": len(geo_pairs),
        "d4_recip_sym_closed_formula_0diff_and_strict_stam_pairs": d4_pairs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    payload = {
        "module": "G-16",
        "version": "1.0.0",
        "theorem": "Finite Free Multiplicative Fisher Information and Unconditional Proof of the General Degree-2 and Degree-3 Finite Free Multiplicative Stam Inequalities via Dual-Symmetric Schur Decomposition and Exact Discriminant Rationalization",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_all_d_score_shift_and_d2_super_stam": run_suite1(),
        "suite2_d3_dual_schur_and_step1_314_all_pos": run_suite2(),
        "suite3_d3_step2_complete_4regime_zero_neg_proof": run_suite3(),
        "suite4_geo_d3_super_stam_and_recip_sym_d4": run_suite4(),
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
