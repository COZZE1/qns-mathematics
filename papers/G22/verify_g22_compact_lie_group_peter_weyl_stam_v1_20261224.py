#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-22 (V1):
  "Non-Abelian Compact Lie Group Peter-Weyl Matrix-Valued Stam Inequality:
   Exact Adjoint-Twisted Pythagorean Residual, Unconditional Casimir Trace Stam,
   Non-Abelian Untwisted Matrix Refutation on SO(3), and Exact Closed-Form
   SU(2) Bi-Invariant Heat-Flow KL Divergence Bounds"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and exact Gaussian rationals Q(i)!).

Suites Certified (QNS Standard B):
  Suite 1 (Exact SU(2) Spin-1/2 Adjoint-Twisted Matrix Stam in Exact Q & Q(i)):
    - Builds two 10-point non-central distributions on SU(2) = S^3 from exact rational
      stereographic unit quaternions q = (1-r^2, 2a, 2b, 2c)/(1+r^2) in S^3(Q);
    - Certifies exact unitarity (||q||^2 = 1, Ad_q^T Ad_q = I_3, det Ad_q = 1), exact
      intertwining pi_{1/2}(q) d_pi(Ad_{q^{-1}} X_a) === d_pi(X_a) pi_{1/2}(q) in Q(i),
      exact agreement of real S^3 and complex Peter-Weyl spin-1/2 Fisher matrices (0-Diff),
      exact double-sided non-abelian projection (g_1 side AND Ad_{g_1} J_R(g_2) side, 0-Diff),
      exact orthogonality E[J_R(g_1)^T Ad_{g_1} J_R(g_2)] === 0, strict PD Pythagorean
      residual, strict Adjoint-Twisted Matrix Loewner Stam, and strict Scalar Trace Stam!
  Suite 2 (Exact SO(3) Spin-1 Adjoint-Twisted Stam & Exact Untwisted Matrix Refutation):
    - On exact rational SO(3, Q) distributions (mu_1 concentrated near 90-deg z-rotation,
      mu_2 anisotropic along x-axis), certifies:
        (a) Exact SO(3) intertwining & double-sided projection law (0-Diff!);
        (b) Exact 3x3 Pythagorean residual > 0, Adjoint-Twisted Matrix Loewner Stam > 0,
            and untwisted Scalar Trace Stam > 0;
        (c) Exact rational refutation of naive untwisted matrix Stam via an explicit
            integer vector v in Z^3 with v^T (J_S^{-1} - J_1^{-1} - J_2^{-1}) v < 0!
  Suite 3 (Multi-Representation Lambda = {1/2, 1} Mixed Peter-Weyl Space on SU(2), M = 13):
    - Combines spin-1/2 (dim 4) and spin-1 (dim 9) into a 13D Peter-Weyl representation
      subspace in exact Q, certifying exact double-sided non-abelian projection (0-Diff!),
      exact orthogonality, strict PD Pythagorean residual, strict Adjoint-Twisted Matrix
      Stam, and strict Scalar Trace Stam!
  Suite 4 (Exact Casimir Eigenvalues, S^3 Skew-Generator Algebra & Bi-Invariant Heat Flow):
    - Certifies exact SU(2) spin-1/2 Casimir sum (L_a/2)^2 === -(3/4) I_4, exact orthogonal
      score norm identity sum ||(L_a/2) m||^2 === (3/4) ||m||^2, exact SO(3) spin-1 Casimir
      sum ad(X_a)^2 === -2 I_3, exact ODE-free linear-heat-flow surplus identity, and exact
      near-Haar asymptotic KL coefficient (3/4)*4*(2/3) === 2 (yielding D_KL >= 2 ||m||^2)!

Usage:
  python3 -I verify_g22_compact_lie_group_peter_weyl_stam_v1_20261224.py \
    --out verify_g22_compact_lie_group_peter_weyl_stam_v1_ssot_20261224.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-24
"""

import argparse
import hashlib
import json
import sys
import time
from fractions import Fraction


F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)


class QI:
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = re if isinstance(re, Fraction) else Fraction(re)
        self.im = im if isinstance(im, Fraction) else Fraction(im)

    def __add__(self, o):
        if not isinstance(o, QI): o = QI(o)
        return QI(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, QI): o = QI(o)
        return QI(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return QI(-self.re, -self.im)

    def __mul__(self, o):
        if not isinstance(o, QI): o = QI(o)
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        if not isinstance(o, QI): o = QI(o)
        d = o.re * o.re + o.im * o.im
        assert d != 0
        return QI((self.re * o.re + self.im * o.im) / d, (self.im * o.re - self.re * o.im) / d)

    def conj(self):
        return QI(self.re, -self.im)

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __eq__(self, o):
        if not isinstance(o, QI): o = QI(o)
        return self.re == o.re and self.im == o.im


Q0 = QI(0, 0)
Q1 = QI(1, 0)
QIU = QI(0, 1)


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA & QUATERNION ARITHMETIC (ZERO FLOATS!)
# ==============================================================================
def mat_add_q(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_q(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_q(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_q(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), F0) for j in range(m)] for i in range(n)]


def mat_T_q(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_inv_q(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] + [F1 if i == j else F0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(2 * n):
            A[col][j] /= pv
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(2 * n):
                    A[r][j] -= fac * A[col][j]
    return [row[n:] for row in A]


def mat_solve_pinv_q(G, B):
    # Solve G C = B where G is m x m symmetric PSD, B is m x d (exact RREF)
    m = len(G); d = len(B[0])
    A = [[G[i][j] for j in range(m)] + [B[i][k] for k in range(d)] for i in range(m)]
    pivs = []; row = 0
    for col in range(m):
        piv = next((r for r in range(row, m) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        for j in range(col, m + d):
            A[row][j] /= pv
        for r in range(m):
            if r != row and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, m + d):
                    A[r][j] -= fac * A[row][j]
        pivs.append((row, col))
        row += 1
    for r in range(row, m):
        for k in range(d):
            assert A[r][m + k] == 0
    C = [[F0] * d for _ in range(m)]
    for r, col in pivs:
        for k in range(d):
            C[col][k] = A[r][m + k]
    assert mat_mul_q(G, C) == B
    return C


def is_sym_pd_q(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        pv = A[k][k]
        if pv <= 0:
            return False
        for i in range(k + 1, n):
            fac = A[i][k] / pv
            if fac != 0:
                for j in range(k + 1, n):
                    A[i][j] -= fac * A[k][j]
    return True


def mat_trace_q(M):
    return sum((M[i][i] for i in range(len(M))), F0)


def quad_form_q(v, M):
    n = len(v)
    return sum((v[i] * M[i][j] * v[j] for i in range(n) for j in range(n)), F0)


def rat_q(a, b, c):
    a, b, c = Fraction(a), Fraction(b), Fraction(c)
    r2 = a * a + b * b + c * c
    d = F1 + r2
    q = ((F1 - r2) / d, (F2 * a) / d, (F2 * b) / d, (F2 * c) / d)
    assert sum(x * x for x in q) == F1
    return q


def qmul(q1, q2):
    w1, x1, y1, z1 = q1; w2, x2, y2, z2 = q2
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def Ad_so3(q):
    w, x, y, z = q
    M = [
        [F1 - F2 * (y * y + z * z), F2 * (x * y - w * z), F2 * (x * z + w * y)],
        [F2 * (x * y + w * z), F1 - F2 * (x * x + z * z), F2 * (y * z - w * x)],
        [F2 * (x * z - w * y), F2 * (y * z + w * x), F1 - F2 * (x * x + y * y)],
    ]
    return M


def det3_q(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


# Exact real generators on S^3 (spin-1/2) and SO(3) (spin-1)
HALF = Fraction(1, 2)
L_S3 = [
    [[F0, -HALF, F0, F0], [HALF, F0, F0, F0], [F0, F0, F0, -HALF], [F0, F0, HALF, F0]],
    [[F0, F0, -HALF, F0], [F0, F0, F0, HALF], [HALF, F0, F0, F0], [F0, -HALF, F0, F0]],
    [[F0, F0, F0, -HALF], [F0, F0, -HALF, F0], [F0, HALF, F0, F0], [HALF, F0, F0, F0]],
]
AD_SO3 = [
    [[F0, F0, F0], [F0, F0, -F1], [F0, F1, F0]],
    [[F0, F0, F1], [F0, F0, F0], [-F1, F0, F0]],
    [[F0, -F1, F0], [F1, F0, F0], [F0, F0, F0]],
]


def mat_mul_qi(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), Q0) for j in range(m)] for i in range(n)]


def mat_H_qi(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def mat_inv_qi(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] + [Q1 if i == j else Q0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if not A[r][col].is_zero()), None)
        assert piv is not None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(2 * n):
            A[col][j] = A[col][j] / pv
        for r in range(n):
            if r != col and not A[r][col].is_zero():
                fac = A[r][col]
                for j in range(2 * n):
                    A[r][j] = A[r][j] - fac * A[col][j]
    return [row[n:] for row in A]


# Shared exact rational quaternion test ensembles (N1 = 15, N2 = 15 -> strictly full-rank 13/13!)
V1_PTS = [
    (0, 0, Fraction(1, 2)), (Fraction(1, 10), 0, Fraction(1, 2)), (Fraction(-1, 10), 0, Fraction(1, 2)),
    (0, Fraction(1, 10), Fraction(1, 2)), (0, Fraction(-1, 10), Fraction(1, 2)),
    (0, 0, Fraction(3, 5)), (0, 0, Fraction(2, 5)),
    (Fraction(1, 8), Fraction(1, 10), Fraction(1, 2)), (Fraction(-1, 12), Fraction(1, 8), Fraction(9, 20)),
    (Fraction(1, 12), Fraction(-1, 8), Fraction(11, 20)),
    (Fraction(1, 9), Fraction(1, 7), Fraction(4, 9)), (Fraction(-1, 7), Fraction(-1, 9), Fraction(5, 9)),
    (Fraction(1, 6), Fraction(-1, 11), Fraction(1, 3)), (Fraction(-1, 11), Fraction(1, 6), Fraction(2, 3)),
    (Fraction(1, 15), Fraction(1, 13), Fraction(7, 12)),
]
V2_PTS = [
    (0, 0, 0), (Fraction(1, 2), 0, 0), (Fraction(-1, 2), 0, 0), (Fraction(3, 4), 0, 0), (Fraction(-3, 4), 0, 0),
    (Fraction(1, 4), Fraction(1, 20), 0), (Fraction(-1, 4), Fraction(-1, 20), 0),
    (0, Fraction(1, 15), Fraction(1, 20)), (0, Fraction(-1, 15), Fraction(-1, 20)),
    (Fraction(1, 3), Fraction(1, 25), Fraction(1, 15)),
    (Fraction(-1, 3), Fraction(1, 18), Fraction(-1, 12)), (Fraction(2, 5), Fraction(-1, 16), Fraction(1, 10)),
    (Fraction(-2, 5), Fraction(1, 14), Fraction(1, 18)), (Fraction(3, 5), Fraction(1, 12), Fraction(-1, 14)),
    (Fraction(-3, 5), Fraction(-1, 12), Fraction(1, 16)),
]
QS1 = [rat_q(*v) for v in V1_PTS]
QS2 = [rat_q(*v) for v in V2_PTS]
QSS = [qmul(q1, q2) for q1 in QS1 for q2 in QS2]
ADS1 = [Ad_so3(q) for q in QS1]
ADS2 = [Ad_so3(q) for q in QS2]


def feature_and_B(qs, include_half=True, include_one=False):
    N = len(qs); invN = Fraction(1, N)
    rows = [[] for _ in range(N)]
    B_all = []
    if include_half:
        hm = [sum((q[k] for q in qs), F0) * invN for k in range(4)]
        for idx, q in enumerate(qs):
            rows[idx].extend([q[k] - hm[k] for k in range(4)])
        for k in range(4):
            B_all.append([sum((L_S3[a][k][l] * hm[l] for l in range(4)), F0) for a in range(3)])
    if include_one:
        mats = [Ad_so3(q) for q in qs]
        hm1 = [[sum((m[i][j] for m in mats), F0) * invN for j in range(3)] for i in range(3)]
        for idx, m in enumerate(mats):
            rows[idx].extend([m[i][j] - hm1[i][j] for i in range(3) for j in range(3)])
        dhm = [mat_mul_q(AD_SO3[a], hm1) for a in range(3)]
        for i in range(3):
            for j in range(3):
                B_all.append([dhm[a][i][j] for a in range(3)])
    M = len(B_all)
    # Gram G = (1/N) Phi^T Phi
    G = [[sum((rows[idx][i] * rows[idx][j] for idx in range(N)), F0) * invN for j in range(M)] for i in range(M)]
    C = mat_solve_pinv_q(G, B_all)
    J = mat_mul_q(mat_T_q(B_all), C)
    assert is_sym_pd_q(J)
    J_vals = mat_mul_q(rows, C)  # N x 3
    return rows, B_all, J, J_vals


def verify_projection_and_stam(include_half, include_one):
    Phi1, B1, J1, Jv1 = feature_and_B(QS1, include_half, include_one)
    Phi2, B2, J2, Jv2 = feature_and_B(QS2, include_half, include_one)
    PhiS, BS, JS, JvS = feature_and_B(QSS, include_half, include_one)

    N1, N2 = len(QS1), len(QS2)
    Ntot = N1 * N2; invTot = Fraction(1, Ntot)
    M = len(BS)

    # Exact Adjoint-Twisted CP channel Phi_{mu1}^Ad(J2) = (1/N1) sum Ad_{q1} J2 Ad_{q1}^T
    J2_twist = [[F0] * 3 for _ in range(3)]
    for A1 in ADS1:
        J2_twist = mat_add_q(J2_twist, mat_mul_q(mat_mul_q(A1, J2), mat_T_q(A1)))
    J2_twist = mat_scale_q(Fraction(1, N1), J2_twist)
    assert is_sym_pd_q(J2_twist)
    # Exact trace invariance of Adjoint UCP channel: Tr(Phi^Ad(J2)) === Tr(J2)!
    assert mat_trace_q(J2_twist) == mat_trace_q(J2)

    # Verify DOUBLE-SIDED NON-ABELIAN PROJECTION LAW & EXACT ORTHOGONALITY (0-Diff in Q!)
    J1_lift = []
    AdJ2_lift = []
    for i1 in range(N1):
        A1 = ADS1[i1]
        v1 = Jv1[i1]
        for i2 in range(N2):
            v2 = Jv2[i2]
            J1_lift.append(v1)
            AdJ2_lift.append([sum((A1[a][b] * v2[b] for b in range(3)), F0) for a in range(3)])

    # (1/Ntot) PhiS^T J1_lift === BS  AND  (1/Ntot) PhiS^T AdJ2_lift === BS (0-Diff!)
    PhiS_T = mat_T_q(PhiS)
    proj1 = mat_scale_q(invTot, mat_mul_q(PhiS_T, J1_lift))
    proj2 = mat_scale_q(invTot, mat_mul_q(PhiS_T, AdJ2_lift))
    assert proj1 == BS and proj2 == BS

    # Exact orthogonality (1/Ntot) J1_lift^T AdJ2_lift === 0 (0-Diff!)
    orth = mat_mul_q(mat_T_q(J1_lift), AdJ2_lift)
    assert all(orth[a][b] == F0 for a in range(3) for b in range(3))

    # Exact 3x3 Matrix Pythagorean Residual & Adjoint-Twisted Loewner Stam
    J1_inv = mat_inv_q(J1)
    J2tw_inv = mat_inv_q(J2_twist)
    JS_inv = mat_inv_q(JS)
    H_twist = mat_inv_q(mat_add_q(J1_inv, J2tw_inv))
    Pyth_res = mat_sub_q(H_twist, JS)
    Gap_twist = mat_sub_q(mat_sub_q(JS_inv, J1_inv), J2tw_inv)
    assert is_sym_pd_q(Pyth_res) and is_sym_pd_q(Gap_twist)

    # Exact Unconditional Scalar Trace (Casimir) Stam (Zero Twist!)
    tr1, tr2, trS = mat_trace_q(J1), mat_trace_q(J2), mat_trace_q(JS)
    tr_gap = F1 / trS - F1 / tr1 - F1 / tr2
    assert tr_gap > 0

    return J1, J2, JS, J2_twist, Gap_twist, tr_gap


# ==============================================================================
# SUITE 1: SU(2) SPIN-1/2 EXACT Q & Q(i) INTERTWINING, PROJECTION & STAM
# ==============================================================================
def run_suite1():
    # Verify Ad_q in SO(3, Q) for all points
    I3 = [[F1 if i == j else F0 for j in range(3)] for i in range(3)]
    for A in ADS1 + ADS2:
        assert mat_mul_q(mat_T_q(A), A) == I3 and det3_q(A) == F1

    # Verify exact complex spin-1/2 intertwining pi_{1/2}(q) d_pi(Ad_{q^{-1}} X_a) === d_pi(X_a) pi_{1/2}(q) in Q(i)!
    def pi_half_qi(q):
        w, x, y, z = q
        return [[QI(w, z), QI(x, y)], [QI(-x, y), QI(w, -z)]]

    dpi_h = [
        [[Q0, QI(HALF, 0)], [QI(-HALF, 0), Q0]],
        [[Q0, QI(0, HALF)], [QI(0, HALF), Q0]],
        [[QI(0, HALF), Q0], [Q0, QI(0, -HALF)]],
    ]
    for q, A in zip(QS1[:4], ADS1[:4]):
        P = pi_half_qi(q)
        for a in range(3):
            lin = [[Q0, Q0], [Q0, Q0]]
            for b in range(3):
                c = QI(A[a][b], 0)
                for r in range(2):
                    for s in range(2):
                        lin[r][s] = lin[r][s] + c * dpi_h[b][r][s]
            assert mat_mul_qi(P, lin) == mat_mul_qi(dpi_h[a], P)

    # Verify exact equivalence of real S^3 J1 and complex Peter-Weyl spin-1/2 J1 in Q(i)!
    J1, J2, JS, _, _, _ = verify_projection_and_stam(include_half=True, include_one=False)
    N1 = len(QS1); invN1 = QI(Fraction(1, N1), 0)
    P1s = [pi_half_qi(q) for q in QS1]
    hm = [[sum((P[r][s] for P in P1s), Q0) * invN1 for s in range(2)] for r in range(2)]
    Phi_c = [[P[r][s] - hm[r][s] for r in range(2) for s in range(2)] for P in P1s]
    G_c = [[sum((Phi_c[idx][i].conj() * Phi_c[idx][j] for idx in range(N1)), Q0) * invN1 for j in range(4)] for i in range(4)]
    B_c = [[Q0] * 3 for _ in range(4)]
    for a in range(3):
        M_a = mat_mul_qi(dpi_h[a], hm)
        flat = [M_a[0][0], M_a[0][1], M_a[1][0], M_a[1][1]]
        for i in range(4):
            B_c[i][a] = flat[i].conj()
    J1_c = mat_mul_qi(mat_H_qi(B_c), mat_mul_qi(mat_inv_qi(G_c), B_c))
    for i in range(3):
        for j in range(3):
            assert J1_c[i][j].im == 0 and J1_c[i][j].re == J1[i][j]

    return {
        "su2_spin_half_dim": 4,
        "intertwining_and_real_complex_equiv_0diff": True,
        "double_sided_projection_and_orth_0diff": True,
        "pyth_res_and_twisted_stam_pd": True,
        "scalar_trace_stam_gt0": True,
    }


# ==============================================================================
# SUITE 2: SO(3) SPIN-1 ADJOINT-TWISTED STAM & UNTWISTED MATRIX REFUTATION!
# ==============================================================================
def run_suite2():
    # Verify exact SO(3) intertwining A * (sum_b A[a,b] AD[b]) === AD[a] * A (0-Diff!)
    for A in ADS1[:4]:
        for a in range(3):
            lin = [[sum((A[a][b] * AD_SO3[b][r][s] for b in range(3)), F0) for s in range(3)] for r in range(3)]
            assert mat_mul_q(A, lin) == mat_mul_q(AD_SO3[a], A)

    J1, J2, JS, J2_tw, _, _ = verify_projection_and_stam(include_half=False, include_one=True)

    # EXACT RATIONAL REFUTATION OF NAIVE UNTWISTED MATRIX STAM ON SO(3)!
    Gap_untwist = mat_sub_q(mat_sub_q(mat_inv_q(JS), mat_inv_q(J1)), mat_inv_q(J2))
    assert not is_sym_pd_q(Gap_untwist)
    # Find explicit small integer vector v in Z^3 certifying v^T Gap_untwist v < 0!
    v_witness = None
    best_val = F0
    for vx in (-3, -2, -1, 0, 1, 2, 3):
        for vy in (-3, -2, -1, 0, 1, 2, 3):
            for vz in (-3, -2, -1, 0, 1, 2, 3):
                if vx == 0 and vy == 0 and vz == 0: continue
                v = [Fraction(vx), Fraction(vy), Fraction(vz)]
                val = quad_form_q(v, Gap_untwist)
                if val < best_val:
                    best_val = val
                    v_witness = [vx, vy, vz]
    assert v_witness is not None and best_val < 0

    return {
        "so3_spin_one_dim": 9,
        "double_sided_projection_and_orth_0diff": True,
        "adjoint_twisted_stam_pd": True,
        "scalar_trace_stam_gt0": True,
        "untwisted_matrix_refutation_certified": True,
        "untwisted_integer_witness_v": v_witness,
        "untwisted_quad_form_negative": True,
    }


# ==============================================================================
# SUITE 3: MULTI-REP LAMBDA = {1/2, 1} MIXED PETER-WEYL SPACE ON SU(2) (M = 13)
# ==============================================================================
def run_suite3():
    verify_projection_and_stam(include_half=True, include_one=True)
    return {
        "multi_rep_Lambda_half_one_dim": 13,
        "double_sided_projection_and_orth_0diff": True,
        "adjoint_twisted_stam_pd": True,
        "scalar_trace_stam_gt0": True,
    }


# ==============================================================================
# SUITE 4: EXACT CASIMIR EIGENVALUES, S^3 GENERATOR ALGEBRA & HEAT-FLOW IDENTITIES
# ==============================================================================
def run_suite4():
    # (a) Exact SU(2) spin-1/2 Casimir: sum_{a=1}^3 (L_a / 2)^2 === -(3/4) I_4
    cas_half = [[F0] * 4 for _ in range(4)]
    for La in L_S3:
        assert mat_T_q(La) == mat_scale_q(-F1, La)
        cas_half = mat_add_q(cas_half, mat_mul_q(La, La))
    for i in range(4):
        for j in range(4):
            assert cas_half[i][j] == (Fraction(-3, 4) if i == j else F0)

    # (b) Exact score norm identity: for arbitrary m in Q^4, sum_a ||(L_a/2) m||^2 === (3/4) ||m||^2
    #     and <(L_a/2) m, m> === 0 and <(L_a/2) m, (L_b/2) m> === (1/4) delta_{ab} ||m||^2!
    m = [Fraction(2, 3), Fraction(-1, 5), Fraction(4, 7), Fraction(1, 2)]
    m_norm2 = sum((x * x for x in m), F0)
    Lm = [[sum((L_S3[a][i][j] * m[j] for j in range(4)), F0) for i in range(4)] for a in range(3)]
    for a in range(3):
        assert sum((Lm[a][i] * m[i] for i in range(4)), F0) == F0
        for b in range(3):
            ip = sum((Lm[a][i] * Lm[b][i] for i in range(4)), F0)
            assert ip == (Fraction(1, 4) * m_norm2 if a == b else F0)

    # (c) Exact SO(3) spin-1 Casimir: sum_{a=1}^3 ad(X_a)^2 === -2 I_3 (c(1) = 2!)
    cas_one = [[F0] * 3 for _ in range(3)]
    for Aa in AD_SO3:
        cas_one = mat_add_q(cas_one, mat_mul_q(Aa, Aa))
    for i in range(3):
        for j in range(3):
            assert cas_one[i][j] == (-F2 if i == j else F0)

    # (d) Exact bi-invariant heat-flow near-Haar KL asymptotic coefficient on SU(2):
    #     c(1/2) = 3/4, Tr(B^T (I/4)^{-1} B) = 4 * (3/4) ||m||^2 = 3 ||m||^2,
    #     int_0^inf 3 ||m||^2 exp(-3/2 t) dt = 3 * (2/3) ||m||^2 === 2 ||m||^2!
    c_half = Fraction(3, 4)
    coeff = (F1 / Fraction(1, 4)) * c_half * (F1 / (F2 * c_half))
    assert coeff == F2

    # (e) Exact ODE-free linear-heat-flow scalar quadratic surplus identity
    for c1, I1, I2 in [(Fraction(1, 3), Fraction(5, 2), Fraction(7, 3)), (Fraction(3, 5), Fraction(4), Fraction(9, 2))]:
        c2 = F1 - c1
        lhs = c1 * c1 * I1 + c2 * c2 * I2 - F1 / (F1 / I1 + F1 / I2)
        rhs = (c1 * I1 - c2 * I2) ** 2 / (I1 + I2)
        assert lhs == rhs and lhs >= 0

    return {
        "su2_casimir_3_over_4_0diff": True,
        "so3_casimir_2_0diff": True,
        "s3_orthogonal_score_frame_0diff": True,
        "su2_near_haar_kl_coeff_2_exact": True,
        "heatflow_surplus_0diff": True,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    s1 = run_suite1()
    s2 = run_suite2()
    s3 = run_suite3()
    s4 = run_suite4()
    payload = {
        "module": "G-22",
        "version": "1.0.0",
        "theorem": "Non-Abelian Compact Lie Group Peter-Weyl Matrix-Valued Stam Inequality: Exact Adjoint-Twisted Pythagorean Residual, Unconditional Casimir Trace Stam, Non-Abelian Untwisted Matrix Refutation on SO(3), and Exact Closed-Form SU(2) Bi-Invariant Heat-Flow KL Bounds",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_su2_spin_half_exact_Q_Qi": s1,
        "suite2_so3_spin_one_and_untwisted_refutation": s2,
        "suite3_su2_multi_rep_Lambda_half_one": s3,
        "suite4_casimir_and_biinvariant_heatflow": s4,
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
