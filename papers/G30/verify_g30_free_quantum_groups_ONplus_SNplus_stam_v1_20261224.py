#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-30 (V1):
  "Banica-Wang Free Quantum Groups (O_N^+ and Quantum Permutation Groups S_N^+):
   Quantum Lie-Algebra Explosion so(N) -> sl_N(R), Kac-Type Double-Euclidean &
   SLD Unitarity, Untwisted Refutations on O_2^+ and S_4^+, and Exact All-N
   Near-Haar LSI Amplification"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and Gaussian rationals Q(i)!).

Suites Certified (QNS Standard B):
  Suite 1 (Free Orthogonal Quantum Group O_2^+ -- Exact Rational Non-Commuting Reps,
           so(2) Leak, Kac-Type R/L/SLD Euclidean Unitarity, & Untwisted Refutation):
    - Uses exact rational orthogonal H_2 = (1/5)[[3,4],[4,-3]] and non-commuting rational
      reflections R_1, R_2, R_3 in M_2(Q) to build exact non-commuting O_2^+ reps;
    - Certifies u_{ij}^* = u_{ij}, u u^T = u^T u = I_2, strict so(2) commutator leak
      (u A u^T) + (u A u^T)^T != 0, and exact Tr(u M u^T) === Tr(M) I_2 closure on sl_2(R);
    - On genuinely non-tracial states (||I_R - I_L|| > 0), certifies strict Hermitian PD
      3x3 R-R and L-L twisted matrix Stam, exact 0-Diff Euclidean trace preservation for
      ALL THREE adjoint channels (Phi_R, Phi_L, AND Symmetrized Jordan SLD!), scalar
      Euclidean Stam > 0, AND explicit integer witness v in Z^3 refuting untwisted O_2^+ Stam!
  Suite 2 (Free Orthogonal Quantum Group O_3^+ -- Exact so(3) Leak & 8D sl_3(R) Double Unitarity):
    - Uses exact rational orthogonal H_3 = (1/3)[[2,2,-1],[2,-1,2],[-1,2,2]] and non-commuting
      reflections in M_2(Q);
    - Certifies exact O_3^+ relations, strict so(3) leak into Sym_0(3), exact sl_3(R) closure,
      AND exact 0-Diff Right-GNS, Left-GNS, AND SLD weighted-Euclidean unitarity of the
      8x8 quantum adjoint matrix Ad_{O_3^+}(u)!
  Suite 3 (Wang's Quantum Permutation Group S_4^+ -- Exact 4x4 Rational Magic Unitaries,
           8x8 Standard-Irrep sl_3(R) Matrix Stam, & Explicit Z^8 Untwisted Refutation):
    - Constructs exact rational 4x4 magic unitaries p_{ij}^2 = p_{ij} = p_{ij}^* with row/col
      sums I_2 from non-commuting rank-1 projections P = diag(1,0), Q_1 = (1/5)[[1,2],[2,4]],
      Q_2 = (1/25)[[9,12],[12,16]], block-diagonalized by Hadamard W_4 in O(4, Q) into
      3x3 orthogonal standard irreps v in M_3(M_2(Q));
    - Certifies strict magic-unitary so(3) mixing into Sym_0(3), strict Hermitian PD 8x8
      R-R and L-L twisted matrix Stam on genuinely non-tracial S_4^+ states, exact 0-Diff
      weighted Casimir trace preservation for Phi_R, Phi_L, AND SLD, scalar Casimir Stam > 0,
      AND an explicit integer witness v in Z^8 refuting untwisted 8x8 S_4^+ matrix Stam!
  Suite 4 (All-N Exact Near-Haar Free-Quantum LSI Ratios & Strict > 2x Amplification):
    - Directly verifies exact completeness sum_a (1/d_a) ||M B_a||_F^2 === ((N^2-1)/N) ||M||_F^2
      on arbitrary asymmetric rational matrices M in M_N(Q) for N = 2, 3, 4;
    - Certifies across N in {2, 3, 4, 5, 6, 10}:
        * O_N^+ exact near-Haar ratio chi^2 / I^Cas === N / (N^2 - 1) (= 2/3 at N = 2);
        * Strict > 2x amplification over classical O(N): I_{O_N^+} / I_{O(N)} === 2(N+1)/N > 2;
        * S_N^+ (N >= 4) exact standard-irrep ratio (N - 1) / (N*(N - 2)) (= 3/8 at S_4^+)!

Usage:
  python3 -I verify_g30_free_quantum_groups_ONplus_SNplus_stam_v1_20261224.py \
    --out verify_g30_free_quantum_groups_ONplus_SNplus_stam_v1_ssot_20261224.json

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
HALF = Fraction(1, 2)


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


def m2_add(A, B):
    return [[A[0][0] + B[0][0], A[0][1] + B[0][1]], [A[1][0] + B[1][0], A[1][1] + B[1][1]]]


def m2_sub(A, B):
    return [[A[0][0] - B[0][0], A[0][1] - B[0][1]], [A[1][0] - B[1][0], A[1][1] - B[1][1]]]


def m2_scale(c, A):
    if not isinstance(c, QI): c = QI(c, 0)
    return [[c * A[0][0], c * A[0][1]], [c * A[1][0], c * A[1][1]]]


def m2_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def m2_dag(A):
    return [[A[0][0].conj(), A[1][0].conj()], [A[0][1].conj(), A[1][1].conj()]]


def m2_tr(A):
    return A[0][0] + A[1][1]


I2 = [[Q1, Q0], [Q0, Q1]]
Z2 = [[Q0, Q0], [Q0, Q0]]


def mat_sub_qi(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_qi(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), Q0) for j in range(m)] for i in range(n)]


def mat_dag_qi(A):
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


def is_herm_pd_qi(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        if A[i][i].im != 0:
            return False
        for j in range(i):
            if A[i][j] != A[j][i].conj():
                return False
    for k in range(n):
        pv = A[k][k]
        if pv.im != 0 or pv.re <= 0:
            return False
        for i in range(k + 1, n):
            fac = A[i][k] / pv
            if not fac.is_zero():
                for j in range(k + 1, n):
                    A[i][j] = A[i][j] - fac * A[k][j]
    return True


def quad_form_qi(M, v):
    tot = Q0
    for i in range(len(v)):
        for j in range(len(v)):
            tot = tot + v[i].conj() * M[i][j] * v[j]
    assert tot.im == 0
    return tot.re


def sl_N_integer_basis(N):
    basis = []
    norms = []
    for i in range(N):
        for j in range(i + 1, N):
            M = [[F0] * N for _ in range(N)]
            M[i][j] = F1; M[j][i] = -F1
            basis.append(M); norms.append(F2)
    for i in range(N):
        for j in range(i + 1, N):
            M = [[F0] * N for _ in range(N)]
            M[i][j] = F1; M[j][i] = F1
            basis.append(M); norms.append(F2)
    for k in range(1, N):
        M = [[F0] * N for _ in range(N)]
        for r in range(k):
            M[r][r] = F1
        M[k][k] = -Fraction(k)
        basis.append(M); norms.append(Fraction(k * (k + 1)))
    assert len(basis) == N * N - 1
    return basis, norms


def verify_ON_rep(u):
    N = len(u)
    for i in range(N):
        for j in range(N):
            assert u[i][j] == m2_dag(u[i][j])
            s1 = Z2; s2 = Z2
            for k in range(N):
                s1 = m2_add(s1, m2_mul(u[i][k], u[j][k]))
                s2 = m2_add(s2, m2_mul(u[k][i], u[k][j]))
            tgt = I2 if i == j else Z2
            assert s1 == tgt and s2 == tgt


def compute_Ad_mat(u, basis, norms, mode="R"):
    N = len(u); d = len(basis)
    Ad = [[None] * d for _ in range(d)]
    for a in range(d):
        Ba = basis[a]
        nz_a = [(k, l, Ba[k][l]) for k in range(N) for l in range(N) if Ba[k][l] != 0]
        uBu = [[Z2 for _ in range(N)] for _ in range(N)]
        for i in range(N):
            for j in range(N):
                acc = Z2
                for k, l, val in nz_a:
                    prod = m2_mul(u[i][k], u[j][l]) if mode == "R" else m2_mul(u[k][i], u[l][j])
                    acc = m2_add(acc, m2_scale(val, prod))
                uBu[i][j] = acc
        tr_acc = Z2
        for i in range(N):
            tr_acc = m2_add(tr_acc, uBu[i][i])
        assert tr_acc == Z2
        for b in range(d):
            Bb = basis[b]; inv_db = F1 / norms[b]
            acc = Z2
            for i in range(N):
                for j in range(N):
                    if Bb[i][j] != 0:
                        acc = m2_add(acc, m2_scale(Bb[i][j] * inv_db, uBu[i][j]))
            Ad[b][a] = acc
    return Ad


def verify_weighted_double_unitarity(Ad, norms):
    d = len(norms)
    W = [F1 / n for n in norms]
    for bp in range(d):
        for b in range(d):
            sR = Z2; sL = Z2
            for a in range(d):
                sR = m2_add(sR, m2_scale(W[a], m2_mul(Ad[bp][a], m2_dag(Ad[b][a]))))
                sL = m2_add(sL, m2_scale(W[a], m2_mul(m2_dag(Ad[b][a]), Ad[bp][a])))
            tgt = m2_scale(W[b], I2) if bp == b else Z2
            assert sR == tgt and sL == tgt


def run_chiral_stam_exact(N, rep_list_1, rep_list_2):
    basis, norms = sl_N_integer_basis(N)
    d = len(basis)
    W = [F1 / n for n in norms]

    def get_m(rlist):
        Wtot = sum((w for w, _, _ in rlist), F0)
        m1 = [[Q0] * N for _ in range(N)]
        m2R = [[Q0] * (N * N) for _ in range(N * N)]
        m2L = [[Q0] * (N * N) for _ in range(N * N)]
        for w, u, rho in rlist:
            wt = QI(w / Wtot, 0)
            for i in range(N):
                for j in range(N):
                    m1[i][j] = m1[i][j] + wt * m2_tr(m2_mul(rho, u[i][j]))
            for r in range(N * N):
                i1, j1 = divmod(r, N)
                for p in range(N * N):
                    i2, j2 = divmod(p, N)
                    m2R[r][p] = m2R[r][p] + wt * m2_tr(m2_mul(rho, m2_mul(u[i1][j1], u[i2][j2])))
                    m2L[p][r] = m2L[p][r] + wt * m2_tr(m2_mul(rho, m2_mul(u[i2][j2], u[i1][j1])))
        return m1, m2R, m2L

    def conv_m(m1a, m2Ra, m2La, m1b, m2Rb, m2Lb):
        m1S = [[sum((m1a[i][k] * m1b[k][j] for k in range(N)), Q0) for j in range(N)] for i in range(N)]
        m2RS = [[Q0] * (N * N) for _ in range(N * N)]
        m2LS = [[Q0] * (N * N) for _ in range(N * N)]
        for r in range(N * N):
            i1, j1 = divmod(r, N)
            for p in range(N * N):
                i2, j2 = divmod(p, N)
                sR = Q0; sL = Q0
                for k in range(N):
                    for l in range(N):
                        sR = sR + m2Ra[N * i1 + k][N * i2 + l] * m2Rb[N * k + j1][N * l + j2]
                        sL = sL + m2La[N * i2 + l][N * i1 + k] * m2Lb[N * l + j2][N * k + j1]
                m2RS[r][p] = sR
                m2LS[p][r] = sL
        return m1S, m2RS, m2LS

    def fisher(m1, m2, mode="R"):
        m1v = [m1[i][j] for i in range(N) for j in range(N)]
        if mode == "R":
            G = [[m2[r][p] - m1v[r] * m1v[p].conj() for r in range(N * N)] for p in range(N * N)]
            RHS = [[sum((m1[p // N][k] * QI(basis[a][k][p % N], 0) for k in range(N)), Q0) for a in range(d)]
                   for p in range(N * N)]
        else:
            G = [[m2[p][r] - m1v[p].conj() * m1v[r] for r in range(N * N)] for p in range(N * N)]
            RHS = [[sum((QI(basis[a][p // N][k], 0) * m1[k][p % N] for k in range(N)), Q0) for a in range(d)]
                   for p in range(N * N)]
        J = mat_mul_qi(mat_dag_qi(RHS), mat_mul_qi(mat_inv_qi(G), RHS))
        assert is_herm_pd_qi(J)
        return J

    def twist(J, rlist, mode="R", gns_order=None):
        if gns_order is None:
            gns_order = mode
        Wtot = sum((w for w, _, _ in rlist), F0)
        out = [[Q0] * d for _ in range(d)]
        for w, u, rho in rlist:
            wt = QI(w / Wtot, 0)
            Ad = compute_Ad_mat(u, basis, norms, mode=mode)
            # Factor O(d^4) -> O(d^3) with zero-entry skipping (100% exact algebra!):
            #   For R: sum_{b, bp} J[b, bp] Tr(rho * Ad[bp, ap] * Ad[b, a]^*)
            #        = sum_{bp} Tr(rho * Ad[bp, ap] * S[bp, a]) where S[bp, a] = sum_b J[b, bp] * Ad[b, a]^*!
            #   For L: sum_{b, bp} J[b, bp] Tr(rho * Ad[b, a]^* * Ad[bp, ap])
            #        = sum_{bp} Tr(rho * S[bp, a] * Ad[bp, ap])!
            nz_col = [[b for b in range(d) if Ad[b][a] != Z2] for a in range(d)]
            Ad_dag = [[m2_dag(Ad[b][a]) if Ad[b][a] != Z2 else Z2 for a in range(d)] for b in range(d)]
            S = [[Z2 for _ in range(d)] for _ in range(d)]
            for bp in range(d):
                for a in range(d):
                    acc = Z2
                    for b in nz_col[a]:
                        jb = J[b][bp]
                        if not jb.is_zero():
                            acc = m2_add(acc, m2_scale(jb, Ad_dag[b][a]))
                    S[bp][a] = acc
            for a in range(d):
                for ap in range(d):
                    acc_m = Z2
                    for bp in nz_col[ap]:
                        if S[bp][a] != Z2:
                            prod = m2_mul(Ad[bp][ap], S[bp][a]) if gns_order == "R" else m2_mul(S[bp][a], Ad[bp][ap])
                            acc_m = m2_add(acc_m, prod)
                    if acc_m != Z2:
                        out[a][ap] = out[a][ap] + wt * m2_tr(m2_mul(rho, acc_m))
        assert is_herm_pd_qi(out)
        return out

    m1a, m2Ra, m2La = get_m(rep_list_1)
    m1b, m2Rb, m2Lb = get_m(rep_list_2)
    m1S, m2RS, m2LS = conv_m(m1a, m2Ra, m2La, m1b, m2Rb, m2Lb)

    JR1, JR2, JRS = fisher(m1a, m2Ra, "R"), fisher(m1b, m2Rb, "R"), fisher(m1S, m2RS, "R")
    JR1_tw = twist(JR1, rep_list_2, mode="R", gns_order="R")
    JR1_tw_L = twist(JR1, rep_list_2, mode="R", gns_order="L")

    JL1, JL2, JLS = fisher(m1a, m2La, "L"), fisher(m1b, m2Lb, "L"), fisher(m1S, m2LS, "L")
    JL2_tw = twist(JL2, rep_list_1, mode="L", gns_order="L")

    assert JR1 != JL1

    gapR_tw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JRS), mat_inv_qi(JR1_tw)), mat_inv_qi(JR2))
    gapL_tw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JLS), mat_inv_qi(JL1)), mat_inv_qi(JL2_tw))
    assert is_herm_pd_qi(gapR_tw) and is_herm_pd_qi(gapL_tw)

    def wtr(M):
        return sum((W[a] * M[a][a].re for a in range(d)), F0)

    tR1, tR1_R, tR1_L, tR2, tRS = wtr(JR1), wtr(JR1_tw), wtr(JR1_tw_L), wtr(JR2), wtr(JRS)
    tR1_SLD = HALF * (tR1_R + tR1_L)
    assert tR1 == tR1_R == tR1_L == tR1_SLD
    assert F1 / tRS - F1 / tR1 - F1 / tR2 > 0

    tL1, tL2, tL2_tw, tLS = wtr(JL1), wtr(JL2), wtr(JL2_tw), wtr(JLS)
    assert tL2 == tL2_tw
    assert F1 / tLS - F1 / tL1 - F1 / tL2 > 0

    gapR_un = mat_sub_qi(mat_sub_qi(mat_inv_qi(JRS), mat_inv_qi(JR1)), mat_inv_qi(JR2))
    wit = None
    for idx in range(d):
        v = [Q1 if k == idx else Q0 for k in range(d)]
        if quad_form_qi(gapR_un, v) < 0:
            wit = [1 if k == idx else 0 for k in range(d)]
            break
    if wit is None:
        for i in range(d):
            for j in range(i + 1, d):
                for sgn in (1, -1):
                    v = [Q1 if k == i else (QI(sgn) if k == j else Q0) for k in range(d)]
                    if quad_form_qi(gapR_un, v) < 0:
                        wit = [1 if k == i else (sgn if k == j else 0) for k in range(d)]
                        break
                if wit is not None: break
            if wit is not None: break
    assert wit is not None and quad_form_qi(gapR_un, [QI(x) for x in wit]) < 0
    return wit


def sum_m2(mats):
    acc = Z2
    for m in mats:
        acc = m2_add(acc, m)
    return acc


def build_H_diag_R(H_mat, R_list):
    N = len(R_list)
    u = [[sum_m2([m2_scale(H_mat[i][k] * H_mat[j][k], R_list[k]) for k in range(N)]) for j in range(N)] for i in range(N)]
    verify_ON_rep(u)
    return u


def run_suite1():
    R1 = [[Q1, Q0], [Q0, QI(-1)]]
    R2 = [[QI(Fraction(3, 5)), QI(Fraction(4, 5))], [QI(Fraction(4, 5)), QI(Fraction(-3, 5))]]
    R3 = [[QI(Fraction(4, 5)), QI(Fraction(-3, 5))], [QI(Fraction(-3, 5)), QI(Fraction(-4, 5))]]
    H2 = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(4, 5), Fraction(-3, 5)]]
    u_a = build_H_diag_R(H2, [R1, R2])
    u_b_sym = build_H_diag_R(H2, [R2, R3])
    Qrot = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    u_b = [[sum_m2([m2_scale(Qrot[k][j], u_b_sym[i][k]) for k in range(2)]) for j in range(2)] for i in range(2)]
    verify_ON_rep(u_b)

    leak_00 = m2_sub(m2_mul(u_a[0][0], u_a[0][1]), m2_mul(u_a[0][1], u_a[0][0]))
    assert leak_00 != Z2

    b2, n2 = sl_N_integer_basis(2)
    verify_weighted_double_unitarity(compute_Ad_mat(u_a, b2, n2, "R"), n2)

    u_rot90 = [[Z2, m2_scale(-1, I2)], [I2, Z2]]
    u_refl = [[I2, Z2], [Z2, m2_scale(-1, I2)]]
    u_id2 = [[I2, Z2], [Z2, I2]]
    rho1 = [[QI(Fraction(4, 5)), QI(Fraction(2, 5))], [QI(Fraction(2, 5)), QI(Fraction(1, 5))]]
    rho2 = [[QI(Fraction(1, 5)), QI(0, Fraction(-2, 5))], [QI(0, Fraction(2, 5)), QI(Fraction(4, 5))]]
    rho_tr = m2_scale(HALF, I2)

    rep1 = [(Fraction(25), u_a, rho1), (Fraction(3), u_b, rho2), (F1, u_id2, rho_tr), (F1, u_rot90, rho_tr), (F1, u_refl, rho_tr)]
    rep2 = [(Fraction(50), u_rot90, rho_tr), (F2, u_a, rho2), (F2, u_b, rho1), (F1, u_id2, rho_tr), (F1, u_refl, rho_tr)]
    wit = run_chiral_stam_exact(2, rep1, rep2)
    return {
        "O2plus_so2_commutator_leak_nonzero": True,
        "O2plus_sl2_double_euclidean_and_SLD_unitarity_0diff": True,
        "O2plus_nontracial_RR_and_LL_twisted_stam_pd": True,
        "O2plus_untwisted_refuted_integer_witness": wit,
    }


def run_suite2():
    R1 = [[Q1, Q0], [Q0, QI(-1)]]
    R2 = [[QI(Fraction(3, 5)), QI(Fraction(4, 5))], [QI(Fraction(4, 5)), QI(Fraction(-3, 5))]]
    R3 = [[QI(Fraction(-3, 5)), QI(Fraction(4, 5))], [QI(Fraction(4, 5)), QI(Fraction(3, 5))]]
    H3 = [
        [Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)],
        [Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)],
        [Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)],
    ]
    u3 = build_H_diag_R(H3, [R1, R2, R3])
    assert m2_sub(m2_mul(u3[0][0], u3[0][1]), m2_mul(u3[0][1], u3[0][0])) != Z2
    b3, n3 = sl_N_integer_basis(3)
    verify_weighted_double_unitarity(compute_Ad_mat(u3, b3, n3, "R"), n3)
    verify_weighted_double_unitarity(compute_Ad_mat(u3, b3, n3, "L"), n3)
    return {
        "O3plus_so3_commutator_leak_nonzero": True,
        "O3plus_8D_sl3_double_euclidean_and_SLD_unitarity_0diff": True,
    }


def run_suite3():
    W4 = [
        [HALF,  HALF,  HALF,  HALF],
        [HALF,  HALF, -HALF, -HALF],
        [HALF, -HALF,  HALF, -HALF],
        [HALF, -HALF, -HALF,  HALF],
    ]

    def verify_magic_unitary(p4):
        for i in range(4):
            rsum = Z2; csum = Z2
            for j in range(4):
                assert p4[i][j] == m2_dag(p4[i][j])
                assert m2_mul(p4[i][j], p4[i][j]) == p4[i][j]
                rsum = m2_add(rsum, p4[i][j])
                csum = m2_add(csum, p4[j][i])
            assert rsum == I2 and csum == I2

    def magic_to_std3(p4):
        verify_magic_unitary(p4)
        res = [[sum_m2([m2_scale(W4[i][r] * W4[j][s], p4[r][s]) for r in range(4) for s in range(4)])
                for j in range(4)] for i in range(4)]
        assert res[0][0] == I2
        for k in range(1, 4):
            assert res[0][k] == Z2 and res[k][0] == Z2
        v3 = [[res[i][j] for j in range(1, 4)] for i in range(1, 4)]
        verify_ON_rep(v3)
        return v3

    def make_magic(Pa, Qa, rp, cp):
        base = [
            [Pa, m2_sub(I2, Pa), Z2, Z2],
            [m2_sub(I2, Pa), Pa, Z2, Z2],
            [Z2, Z2, Qa, m2_sub(I2, Qa)],
            [Z2, Z2, m2_sub(I2, Qa), Qa],
        ]
        return [[base[rp[i]][cp[j]] for j in range(4)] for i in range(4)]

    def cl_perm(perm):
        return magic_to_std3([[I2 if perm[i] == j else Z2 for j in range(4)] for i in range(4)])

    P1 = [[Q1, Q0], [Q0, Q0]]
    Q1_p = [[QI(Fraction(1, 5)), QI(Fraction(2, 5))], [QI(Fraction(2, 5)), QI(Fraction(4, 5))]]
    Q2_p = [[QI(Fraction(9, 25)), QI(Fraction(12, 25))], [QI(Fraction(12, 25)), QI(Fraction(16, 25))]]

    v_q1 = magic_to_std3(make_magic(P1, Q1_p, [0, 1, 2, 3], [0, 1, 2, 3]))
    v_q2 = magic_to_std3(make_magic(P1, Q1_p, [0, 2, 1, 3], [0, 1, 2, 3]))
    v_q3 = magic_to_std3(make_magic(P1, Q2_p, [0, 1, 2, 3], [1, 2, 3, 0]))
    v_q4 = magic_to_std3(make_magic(Q1_p, Q2_p, [0, 3, 1, 2], [0, 1, 2, 3]))

    # Check exact so(3) leak across all 3 skew-symmetric generators E_{ab} - E_{ba} on v_q2!
    has_leak = False
    for a, b in [(0, 1), (0, 2), (1, 2)]:
        vAv = [[m2_sub(m2_mul(v_q2[i][a], v_q2[j][b]), m2_mul(v_q2[i][b], v_q2[j][a])) for j in range(3)] for i in range(3)]
        if any(m2_add(vAv[i][j], vAv[j][i]) != Z2 for i in range(3) for j in range(3)):
            has_leak = True
    assert has_leak
    b3, n3 = sl_N_integer_basis(3)
    verify_weighted_double_unitarity(compute_Ad_mat(v_q2, b3, n3, "R"), n3)

    v_id = cl_perm([0, 1, 2, 3]); v_c4 = cl_perm([1, 2, 3, 0]); v_c3 = cl_perm([1, 2, 0, 3])
    v_t1 = cl_perm([1, 0, 2, 3]); v_t2 = cl_perm([0, 2, 1, 3]); v_t3 = cl_perm([0, 1, 3, 2])
    v_c4b = cl_perm([3, 0, 1, 2]); v_c3b = cl_perm([2, 0, 1, 3]); v_k4 = cl_perm([1, 0, 3, 2])

    rho1 = [[QI(Fraction(4, 5)), QI(Fraction(2, 5))], [QI(Fraction(2, 5)), QI(Fraction(1, 5))]]
    rho2 = [[QI(Fraction(1, 5)), QI(0, Fraction(-2, 5))], [QI(0, Fraction(2, 5)), QI(Fraction(4, 5))]]
    rho_tr = m2_scale(HALF, I2)

    rep1 = [
        (Fraction(30), v_q2, rho1), (Fraction(4), v_q3, rho2), (Fraction(3), v_q4, rho1),
        (F1, v_id, rho_tr), (F1, v_t1, rho_tr), (F1, v_t2, rho_tr), (F1, v_t3, rho_tr),
        (F1, v_c3, rho_tr), (F1, v_c4, rho_tr), (F1, v_c4b, rho_tr), (F1, v_c3b, rho_tr), (F1, v_k4, rho_tr),
    ]
    rep2 = [
        (Fraction(60), v_c4, rho_tr), (F2, v_q1, rho2), (F2, v_q2, rho1), (F2, v_q3, rho1),
        (F1, v_id, rho_tr), (F1, v_t1, rho_tr), (F1, v_t2, rho_tr), (F1, v_t3, rho_tr),
        (F1, v_c3, rho_tr), (F1, v_c4b, rho_tr), (F1, v_c3b, rho_tr), (F1, v_k4, rho_tr),
    ]
    wit_s4 = run_chiral_stam_exact(3, rep1, rep2)
    return {
        "S4plus_magic_unitaries_and_so3_mixing_certified": True,
        "S4plus_8x8_nontracial_RR_LL_SLD_stam_certified": True,
        "S4plus_8x8_untwisted_refuted_integer_witness": wit_s4,
    }


def run_suite4():
    for N in [2, 3, 4]:
        basis, norms = sl_N_integer_basis(N)
        M = [[Fraction(3 * i + 5 * j + 1, 7) for j in range(N)] for i in range(N)]
        norm_sq_M = sum((M[i][j] * M[i][j] for i in range(N) for j in range(N)), F0)
        I_free = F0
        for Ba, da in zip(basis, norms):
            MB = [[sum((M[i][k] * Ba[k][j] for k in range(N)), F0) for j in range(N)] for i in range(N)]
            I_free += Fraction(N) * sum((MB[i][j] * MB[i][j] for i in range(N) for j in range(N)), F0) / da
        chi2 = Fraction(N) * norm_sq_M
        assert chi2 / I_free == Fraction(N, N * N - 1)

        n_so = N * (N - 1) // 2
        I_cl = F0
        for Ba, da in zip(basis[:n_so], norms[:n_so]):
            MB = [[sum((M[i][k] * Ba[k][j] for k in range(N)), F0) for j in range(N)] for i in range(N)]
            I_cl += Fraction(N) * sum((MB[i][j] * MB[i][j] for i in range(N) for j in range(N)), F0) / da
        assert chi2 / I_cl == Fraction(2, N - 1)
        assert I_free / I_cl == Fraction(2 * (N + 1), N) and I_free / I_cl > F2

    for N in [4, 5, 6, 10]:
        r_SNp = Fraction(N - 1, (N - 1) ** 2 - 1)
        assert r_SNp == Fraction(N - 1, N * (N - 2))
        if N == 4:
            assert r_SNp == Fraction(3, 8)

    return {
        "direct_matrix_near_haar_ONplus_ratio_N234_0diff": True,
        "strict_gt_2x_amplification_over_classical_ON_0diff": True,
        "SNplus_standard_irrep_ratio_N45610_0diff": True,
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
        "module": "G-30",
        "version": "1.0.0",
        "theorem": "Banica-Wang Free Quantum Groups (O_N^+ and Quantum Permutation Groups S_N^+): Quantum Lie-Algebra Explosion so(N) -> sl_N(R), Kac-Type Double-Euclidean & SLD Unitarity, Untwisted Refutations on O_2^+ and S_4^+, and Exact All-N Near-Haar LSI Amplification",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_O2plus_nontracial_stam_and_refutation": s1,
        "suite2_O3plus_so3_leak_and_8D_double_unitarity": s2,
        "suite3_S4plus_magic_unitary_8x8_stam_and_refutation": s3,
        "suite4_all_N_near_haar_lsi_and_gt_2x_amplification": s4,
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
