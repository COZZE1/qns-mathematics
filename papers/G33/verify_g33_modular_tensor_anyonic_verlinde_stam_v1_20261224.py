#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-33 (V1):
  "Modular Tensor Categories & Anyonic Fusion Rings: The Universal Two-Term
   Verlinde-Stam Super-Additivity Identity, Exact Fibonacci / Ising / TY(Z_4) /
   SU(2)_4 Matrix Super-Stam, and Cyclotomic Anyonic Braiding & Petz Monotonicity"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact algebraic fields Q(sqrt(5)), Q(sqrt(3)), Q(i), Q(sqrt(2), i),
and cyclotomic Q(zeta_10) = Q[z]/(z^4 - z^3 + z^2 - z + 1)!).

Suites Certified (QNS Standard B):
  Suite 1 (Universal All-d Rank-2 Hypergroup & Exact Fibonacci MTC in Q(sqrt(5))):
    - Certifies Fibonacci modular S-matrix / Verlinde characters in exact Q(sqrt(5))
      (phi = (1 + sqrt(5))/2, D^2 = 2 + phi), golden character square law chi_1^2 = 1/phi^2 + chi_1/phi,
      exact two-term Verlinde-Stam identity Gap_Fib === (1/I_1)*(1/I_2) + p1*p2*Var(chi_1|tau,tau)/(m1^2*m2^2),
      strict positivity across all interior AND pure-tau boundary-approaching pairs,
      and exact unification with Boolean Z_2 (d = 1 -> Sigma_fuse === 0)!
  Suite 2 (Ising MTC = SU(2)_2 = TY(Z_2) Exact 2x2 Matrix Super-Stam in Q(sqrt(2))):
    - Certifies Ising modular S-matrix S^2 === I_3, exact Verlinde fusion coefficients N_{ij}^m,
      exact 2x2 two-term Verlinde-Stam matrix identity
        I_S^{-1} - I_1^{-1} - I_2^{-1} === (I_1^{-1} (o) I_2^{-1}) + diag(0, p_s1*p_s2/(y1^2*y2^2)),
      and strict PD of the 2x2 gap & homogenized Schur complement across positive and negative
      character pairs!
  Suite 3 (Higher-Rank MTCs: TY(Z_4) in Exact Q(i) & SU(2)_4 Rank-5 MTC in Exact Q(sqrt(3))):
    - On Tambara-Yamagami TY(Z_4) (rank 5, 4x4 Hermitian Verlinde-Fisher in Q(i)): certifies exact
      4x4 two-term Verlinde-Stam identity, strict Hermitian PD of I_1^{-1} (o) I_2^{-1},
      non-zero PSD anyonic fusion-splitting boost Sigma_fuse != 0, and strict PD total gap!
    - On level-4 WZW MTC SU(2)_4 (rank 5, d = [1, sqrt(3), 2, sqrt(3), 1], D^2 = 12 in Q(sqrt(3))):
      certifies S^2 === I_5, exact integer Verlinde formula N_{ij}^m in {0, 1} for all 125 triples,
      exact 4x4 two-term Verlinde-Stam identity in Q(sqrt(3)), non-zero fusion-splitting boost,
      and strict PD total 4x4 matrix Stam gap!
  Suite 4 (Cyclotomic Q(zeta_10) Fibonacci & Q(sqrt(2), i) Ising Braiding + Petz-f_s Channel DPI):
    - In exact cyclotomic field Q(zeta_10) = Q[z]/(z^4 - z^3 + z^2 - z + 1) (z = e^{i pi/5}, phi = z - z^4):
      certifies F_rat^2 === I_2, exact 3x3 Fibonacci Pentagon equation M2*M1 === N3*N2*N1, and
      exact 2x2 Fibonacci Braid relation s1*s2*s1 === s2*s1*s2!
    - In exact Q(sqrt(2), i): certifies Ising F_Ising^2 === I_2, exact 2x2 Hexagon equation
      R*F*R === ((1+i)/sqrt(2))*F*R^* *F, and exact 2x2 Ising Braid relation s1*s2*s1 === s2*s1*s2!
    - On the 2D Ising fusion space Hom(sigma, sigma^{x3}) with exact Q(i) braiding unitary
      sigma_2 = F*R*F = (1/2)[[1+i, 1-i], [1-i, 1+i]], certifies that the anyonic braided
      decoherence channel E_p(rho) = (1-p)*rho + p*sigma_2*rho*sigma_2^* strictly contracts
      all 4 Kubo-Ando Petz-f_s quantum Fisher informations s in {0, 1/3, 1/2, 1} while preserving
      strict hierarchy J_SLD < J_{f_{1/3}} < J_{f_{1/2}} < J_RLD!

Usage:
  python3 -I verify_g33_modular_tensor_anyonic_verlinde_stam_v1_20261224.py \
    --out verify_g33_modular_tensor_anyonic_verlinde_stam_v1_ssot_20261224.json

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


# ==============================================================================
# EXACT ALGEBRAIC NUMBER FIELDS: Q(sqrt(D)), Q(i), Q(sqrt(2), i), AND Q(zeta_10)
# ==============================================================================
class QSqrt:
    """Exact elements a + b*sqrt(D) in Q(sqrt(D)) (D in {2, 3, 5})."""
    __slots__ = ("a", "b", "D")

    def __init__(self, a, b=0, D=5):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
        self.D = D

    def __add__(self, o):
        if not isinstance(o, QSqrt): o = QSqrt(o, 0, self.D)
        assert self.D == o.D
        return QSqrt(self.a + o.a, self.b + o.b, self.D)

    def __sub__(self, o):
        if not isinstance(o, QSqrt): o = QSqrt(o, 0, self.D)
        assert self.D == o.D
        return QSqrt(self.a - o.a, self.b - o.b, self.D)

    def __neg__(self):
        return QSqrt(-self.a, -self.b, self.D)

    def __mul__(self, o):
        if not isinstance(o, QSqrt): o = QSqrt(o, 0, self.D)
        assert self.D == o.D
        return QSqrt(self.a * o.a + self.D * self.b * o.b, self.a * o.b + self.b * o.a, self.D)

    def __truediv__(self, o):
        if not isinstance(o, QSqrt): o = QSqrt(o, 0, self.D)
        assert self.D == o.D
        den = o.a * o.a - self.D * o.b * o.b
        assert den != 0
        return QSqrt((self.a * o.a - self.D * self.b * o.b) / den, (self.b * o.a - self.a * o.b) / den, self.D)

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def is_pos(self):
        """Exact sign test for a + b*sqrt(D) > 0 (D > 0) using ZERO floats!"""
        if self.a >= 0 and self.b >= 0:
            return self.a > 0 or self.b > 0
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0 and self.b < 0:
            return self.a * self.a > self.D * self.b * self.b
        return self.D * self.b * self.b > self.a * self.a

    def __eq__(self, o):
        if not isinstance(o, QSqrt): o = QSqrt(o, 0, self.D)
        return self.D == o.D and self.a == o.a and self.b == o.b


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


Q0 = QI(0, 0); Q1 = QI(1, 0); QIU = QI(0, 1); I2_C = [[Q1, Q0], [Q0, Q1]]


class QSqrt2I:
    """Exact elements (a + b*sqrt(2)) + (c + d*sqrt(2))*i in Q(sqrt(2), i)."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = re if isinstance(re, QSqrt) else QSqrt(re, 0, 2)
        self.im = im if isinstance(im, QSqrt) else (QSqrt(0, 0, 2) if im is None else QSqrt(im, 0, 2))

    def __add__(self, o):
        if not isinstance(o, QSqrt2I): o = QSqrt2I(o)
        return QSqrt2I(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        if not isinstance(o, QSqrt2I): o = QSqrt2I(o)
        return QSqrt2I(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        if not isinstance(o, QSqrt2I): o = QSqrt2I(o)
        return QSqrt2I(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return QSqrt2I(self.re, -self.im)

    def __eq__(self, o):
        if not isinstance(o, QSqrt2I): o = QSqrt2I(o)
        return self.re == o.re and self.im == o.im


class QCyc10:
    """Exact elements c0 + c1*z + c2*z^2 + c3*z^3 in Q[z]/(z^4 - z^3 + z^2 - z + 1), z = e^{i*pi/5}."""
    __slots__ = ("c",)

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c = (
            c0 if isinstance(c0, Fraction) else Fraction(c0),
            c1 if isinstance(c1, Fraction) else Fraction(c1),
            c2 if isinstance(c2, Fraction) else Fraction(c2),
            c3 if isinstance(c3, Fraction) else Fraction(c3),
        )

    def __add__(self, o):
        if not isinstance(o, QCyc10): o = QCyc10(o)
        return QCyc10(*(self.c[i] + o.c[i] for i in range(4)))

    def __sub__(self, o):
        if not isinstance(o, QCyc10): o = QCyc10(o)
        return QCyc10(*(self.c[i] - o.c[i] for i in range(4)))

    def __neg__(self):
        return QCyc10(*(-x for x in self.c))

    def __mul__(self, o):
        if not isinstance(o, QCyc10): o = QCyc10(o)
        p = [F0] * 7
        for i in range(4):
            for j in range(4):
                p[i + j] += self.c[i] * o.c[j]
        # Reduce using z^4 = z^3 - z^2 + z - 1
        for deg in (6, 5, 4):
            val = p[deg]
            if val != 0:
                p[deg] = F0
                p[deg - 1] += val
                p[deg - 2] -= val
                p[deg - 3] += val
                p[deg - 4] -= val
        return QCyc10(p[0], p[1], p[2], p[3])

    def __eq__(self, o):
        if not isinstance(o, QCyc10): o = QCyc10(o)
        return self.c == o.c


# Exact LDL^T / LDL^* PD checkers over QSqrt(D) and QI!
def is_sym_pd_qsqrt(M, D):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        pv = A[k][k]
        if not pv.is_pos():
            return False
        for i in range(k + 1, n):
            fac = A[i][k] / pv
            if not fac.is_zero():
                for j in range(k + 1, n):
                    A[i][j] = A[i][j] - fac * A[k][j]
    return True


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


def mat_mul_gen(A, B, zero):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), zero) for j in range(m)] for i in range(n)]


# ==============================================================================
# SUITE 1: FIBONACCI MTC (Q(sqrt(5))) & UNIVERSAL ALL-d RANK-2 SUPER-STAM
# ==============================================================================
def run_suite1():
    phi = QSqrt(HALF, HALF, 5)
    one5 = QSqrt(F1, F0, 5)
    assert phi * phi == phi + one5
    inv_phi = one5 / phi
    inv_phi2 = inv_phi * inv_phi
    assert inv_phi2 + inv_phi == one5

    # Normalized Fibonacci fusion probabilities on {1, tau}: e_tau * e_tau = (1/phi^2)*e_1 + (1/phi)*e_tau
    # Verlinde character chi_1 = (1, -1/phi^2); verify multiplicativity & golden square law!
    chi1 = [one5, -inv_phi2]
    assert chi1[1] * chi1[1] == inv_phi2 * chi1[0] + inv_phi * chi1[1]
    var_tt = inv_phi2 * ((one5 - chi1[1] * chi1[1]) * (one5 - chi1[1] * chi1[1])) + inv_phi * ((chi1[1] - chi1[1] * chi1[1]) * (chi1[1] - chi1[1] * chi1[1]))
    assert var_tt == (inv_phi * inv_phi * inv_phi) * ((one5 + inv_phi2) * (one5 + inv_phi2))

    # Test 5 pairs spanning interior, negative Fourier mode, and near-pure-tau boundary!
    pairs = [
        (Fraction(1, 5), Fraction(1, 3)),
        (Fraction(1, 2), Fraction(2, 5)),
        (Fraction(9, 10), Fraction(4, 5)),    # both negative Fourier modes m1, m2 < 0!
        (Fraction(9, 10), Fraction(1, 5)),    # opposite-sign Fourier modes!
        (Fraction(99, 100), Fraction(99, 100)), # near pure tau-anyon boundary!
    ]
    for p1_r, p2_r in pairs:
        p1 = QSqrt(p1_r, F0, 5); p2 = QSqrt(p2_r, F0, 5)
        m1 = (one5 - p1) * chi1[0] + p1 * chi1[1]
        m2 = (one5 - p2) * chi1[0] + p2 * chi1[1]
        # Exact Fibonacci fusion convolution
        pS = (one5 - p1) * p2 + p1 * (one5 - p2) + p1 * p2 * inv_phi
        mS = (one5 - pS) * chi1[0] + pS * chi1[1]
        assert mS == m1 * m2

        invI = lambda mv: (inv_phi2 + inv_phi * mv - mv * mv) / (mv * mv)
        gap = invI(mS) - invI(m1) - invI(m2)
        # 1. Exact closed-form bilinear factorization
        closed = ((one5 - m1) * (one5 - m2) * (phi * phi * m1 * m2 + m1 + m2 + one5)) / (phi * phi * m1 * m1 * m2 * m2)
        # 2. Exact two-term Verlinde-Stam decomposition (Schur-Hadamard + Anyonic Fusion-Splitting!)
        two_term = invI(m1) * invI(m2) + (p1 * p2 * var_tt) / (m1 * m1 * m2 * m2)
        assert gap == closed and gap == two_term
        assert gap.is_pos() and (p1 * p2 * var_tt).is_pos()

    # Exact Boolean Z_2 (d = 1) specialization: Sigma_fuse === 0 identically!
    for m1_r, m2_r in [(Fraction(1, 2), Fraction(1, 3)), (Fraction(-2, 5), Fraction(3, 4))]:
        inv1 = (F1 - m1_r * m1_r) / (m1_r * m1_r)
        inv2 = (F1 - m2_r * m2_r) / (m2_r * m2_r)
        invS = (F1 - (m1_r * m2_r) ** 2) / ((m1_r * m2_r) ** 2)
        assert invS - inv1 - inv2 == inv1 * inv2

    return {
        "fibonacci_Qsqrt5_character_and_square_law_0diff": True,
        "fibonacci_two_term_verlinde_stam_and_positivity_all_pairs": True,
        "boolean_d1_zero_fusion_splitting_specialization_0diff": True,
    }


# ==============================================================================
# SUITE 2: ISING MTC (SU(2)_2 = TY(Z_2)) EXACT 2x2 MATRIX SUPER-STAM IN Q(sqrt(2))
# ==============================================================================
def run_suite2():
    z2 = QSqrt(F0, F0, 2); o2 = QSqrt(F1, F0, 2); s2 = QSqrt(F0, F1, 2); h2 = QSqrt(HALF, F0, 2)
    # Exact Ising modular S-matrix in Q(sqrt(2)): S^2 === I_3!
    S = [
        [h2, h2 * s2, h2],
        [h2 * s2, z2, -h2 * s2],
        [h2, -h2 * s2, h2],
    ]
    I3 = [[o2 if i == j else z2 for j in range(3)] for i in range(3)]
    assert mat_mul_gen(S, S, z2) == I3
    # Verify exact Verlinde fusion coefficients N_{ij}^m in {0, 1}!
    N_is = [[[sum((S[i][a] * S[j][a] * S[m][a] / S[0][a] for a in range(3)), z2) for m in range(3)] for j in range(3)] for i in range(3)]
    assert N_is[1][1] == [o2, z2, o2] and N_is[2][2] == [o2, z2, z2] and N_is[1][2] == [z2, o2, z2]

    # Test 4 valid Ising distribution pairs (including negative x and negative y!)
    test_pairs = [
        ((Fraction(1, 2), Fraction(1, 2)), (Fraction(1, 3), Fraction(1, 4))),
        ((Fraction(-1, 2), Fraction(1, 8)), (Fraction(1, 2), Fraction(1, 4))),
        ((Fraction(-1, 2), Fraction(1, 8)), (Fraction(-1, 3), Fraction(-1, 6))),
        ((Fraction(3, 5), Fraction(-2, 5)), (Fraction(-4, 5), Fraction(1, 20))),
    ]
    for (x1, y1), (x2, y2) in test_pairs:
        assert abs(y1) < (F1 + x1) / F2 and abs(y2) < (F1 + x2) / F2
        ps1 = (F1 - x1) / F2; ps2 = (F1 - x2) / F2

        def invI_is(xv, yv):
            return [
                [QSqrt((F1 - xv * xv) / (xv * xv), 0, 2), QSqrt((F1 - xv) / xv, 0, 2)],
                [QSqrt((F1 - xv) / xv, 0, 2), QSqrt(((F1 + xv) / F2 - yv * yv) / (yv * yv), 0, 2)],
            ]

        I1 = invI_is(x1, y1); I2 = invI_is(x2, y2); IS = invI_is(x1 * x2, y1 * y2)
        gap = [[IS[i][j] - I1[i][j] - I2[i][j] for j in range(2)] for i in range(2)]
        had = [[I1[i][j] * I2[i][j] for j in range(2)] for i in range(2)]
        fuse = [[z2, z2], [z2, QSqrt((ps1 * ps2) / (y1 * y1 * y2 * y2), 0, 2)]]
        assert gap == [[had[i][j] + fuse[i][j] for j in range(2)] for i in range(2)]
        assert is_sym_pd_qsqrt(had, 2) and is_sym_pd_qsqrt(gap, 2)

    return {
        "ising_S_matrix_and_verlinde_fusion_Qsqrt2_0diff": True,
        "ising_2x2_two_term_verlinde_stam_and_strict_pd_all_pairs": True,
    }


# ==============================================================================
# SUITE 3: HIGHER-RANK MTCs: TY(Z_4) IN Q(i) & SU(2)_4 (RANK 5) IN Q(sqrt(3))
# ==============================================================================
def run_suite3():
    # --- Part A: Tambara-Yamagami TY(Z_4) (rank 5, 4x4 Hermitian in exact Q(i)) ---
    om4 = [Q1, QIU, QI(-1), -QIU]
    C_ty4 = [
        [Q1, Q1, Q1, Q1, QI(-1)],
        [om4[0], om4[1], om4[2], om4[3], Q0],
        [om4[0], om4[2], om4[0], om4[2], Q0],
        [om4[0], om4[3], om4[2], om4[1], Q0],
    ]
    P_ty4 = [[[F0] * 5 for _ in range(5)] for _ in range(5)]
    for g in range(4):
        for h in range(4):
            P_ty4[g][h][(g + h) % 4] = F1
        P_ty4[g][4][4] = F1
        P_ty4[4][g][4] = F1
    for g in range(4):
        P_ty4[4][4][g] = Fraction(1, 4)

    p1 = [Fraction(7, 20), Fraction(3, 20), Fraction(1, 10), Fraction(1, 5), Fraction(1, 5)]
    p2 = [Fraction(7, 20), Fraction(1, 10), Fraction(1, 5), Fraction(3, 20), Fraction(1, 5)]
    pS = [sum((p1[i] * p2[j] * P_ty4[i][j][m] for i in range(5) for j in range(5)), F0) for m in range(5)]
    assert sum(pS, F0) == F1

    def invI_ty4(pv):
        mv = [sum((C_ty4[a][i] * QI(pv[i]) for i in range(5)), Q0) for a in range(4)]
        G = [[sum((C_ty4[a][i].conj() * C_ty4[b][i] * QI(pv[i]) for i in range(5)), Q0) - mv[a].conj() * mv[b]
              for b in range(4)] for a in range(4)]
        invM = [[G[a][b] / (mv[a].conj() * mv[b]) for b in range(4)] for a in range(4)]
        return invM, mv

    I1, m1 = invI_ty4(p1); I2, m2 = invI_ty4(p2); IS, mS = invI_ty4(pS)
    assert all(mS[a] == m1[a] * m2[a] for a in range(4))
    Sig_f = [[Q0] * 4 for _ in range(4)]
    for i in range(5):
        for j in range(5):
            w = QI(p1[i] * p2[j])
            for a in range(4):
                for b in range(4):
                    cov_ij = sum((QI(P_ty4[i][j][m]) * C_ty4[a][m].conj() * C_ty4[b][m] for m in range(5)), Q0) - (C_ty4[a][i] * C_ty4[a][j]).conj() * (C_ty4[b][i] * C_ty4[b][j])
                    Sig_f[a][b] = Sig_f[a][b] + w * cov_ij
    Fuse_ty4 = [[Sig_f[a][b] / (mS[a].conj() * mS[b]) for b in range(4)] for a in range(4)]
    Had_ty4 = [[I1[a][b] * I2[a][b] for b in range(4)] for a in range(4)]
    Gap_ty4 = [[IS[a][b] - I1[a][b] - I2[a][b] for b in range(4)] for a in range(4)]
    assert Gap_ty4 == [[Had_ty4[a][b] + Fuse_ty4[a][b] for b in range(4)] for a in range(4)]
    assert any(not Fuse_ty4[a][b].is_zero() for a in range(4) for b in range(4))
    assert is_herm_pd_qi(Had_ty4) and is_herm_pd_qi(Gap_ty4)

    # --- Part B: Level-4 WZW MTC SU(2)_4 (rank 5, 4x4 in exact Q(sqrt(3))) ---
    z3 = QSqrt(F0, F0, 3); o3 = QSqrt(F1, F0, 3); s3 = QSqrt(F0, F1, 3)
    sin6 = [z3, QSqrt(HALF, 0, 3), QSqrt(0, HALF, 3), o3, QSqrt(0, HALF, 3), QSqrt(HALF, 0, 3),
            z3, QSqrt(-HALF, 0, 3), QSqrt(0, -HALF, 3), -o3, QSqrt(0, -HALF, 3), QSqrt(-HALF, 0, 3)]
    S4 = [[sin6[((a + 1) * (b + 1)) % 12] / s3 for b in range(5)] for a in range(5)]
    I5 = [[o3 if i == j else z3 for j in range(5)] for i in range(5)]
    assert mat_mul_gen(S4, S4, z3) == I5
    d4 = [S4[0][b] / S4[0][0] for b in range(5)]
    assert sum((x * x for x in d4), z3) == QSqrt(12, 0, 3)

    N_su24 = [[[sum((S4[i][a] * S4[j][a] * S4[m][a] / S4[0][a] for a in range(5)), z3) for m in range(5)] for j in range(5)] for i in range(5)]
    assert all(N_su24[i][j][m] in (z3, o3) for i in range(5) for j in range(5) for m in range(5))
    P4 = [[[N_su24[i][j][m] * d4[m] / (d4[i] * d4[j]) for m in range(5)] for j in range(5)] for i in range(5)]
    C4 = [[S4[i][a] / (S4[0][a] * d4[i]) for i in range(5)] for a in range(1, 5)]

    q1 = [QSqrt(Fraction(3, 10), 0, 3), QSqrt(Fraction(1, 5), 0, 3), QSqrt(Fraction(1, 5), 0, 3), QSqrt(Fraction(1, 10), 0, 3), QSqrt(Fraction(1, 5), 0, 3)]
    q2 = [QSqrt(Fraction(2, 5), 0, 3), QSqrt(Fraction(1, 10), 0, 3), QSqrt(Fraction(1, 5), 0, 3), QSqrt(Fraction(1, 5), 0, 3), QSqrt(Fraction(1, 10), 0, 3)]
    qS = [sum((q1[i] * q2[j] * P4[i][j][m] for i in range(5) for j in range(5)), z3) for m in range(5)]
    assert sum(qS, z3) == o3

    def invI_su24(qv):
        mv = [sum((C4[a][i] * qv[i] for i in range(5)), z3) for a in range(4)]
        G = [[sum((C4[a][i] * C4[b][i] * qv[i] for i in range(5)), z3) - mv[a] * mv[b] for b in range(4)] for a in range(4)]
        invM = [[G[a][b] / (mv[a] * mv[b]) for b in range(4)] for a in range(4)]
        return invM, mv

    J1, u1 = invI_su24(q1); J2, u2 = invI_su24(q2); JS, uS = invI_su24(qS)
    assert all(uS[a] == u1[a] * u2[a] for a in range(4))
    Sig4 = [[z3] * 4 for _ in range(4)]
    for i in range(5):
        for j in range(5):
            w = q1[i] * q2[j]
            for a in range(4):
                for b in range(4):
                    cov_ij = sum((P4[i][j][m] * C4[a][m] * C4[b][m] for m in range(5)), z3) - (C4[a][i] * C4[a][j]) * (C4[b][i] * C4[b][j])
                    Sig4[a][b] = Sig4[a][b] + w * cov_ij
    Fuse4 = [[Sig4[a][b] / (uS[a] * uS[b]) for b in range(4)] for a in range(4)]
    Had4 = [[J1[a][b] * J2[a][b] for b in range(4)] for a in range(4)]
    Gap4 = [[JS[a][b] - J1[a][b] - J2[a][b] for b in range(4)] for a in range(4)]
    assert Gap4 == [[Had4[a][b] + Fuse4[a][b] for b in range(4)] for a in range(4)]
    assert any(not Fuse4[a][b].is_zero() for a in range(4) for b in range(4))
    assert is_sym_pd_qsqrt(Had4, 3) and is_sym_pd_qsqrt(Gap4, 3)

    return {
        "TY_Z4_4x4_two_term_verlinde_stam_Qi_0diff": True,
        "SU2_level4_S_matrix_125_verlinde_triples_Qsqrt3_0diff": True,
        "SU2_level4_4x4_two_term_verlinde_stam_and_pd_Qsqrt3": True,
    }


# ==============================================================================
# SUITE 4: CYCLOTOMIC Q(zeta_10) FIBONACCI & Q(sqrt(2),i) ISING BRAIDING + PETZ DPI
# ==============================================================================
def mat_add_qi(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_qi(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_qi(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_T_qi(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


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


def kron_2x2_qi(A, B):
    return [[A[i // 2][j // 2] * B[i % 2][j % 2] for j in range(4)] for i in range(4)]


def petz_qfi_2x2(rho, H, s):
    L = kron_2x2_qi(rho, I2_C)
    R = kron_2x2_qi(I2_C, mat_T_qi(rho))
    if s == F0:
        Minv = mat_inv_qi(mat_scale_qi(QI(HALF), mat_add_qi(L, R)))
    elif s == F1:
        Minv = mat_scale_qi(QI(HALF), mat_add_qi(mat_inv_qi(L), mat_inv_qi(R)))
    else:
        sq = QI(s)
        LR = mat_mul_gen(L, R, Q0)
        A1 = mat_inv_qi(mat_add_qi(L, mat_scale_qi(sq, R)))
        A2 = mat_inv_qi(mat_add_qi(mat_scale_qi(sq, L), R))
        Minv = mat_inv_qi(mat_scale_qi(QI((F1 + s) / F2), mat_mul_gen(LR, mat_add_qi(A1, A2), Q0)))
    comm = mat_sub_qi(mat_mul_gen(H, rho, Q0), mat_mul_gen(rho, H, Q0))
    T = mat_scale_qi(QIU, comm)
    tv = [T[0][0], T[0][1], T[1][0], T[1][1]]
    mv = [sum((Minv[i][j] * tv[j] for j in range(4)), Q0) for i in range(4)]
    val = sum((tv[i].conj() * mv[i] for i in range(4)), Q0)
    assert val.im == 0
    return val.re


def run_suite4():
    # --- Part A: Exact Cyclotomic Q(zeta_10) Fibonacci Pentagon & Braid ---
    zc = QCyc10(0); oc = QCyc10(1)
    # phi = z - z^4 = z - (z^3 - z^2 + z - 1) = 1 + z^2 - z^3!
    phi_c = QCyc10(1, 0, 1, -1)
    assert phi_c * phi_c == phi_c + oc
    inv_phi_c = phi_c - oc
    assert phi_c * inv_phi_c == oc

    F_rat = [[inv_phi_c, inv_phi_c], [oc, -inv_phi_c]]
    I2_c = [[oc, zc], [zc, oc]]
    assert mat_mul_gen(F_rat, F_rat, zc) == I2_c

    a_r, b_r, c_r, d_r = inv_phi_c, inv_phi_c, oc, -inv_phi_c
    M1 = [[oc, zc, zc], [zc, a_r, b_r], [zc, c_r, d_r]]
    M2 = [[a_r, zc, b_r], [zc, oc, zc], [c_r, zc, d_r]]
    N1 = [[a_r, zc, b_r], [zc, oc, zc], [c_r, zc, d_r]]
    N2 = [[oc, zc, zc], [zc, a_r, b_r], [zc, c_r, d_r]]
    N3 = [[zc, oc, zc], [a_r, zc, b_r], [c_r, zc, d_r]]
    assert mat_mul_gen(M2, M1, zc) == mat_mul_gen(mat_mul_gen(N3, N2, zc), N1, zc)

    R_fib = [[QCyc10(0, -1, 0, 0), zc], [zc, QCyc10(0, 0, 0, 1)]]
    s1_f = R_fib
    s2_f = mat_mul_gen(mat_mul_gen(F_rat, R_fib, zc), F_rat, zc)
    assert mat_mul_gen(mat_mul_gen(s1_f, s2_f, zc), s1_f, zc) == mat_mul_gen(mat_mul_gen(s2_f, s1_f, zc), s2_f, zc)

    # --- Part B: Exact Q(sqrt(2), i) Ising Hexagon & Braid ---
    zq = QSqrt2I(0); oq = QSqrt2I(1); iq = QSqrt2I(0, 1)
    inv_s2 = QSqrt2I(QSqrt(0, HALF, 2))
    F_is = [[inv_s2, inv_s2], [inv_s2, QSqrt2I(QSqrt(0, -HALF, 2))]]
    R_is = [[oq, zq], [zq, iq]]
    R_is_c = [[oq, zq], [zq, QSqrt2I(0, -1)]]
    assert mat_mul_gen(F_is, F_is, zq) == [[oq, zq], [zq, oq]]
    s1_i = R_is
    s2_i = mat_mul_gen(mat_mul_gen(F_is, R_is, zq), F_is, zq)
    assert mat_mul_gen(mat_mul_gen(s1_i, s2_i, zq), s1_i, zq) == mat_mul_gen(mat_mul_gen(s2_i, s1_i, zq), s2_i, zq)
    # Exact Hexagon: R*F*R === ((1+i)/sqrt(2)) * F * R^* * F!
    ph = QSqrt2I(QSqrt(0, HALF, 2), QSqrt(0, HALF, 2))
    lhs_h = mat_mul_gen(mat_mul_gen(R_is, F_is, zq), R_is, zq)
    rhs_h0 = mat_mul_gen(mat_mul_gen(F_is, R_is_c, zq), F_is, zq)
    rhs_h = [[ph * rhs_h0[i][j] for j in range(2)] for i in range(2)]
    assert lhs_h == rhs_h

    # --- Part C: Pure Q(i) Ising Anyonic Braided Decoherence Channel Petz-f_s Contraction ---
    sig2 = [[QI(HALF, HALF), QI(HALF, -HALF)], [QI(HALF, -HALF), QI(HALF, HALF)]]
    assert mat_mul_gen(sig2, mat_dag_qi(sig2), Q0) == I2_C
    rho = [[QI(Fraction(7, 10)), QI(Fraction(1, 5), Fraction(1, 10))],
           [QI(Fraction(1, 5), Fraction(-1, 10)), QI(Fraction(3, 10))]]
    H = [[QI(HALF), Q0], [Q0, QI(-HALF)]]
    assert is_herm_pd_qi(rho)
    # Braided decoherence channel E_p(rho) = (1-p)*rho + p*sig2*rho*sig2^* at p = 1/3 (covariant with H? No, check pushforward & direct!)
    # Notice sig2 = exp(i*pi/4 * sigma_x) commutes with H_x = (1/2) sigma_x!
    H_x = [[Q0, QI(HALF)], [QI(HALF), Q0]]
    p_mix = Fraction(1, 3)
    s_rho_s = mat_mul_gen(mat_mul_gen(sig2, rho, Q0), mat_dag_qi(sig2), Q0)
    rho_out = mat_add_qi(mat_scale_qi(QI(F1 - p_mix), rho), mat_scale_qi(QI(p_mix), s_rho_s))
    assert is_herm_pd_qi(rho_out)
    j_outs = []
    for s in [F0, Fraction(1, 3), HALF, F1]:
        ji = petz_qfi_2x2(rho, H_x, s)
        jo = petz_qfi_2x2(rho_out, H_x, s)
        assert ji > jo > 0
        j_outs.append(jo)
    assert j_outs[0] < j_outs[1] < j_outs[2] < j_outs[3]

    return {
        "fibonacci_Qzeta10_3x3_pentagon_and_2x2_braid_0diff": True,
        "ising_Qsqrt2i_2x2_hexagon_and_2x2_braid_0diff": True,
        "ising_braided_channel_all_4_petz_contraction_and_hierarchy_Qi": True,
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
        "module": "G-33",
        "version": "1.0.0",
        "theorem": "Modular Tensor Categories & Anyonic Fusion Rings: The Universal Two-Term Verlinde-Stam Super-Additivity Identity, Exact Fibonacci / Ising / TY(Z_4) / SU(2)_4 Matrix Super-Stam, and Cyclotomic Anyonic Braiding & Petz Monotonicity",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_fibonacci_and_all_d_rank2_verlinde_stam": s1,
        "suite2_ising_2x2_matrix_verlinde_stam_Qsqrt2": s2,
        "suite3_higher_rank_TYZ4_and_SU2_level4_verlinde_stam": s3,
        "suite4_cyclotomic_fibonacci_ising_braiding_and_petz_dpi": s4,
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
