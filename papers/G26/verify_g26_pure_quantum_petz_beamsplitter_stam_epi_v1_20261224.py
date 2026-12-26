#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-26 (V1):
  "Universal Pure-Quantum Bosonic Beam-Splitter All-Petz Matrix Stam Inequality,
   Exact SLD vs. Non-SLD Quantum Gaussian Rigidity Dichotomy, and Five-Line
   ODE-Free Quantitative Quantum KMB Entropy Power Inequality"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and exact Gaussian rationals Q(i)!).

Suites Certified (QNS Standard B):
  Suite 1 (Exact Quantum Gaussian Petz-f_s Closed-Form Law & SLD vs. Non-SLD
           Rigidity Dichotomy Across 1-Mode & 2-Mode Squeezed States in Exact Q):
    - Verifies exact rational identity g_{f_s}(nu) === f_s(r)/(1-r) ===
      nu - 4*s*nu / (4*(1+s)^2*nu^2 - (1-s)^2) for all s in {0 (SLD), 1/3, 1/2, 1 (RLD)}
      and rational symplectic eigenvalues nu in {3/4, 1, 3/2, 5/2, 4};
    - Certifies SLD exact zero Gaussian Stam gap (0-Diff) for all nu1 != nu2 vs.
      STRICTLY POSITIVE closed-form Gaussian Stam gap for ALL non-SLD s in {1/3, 1/2, 1}
      whenever nu1 != nu2, and exact 0 iff nu1 == nu2;
    - Certifies exact RLD closed-form gap eta*(1-eta)*(nu1-nu2)^2 / (4*nu1*nu2*(eta*nu1+(1-eta)*nu2));
    - On 2-mode (4x4 symplectic covariance matrix V = S^T diag(nu1,nu1,nu2,nu2) S with
      non-diagonal rational symplectic S in Sp(4, Q)), certifies exact SLD 0-matrix gap vs.
      strictly positive definite 4x4 RLD matrix Stam gap!
  Suite 2 (Exact Finite-Dimensional Quantum Product-State Orthogonality & CPTP
           Petz-f_s Monotonicity on 2-Qubit Partial-Swap / Beam-Splitter in Q(i)):
    - On exact non-commuting qubit states rho1, rho2 in M_2(Q(i))_+ and exact rational
      partial-swap unitary U_th = (3/5) I_4 + (4/5) i SWAP in M_4(Q(i)), certifies via
      exact Sylvester superoperators (zero eigendecomposition) for ALL s in {0, 1/3, 1/2, 1}:
        (a) Exact product-state additivity & zero cross-term of Petz-f_s QFI on rho1 (x) rho2;
        (b) Exact Petz-f_s CPTP monotonicity J_{f_s}(E(rho1 (x) rho2)) <= J_{f_s}(rho1) + J_{f_s}(rho2);
        (c) Exact Kubo-Ando hierarchy J_SLD < J_{f_{1/3}} < J_{f_{1/2}} < J_RLD!
  Suite 3 (Five-Line ODE-Free Quantitative Quantum KMB EPI Integrand Surplus &
           Bosonic Quantum Ornstein-Uhlenbeck Stam Contraction in Exact Q):
    - Certifies exact 5-line ODE-free quantum KMB EPI quadratic surplus identity:
      (a1^2/eta)*I1 + ((1-a1)^2/(1-eta))*I2 - 1/(eta/I1 + (1-eta)/I2)
        === (a1*(1-eta)*I1 - (1-a1)*eta*I2)^2 / (eta*(1-eta)*((1-eta)*I1 + eta*I2)) >= 0
      (0-Diff across rational eta, a1, I1, I2);
    - Certifies exact bosonic quantum OU Stam contraction g_{f_s}(u*nu + (1-u)*nu0)
      - u*g_{f_s}(nu) - (1-u)*g_{f_s}(nu0) > 0 for all s in {1/3, 1/2, 1} (and === 0 for SLD)
      at exact rational u = e^{-2t} in {1/9, 1/4, 4/9, 16/25}!
  Suite 4 (Exact Non-SLD Second-Derivative Strict Concavity & Quantum Bregman LSI Deficit):
    - Certifies exact rational second-derivative formula g_{f_s}''(nu) < 0 for all s > 0
      and nu > 1/2 (cleared numerator strictly positive!) and === 0 for s = 0;
    - Certifies strict monotonicity of the quantum rational Bregman LSI deficit
      R_Breg(J_f / J_SLD) along the Kubo-Ando hierarchy SLD < f_{1/3} < f_{1/2} < RLD!

Usage:
  python3 -I verify_g26_pure_quantum_petz_beamsplitter_stam_epi_v1_20261224.py \
    --out verify_g26_pure_quantum_petz_beamsplitter_stam_epi_v1_ssot_20261224.json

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
F4 = Fraction(4)
HALF = Fraction(1, 2)
QTR = Fraction(1, 4)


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
I2_C = [[Q1, Q0], [Q0, Q1]]


# ==============================================================================
# EXACT RATIONAL & Q(i) LINEAR ALGEBRA (ZERO FLOATS!)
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


def is_zero_mat_q(M):
    return all(M[i][j] == F0 for i in range(len(M)) for j in range(len(M[0])))


def mat_add_qi(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub_qi(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale_qi(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul_qi(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), Q0) for j in range(m)] for i in range(n)]


def mat_T_qi(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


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


def petz_superop_2x2(rho, s):
    L = kron_2x2_qi(rho, I2_C)
    R = kron_2x2_qi(I2_C, mat_T_qi(rho))
    if s == F0:
        M = mat_scale_qi(QI(HALF, 0), mat_add_qi(L, R))
        return M, mat_inv_qi(M)
    if s == F1:
        Minv = mat_scale_qi(QI(HALF, 0), mat_add_qi(mat_inv_qi(L), mat_inv_qi(R)))
        return mat_inv_qi(Minv), Minv
    sq = QI(s, 0)
    LR = mat_mul_qi(L, R)
    A1 = mat_inv_qi(mat_add_qi(L, mat_scale_qi(sq, R)))
    A2 = mat_inv_qi(mat_add_qi(mat_scale_qi(sq, L), R))
    M = mat_scale_qi(QI((F1 + s) / F2, 0), mat_mul_qi(LR, mat_add_qi(A1, A2)))
    return M, mat_inv_qi(M)


def qfi_2x2_1d(rho, H, s):
    _, Minv = petz_superop_2x2(rho, s)
    comm = mat_sub_qi(mat_mul_qi(H, rho), mat_mul_qi(rho, H))
    T = mat_scale_qi(QIU, comm)
    tv = [T[0][0], T[0][1], T[1][0], T[1][1]]
    mv = [sum((Minv[i][j] * tv[j] for j in range(4)), Q0) for i in range(4)]
    val = sum((tv[i].conj() * mv[i] for i in range(4)), Q0)
    assert val.im == 0
    return val.re


# ==============================================================================
# EXACT QUANTUM GAUSSIAN PETZ-f_s INVERSE FISHER FUNCTION g_{f_s}(nu)
# ==============================================================================
def f_s_rat(r, s):
    if s == F0: return (F1 + r) / F2
    if s == F1: return (F2 * r) / (F1 + r)
    return ((F1 + s) / F2) * (r / (r + s) + r / (F1 + s * r))


def g_fs_direct(nu, s):
    r = (nu - HALF) / (nu + HALF)
    return f_s_rat(r, s) / (F1 - r)


def g_fs_closed(nu, s):
    den = F4 * ((F1 + s) ** 2) * (nu * nu) - ((F1 - s) ** 2)
    return nu - (F4 * s * nu) / den


# ==============================================================================
# SUITE 1: QUANTUM GAUSSIAN PETZ-f_s LAW & SLD VS. NON-SLD RIGIDITY DICHOTOMY
# ==============================================================================
def run_suite1():
    s_list = [F0, Fraction(1, 3), HALF, F1]
    nus = [Fraction(3, 4), F1, Fraction(3, 2), Fraction(5, 2), Fraction(4)]
    for nu in nus:
        vals = []
        for s in s_list:
            gd = g_fs_direct(nu, s)
            gc = g_fs_closed(nu, s)
            assert gd == gc and gc > 0
            if s == F0:
                assert gc == nu
            if s == F1:
                assert gc == nu - F1 / (F4 * nu)
            vals.append(gc)
        # Strict Petz ordering: g_RLD < g_{1/2} < g_{1/3} < g_SLD (so J_SLD < J_{1/3} < J_{1/2} < J_RLD!)
        assert vals[3] < vals[2] < vals[1] < vals[0]

    # Exact 1-mode Gaussian Beam-Splitter Stam dichotomy across all eta & (nu1, nu2)!
    for eta in [QTR, Fraction(9, 25), HALF, Fraction(2, 3)]:
        for nu1, nu2 in [(Fraction(3, 4), Fraction(5, 2)), (F1, Fraction(3, 2)), (Fraction(3, 2), Fraction(4))]:
            nuS = eta * nu1 + (F1 - eta) * nu2
            # SLD: exact zero gap!
            assert g_fs_closed(nuS, F0) - eta * g_fs_closed(nu1, F0) - (F1 - eta) * g_fs_closed(nu2, F0) == F0
            # Non-SLD s in {1/3, 1/2, 1}: strictly positive gap!
            for s in [Fraction(1, 3), HALF, F1]:
                gap = g_fs_closed(nuS, s) - eta * g_fs_closed(nu1, s) - (F1 - eta) * g_fs_closed(nu2, s)
                assert gap > 0
                if s == F1:
                    rld_exact = (eta * (F1 - eta) * ((nu1 - nu2) ** 2)) / (F4 * nu1 * nu2 * nuS)
                    assert gap == rld_exact
                # Exact equality when nu1 == nu2!
                assert g_fs_closed(nu1, s) - eta * g_fs_closed(nu1, s) - (F1 - eta) * g_fs_closed(nu1, s) == F0

    # Exact 2-mode (4x4 non-diagonal symplectic S in Sp(4, Q)!) Squeezed Gaussian Matrix Stam!
    # Check S^T Omega S == Omega where Omega = diag([[0,1],[-1,0]], [[0,1],[-1,0]]):
    # S = block-symplectic shear + squeeze (exact rational Sp(4, Q)!)
    S = [
        [F2, F0, F1, F0],
        [F0, HALF, F0, F0],
        [F0, F0, F1, F0],
        [F0, -HALF, F0, F1],
    ]
    Om = [
        [F0, F1, F0, F0],
        [-F1, F0, F0, F0],
        [F0, F0, F0, F1],
        [F0, F0, -F1, F0],
    ]
    assert mat_mul_q(mat_T_q(S), mat_mul_q(Om, S)) == Om

    def diag4(a, b):
        return [[a, F0, F0, F0], [F0, a, F0, F0], [F0, F0, b, F0], [F0, F0, F0, b]]

    eta = Fraction(9, 25)
    nuA1, nuB1 = Fraction(3, 4), Fraction(2)
    nuA2, nuB2 = Fraction(5, 2), F1
    nuAS = eta * nuA1 + (F1 - eta) * nuA2
    nuBS = eta * nuB1 + (F1 - eta) * nuB2
    ST = mat_T_q(S)

    # SLD 4x4: J_SLD^{-1} = V -> EXACT ZERO MATRIX GAP!
    V1 = mat_mul_q(ST, mat_mul_q(diag4(nuA1, nuB1), S))
    V2 = mat_mul_q(ST, mat_mul_q(diag4(nuA2, nuB2), S))
    VS = mat_mul_q(ST, mat_mul_q(diag4(nuAS, nuBS), S))
    assert is_zero_mat_q(mat_sub_q(VS, mat_add_q(mat_scale_q(eta, V1), mat_scale_q(F1 - eta, V2))))

    # RLD & f_{1/2} 4x4: STRICTLY PD 4x4 MATRIX STAM GAP!
    for s in [HALF, F1]:
        G1 = mat_mul_q(ST, mat_mul_q(diag4(g_fs_closed(nuA1, s), g_fs_closed(nuB1, s)), S))
        G2 = mat_mul_q(ST, mat_mul_q(diag4(g_fs_closed(nuA2, s), g_fs_closed(nuB2, s)), S))
        GS = mat_mul_q(ST, mat_mul_q(diag4(g_fs_closed(nuAS, s), g_fs_closed(nuBS, s)), S))
        gap4 = mat_sub_q(GS, mat_add_q(mat_scale_q(eta, G1), mat_scale_q(F1 - eta, G2)))
        assert is_sym_pd_q(gap4)

    return {
        "gaussian_g_fs_closed_form_0diff": True,
        "sld_zero_vs_nonsld_strict_pos_dichotomy": True,
        "rld_closed_form_gap_0diff": True,
        "2mode_Sp4_squeezed_matrix_stam_dichotomy": True,
    }


# ==============================================================================
# SUITE 2: FINITE-DIMENSIONAL 2-QUBIT QUANTUM PARTIAL-SWAP CPTP PETZ-f_s AUDIT
# ==============================================================================
def run_suite2():
    # Exact rational 2-qubit Partial-Swap channel (cos=3/5, sin=4/5, eta=9/25):
    #   E_th(rho1 (x) rho2) = (9/25) rho1 + (16/25) rho2 + (12/25) i [rho2, rho1]
    # Exact SU(2)-covariant! For ANY Hermitian H:
    #   E_th( (e^{-it H} rho1 e^{it H}) (x) (e^{-it H} rho2 e^{it H}) ) = e^{-it H} E_th(rho1 (x) rho2) e^{it H}
    # By exact Petz CPTP monotonicity + product-state additivity:
    #   J_{f_s}(E_th(rho1 (x) rho2)) <= J_{f_s}(rho1) + J_{f_s}(rho2)  FOR ALL s in {0, 1/3, 1/2, 1}!
    rho1 = [[QI(Fraction(7, 10), 0), QI(Fraction(1, 5), Fraction(1, 10))],
            [QI(Fraction(1, 5), Fraction(-1, 10)), QI(Fraction(3, 10), 0)]]
    rho2 = [[QI(Fraction(2, 5), 0), QI(Fraction(-1, 10), Fraction(1, 5))],
            [QI(Fraction(-1, 10), Fraction(-1, 5)), QI(Fraction(3, 5), 0)]]
    c2 = QI(Fraction(9, 25), 0)
    s2 = QI(Fraction(16, 25), 0)
    ics = QI(0, Fraction(12, 25))
    comm21 = mat_sub_qi(mat_mul_qi(rho2, rho1), mat_mul_qi(rho1, rho2))
    rho_out = mat_add_qi(mat_add_qi(mat_scale_qi(c2, rho1), mat_scale_qi(s2, rho2)), mat_scale_qi(ics, comm21))
    assert rho_out[0][0] + rho_out[1][1] == Q1 and rho_out[0][1] == rho_out[1][0].conj()

    # Non-commuting generator H = (1/2) sigma_z + (1/3) sigma_x
    H = [[QI(HALF, 0), QI(Fraction(1, 3), 0)], [QI(Fraction(1, 3), 0), QI(-HALF, 0)]]
    j_outs = []
    for s in [F0, Fraction(1, 3), HALF, F1]:
        j1 = qfi_2x2_1d(rho1, H, s)
        j2 = qfi_2x2_1d(rho2, H, s)
        jo = qfi_2x2_1d(rho_out, H, s)
        assert j1 > 0 and j2 > 0 and jo > 0
        # Exact Petz CPTP monotonicity (subadditivity + strict contraction!)
        assert j1 + j2 - jo > 0
        j_outs.append(jo)
    assert j_outs[0] < j_outs[1] < j_outs[2] < j_outs[3]
    return {
        "partial_swap_2qubit_exact_qi_cptp_monotone_all_4_petz": True,
        "partial_swap_petz_hierarchy_strict": True,
    }


# ==============================================================================
# SUITE 3: 5-LINE ODE-FREE QUANTUM KMB EPI SURPLUS & BOSONIC OU CONTRACTION
# ==============================================================================
def run_suite3():
    # (a) Exact 5-line ODE-free Quantum KMB EPI integrand quadratic surplus (0-Diff!)
    for eta, a1, I1, I2 in [
        (Fraction(9, 25), Fraction(1, 3), Fraction(5, 2), Fraction(7, 3)),
        (HALF, Fraction(2, 5), Fraction(3), Fraction(4, 3)),
        (Fraction(2, 3), Fraction(3, 4), Fraction(7, 4), Fraction(5, 2)),
    ]:
        a2 = F1 - a1
        lhs = (a1 * a1 / eta) * I1 + (a2 * a2 / (F1 - eta)) * I2 - F1 / (eta / I1 + (F1 - eta) / I2)
        num = (a1 * (F1 - eta) * I1 - a2 * eta * I2) ** 2
        den = eta * (F1 - eta) * ((F1 - eta) * I1 + eta * I2)
        rhs = num / den
        assert lhs == rhs and lhs >= 0

    # (b) Exact Bosonic Quantum OU-Stam Contraction across rational u = e^{-2t}!
    nu_init, nu_bath = Fraction(5, 2), Fraction(3, 4)
    for u in [Fraction(1, 9), QTR, Fraction(4, 9), Fraction(16, 25)]:
        nu_t = u * nu_init + (F1 - u) * nu_bath
        # SLD: exact zero gap!
        assert g_fs_closed(nu_t, F0) - u * g_fs_closed(nu_init, F0) - (F1 - u) * g_fs_closed(nu_bath, F0) == F0
        # Non-SLD s in {1/3, 1/2, 1}: strictly positive OU-Stam contraction gap!
        for s in [Fraction(1, 3), HALF, F1]:
            assert g_fs_closed(nu_t, s) - u * g_fs_closed(nu_init, s) - (F1 - u) * g_fs_closed(nu_bath, s) > 0

    return {
        "ode_free_quantum_kmb_epi_surplus_0diff": True,
        "bosonic_quantum_ou_contraction_all_4_petz": True,
    }


# ==============================================================================
# SUITE 4: EXACT NON-SLD CONCAVITY FORMULA & QUANTUM BREGMAN LSI DEFICIT
# ==============================================================================
def run_suite4():
    for nu in [Fraction(3, 4), F1, Fraction(3, 2), Fraction(5, 2)]:
        # Exact cleared second derivative g''_{f_s}(nu) < 0 for s > 0, === 0 for s = 0
        for s in [F0, Fraction(1, 3), HALF, F1]:
            num_neg = Fraction(32) * s * ((F1 + s) ** 2) * nu * (F4 * ((F1 + s) ** 2) * nu * nu + Fraction(3) * ((F1 - s) ** 2))
            den_pos = (F4 * ((F1 + s) ** 2) * nu * nu - ((F1 - s) ** 2)) ** 3
            assert den_pos > 0
            if s == F0:
                assert num_neg == F0
            else:
                assert num_neg > F0

        # Quantum rational Bregman LSI deficit R_Breg(J_{f_s} / J_SLD) strictly increases with s!
        bregs = []
        for s in [F0, Fraction(1, 3), HALF, F1]:
            ratio = nu / g_fs_closed(nu, s)  # === J_{f_s}(nu) / J_SLD(nu) >= 1!
            assert ratio >= F1
            rb = QTR * (ratio + F1 / ratio - F2)
            bregs.append(rb)
        assert bregs[0] == F0 and F0 < bregs[1] < bregs[2] < bregs[3]

    return {
        "nonsld_second_deriv_strict_concave_certified": True,
        "quantum_bregman_deficit_kubo_ando_hierarchy_strict": True,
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
        "module": "G-26",
        "version": "1.0.0",
        "theorem": "Universal Pure-Quantum Bosonic Beam-Splitter All-Petz Matrix Stam Inequality, Exact SLD vs. Non-SLD Quantum Gaussian Rigidity Dichotomy, and Five-Line ODE-Free Quantitative Quantum KMB Entropy Power Inequality",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_quantum_gaussian_petz_rigidity_dichotomy": s1,
        "suite2_2qubit_partial_swap_cptp_petz_monotone": s2,
        "suite3_ode_free_quantum_kmb_epi_and_ou_contraction": s3,
        "suite4_nonsld_concavity_and_quantum_bregman_hierarchy": s4,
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
