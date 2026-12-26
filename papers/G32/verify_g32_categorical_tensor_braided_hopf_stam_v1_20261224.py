#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-32 (V1):
  "Categorical Monoidal / Rigid C*-Tensor Stam, the Universal Quantum-Dimension
   Near-Haar Fisher Law d_q(V) - d_q(V)^{-1}, and the Exact Cubic Phase Transition
   q_c^3 + 2 q_c - 1 = 0 on Majid's Braided Hopf Line A_q^1"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and Gaussian rationals Q(i)!).

Suites Certified (QNS Standard B):
  Suite 1 (Universal Categorical Quantum-Dimension Near-Haar Fisher Law on Rigid C*-Tensor
           Categories & Non-Kac U_N^+(F) across N = 2, 3, 4):
    - Directly builds the F^2-orthogonal sl_N^{(F)} basis and Right-GNS weights W_R for
      non-Kac U_2^+(1, 1/2), U_2^+(1, 3/5), U_3^+(4, 2, 1), U_3^+(5, 3, 1), U_4^+(7, 5, 3, 1),
      and Kac U_3^+(I_3);
    - On arbitrary asymmetric rational perturbation matrices M in M_N(Q), certifies 0-Diff:
        (I_{U_N^+(F)}^{Cas} / chi^2) * Tr(F^2) === Tr(F^2)*Tr(F^{-2}) - 1 = d_F(V)^2 - 1
      (which under canonical normalization Tr(F^2)=Tr(F^{-2})=d_F(V) equals d_F(V) - 1/d_F(V)!);
    - Certifies strict Cauchy-Schwarz non-Kac amplification d_F(V)^2 - N^2 > 0 iff F^2 !propto I_N!
  Suite 2 (Abstract Dagger / Markov-Category Monoidal Schur-Complement DPI in Exact Q(i)):
    - Constructs exact rational/Gaussian-rational isometry V in M_{8x4}(Q(i)) (V^* V === I_4),
      non-commuting Hermitian PD Gram operator G in M_8(Q(i))_{++}, and score frame R in M_{4x3}(Q(i));
    - Certifies 0-Diff V^* V === I_4 and strict Hermitian PD of the categorical Data Processing
      Inequality residual (V R)^* G^{-1} (V R) - R^* (V^* G V)^{-1} R > 0!
  Suite 3 (Majid's Braided Hopf Line A_q^1 -- Exact Cubic Phase Transition q_c^3 + 2 q_c - 1 = 0):
    - Certifies exact extra-mass factorization D_q = [4 choose 2]_q - 2 === (q + 1)*(q^3 + 2*q - 1)
      and exact braided q-cumulant additivity obstruction [4 choose 2]_q - 2*[3]_q === (q - 1)*(q + 1)*(q^2 + q + 1);
    - On the valid 3-point rational measure mu = (1/2)delta_{-1} + (1/4)delta_0 + (1/4)delta_2 (H_3 = 9/8 > 0),
      certifies exact refutations Gap_3(0) = -2 < 0, Gap_3(1/3) = -32/65 < 0, Gap_3(2/5) = -238/1131 < 0,
      exact fermionic boundary Gap_3(-1) = 0, and strict positivity Gap_3(1/2) = 6/35 > 0,
      Gap_3(3/4) = 826/925 > 0, Gap_3(1) = 4/3 > 0;
    - Certifies unconditional braided K = 3 Stam > 0 on an asymmetric pair (mu_1, mu_2) for q in {-1, 1/2, 3/4, 1}!
  Suite 4 (Yang-Baxter R-Matrix, Hecke Algebra, & Temperley-Lieb TL(d_q) on Rep(SU_q(2))):
    - Across q in {1/2, 3/5, 4/5, 1}, certifies 0-Diff Hecke relation (R_q - q I_4)(R_q + q^{-1} I_4) === 0,
      8x8 Yang-Baxter braid equation R_{12} R_{23} R_{12} === R_{23} R_{12} R_{23}, Temperley-Lieb
      idempotency e_1^2 === e_1, Jones projection law e_1 e_2 e_1 === d_q^{-2} e_1 (d_q = q + q^{-1}),
      and exact rank-1 trace Tr(e_q) === 1!

Usage:
  python3 -I verify_g32_categorical_tensor_braided_hopf_stam_v1_20261224.py \
    --out verify_g32_categorical_tensor_braided_hopf_stam_v1_ssot_20261224.json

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


def mat_mul_q(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum((A[i][k] * B[k][j] for k in range(p)), F0) for j in range(m)] for i in range(n)]


def kron_q(A, B):
    na, ma = len(A), len(A[0]); nb, mb = len(B), len(B[0])
    return [[A[i // nb][j // mb] * B[i % nb][j % mb] for j in range(ma * mb)] for i in range(na * nb)]


# ==============================================================================
# SUITE 1: UNIVERSAL CATEGORICAL QUANTUM-DIMENSION NEAR-HAAR FISHER LAW
# ==============================================================================
def run_suite1():
    cases = [
        ("SU_q(2)_1over2", [F1, HALF], False),
        ("SU_q(2)_3over5", [F1, Fraction(3, 5)], False),
        ("U_3^+(4,2,1)", [Fraction(4), F2, F1], False),
        ("U_3^+(5,3,1)", [Fraction(5), Fraction(3), F1], False),
        ("U_4^+(7,5,3,1)", [Fraction(7), Fraction(5), Fraction(3), F1], False),
        ("Kac_U_3^+(I_3)", [F1, F1, F1], True),
    ]
    dF_sq_table = {}
    for label, f_diag, is_kac in cases:
        N = len(f_diag)
        f2 = [x * x for x in f_diag]
        trF2 = sum(f2, F0)
        trFm2 = sum((F1 / x for x in f2), F0)
        dF_sq = trF2 * trFm2

        # Verify Cauchy-Schwarz non-Kac excess d_F(V)^2 - N^2 === sum_{i<j} (f_i^2 - f_j^2)^2 / (f_i^2 f_j^2)
        cs_rhs = sum(((f2[i] - f2[j]) ** 2) / (f2[i] * f2[j]) for i in range(N) for j in range(i + 1, N))
        assert dF_sq - Fraction(N * N) == cs_rhs
        if is_kac:
            assert dF_sq == Fraction(N * N)
        else:
            assert dF_sq > Fraction(N * N)

        # Build exact sl_N^{(F)} basis & Right-GNS weights W_R
        B_list = []; WR_list = []
        for k in range(N):
            for l in range(N):
                if k != l:
                    B = [[F0] * N for _ in range(N)]; B[k][l] = F1
                    B_list.append(B); WR_list.append(F1 / f2[l])
        S_prev = f2[0]
        for m in range(1, N):
            B = [[F0] * N for _ in range(N)]
            for r in range(m): B[r][r] = f2[m]
            B[m][m] = -S_prev
            norm_m = S_prev * f2[m] * (S_prev + f2[m])
            B_list.append(B); WR_list.append(F1 / norm_m)
            S_prev += f2[m]

        # Test on TWO completely different asymmetric rational matrices M1, M2 in M_N(Q) (proving M-independence!)
        for shift in (2, 13):
            M = [[Fraction(3 * i + 7 * j + shift, 11) for j in range(N)] for i in range(N)]
            chi2 = trF2 * sum((M[i][j] * M[i][j] / f2[j] for i in range(N) for j in range(N)), F0)
            # Exact Right-GNS derivation on u^*: R_a(u^*) = -B_a u^* -> entry (i, j) is -sum_l B_a[j][l] M[i][l]
            I_R = F0
            for Ba, wa in zip(B_list, WR_list):
                ja = F0
                for i in range(N):
                    for j in range(N):
                        val = sum((Ba[j][l] * M[i][l] for l in range(N)), F0)
                        if val != 0:
                            ja += (trF2 / f2[j]) * val * val
                I_R += wa * ja
            assert (I_R / chi2) * trF2 == dF_sq - F1

        dF_sq_table[label] = str(dF_sq)

    return {
        "universal_categorical_qdim_fisher_law_N234_0diff": True,
        "cauchy_schwarz_strict_nonkac_amplification_0diff": True,
        "quantum_dim_squared_table": dF_sq_table,
    }


# ==============================================================================
# SUITE 2: ABSTRACT DAGGER / MARKOV-CATEGORY SCHUR-COMPLEMENT DPI IN EXACT Q(i)
# ==============================================================================
def run_suite2():
    # Build an exact 8x4 Q(i) isometry V (V^* V === I_4) from two 4x2 unitary blocks
    # 2x2 unitary blocks with denom 5: U1 = (1/5)[[3, 4i], [4i, 3]], U2 = (1/5)[[4, 3], [-3, 4]]
    # Stack two scaled blocks (1/5)*[[3, 4i], ...] and (1/5)*[[4, 3], ...] / ? Use Pythagorean (3, 4, 5):
    #   Col 0: [3/5, 0, 4i/5, 0, 0, 0, 0, 0]
    #   Col 1: [0, 3/5, 0, 4/5, 0, 0, 0, 0]
    #   Col 2: [0, 0, 0, 0, 3/5, 4i/5, 0, 0]
    #   Col 3: [0, 0, 0, 0, 0, 0, 4/5, -3i/5]
    # Better: use 4-component Pythagorean (1/5)*(1, 2, 2, 4)? 1+4+4+16 = 25 = 5^2!!
    # Orthogonal 8x4 isometry V with ALL columns mixing rows cleanly (using Hadamard signs on (1,2,2,4)/5):
    s = Fraction(1, 5)
    V = [
        [QI(s),      QI(2*s),    QI(2*s),    QI(4*s)],
        [QI(2*s),    QI(-s),     QI(4*s),    QI(-2*s)],
        [QI(0, 2*s), QI(0, 4*s), QI(0, -s),  QI(0, -2*s)],
        [QI(0, 4*s), QI(0, -2*s),QI(0, -2*s),QI(0, s)],
        [Q0,         Q0,         Q0,         Q0],
        [Q0,         Q0,         Q0,         Q0],
        [Q0,         Q0,         Q0,         Q0],
        [Q0,         Q0,         Q0,         Q0],
    ]
    # Mix top 4 rows with bottom 4 rows via exact (3/5, 4/5) rotation so ALL 8 rows are active!
    V_full = [[Q0] * 4 for _ in range(8)]
    for i in range(4):
        for j in range(4):
            V_full[i][j] = QI(Fraction(3, 5), 0) * V[i][j]
            V_full[i + 4][j] = QI(0, Fraction(4, 5)) * V[(i + 1) % 4][j]
    V = V_full
    VdV = mat_mul_qi(mat_dag_qi(V), V)
    I4 = [[Q1 if i == j else Q0 for j in range(4)] for i in range(4)]
    assert VdV == I4

    # Construct strictly Hermitian PD non-commuting Gram matrix G = A^* A + I_8 in M_8(Q(i))_{++}
    A = [[QI(Fraction((i + 2 * j + 1) % 5 - 2, 3), Fraction((i * j + 1) % 3 - 1, 4)) for j in range(8)] for i in range(8)]
    G = mat_mul_qi(mat_dag_qi(A), A)
    for i in range(8):
        G[i][i] = G[i][i] + QI(2, 0)
    assert is_herm_pd_qi(G)

    # Derivation score frame R in M_{4x3}(Q(i)) of full column rank 3
    R = [
        [Q1, QIU, Q0],
        [QI(2), Q1, QIU],
        [Q0, QI(-1), Q1],
        [QIU, Q0, QI(2)],
    ]
    VR = mat_mul_qi(V, R)
    I_big = mat_mul_qi(mat_dag_qi(VR), mat_mul_qi(mat_inv_qi(G), VR))
    G_sub = mat_mul_qi(mat_dag_qi(V), mat_mul_qi(G, V))
    I_sub = mat_mul_qi(mat_dag_qi(R), mat_mul_qi(mat_inv_qi(G_sub), R))
    dpi_res = mat_sub_qi(I_big, I_sub)
    assert is_herm_pd_qi(I_big) and is_herm_pd_qi(I_sub) and is_herm_pd_qi(dpi_res)

    return {
        "exact_8x4_Qi_isometry_VdV_eq_I4_0diff": True,
        "markov_category_schur_dpi_residual_strict_herm_pd": True,
    }


# ==============================================================================
# SUITE 3: MAJID'S BRAIDED HOPF LINE A_q^1 CUBIC PHASE TRANSITION
# ==============================================================================
def run_suite3():
    # Valid 3-point rational probability measure mu = (1/2)d_{-1} + (1/4)d_0 + (1/4)d_2
    a = Fraction(3, 2); b = Fraction(3, 2); c = Fraction(9, 2); M = c - a * a
    assert a * M - b * b == Fraction(9, 8) > 0

    # Exact cubic phase transition checks across q
    gap_witnesses = {}
    for qv in [Fraction(-1), F0, Fraction(1, 3), Fraction(2, 5), HALF, Fraction(3, 4), F1, F2]:
        q2 = qv * qv; q3 = q2 * qv; q4 = q2 * q2
        qbin42 = q4 + q3 + F2 * q2 + qv + F1
        qint3 = q2 + qv + F1
        Dq = qbin42 - F2
        assert Dq == (qv + F1) * (q3 + F2 * qv - F1)
        assert qbin42 - F2 * qint3 == (qv - F1) * (qv + F1) * (q2 + qv + F1)

        M_S = F2 * M + Dq * a * a
        assert M_S > 0
        gap3 = (b * b) / M + (b * b) / M - ((F2 * b) ** 2) / M_S
        assert gap3 == (F2 * Dq * a * a * b * b) / (M * M_S)
        gap_witnesses[str(qv)] = str(gap3)

    assert gap_witnesses["-1"] == "0"
    assert gap_witnesses["0"] == "-2"
    assert gap_witnesses["1/3"] == "-32/65"
    assert gap_witnesses["2/5"] == "-238/1131"
    assert gap_witnesses["1/2"] == "6/35"
    assert gap_witnesses["3/4"] == "826/925"
    assert gap_witnesses["1"] == "4/3"

    # Also test asymmetric pair (mu_1, mu_2) for q in {-1, 1/2, 3/4, 1}:
    # mu_2 = (2/3)d_{-1} + (1/3)d_2 -> m1=0, a2=2, b2=2, c2=6, M2=2, H3_2 = 2*2 - 4 = 0 -> mix with 1/2*(d_{-1}+d_1):
    # Better: mu_2 = (1/2)d_{-1} + (1/6)d_0 + (1/3)d_{3/2}: m1 = -1/2 + 1/2 = 0, a2=1/2+3/4=5/4, b2=-1/2+9/8=5/8, c2=1/2+27/16=35/16
    a2 = Fraction(5, 4); b2 = Fraction(5, 8); c2 = Fraction(35, 16); M2 = c2 - a2 * a2
    assert a2 * M2 - b2 * b2 > 0
    for qv in [Fraction(-1), HALF, Fraction(3, 4), F1]:
        Dq = (qv + F1) * (qv ** 3 + F2 * qv - F1)
        M_S = M + M2 + Dq * a * a2
        gap_asym = (b * b) / M + (b2 * b2) / M2 - ((b + b2) ** 2) / M_S
        assert gap_asym == ((M2 * b - M * b2) ** 2 + Dq * a * a2 * (M2 * b * b + M * b2 * b2)) / (M * M2 * M_S)
        assert gap_asym > 0

    return {
        "braided_extra_mass_cubic_factorization_0diff": True,
        "braided_qcumulant_obstruction_only_zero_at_pm1": True,
        "exact_3pt_measure_phase_transition_gaps": gap_witnesses,
        "asymmetric_pair_braided_K3_stam_strict_pos": True,
    }


# ==============================================================================
# SUITE 4: YANG-BAXTER R-MATRIX, HECKE & TEMPERLEY-LIEB TL(d_q) ON Rep(SU_q(2))
# ==============================================================================
def run_suite4():
    I2 = [[F1, F0], [F0, F1]]
    I4 = [[F1 if i == j else F0 for j in range(4)] for i in range(4)]
    Z4 = [[F0] * 4 for _ in range(4)]
    I8 = [[F1 if i == j else F0 for j in range(8)] for i in range(8)]
    Z8 = [[F0] * 8 for _ in range(8)]

    for qv in [HALF, Fraction(3, 5), Fraction(4, 5), F1]:
        qi = F1 / qv
        dq = qv + qi
        Rc = [
            [qv, F0, F0, F0],
            [F0, qv - qi, F1, F0],
            [F0, F1, F0, F0],
            [F0, F0, F0, qv],
        ]
        # 1. Exact Hecke relation (Rc - q I_4)(Rc + q^{-1} I_4) === 0
        H1 = [[Rc[i][j] - (qv if i == j else F0) for j in range(4)] for i in range(4)]
        H2 = [[Rc[i][j] + (qi if i == j else F0) for j in range(4)] for i in range(4)]
        assert mat_mul_q(H1, H2) == Z4

        # 2. Exact 8x8 Yang-Baxter braid equation R12 R23 R12 === R23 R12 R23
        R12 = kron_q(Rc, I2)
        R23 = kron_q(I2, Rc)
        assert mat_mul_q(mat_mul_q(R12, R23), R12) == mat_mul_q(mat_mul_q(R23, R12), R23)

        # 3. Exact Temperley-Lieb projection e_q = (q I_4 - Rc) / d_q and Jones law e1 e2 e1 === d_q^{-2} e1
        eq4 = [[((qv if i == j else F0) - Rc[i][j]) / dq for j in range(4)] for i in range(4)]
        assert sum((eq4[i][i] for i in range(4)), F0) == F1
        assert mat_mul_q(eq4, eq4) == eq4
        e1 = kron_q(eq4, I2)
        e2 = kron_q(I2, eq4)
        e121 = mat_mul_q(mat_mul_q(e1, e2), e1)
        inv_dq2 = F1 / (dq * dq)
        assert e121 == [[inv_dq2 * e1[i][j] for j in range(8)] for i in range(8)]

    return {
        "hecke_quadratic_relation_all_q_0diff": True,
        "yang_baxter_8x8_braid_equation_all_q_0diff": True,
        "temperley_lieb_jones_projection_e1e2e1_0diff": True,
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
        "module": "G-32",
        "version": "1.0.0",
        "theorem": "Categorical Monoidal / Rigid C*-Tensor Stam, the Universal Quantum-Dimension Near-Haar Fisher Law d_q(V) - d_q(V)^{-1}, and the Exact Cubic Phase Transition q_c^3 + 2 q_c - 1 = 0 on Majid's Braided Hopf Line A_q^1",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_universal_categorical_qdim_fisher_law": s1,
        "suite2_markov_category_schur_dpi_Qi": s2,
        "suite3_majid_braided_line_cubic_phase_transition": s3,
        "suite4_yang_baxter_hecke_temperley_lieb_braiding": s4,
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
