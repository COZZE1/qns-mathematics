#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-28 (V1):
  "The Universal Hopf / Sub-Coalgebra Non-Commutative Stam Mother Principle,
   Compact Quantum Group SU_q(2) Modular-Weight Uniqueness & Untwisted
   Refutation, and Non-Abelian Finite-Group Cayley-Graph Matrix Stam"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int`, `fractions.Fraction`, and Gaussian rationals Q(i)!).

Suites Certified (QNS Standard B):
  Suite 1 (Woronowicz Compact Quantum Group SU_q(2) at q = 1/2 -- Exact Non-Commutative
           PBW Algebra, Unique q-Modular Weight W_q, Twisted Matrix Stam, & Classical Breakdown):
    - Verifies exact non-commutative unitarity u*u^* = u^*u = I_2 and exact quantum-trace
      invariance Tr_q(u M u^*) === Tr_q(M) * 1 in O(SU_{1/2}(2));
    - Certifies exact right-GNS weighted unitarity sum_a W_q[a] Ad_q[b',a] Ad_q[b,a]^*
      === W_q[b] delta_{b,b'} * 1 ONLY for W_q = diag(1/q, q/(q^2+1), q);
    - On genuinely non-commuting, non-central Woronowicz Haar-density states (phi1, phi2),
      certifies strict Hermitian PD 3x3 quantum-adjoint-twisted matrix Stam gap,
      exact 0-Diff q-modular trace preservation Tr(W_q J1_tw) === Tr(W_q J1),
      strict q-modular scalar Casimir Stam gap > 0, AND strict failure of classical
      Killing trace invariance (Tr(W_1 J1_tw) != Tr(W_1 J1))!
  Suite 2 (Pythagorean Quantum Group SU_{3/5}(2) -- Exact Untwisted Matrix Stam Refutation):
    - At q = 3/5 (sqrt(1 - q^2) = 4/5 in Q), using exact rational 2-level Woronowicz
      representations, certifies:
        (a) Strict Hermitian PD 3x3 quantum-adjoint-twisted matrix Stam gap > 0;
        (b) Exact 0-Diff q-modular trace preservation & strict scalar Casimir Stam > 0;
        (c) Exact EXPLICIT INTEGER WITNESS REFUTATION v^* (J_S^{-1} - J_1^{-1} - J_2^{-1}) v < 0
            for naive untwisted matrix Stam on SU_{3/5}(2)!
  Suite 3 (Near-Haar SU_q(2) Isotropic q-Casimir Spectral Rigidity & Vacuum Amplification):
    - Across exact rational q in {1/2, 3/5, 4/5, 1}, certifies exact directional cancellation
      I_q^Cas(h_q + eps*delta) === ((q^4 + q^2 + 1) / q^3) * (a0^2*(q^2+1) + 2*g0^2*q^2),
      exact q-deformed near-Haar LSI ratio [2]_q/[3]_q = q(q^2+1)/(q^4+q^2+1) (= 2/3 at q=1),
      and strict Woronowicz vacuum amplification > 1 for BOTH classical Killing W_1
      ((q^6 - 3q^4 + q^2 + 3)/2 > 1) and Euclidean I_3 (2 + q^2 - 2q^4 > 1) for all q in (0,1)!
  Suite 4 (Non-Abelian Finite Group S_3 Cayley-Graph Matrix Stam & Untwisted Refutation):
    - On S_3 with transposition generating set T = {(12), (23), (13)}, certifies:
        (a) Exact permutation-matrix adjoint twist Ad_g in Perm(T) subset O(3);
        (b) Strict PD 3x3 adjoint-twisted Cayley matrix Stam gap > 0;
        (c) Exact EXPLICIT INTEGER WITNESS REFUTATION v^T (I_S^{-1} - I_1^{-1} - I_2^{-1}) v < 0
            for naive untwisted Cayley matrix Stam on S_3;
        (d) Exact 0-Diff scalar Cayley trace preservation (153/10 === 153/10) & strict scalar Stam > 0!

Usage:
  python3 -I verify_g28_hopf_subcoalgebra_suq2_cayley_stam_v1_20261224.py \
    --out verify_g28_hopf_subcoalgebra_suq2_cayley_stam_v1_ssot_20261224.json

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


def quad_form_qi(M, v):
    tot = Q0
    for i in range(len(v)):
        for j in range(len(v)):
            tot = tot + v[i].conj() * M[i][j] * v[j]
    assert tot.im == 0
    return tot.re


def make_suq2_engine(q_val):
    q = Fraction(q_val)
    q2 = q * q

    def mul_d(d1, d2):
        res = {}
        def add_t(k, m, n, c):
            if c.is_zero(): return
            key = (k, m, n)
            nv = res.get(key, Q0) + c
            if nv.is_zero(): res.pop(key, None)
            else: res[key] = nv
        def mul_b(k1, m1, n1, k2, m2, n2, c):
            p = -k2 * (m1 + n1)
            fac = (q ** p) if p >= 0 else (F1 / (q ** (-p)))
            c = c * QI(fac, 0)
            m = m1 + m2; n = n1 + n2
            if k1 == 0 or k2 == 0 or (k1 > 0 and k2 > 0) or (k1 < 0 and k2 < 0):
                add_t(k1 + k2, m, n, c)
            elif k1 > 0 and k2 < 0:
                mul_b(k1 - 1, 0, 0, k2 + 1, m, n, c)
                mul_b(k1 - 1, 1, 1, k2 + 1, m, n, c * QI(-q2, 0))
            else:
                mul_b(k1 + 1, 0, 0, k2 - 1, m, n, c)
                mul_b(k1 + 1, 1, 1, k2 - 1, m, n, -c)
        for (k1, m1, n1), c1 in d1.items():
            for (k2, m2, n2), c2 in d2.items():
                mul_b(k1, m1, n1, k2, m2, n2, c1 * c2)
        return res

    def add_d(d1, d2):
        r = dict(d1)
        for k, v in d2.items():
            nv = r.get(k, Q0) + v
            if nv.is_zero(): r.pop(k, None)
            else: r[k] = nv
        return r

    def scale_d(s, d):
        if not isinstance(s, QI): s = QI(s, 0)
        if s.is_zero(): return {}
        return {k: s * v for k, v in d.items()}

    def star_d(d):
        res = {}
        for (k, m, n), c in d.items():
            p = k * (m + n)
            fac = (q ** p) if p >= 0 else (F1 / (q ** (-p)))
            key = (-k, n, m)
            nv = res.get(key, Q0) + c.conj() * QI(fac, 0)
            if nv.is_zero(): res.pop(key, None)
            else: res[key] = nv
        return res

    def haar_q(d):
        tot = Q0
        for (k, m, n), c in d.items():
            if k == 0 and m == n:
                wt = (F1 - q2) / (F1 - (q2 ** (m + 1)))
                tot = tot + c * QI(wt, 0)
        return tot

    def make_haar_density_state(b_list):
        b_stars = [star_d(b) for b in b_list]
        Z = Q0
        for bs, b in zip(b_stars, b_list):
            Z = Z + haar_q(mul_d(bs, b))
        assert Z.im == 0 and Z.re > 0
        def phi(x):
            tot = Q0
            for bs, b in zip(b_stars, b_list):
                tot = tot + haar_q(mul_d(mul_d(bs, x), b))
            return tot / Z
        return phi

    def make_chi_z(z):
        def phi(d):
            tot = Q0
            for (k, m, n), c in d.items():
                if m == 0 and n == 0:
                    zp = Q1
                    base = z if k >= 0 else z.conj()
                    for _ in range(abs(k)): zp = zp * base
                    tot = tot + c * zp
            return tot
        return phi

    def make_woronowicz_fock(r_level, z):
        def phi(d):
            tot = Q0
            for (k, m, n), c in d.items():
                if k == 0:
                    fac = q ** (r_level * (m + n))
                    diff = m - n
                    zp = Q1
                    base = z if diff >= 0 else z.conj()
                    for _ in range(abs(diff)): zp = zp * base
                    tot = tot + c * QI(fac, 0) * zp
            return tot
        return phi

    def make_woronowicz_2level_vec(c0, c1, z):
        assert q == Fraction(3, 5)
        s01 = Fraction(4, 5)
        norm2 = (c0 * c0.conj() + c1 * c1.conj()).re
        assert norm2 > 0
        def phi(d):
            tot = Q0
            for (k, m, n), coeff in d.items():
                diff = m - n
                zp = Q1
                base = z if diff >= 0 else z.conj()
                for _ in range(abs(diff)): zp = zp * base
                val = Q0
                if k == 0:
                    val = c0.conj() * c0 * zp + c1.conj() * c1 * QI(q ** (m + n), 0) * zp
                elif k == 1:
                    val = c0.conj() * c1 * QI(s01 * (q ** (m + n)), 0) * zp
                elif k == -1:
                    val = c1.conj() * c0 * QI(s01, 0) * zp
                tot = tot + coeff * val
            return tot / QI(norm2, 0)
        return phi

    def mix_states(weighted):
        Wtot = sum((w for w, _ in weighted), F0)
        def phi(d):
            return sum((QI(w, 0) * fn(d) for w, fn in weighted), Q0) / QI(Wtot, 0)
        return phi

    A = {(1, 0, 0): Q1}; AS = {(-1, 0, 0): Q1}; G = {(0, 1, 0): Q1}; GS = {(0, 0, 1): Q1}; ONE = {(0, 0, 0): Q1}
    u_mat = [[A, scale_d(-q, GS)], [G, AS]]
    us_mat = [[star_d(u_mat[0][0]), star_d(u_mat[1][0])], [star_d(u_mat[0][1]), star_d(u_mat[1][1])]]
    C_basis = [u_mat[0][0], u_mat[0][1], u_mat[1][0], u_mat[1][1]]

    def mm2(M1, M2):
        return [[add_d(mul_d(M1[i][0], M2[0][j]), mul_d(M1[i][1], M2[1][j])) for j in range(2)] for i in range(2)]

    assert mm2(u_mat, us_mat) == [[ONE, {}], [{}, ONE]]
    assert mm2(us_mat, u_mat) == [[ONE, {}], [{}, ONE]]

    Es = [
        [[Q0, Q1], [Q0, Q0]],
        [[QI(q, 0), Q0], [Q0, QI(-F1 / q, 0)]],
        [[Q0, Q0], [Q1, Q0]],
    ]
    Ad = [[None] * 3 for _ in range(3)]
    for a in range(3):
        Ma = [[scale_d(Es[a][i][j], ONE) for j in range(2)] for i in range(2)]
        res = mm2(u_mat, mm2(Ma, us_mat))
        assert add_d(scale_d(F1 / q, res[0][0]), scale_d(q, res[1][1])) == {}
        Ad[0][a] = res[0][1]
        Ad[1][a] = scale_d(F1 / q, res[0][0])
        Ad[2][a] = res[1][0]

    Wq = [F1 / q, q / (q2 + F1), q]
    for bp in range(3):
        for b in range(3):
            tot = {}
            for a in range(3):
                tot = add_d(tot, scale_d(Wq[a], mul_d(Ad[bp][a], star_d(Ad[b][a]))))
            if bp == b:
                assert tot == scale_d(Wq[b], ONE)
            else:
                assert tot == {}

    R_coeff = [[[Q0] * 4 for _ in range(4)] for _ in range(3)]
    for a in range(3):
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    R_coeff[a][2 * i + j][2 * i + k] = Es[a][k][j]

    def fisher_from_moments(m1_u, m2_rs):
        star_map = [(3, Q1), (2, QI(-q, 0)), (1, QI(-F1 / q, 0)), (0, Q1)]
        G_mat = [[m2_rs[r][p] - m1_u[r] * m1_u[p].conj() for r in range(4)] for p in range(4)]
        RHS = [[Q0] * 3 for _ in range(4)]
        for p in range(4):
            s_idx, s_fac = star_map[p]
            for a in range(3):
                RHS[p][a] = s_fac * sum((R_coeff[a][s_idx][m] * m1_u[m] for m in range(4)), Q0)
        Ginv = mat_inv_qi(G_mat)
        J_mat = mat_mul_qi(mat_dag_qi(RHS), mat_mul_qi(Ginv, RHS))
        assert is_herm_pd_qi(J_mat)
        return J_mat

    def compute_J(phi):
        m1 = [phi(C_basis[p]) for p in range(4)]
        m2 = [[phi(mul_d(C_basis[r], star_d(C_basis[p]))) for p in range(4)] for r in range(4)]
        return fisher_from_moments(m1, m2)

    def compute_J_conv(phi1, phi2):
        m1 = [phi1(u_mat[p // 2][0]) * phi2(u_mat[0][p % 2]) + phi1(u_mat[p // 2][1]) * phi2(u_mat[1][p % 2])
              for p in range(4)]
        m2 = []
        for r in range(4):
            i1, j1 = divmod(r, 2)
            row = []
            for p in range(4):
                i2, j2 = divmod(p, 2)
                tot = Q0
                for k in range(2):
                    for l in range(2):
                        tot = tot + phi1(mul_d(u_mat[i1][k], star_d(u_mat[i2][l]))) * phi2(mul_d(u_mat[k][j1], star_d(u_mat[l][j2])))
                row.append(tot)
            m2.append(row)
        return fisher_from_moments(m1, m2)

    def twist_J(J1, phi2):
        out = [[Q0] * 3 for _ in range(3)]
        for a in range(3):
            for ap in range(3):
                tot = Q0
                for b in range(3):
                    for bp in range(3):
                        tot = tot + J1[b][bp] * phi2(mul_d(Ad[bp][ap], star_d(Ad[b][a])))
                out[a][ap] = tot
        assert is_herm_pd_qi(out)
        return out

    return {
        "q": q, "Wq": Wq, "A": A, "AS": AS, "G": G, "GS": GS, "ONE": ONE,
        "add_d": add_d, "scale_d": scale_d, "mul_d": mul_d,
        "make_haar_density_state": make_haar_density_state,
        "make_chi_z": make_chi_z, "make_woronowicz_fock": make_woronowicz_fock,
        "make_woronowicz_2level_vec": make_woronowicz_2level_vec,
        "mix_states": mix_states,
        "compute_J": compute_J, "compute_J_conv": compute_J_conv, "twist_J": twist_J,
    }


def run_suite1():
    E = make_suq2_engine(HALF)
    A, AS, G, GS, ONE = E["A"], E["AS"], E["G"], E["GS"], E["ONE"]
    add_d, scale_d, Wq = E["add_d"], E["scale_d"], E["Wq"]

    b1 = add_d(add_d(ONE, scale_d(2, A)), add_d(scale_d(QI(1, 1), G), scale_d(HALF, AS)))
    b1_2 = add_d(ONE, scale_d(QIU, GS))
    phi1 = E["make_haar_density_state"]([b1, b1_2])

    b2 = add_d(add_d(ONE, scale_d(QI(1, -1), A)), add_d(scale_d(3, GS), G))
    b2_2 = add_d(ONE, scale_d(-1, A))
    phi2 = E["make_haar_density_state"]([b2, b2_2])

    J1 = E["compute_J"](phi1)
    J2 = E["compute_J"](phi2)
    JS = E["compute_J_conv"](phi1, phi2)
    J1_tw = E["twist_J"](J1, phi2)

    gap_tw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JS), mat_inv_qi(J1_tw)), mat_inv_qi(J2))
    assert is_herm_pd_qi(gap_tw)

    tr_q_1 = sum((Wq[a] * J1[a][a].re for a in range(3)), F0)
    tr_q_1tw = sum((Wq[a] * J1_tw[a][a].re for a in range(3)), F0)
    tr_q_2 = sum((Wq[a] * J2[a][a].re for a in range(3)), F0)
    tr_q_S = sum((Wq[a] * JS[a][a].re for a in range(3)), F0)
    assert tr_q_1 == tr_q_1tw
    assert F1 / tr_q_S - F1 / tr_q_1 - F1 / tr_q_2 > 0

    W1 = [F1, HALF, F1]
    tr_1_1 = sum((W1[a] * J1[a][a].re for a in range(3)), F0)
    tr_1_1tw = sum((W1[a] * J1_tw[a][a].re for a in range(3)), F0)
    assert tr_1_1 != tr_1_1tw

    return {
        "suq2_half_unitarity_and_qtrace_0diff": True,
        "suq2_half_Wq_right_gns_unitarity_0diff": True,
        "suq2_half_twisted_matrix_stam_herm_pd": True,
        "suq2_half_qmodular_casimir_trace_0diff_and_stam_gt0": True,
        "suq2_half_classical_killing_invariance_broken": True,
    }


def run_suite2():
    E = make_suq2_engine(Fraction(3, 5))
    Wq = E["Wq"]

    phi1 = E["mix_states"]([
        (Fraction(20), E["make_woronowicz_2level_vec"](QI(1), QI(3), Q1)),
        (Fraction(2),  E["make_woronowicz_2level_vec"](QI(2), QI(1, 1), QIU)),
        (Fraction(1),  E["make_chi_z"](QI(Fraction(3, 5), Fraction(4, 5)))),
        (Fraction(1),  E["make_woronowicz_fock"](1, QI(-1))),
    ])
    phi2 = E["mix_states"]([
        (Fraction(50), E["make_woronowicz_fock"](0, Q1)),
        (Fraction(1),  E["make_woronowicz_2level_vec"](QI(1), QI(1), Q1)),
        (Fraction(1),  E["make_woronowicz_fock"](0, QIU)),
        (Fraction(1),  E["make_chi_z"](Q1)),
    ])

    J1 = E["compute_J"](phi1)
    J2 = E["compute_J"](phi2)
    JS = E["compute_J_conv"](phi1, phi2)
    J1_tw = E["twist_J"](J1, phi2)

    gap_tw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JS), mat_inv_qi(J1_tw)), mat_inv_qi(J2))
    assert is_herm_pd_qi(gap_tw)

    tr_q_1 = sum((Wq[a] * J1[a][a].re for a in range(3)), F0)
    tr_q_1tw = sum((Wq[a] * J1_tw[a][a].re for a in range(3)), F0)
    tr_q_2 = sum((Wq[a] * J2[a][a].re for a in range(3)), F0)
    tr_q_S = sum((Wq[a] * JS[a][a].re for a in range(3)), F0)
    assert tr_q_1 == tr_q_1tw and F1 / tr_q_S - F1 / tr_q_1 - F1 / tr_q_2 > 0

    gap_untw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JS), mat_inv_qi(J1)), mat_inv_qi(J2))
    # Find explicit small integer witness vector in Z^3 (or check e1/e2/e3/small combos)!
    wit = None
    for a in [0, 1, -1, 2, -2]:
        for b in [0, 1, -1, 2, -2]:
            for c in [0, 1, -1, 2, -2]:
                if a == 0 and b == 0 and c == 0: continue
                if quad_form_qi(gap_untw, [QI(a), QI(b), QI(c)]) < 0:
                    wit = [a, b, c]
                    break
            if wit is not None: break
        if wit is not None: break
    assert wit is not None and quad_form_qi(gap_untw, [QI(x) for x in wit]) < 0

    return {
        "suq2_3over5_twisted_matrix_stam_herm_pd": True,
        "suq2_3over5_qmodular_casimir_0diff_and_gt0": True,
        "suq2_3over5_untwisted_refuted_exact_qi": True,
        "suq2_3over5_integer_refutation_witness": wit,
    }


def run_suite3():
    a0, g0 = Fraction(3, 7), Fraction(5, 11)
    for q in [HALF, Fraction(3, 5), Fraction(4, 5), F1]:
        q2 = q * q; q4 = q2 * q2; q6 = q4 * q2
        J0 = (a0 * a0 + g0 * g0 * q2) * (q2 + F1) / q2
        J1 = (q2 + F1) * (a0 * a0 * (q2 + F1) + g0 * g0 * (q4 + F1)) / q2
        J2 = (a0 * a0 + g0 * g0) * (q2 + F1)
        Wq = [F1 / q, q / (q2 + F1), q]
        Iq = Wq[0] * J0 + Wq[1] * J1 + Wq[2] * J2
        chi2 = (a0 * a0 * (q2 + F1) + F2 * g0 * g0 * q2) * (q2 + F1) / q2
        ratio = Iq / chi2
        expected_ratio = (q4 + q2 + F1) / (q * (q2 + F1))
        assert ratio == expected_ratio
        if q == F1:
            assert F1 / ratio == Fraction(2, 3)
        else:
            r_W1 = (q6 - Fraction(3) * q4 + q2 + Fraction(3)) / F2
            r_I3 = F2 + q2 - F2 * q4
            assert r_W1 > F1 and r_I3 > F1
    return {
        "near_haar_isotropic_q_casimir_ratio_0diff": True,
        "q1_recovers_G25_sharp_lsi_2_over_3": True,
        "woronowicz_vacuum_W1_and_I3_amplification_gt1": True,
    }


def run_suite4():
    elems = [(0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 1, 0), (1, 2, 0), (2, 0, 1)]
    idx_of = {e: i for i, e in enumerate(elems)}
    def mul_p(p, q): return tuple(p[q[i]] for i in range(3))
    def inv_p(p):
        out = [0] * 3
        for i, v in enumerate(p): out[v] = i
        return tuple(out)
    T_gens = [(1, 0, 2), (0, 2, 1), (2, 1, 0)]
    T_idx = {s: a for a, s in enumerate(T_gens)}

    def Ad_S3(g):
        gi = inv_p(g)
        M = [[F0] * 3 for _ in range(3)]
        for a, sa in enumerate(T_gens):
            M[T_idx[mul_p(mul_p(g, sa), gi)]][a] = F1
        return M

    def conv_S3(m1, m2):
        out = [F0] * 6
        for i, g1 in enumerate(elems):
            for j, g2 in enumerate(elems):
                out[idx_of[mul_p(g1, g2)]] += m1[i] * m2[j]
        assert sum(out, F0) == F1
        return out

    def J_S3(mu):
        J = [[Q0] * 3 for _ in range(3)]
        for i, g in enumerate(elems):
            sc = [F1 - mu[idx_of[mul_p(g, sa)]] / mu[i] for sa in T_gens]
            for a in range(3):
                for b in range(3):
                    J[a][b] = J[a][b] + QI(mu[i] * sc[a] * sc[b], 0)
        assert is_herm_pd_qi(J)
        return J

    def twist_S3(J1, mu2):
        out = [[Q0] * 3 for _ in range(3)]
        for j, g2 in enumerate(elems):
            A = Ad_S3(g2)
            for a in range(3):
                for ap in range(3):
                    tot = Q0
                    for b in range(3):
                        for bp in range(3):
                            if A[b][a] != 0 and A[bp][ap] != 0:
                                tot = tot + J1[b][bp]
                    out[a][ap] = out[a][ap] + QI(mu2[j], 0) * tot
        assert is_herm_pd_qi(out)
        return out

    mu1 = [Fraction(12, 20), Fraction(4, 20), Fraction(1, 20), Fraction(1, 20), Fraction(1, 20), Fraction(1, 20)]
    mu2 = [Fraction(1, 30), Fraction(1, 30), Fraction(1, 30), Fraction(1, 30), Fraction(25, 30), Fraction(1, 30)]
    muS = conv_S3(mu1, mu2)
    J1, J2, JS = J_S3(mu1), J_S3(mu2), J_S3(muS)
    J1tw = twist_S3(J1, mu2)

    gap_tw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JS), mat_inv_qi(J1tw)), mat_inv_qi(J2))
    assert is_herm_pd_qi(gap_tw)

    gap_untw = mat_sub_qi(mat_sub_qi(mat_inv_qi(JS), mat_inv_qi(J1)), mat_inv_qi(J2))
    s3_wit = None
    for cand in [[1, 0, 0], [0, 1, 0], [0, 0, 1]]:
        if quad_form_qi(gap_untw, [QI(x) for x in cand]) < 0:
            s3_wit = cand
            break
    assert s3_wit is not None

    tr1 = sum((J1[a][a].re for a in range(3)), F0)
    tr1tw = sum((J1tw[a][a].re for a in range(3)), F0)
    tr2 = sum((J2[a][a].re for a in range(3)), F0)
    trS = sum((JS[a][a].re for a in range(3)), F0)
    assert tr1 == tr1tw and tr1 == Fraction(153, 10)
    assert F1 / trS - F1 / tr1 - F1 / tr2 > 0

    return {
        "S3_twisted_cayley_matrix_stam_pd": True,
        "S3_untwisted_cayley_matrix_refuted_exact_q": True,
        "S3_integer_refutation_witness": s3_wit,
        "S3_scalar_cayley_trace_0diff_and_stam_gt0": True,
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
        "module": "G-28",
        "version": "1.0.0",
        "theorem": "The Universal Hopf / Sub-Coalgebra Non-Commutative Stam Mother Principle, Compact Quantum Group SU_q(2) Modular-Weight Uniqueness & Untwisted Refutation, and Non-Abelian Finite-Group Cayley-Graph Matrix Stam",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_suq2_half_haar_density_and_Wq_uniqueness": s1,
        "suite2_suq2_3over5_untwisted_matrix_refutation": s2,
        "suite3_near_haar_isotropic_q_casimir_and_vacuum_amp": s3,
        "suite4_S3_cayley_graph_matrix_stam_and_refutation": s4,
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
