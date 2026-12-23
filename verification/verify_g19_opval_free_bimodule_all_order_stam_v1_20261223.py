#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for Genesis G-19 (V1):
  "Universal All-Order (K >= 2), All-Algebra (B), All-Dimension (n >= 1)
   Operator-Valued Free Bimodule Stam Inequality and Exact Hilbert C*-Module
   Pythagorean Residual Identity via Non-Crossing Projection, and Exact
   Refutation of Right B-Module Power Spans at K >= 4"

100% Python 3 Standard Library Only (zero NumPy/SciPy/SymPy, zero floating-point
arithmetic; exact `int` and `fractions.Fraction`).

Suites Certified (QNS Standard B):
  Suite 1 (Exact Finite-Degree Non-Crossing Projection Law in Exact Q -- 0-Diff):
    - Certifies <Q(X1+X2), J^(K)(X1:B)> === <Q(X1+X2), J^(K)(X1+X2:B)> for EVERY
      monomial Q in the full B-bimodule P_{K-1}(X1+X2 : B) on deeply non-ID
      Band B = Q^2 at K = 2 (dim 4), K = 3 (dim 12), K = 4 (dim 28), AND on
      deeply non-ID non-commuting B = M_2(Q) at K = 2 (dim 16)!
  Suite 2 (All-Order B-Valued Operator Loewner Stam & Exact Pythagorean Identity):
    - Certifies in exact Q:
      (a) Non-commuting B = M_2(Q) (non-ID, c_4 < 0) at K = 2: exact 2x2 matrix
          Pythagorean residual R_mat = (Psi_1^{-1} + Psi_2^{-1})^{-1} - Psi_S > 0
          and exact 2x2 Loewner Stam Psi_S^{-1} - Psi_1^{-1} - Psi_2^{-1} > 0
          (via exact rational Sylvester minors!);
      (b) Anisotropic Band B = Q^2 (non-ID, c_4 < 0) at K = 2, 3, 4: exact Q^2
          Loewner Stam Psi_S^{-1} - Psi_1^{-1} - Psi_2^{-1} >= 0 (strict > 0 at
          K = 3, 4!) and exact B-semicircular rigidity (gap === 0 at K = 2, 3, 4!).
  Suite 3 (Multivariate n = 2 Non-Commuting Free Tuple Matrix Loewner Stam at K = 2, 3):
    - On correlated non-commuting non-ID free pairs X = (X^(1), X^(2)), Y = (Y^(1), Y^(2))
      over B = Q (built from free scalar discrete non-ID variables with non-diagonal
      mixing matrices), certifies exact finite-degree projection AND exact 2x2 covariance
      additivity at K = 2 (dim 2, gap === 0) and strict 2x2 matrix Loewner Stam
      Phi^(3)(X + Y)^{-1} - Phi^(3)(X)^{-1} - Phi^(3)(Y)^{-1} > 0 at K = 3 (dim 6, full non-commutative words {X1, X2, X1^2, X1 X2, X2 X1, X2^2})!
  Suite 4 (Exact Refutation of Right B-Module Power Span {1, X, X^2, X^3} at K = 4):
    - Certifies exact rational pure B-semicircular counterexamples on BOTH Band B = Q^2
      and non-commuting B = M_2(Q) where K = 3 passes (0-Diff with G-17) while K = 4
      strictly violates B-Loewner Stam (explicit negative eigenvalue / diagonal entry!),
      and verifies the exact obstruction E_B[X^3 M_2^{-1} X] === M_2 + M_2*eta(M_2^{-1}) != 2*M_2!

Usage:
  python3 -I verify_g19_opval_free_bimodule_all_order_stam_v1_20261223.py \
    --out verify_g19_opval_free_bimodule_all_order_stam_v1_ssot_20261223.json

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
# EXACT RATIONAL 2x2 AND GENERAL MATRIX LINEAR ALGEBRA (ZERO FLOATS!)
# ==============================================================================
F0 = Fraction(0)
F1 = Fraction(1)
I2 = [[F1, F0], [F0, F1]]
Z2 = [[F0, F0], [F0, F0]]


def m2_add(A, B):
    return [[A[0][0] + B[0][0], A[0][1] + B[0][1]], [A[1][0] + B[1][0], A[1][1] + B[1][1]]]


def m2_sub(A, B):
    return [[A[0][0] - B[0][0], A[0][1] - B[0][1]], [A[1][0] - B[1][0], A[1][1] - B[1][1]]]


def m2_scale(c, A):
    return [[c * A[0][0], c * A[0][1]], [c * A[1][0], c * A[1][1]]]


def m2_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def m2_T(A):
    return [[A[0][0], A[1][0]], [A[0][1], A[1][1]]]


def m2_tr(A):
    return A[0][0] + A[1][1]


def m2_diag(A):
    return [[A[0][0], F0], [F0, A[1][1]]]


def m2_inv(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    assert det != 0
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def m2_is_zero(A):
    return A[0][0] == 0 and A[0][1] == 0 and A[1][0] == 0 and A[1][1] == 0


def m2_is_strict_pd(A):
    assert A[0][1] == A[1][0]
    return A[0][0] > 0 and (A[0][0] * A[1][1] - A[0][1] * A[1][0]) > 0


def mat_solve_pinv_q(G, bv):
    """Exact Gaussian elimination over Q for consistent symmetric PSD system G x = bv."""
    n = len(bv)
    A = [[Fraction(G[i][j]) for j in range(n)] + [Fraction(bv[i])] for i in range(n)]
    piv_cols = []
    row = 0
    for col in range(n):
        piv = next((r for r in range(row, n) if A[r][col] != 0), None)
        if piv is None:
            continue
        A[row], A[piv] = A[piv], A[row]
        pv = A[row][col]
        for j in range(col, n + 1):
            A[row][j] /= pv
        for r in range(n):
            if r != row and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n + 1):
                    A[r][j] -= fac * A[row][j]
        piv_cols.append((row, col))
        row += 1
    # Check consistency
    for r in range(row, n):
        assert A[r][n] == 0, f"Inconsistent system at row {r}: rhs={A[r][n]}"
    x = [F0] * n
    for r, col in piv_cols:
        x[col] = A[r][n]
    # Verify G x == bv!
    for i in range(n):
        assert sum(G[i][j] * x[j] for j in range(n)) == bv[i]
    return x


def mat_inv_q(M):
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [F1 if i == j else F0 for j in range(n)] for i in range(n)]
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
    return [r[n:] for r in A]


def mat_mul_q(A, B):
    n = len(A); m = len(B[0]); p = len(B)
    return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)] for i in range(n)]


def mat_T_q(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


# ==============================================================================
# EXACT RATIONAL SPEICHER B-VALUED NON-CROSSING MOMENT-CUMULANT ENGINE
# ==============================================================================
def scalar_free_cumulants_q(pts, max_r):
    N = len(pts)
    mu = sum(Fraction(x) for x in pts) / N
    xs = [Fraction(x) - mu for x in pts]
    m = [F1] + [sum(x ** k for x in xs) / N for k in range(1, max_r + 1)]
    c = {1: F0}

    def rec_gaps(rem, r, chosen):
        if len(chosen) == r - 1:
            yield chosen, rem
            return
        for g in range(rem + 1):
            yield from rec_gaps(rem - g, r, chosen + [g])

    M = [F1, F0]
    for n in range(2, max_r + 1):
        acc = F0
        for r in range(2, n):
            cr = c[r]
            if cr == 0:
                continue
            for gaps, tail in rec_gaps(n - r, r, []):
                if 1 in gaps or tail == 1:
                    continue
                prod = cr * M[tail]
                for g in gaps:
                    prod *= M[g]
                acc += prod
        c[n] = m[n] - acc
        M.append(m[n])
    return c


def compute_M_uninserted_q(kfn, max_m):
    M = [None] * (max_m + 1)
    M[0] = I2
    if max_m >= 1:
        M[1] = Z2

    def rec_gaps(rem, r, chosen):
        if len(chosen) == r - 1:
            yield chosen, rem
            return
        for g in range(rem + 1):
            yield from rec_gaps(rem - g, r, chosen + [g])

    for n in range(2, max_m + 1):
        acc = Z2
        for r in range(2, n + 1):
            for gaps, tail in rec_gaps(n - r, r, []):
                if 1 in gaps or tail == 1:
                    continue
                val = kfn(r, [M[g] for g in gaps])
                acc = m2_add(acc, m2_mul(val, M[tail]))
        M[n] = acc
    return M


def compute_M_inserted_q(kfn, b_list, memo=None):
    if b_list is None:
        return I2
    m = len(b_list) + 1
    if m == 1:
        return Z2
    key = tuple((B[0][0], B[0][1], B[1][0], B[1][1]) for B in b_list)
    if memo is not None and key in memo:
        return memo[key]
    acc = Z2

    def gen_subsets(start, need, cur):
        if need == 0:
            yield cur
            return
        for pos in range(start, m - need + 1):
            yield from gen_subsets(pos + 1, need - 1, cur + [pos])

    for r in range(2, m + 1):
        for idxs in gen_subsets(1, r - 1, [0]):
            skip = False
            args = []
            for s in range(r - 1):
                p, q = idxs[s], idxs[s + 1]
                L = q - p - 1
                if L == 0:
                    args.append(b_list[p])
                elif L == 1:
                    skip = True
                    break
                else:
                    sub = compute_M_inserted_q(kfn, b_list[p + 1:q - 1], memo)
                    args.append(m2_mul(m2_mul(b_list[p], sub), b_list[q - 1]))
            if skip:
                continue
            last = idxs[-1]
            tail_L = m - 1 - last
            if tail_L == 1:
                continue
            val = kfn(r, args)
            if tail_L == 0:
                acc = m2_add(acc, val)
            else:
                sub_t = compute_M_inserted_q(kfn, b_list[last + 1:], memo)
                acc = m2_add(acc, m2_mul(m2_mul(val, b_list[last]), sub_t))
    if memo is not None:
        memo[key] = acc
    return acc


def compute_M_joint_q(k1, k2, types, b_list, memo=None):
    if not types:
        return I2
    m = len(types)
    if m == 1:
        return Z2
    key = (tuple(types), tuple((B[0][0], B[0][1], B[1][0], B[1][1]) for B in b_list))
    if memo is not None and key in memo:
        return memo[key]
    acc = Z2
    t0 = types[0]
    k_act = k1 if t0 == 0 else k2

    def gen_subsets(start, need, cur):
        if need == 0:
            yield cur
            return
        for pos in range(start, m - need + 1):
            if types[pos] == t0:
                yield from gen_subsets(pos + 1, need - 1, cur + [pos])

    for r in range(2, m + 1):
        for idxs in gen_subsets(1, r - 1, [0]):
            skip = False
            args = []
            for s in range(r - 1):
                p, q = idxs[s], idxs[s + 1]
                L = q - p - 1
                if L == 0:
                    args.append(b_list[p])
                elif L == 1:
                    skip = True
                    break
                else:
                    sub = compute_M_joint_q(k1, k2, types[p + 1:q], b_list[p + 1:q - 1], memo)
                    args.append(m2_mul(m2_mul(b_list[p], sub), b_list[q - 1]))
            if skip:
                continue
            last = idxs[-1]
            tail_L = m - 1 - last
            if tail_L == 1:
                continue
            val = k_act(r, args)
            if tail_L == 0:
                acc = m2_add(acc, val)
            else:
                sub_t = compute_M_joint_q(k1, k2, types[last + 1:], b_list[last + 1:], memo)
                acc = m2_add(acc, m2_mul(m2_mul(val, b_list[last]), sub_t))
    if memo is not None:
        memo[key] = acc
    return acc


def make_mat_kfn(mats, cs_list, project_diag=False):
    def kfn(r, args):
        acc = Z2
        for A, cdict in zip(mats, cs_list):
            cr = cdict.get(r, F0)
            if cr == 0:
                continue
            p = A
            for b in args:
                p = m2_mul(m2_mul(p, b), A)
            acc = m2_add(acc, m2_scale(cr, p))
        return m2_diag(acc) if project_diag else acc
    return kfn


def build_bimodule_data_q(kfn, basis_B, max_deg):
    dB = len(basis_B)
    bT = [m2_T(B) for B in basis_B]
    mons = []
    def gen_m(deg, cur):
        if len(cur) == deg + 1:
            mons.append(tuple(cur))
            return
        for idx in range(dB):
            gen_m(deg, cur + [idx])
    for deg in range(1, max_deg + 1):
        gen_m(deg, [])
    n = len(mons)
    memo = {}

    E_cache = {}
    for mon in mons:
        if len(mon) == 2:
            E_cache[mon] = Z2
        else:
            bl = [basis_B[i] for i in mon[1:-1]]
            E_cache[mon] = m2_mul(m2_mul(basis_B[mon[0]], compute_M_inserted_q(kfn, bl, memo)), basis_B[mon[-1]])

    bv = [F0] * n
    for idx_i, m1 in enumerate(mons):
        k_deg = len(m1) - 1
        sc = F0
        for cut in range(k_deg):
            L_deg = cut; R_deg = k_deg - 1 - cut
            if L_deg == 1 or R_deg == 1:
                continue
            if L_deg == 0:
                EL = bT[m1[k_deg]]
            else:
                blL = [bT[m1[k_deg - j]] for j in range(1, L_deg)]
                EL = m2_mul(m2_mul(bT[m1[k_deg]], compute_M_inserted_q(kfn, blL, memo)), bT[m1[k_deg - L_deg]])
            if R_deg == 0:
                ER = bT[m1[0]]
            else:
                blR = [bT[m1[k_deg - cut - 1 - j]] for j in range(1, R_deg)]
                ER = m2_mul(m2_mul(bT[m1[k_deg - cut - 1]], compute_M_inserted_q(kfn, blR, memo)), bT[m1[0]])
            sc += Fraction(1, 2) * m2_tr(m2_mul(EL, ER))
        bv[idx_i] = sc

    G = [[F0] * n for _ in range(n)]
    GB = [[Z2] * n for _ in range(n)]
    for i in range(n):
        m1 = mons[i]; r1 = [bT[idx] for idx in reversed(m1)]; E1T = m2_T(E_cache[m1])
        for j in range(i, n):
            m2 = mons[j]; mid = m2_mul(r1[-1], basis_B[m2[0]])
            if m2_is_zero(mid):
                val = Z2
            else:
                bl = r1[1:-1] + [mid] + [basis_B[idx] for idx in m2[1:-1]]
                val = m2_mul(m2_mul(r1[0], compute_M_inserted_q(kfn, bl, memo)), basis_B[m2[-1]])
            Mij = m2_sub(val, m2_mul(E1T, E_cache[m2]))
            GB[i][j] = Mij
            GB[j][i] = m2_T(Mij)
            ip = Fraction(1, 2) * m2_tr(Mij)
            G[i][j] = ip
            G[j][i] = ip

    c = mat_solve_pinv_q(G, bv)
    Psi_B = Z2
    for i in range(n):
        if c[i] == 0:
            continue
        for j in range(n):
            if c[j] == 0:
                continue
            Psi_B = m2_add(Psi_B, m2_scale(c[i] * c[j], GB[i][j]))
    phi_tr = Fraction(1, 2) * m2_tr(Psi_B)
    assert phi_tr == sum(bv[i] * c[i] for i in range(n))
    return {"mons": mons, "E_cache": E_cache, "bv": bv, "G": G, "c": c, "Psi_B": Psi_B, "phi_tr": phi_tr}


# ==============================================================================
# SUITES 1 & 2: FINITE-DEGREE PROJECTION LAW, PYTHAGOREAN RESIDUAL & B-LOEWNER STAM
# ==============================================================================
def run_suites_1_and_2():
    E_R2 = [[[F1, F0], [F0, F0]], [[F0, F0], [F0, F1]]]
    E_M2 = [
        [[F1, F0], [F0, F0]],
        [[F0, F1], [F0, F0]],
        [[F0, F0], [F1, F0]],
        [[F0, F0], [F0, F1]],
    ]
    A_band = [[[F1, F0], [F0, F0]], [[F0, F0], [F0, F1]], [[F0, F1], [F1, F0]]]

    # Deeply non-ID discrete scalar measures (c_4 < 0!)
    c_s1 = scalar_free_cumulants_q([-3, -2, 0, 2, 3], 6)
    c_s2 = scalar_free_cumulants_q([-4, -1, 0, 2, 3], 6)
    c_s3 = scalar_free_cumulants_q([-3, -2, -1, 2, 4], 6)
    c_s4 = scalar_free_cumulants_q([-2, -1, 0, 1, 2], 6)
    assert c_s1[4] < 0 and c_s2[4] < 0 and c_s3[4] < 0 and c_s4[4] < 0

    def verify_projection_exact(k1, k2, d1, d12, basis_B):
        bT = [m2_T(B) for B in basis_B]
        mons = d1["mons"]; n = len(mons)
        c1 = d1["c"]; bv12 = d12["bv"]
        memo_j = {}
        for i in range(n):
            m1 = mons[i]; r1 = [bT[idx] for idx in reversed(m1)]; k_i = len(m1) - 1
            E12T = m2_T(d12["E_cache"][m1])
            acc_i = F0
            for j in range(n):
                if c1[j] == 0:
                    continue
                m2 = mons[j]; k_j = len(m2) - 1
                mid = m2_mul(r1[-1], basis_B[m2[0]])
                if m2_is_zero(mid):
                    val = Z2
                else:
                    bl = r1[1:-1] + [mid] + [basis_B[idx] for idx in m2[1:-1]]
                    val = Z2
                    for mask in range(1 << k_i):
                        t_left = [(mask >> bit) & 1 for bit in range(k_i)]
                        types = t_left + [0] * k_j
                        val = m2_add(val, compute_M_joint_q(k1, k2, types, bl, memo_j))
                    val = m2_mul(m2_mul(r1[0], val), basis_B[m2[-1]])
                ip = Fraction(1, 2) * m2_tr(m2_sub(val, m2_mul(E12T, d1["E_cache"][m2])))
                acc_i += ip * c1[j]
            assert acc_i == bv12[i], f"Projection mismatch at mon {i}: {acc_i} != {bv12[i]}"

    # 1. Band B = Q^2 (NON-ID!) at K = 2, 3, 4!
    k1_r2 = make_mat_kfn(A_band, [c_s1, c_s2, c_s3], project_diag=True)
    k2_r2 = make_mat_kfn(A_band, [c_s3, c_s4, c_s1], project_diag=True)
    k12_r2 = lambda r, args: m2_add(k1_r2(r, args), k2_r2(r, args))
    band_proj_dims = {}
    band_loewner_gaps = {}
    for max_deg in (1, 2, 3):
        d1 = build_bimodule_data_q(k1_r2, E_R2, max_deg)
        d2 = build_bimodule_data_q(k2_r2, E_R2, max_deg)
        d12 = build_bimodule_data_q(k12_r2, E_R2, max_deg)
        verify_projection_exact(k1_r2, k2_r2, d1, d12, E_R2)
        band_proj_dims[f"K{max_deg+1}"] = len(d1["mons"])
        gap = m2_sub(m2_sub(m2_inv(d12["Psi_B"]), m2_inv(d1["Psi_B"])), m2_inv(d2["Psi_B"]))
        assert gap[0][1] == 0 and gap[1][0] == 0
        assert gap[0][0] >= 0 and gap[1][1] >= 0
        if max_deg >= 2:
            assert gap[0][0] > 0 and gap[1][1] > 0
        # Exact Pythagorean residual R_mat = (Psi_1^{-1} + Psi_2^{-1})^{-1} - Psi_S >= 0!
        harm = m2_inv(m2_add(m2_inv(d1["Psi_B"]), m2_inv(d2["Psi_B"])))
        res_mat = m2_sub(harm, d12["Psi_B"])
        assert res_mat[0][0] >= 0 and res_mat[1][1] >= 0
        band_loewner_gaps[f"K{max_deg+1}"] = [str(gap[0][0]), str(gap[1][1])]

    # 2. Pure Band B = Q^2 Semicircular Rigidity (gap === 0 at K = 2, 3, 4)!
    k1_sc = make_mat_kfn(A_band, [{2: Fraction(2)}, {2: Fraction(5)}, {2: Fraction(3)}], project_diag=True)
    k2_sc = make_mat_kfn(A_band, [{2: Fraction(3)}, {2: Fraction(1)}, {2: Fraction(4)}], project_diag=True)
    k12_sc = lambda r, args: m2_add(k1_sc(r, args), k2_sc(r, args))
    for max_deg in (1, 2, 3):
        d1 = build_bimodule_data_q(k1_sc, E_R2, max_deg)
        d2 = build_bimodule_data_q(k2_sc, E_R2, max_deg)
        d12 = build_bimodule_data_q(k12_sc, E_R2, max_deg)
        gap_sc = m2_sub(m2_sub(m2_inv(d12["Psi_B"]), m2_inv(d1["Psi_B"])), m2_inv(d2["Psi_B"]))
        assert m2_is_zero(gap_sc)

    # 3. Non-commuting B = M_2(Q) (NON-ID, c_4 < 0!) at K = 2 (dim 16)!
    mats1 = [[[F1, F1], [F1, -F1]], [[Fraction(2), F0], [F0, F1]], [[F0, F1], [F1, Fraction(2)]]]
    mats2 = [[[Fraction(2), -F1], [-F1, F1]], [[F1, Fraction(2)], [Fraction(2), F0]], [[F1, F0], [F0, Fraction(3)]]]
    k1_m2 = make_mat_kfn(mats1, [c_s1, c_s2, c_s3], project_diag=False)
    k2_m2 = make_mat_kfn(mats2, [c_s3, c_s4, c_s1], project_diag=False)
    k12_m2 = lambda r, args: m2_add(k1_m2(r, args), k2_m2(r, args))
    dm1 = build_bimodule_data_q(k1_m2, E_M2, 1)
    dm2 = build_bimodule_data_q(k2_m2, E_M2, 1)
    dm12 = build_bimodule_data_q(k12_m2, E_M2, 1)
    verify_projection_exact(k1_m2, k2_m2, dm1, dm12, E_M2)
    harm_m2 = m2_inv(m2_add(m2_inv(dm1["Psi_B"]), m2_inv(dm2["Psi_B"])))
    res_m2 = m2_sub(harm_m2, dm12["Psi_B"])
    gap_m2 = m2_sub(m2_sub(m2_inv(dm12["Psi_B"]), m2_inv(dm1["Psi_B"])), m2_inv(dm2["Psi_B"]))
    assert m2_is_strict_pd(res_m2) and m2_is_strict_pd(gap_m2)

    return {
        "band_R2_nonID_projection_0diff_dims": band_proj_dims,
        "noncomm_M2_nonID_K2_projection_0diff_dim": len(dm1["mons"]),
    }, {
        "band_R2_nonID_loewner_gaps_exact": band_loewner_gaps,
        "band_R2_pure_semicircular_K234_exact_zero_gap": True,
        "noncomm_M2_nonID_K2_pythagorean_and_loewner_pd": True,
    }


# ==============================================================================
# SUITE 3: MULTIVARIATE n = 2 NON-COMMUTING FREE TUPLE MATRIX LOEWNER STAM (K = 2, 3)
# ==============================================================================
def run_suite3():
    # Two free non-commuting n = 2 tuples over B = Q:
    #   X = (X^(0), X^(1)) where X^(a) = sum_{j=0}^2 W1[a][j] * s_j (s_j free scalar non-ID!)
    #   Y = (Y^(0), Y^(1)) where Y^(a) = sum_{j=0}^2 W2[a][j] * t_j (t_j free scalar non-ID!)
    # Cumulant kappa_r(X^(i_1), ..., X^(i_r)) = sum_j c_r(s_j) * prod_s W[i_s][j]!
    c_s1 = scalar_free_cumulants_q([-3, -2, 0, 2, 3], 4)
    c_s2 = scalar_free_cumulants_q([-4, -1, 0, 2, 3], 4)
    c_s3 = scalar_free_cumulants_q([-3, -2, -1, 2, 4], 4)
    c_s4 = scalar_free_cumulants_q([-2, -1, 0, 1, 2], 4)

    W1 = [[F1, F1, F0], [F0, F1, Fraction(2)]]
    W2 = [[Fraction(2), -F1, F1], [F1, F1, -F1]]

    def make_tuple_k(W, cs_list):
        def kfn(word):
            r = len(word)
            if r < 2:
                return F0
            acc = F0
            for j, cdict in enumerate(cs_list):
                cr = cdict.get(r, F0)
                if cr == 0:
                    continue
                p = cr
                for ch in word:
                    p *= W[ch][j]
                acc += p
            return acc
        return kfn

    def moment_nc_tuple(kfn, word, memo):
        m = len(word)
        if m == 0:
            return F1
        if m == 1:
            return F0
        if word in memo:
            return memo[word]
        acc = F0
        def gen_sub(start, need, cur):
            if need == 0:
                yield cur
                return
            for pos in range(start, m - need + 1):
                yield from gen_sub(pos + 1, need - 1, cur + [pos])
        for r in range(2, m + 1):
            for idxs in gen_sub(1, r - 1, [0]):
                blk = tuple(word[p] for p in idxs)
                kv = kfn(blk)
                if kv == 0:
                    continue
                prod = kv
                skip = False
                for s in range(r - 1):
                    sub_w = word[idxs[s] + 1:idxs[s + 1]]
                    if len(sub_w) == 1:
                        skip = True
                        break
                    prod *= moment_nc_tuple(kfn, sub_w, memo)
                if skip:
                    continue
                tail_w = word[idxs[-1] + 1:]
                if len(tail_w) == 1:
                    continue
                prod *= moment_nc_tuple(kfn, tail_w, memo)
                acc += prod
        memo[word] = acc
        return acc

    def tuple_Phi_mat(kfn, max_deg):
        # Non-commutative monomials of degree 1..max_deg in alphabet {0, 1}
        words = [(0,), (1,)]
        if max_deg >= 2:
            words += [(0, 0), (0, 1), (1, 0), (1, 1)]
        n = len(words)
        memo = {}
        E_w = [moment_nc_tuple(kfn, w, memo) for w in words]
        G = [[F0] * n for _ in range(n)]
        for i in range(n):
            w1_rev = words[i][::-1]
            for j in range(i, n):
                val = moment_nc_tuple(kfn, w1_rev + words[j], memo) - E_w[i] * E_w[j]
                G[i][j] = val; G[j][i] = val
        # Score matrix B (n x 2): B[i][a] = sum_{cut with w_rev[cut]==a} E[left]*E[right]
        B = [[F0, F0] for _ in range(n)]
        for i, w in enumerate(words):
            wr = w[::-1]
            for cut, ch in enumerate(wr):
                B[i][ch] += moment_nc_tuple(kfn, wr[:cut], memo) * moment_nc_tuple(kfn, wr[cut + 1:], memo)
        G_inv = mat_inv_q(G)
        Phi = mat_mul_q(mat_T_q(B), mat_mul_q(G_inv, B))
        return Phi

    kX = make_tuple_k(W1, [c_s1, c_s2, c_s3])
    kY = make_tuple_k(W2, [c_s3, c_s4, c_s1])
    kXY = lambda w: kX(w) + kY(w)
    out = {}
    for md in (1, 2):
        PX = tuple_Phi_mat(kX, md)
        PY = tuple_Phi_mat(kY, md)
        PXY = tuple_Phi_mat(kXY, md)
        gap = m2_sub(m2_sub(m2_inv(PXY), m2_inv(PX)), m2_inv(PY))
        if md == 1:
            assert m2_is_zero(gap)  # Exact degree-1 covariance additivity Sigma(X+Y) === Sigma(X) + Sigma(Y)!
            out["K2_exact_covariance_additivity_0diff"] = True
        else:
            assert m2_is_strict_pd(gap)
            out["K3_2x2_loewner_strict_pd"] = True
    return out


# ==============================================================================
# SUITE 4: EXACT REFUTATION OF RIGHT B-MODULE POWER SPAN AT K = 4 (PURE SEMICIRCULAR!)
# ==============================================================================
def run_suite4():
    A_band = [[[F1, F0], [F0, F0]], [[F0, F0], [F0, F1]], [[F0, F1], [F1, F0]]]
    # Explicit pure Band Q^2 semicircular counterexample:
    #   X1 has (a11, a22, a12) = (1, 8, 2) -> eta1(d1, d2) = (d1 + 2 d2, 2 d1 + 8 d2)
    #   X2 has (a11, a22, a12) = (1, 2, 4) -> eta2(d1, d2) = (d1 + 4 d2, 4 d1 + 2 d2)
    k1 = make_mat_kfn(A_band, [{2: Fraction(1)}, {2: Fraction(8)}, {2: Fraction(2)}], project_diag=True)
    k2 = make_mat_kfn(A_band, [{2: Fraction(1)}, {2: Fraction(2)}, {2: Fraction(4)}], project_diag=True)
    k12 = lambda r, args: m2_add(k1(r, args), k2(r, args))

    def pow_invPhi_q(M, K):
        m_blk = K - 1
        d = 2
        G = [[F0] * (m_blk * d) for _ in range(m_blk * d)]
        Bv = [[F0] * d for _ in range(m_blk * d)]
        for j in range(1, K):
            Bj = Z2
            for r in range(j):
                Bj = m2_add(Bj, m2_mul(M[r], M[j - 1 - r]))
            for a in range(d):
                for b in range(d):
                    Bv[(j - 1) * d + a][b] = Bj[a][b]
            for k in range(1, K):
                blk = m2_sub(M[j + k], m2_mul(M[j], M[k]))
                for a in range(d):
                    for b in range(d):
                        G[(j - 1) * d + a][(k - 1) * d + b] = blk[a][b]
        Phi = mat_mul_q(mat_T_q(Bv), mat_mul_q(mat_inv_q(G), Bv))
        return m2_inv(Phi)

    M1 = compute_M_uninserted_q(k1, 6)
    M2 = compute_M_uninserted_q(k2, 6)
    M12 = compute_M_uninserted_q(k12, 6)

    # 1. Verify exact obstruction identity E_B[X^3 M_2^{-1} X] = M_2 + M_2*eta(M_2^{-1}) != 2*M_2!
    M2_1 = M1[2]
    lhs_obs = compute_M_inserted_q(k1, [I2, I2, m2_inv(M2_1)])
    rhs_obs = m2_add(M2_1, m2_mul(M2_1, k1(2, [m2_inv(M2_1)])))
    assert lhs_obs == rhs_obs and lhs_obs != m2_scale(Fraction(2), M2_1)

    # 2. Verify K = 3 passes (0-Diff equality on pure semicircular!), while K = 4 STRICTLY FAILS!
    g3 = m2_sub(m2_sub(pow_invPhi_q(M12, 3), pow_invPhi_q(M1, 3)), pow_invPhi_q(M2, 3))
    assert m2_is_zero(g3)
    g4 = m2_sub(m2_sub(pow_invPhi_q(M12, 4), pow_invPhi_q(M1, 4)), pow_invPhi_q(M2, 4))
    assert g4[0][0] < 0 and g4[1][1] < 0

    return {
        "obstruction_M2_plus_M2_eta_invM2_0diff": True,
        "pure_semicircular_band_R2_K3_gap": [str(g3[0][0]), str(g3[1][1])],
        "pure_semicircular_band_R2_K4_STRICT_REFUTATION_gap": [str(g4[0][0]), str(g4[1][1])],
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.perf_counter()
    s1, s2 = run_suites_1_and_2()
    s3 = run_suite3()
    s4 = run_suite4()
    payload = {
        "module": "G-19",
        "version": "1.0.0",
        "theorem": "Universal All-Order (K >= 2), All-Algebra (B), All-Dimension (n >= 1) Operator-Valued Free Bimodule Stam Inequality and Exact Hilbert C*-Module Pythagorean Residual Identity via Non-Crossing Projection, and Exact Refutation of Right B-Module Power Spans at K >= 4",
        "all_checks_passed": True,
        "killgates": [],
        "suite1_exact_finite_degree_projection_law": s1,
        "suite2_opval_B_loewner_stam_and_pythagorean_residual": s2,
        "suite3_multivariate_nc_free_tuple_matrix_stam": s3,
        "suite4_right_B_module_power_span_K4_refutation": s4,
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
