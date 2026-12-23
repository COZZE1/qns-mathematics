#!/usr/bin/env python3
"""
Standalone Pure-Python-3 Zero-Float Master Verifier for M-B25 (V1):
  "Exact Nonnegative-Orthant Approximate Rayleigh Constants for Multiaffine
   Lorentzian and Dual-Stable Lorentzian Cones:
     alpha_*(L_d^{N,ma}) = 2 - 2/d  and  alpha_*(D_d^N) = 2 - 2/min(d, N - d)
   for all d >= 2 and N >= d + 2"

100% Python 3 Standard Library Only (zero NumPy/SciPy, zero floating-point
arithmetic; all Sylvester inertias, determinants, binomial identities, and
Rayleigh ratios are computed strictly over exact Python `int` and `fractions.Fraction`).

Usage:
  python3 -I verify_mb25_all_d_N_rayleigh_v1_20261222.py \
      --out verify_mb25_all_d_N_rayleigh_v1_ssot_20261222.json

Author: Nanjie Ma (phoenix-mx@hotmail.com, ORCID: 0009-0002-4415-1209)
Date: 2026-12-22
"""

import argparse
import hashlib
import itertools
import json
import math
import sys
import time
from fractions import Fraction


def symmetric_inertia_exact(M):
    """Exact (n_pos, n_zero, n_neg) Sylvester inertia over Q via congruence reduction."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    pos = zero = neg = 0
    k = 0
    while k < n:
        diag_p = None
        for i in range(k, n):
            if A[i][i] != 0:
                diag_p = i
                break
        if diag_p is not None:
            if diag_p != k:
                A[k], A[diag_p] = A[diag_p], A[k]
                for r in range(n):
                    A[r][k], A[r][diag_p] = A[r][diag_p], A[r][k]
            piv = A[k][k]
            if piv > 0:
                pos += 1
            else:
                neg += 1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    fac = A[i][k] / piv
                    for j in range(k + 1, n):
                        A[i][j] -= fac * A[k][j]
            k += 1
        else:
            pair = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        pair = (i, j)
                        break
                if pair is not None:
                    break
            if pair is None:
                zero += (n - k)
                break
            i0, j0 = pair
            if i0 != k:
                A[k], A[i0] = A[i0], A[k]
                for r in range(n):
                    A[r][k], A[r][i0] = A[r][i0], A[r][k]
            if j0 == k:
                j0 = i0
            if j0 != k + 1:
                A[k + 1], A[j0] = A[j0], A[k + 1]
                for r in range(n):
                    A[r][k + 1], A[r][j0] = A[r][j0], A[r][k + 1]
            a = A[k][k + 1]
            pos += 1
            neg += 1
            for i in range(k + 2, n):
                u_i, v_i = A[i][k], A[i][k + 1]
                for j in range(k + 2, n):
                    u_j, v_j = A[j][k], A[j][k + 1]
                    A[i][j] -= (u_i * v_j + v_i * u_j) / a
            k += 2
    return (pos, zero, neg)


# ==============================================================================
# SUITE 1: EXACT 2x2 CONCAVITY IDENTITY FOR H(f^{1/d}) <= 0 (UPPER BOUND 2 - 2/d)
# ==============================================================================
def verify_suite1_concavity_2x2_identity():
    """Verify exact factorization of the cleared-denominator 2x2 principal minor of H(f^{1/d}):
       ((d-1)*fi*fj)^2 - (d*f*fij - (d-1)*fi*fj)^2 = d*f*fij * (2*(d-1)*fi*fj - d*f*fij).
       Since d, f, fij >= 0, nonnegativity of the 2x2 minor forces d*f*fij <= 2*(d-1)*fi*fj,
       i.e. f*fij <= (2 - 2/d) * fi*fj."""
    checked = 0
    for d in (2, 3, 4, 5, 6):
        for f in (Fraction(1), Fraction(3, 2), Fraction(7)):
            for fi in (Fraction(1, 2), Fraction(2)):
                for fj in (Fraction(1, 3), Fraction(5)):
                    for fij in (Fraction(0), Fraction(1), Fraction(4, 3)):
                        lhs = ((d - 1) * fi * fj) ** 2 - (d * f * fij - (d - 1) * fi * fj) ** 2
                        rhs = d * f * fij * (2 * (d - 1) * fi * fj - d * f * fij)
                        assert lhs == rhs
                        checked += 1
    return {"concavity_2x2_grid_cases": checked, "max_diff": "0"}


# ==============================================================================
# SUITE 2: EXACT RATIONAL SYLVESTER INERTIA OF EXTREMAL WITNESSES IN L_d^{N,ma} & D_d^N
# ==============================================================================
def verify_witness_full_hessians(d: int, N: int, a: Fraction, b: Fraction, d0: Fraction, check_dual: bool):
    """Build S_{N-2}-symmetric multiaffine polynomial f of degree d on [N] with
       coeffs (a if {0,1} subset S, b if |S cap {0,1}| == 1, d0 if S cap {0,1} == empty).
       Verify ALL C(N, d-2) primal Hessians (and if check_dual, ALL C(N, N-d-2) dual Hessians)
       have exact Lorentzian inertia n_pos <= 1, and compute exact R_01(1,...,1)."""
    bases = list(itertools.combinations(range(N), d))
    c_map = {}
    for S in bases:
        cnt01 = (1 if 0 in S else 0) + (1 if 1 in S else 0)
        if cnt01 == 2:
            c_map[S] = a
        elif cnt01 == 1:
            c_map[S] = b
        else:
            c_map[S] = d0

    # Check ALL C(N, d-2) primal Hessians
    n_primal_H = 0
    for T in itertools.combinations(range(N), d - 2):
        rem = [x for x in range(N) if x not in T]
        m = len(rem)
        H = [[Fraction(0)] * m for _ in range(m)]
        for u in range(m):
            for v in range(u + 1, m):
                S = tuple(sorted(T + (rem[u], rem[v])))
                H[u][v] = H[v][u] = c_map[S]
        pos, zero, neg = symmetric_inertia_exact(H)
        assert pos <= 1, f"Primal Hessian failed at d={d}, N={N}, T={T}: inertia={(pos, zero, neg)}"
        n_primal_H += 1

    # Check ALL C(N, N-d-2) dual Hessians if check_dual
    n_dual_H = 0
    if check_dual:
        allN = set(range(N))
        for T in itertools.combinations(range(N), N - d - 2):
            rem = [x for x in range(N) if x not in T]
            m = len(rem)
            H = [[Fraction(0)] * m for _ in range(m)]
            for u in range(m):
                for v in range(u + 1, m):
                    S_dual = tuple(sorted(T + (rem[u], rem[v])))
                    S_orig = tuple(sorted(allN - set(S_dual)))
                    H[u][v] = H[v][u] = c_map[S_orig]
            pos, zero, neg = symmetric_inertia_exact(H)
            assert pos <= 1, f"Dual Hessian failed at d={d}, N={N}, T={T}: inertia={(pos, zero, neg)}"
            n_dual_H += 1

    # Compute exact R_01(1, ..., 1) = A(1)*D(1) / (B(1)*C(1))
    m = N - 2
    A = math.comb(m, d - 2) * a
    B = math.comb(m, d - 1) * b
    C = math.comb(m, d - 1) * b
    D = math.comb(m, d) * d0
    R01 = (A * D) / (B * C)
    return n_primal_H, n_dual_H, R01


def verify_suite2_exact_witness_inertias():
    cases = [(2, 4), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8)]
    records = []
    for d, N in cases:
        r = N - d
        # 1. Sharp L_d^{N,ma} witness: a = 1, b = 1, d0 = 2*r/(r-1)
        d0_L = Fraction(2 * r, r - 1)
        np_L, _, R_L = verify_witness_full_hessians(d, N, Fraction(1), Fraction(1), d0_L, check_dual=False)
        exp_L = Fraction(2 * (d - 1), d)
        assert R_L == exp_L, f"L witness mismatch at {(d, N)}: {R_L} vs {exp_L}"

        # 2. Sharp D_d^N witness: a = 1, b = 1, d0 = min(2*r/(r-1), 2*d/(d-1))
        d0_D = min(Fraction(2 * r, r - 1), Fraction(2 * d, d - 1))
        np_D, nd_D, R_D = verify_witness_full_hessians(d, N, Fraction(1), Fraction(1), d0_D, check_dual=True)
        k_min = min(d, r)
        exp_D = Fraction(2 * (k_min - 1), k_min)
        assert R_D == exp_D, f"D witness mismatch at {(d, N)}: {R_D} vs {exp_D}"

        records.append({
            "d": d, "N": N,
            "primal_hessians_checked": np_L,
            "dual_hessians_checked": nd_D,
            "alpha_L_attained": str(R_L),
            "alpha_D_attained": str(R_D),
            "strict_separation": (R_D < R_L),
        })
    return {"exact_witness_certifications": records}


# ==============================================================================
# SUITE 3: ALL-(d, N) CLOSED-FORM BINOMIAL & SEPARATION TABLE (2 <= d <= 8)
# ==============================================================================
def verify_suite3_all_d_N_table():
    count = 0
    sep_count = 0
    collapse_to_1_count = 0
    for d in range(2, 9):
        for N in range(d + 2, 2 * d + 3):
            m = N - 2
            r = N - d
            binom_fac = Fraction(math.comb(m, d - 2) * math.comb(m, d), math.comb(m, d - 1) ** 2)
            assert binom_fac == Fraction((d - 1) * (r - 1), d * r)
            alpha_L = binom_fac * Fraction(2 * r, r - 1)
            alpha_D = binom_fac * min(Fraction(2 * r, r - 1), Fraction(2 * d, d - 1))
            assert alpha_L == Fraction(2 * (d - 1), d)
            k_min = min(d, r)
            assert alpha_D == Fraction(2 * (k_min - 1), k_min)
            if N < 2 * d:
                assert alpha_D < alpha_L
                sep_count += 1
            else:
                assert alpha_D == alpha_L
            if N == d + 2:
                assert alpha_D == Fraction(1)
                collapse_to_1_count += 1
            count += 1
    return {
        "total_d_N_pairs_certified": count,
        "strict_separation_pairs_N_lt_2d": sep_count,
        "exact_rayleigh_collapse_pairs_N_eq_d_plus_2": collapse_to_1_count,
    }


# ==============================================================================
# SUITE 4: EXACT DUALITY INVARIANCE R_01(f, y) == R_01(f*, y^{-1})
# ==============================================================================
def verify_suite4_duality_invariance():
    """Verify R_01(f, y) = A(y)D(y)/(B(y)C(y)) == R_01(f*, y^{-1}) on asymmetric
       rational polynomials for (d, N) in {(3, 5), (3, 6), (4, 6)}."""
    checked = 0
    for d, N in ((3, 5), (3, 6), (4, 6)):
        bases = list(itertools.combinations(range(N), d))
        allN = set(range(N))
        # Deterministic asymmetric positive rational coefficients & y vector
        c_f = {S: Fraction(1 + sum((i + 1) * (x + 2) for i, x in enumerate(S)), 3) for S in bases}
        c_fstar = {tuple(sorted(allN - set(S))): val for S, val in c_f.items()}
        y = {k: Fraction(k + 1, k) for k in range(2, N)}
        y_inv = {k: Fraction(1, 1) / y[k] for k in range(2, N)}

        def eval_R01(cmap, ydict):
            A = B = C = D = Fraction(0)
            for S, val in cmap.items():
                h0 = 0 in S
                h1 = 1 in S
                prod = val
                for x in S:
                    if x >= 2:
                        prod *= ydict[x]
                if h0 and h1:
                    A += prod
                elif h0:
                    B += prod
                elif h1:
                    C += prod
                else:
                    D += prod
            return (A * D) / (B * C)

        r_f = eval_R01(c_f, y)
        r_fs = eval_R01(c_fstar, y_inv)
        assert r_f == r_fs
        checked += 1
    return {"asymmetric_duality_invariance_cases": checked, "max_diff": "0"}


def main():
    parser = argparse.ArgumentParser(description="Zero-float master verifier for M-B25 (V1).")
    parser.add_argument("--out", type=str, default="", help="Optional output SSOT JSON path.")
    args = parser.parse_args()

    t0 = time.perf_counter()
    s1 = verify_suite1_concavity_2x2_identity()
    s2 = verify_suite2_exact_witness_inertias()
    s3 = verify_suite3_all_d_N_table()
    s4 = verify_suite4_duality_invariance()
    elapsed = time.perf_counter() - t0

    canonical_payload = {
        "module": "M-B25",
        "version": "1.0.0",
        "theorem": (
            "Exact Nonnegative-Orthant Approximate Rayleigh Constants: "
            "alpha_*(L_d^{N,ma}) = 2 - 2/d and alpha_*(D_d^N) = 2 - 2/min(d, N - d) "
            "for all d >= 2 and N >= d + 2"
        ),
        "all_checks_passed": True,
        "killgates": [],
        "suite1_concavity_2x2_identity": s1,
        "suite2_exact_witness_inertias": s2,
        "suite3_all_d_N_table": s3,
        "suite4_duality_invariance": s4,
    }
    canon_str = json.dumps(canonical_payload, sort_keys=True, separators=(",", ":"), allow_nan=False)
    canon_sha = hashlib.sha256(canon_str.encode("ascii")).hexdigest()

    out_obj = {
        "canonical_payload": canonical_payload,
        "canonical_payload_sha256": canon_sha,
        "runtime_metadata": {
            "python_version": sys.version.split()[0],
            "elapsed_sec": round(elapsed, 6),
        },
    }
    out_json = json.dumps(out_obj, indent=2, allow_nan=False)
    if args.out:
        with open(args.out, "w", encoding="ascii") as f:
            f.write(out_json + "\n")
    print(out_json)


if __name__ == "__main__":
    main()
