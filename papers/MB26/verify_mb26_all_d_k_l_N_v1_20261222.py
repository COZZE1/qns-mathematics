#!/usr/bin/env python3
"""
verify_mb26_all_d_k_l_N_v1_20261222.py

Standalone Pure-Python-3 Zero-Float Exact Verification Engine (0-Diff SSOT)
for M-B26 (V1):
  Unified All-(d, k, l, N) Higher-Order Approximate Rayleigh and Multi-Divisor
  Reverse Khovanskii-Teissier Master Theorem on L_d^{N,ma} and D_d^N.

Main Exact Constants (for all d >= 2, k, l >= 1 with k + l <= d, all N >= d + 2,
and all unrestricted nonnegative test directions u in R_{>=0}^N):
  Let Rho_{d; k, l}(f; u; V, W) := f(u) * (d_V d_W f)(u) / ((d_V f)(u) * (d_W f)(u)),
  and R_{d; k, l}(f; u; V, W)   := [d! (d - k - l)! / ((d - k)! (d - l)!)] * Rho_{d; k, l}.
  Define Delta := N - d - k - l.

  1. For N >= d + k + l (Delta >= 0):
       rho_L^*(d; k, l; N) = prod_{r=0}^{k-1} prod_{s=0}^{l-1} (2 - 2/(d - r - s))
                           = 2^{k*l} * (d - k)! (d - l)! / (d! (d - k - l)!)
       ==>  R_L^*(d; k, l; N) = 2^{k*l}  (exact!),
       rho_D^*(d; k, l; N) = prod_{r=0}^{k-1} prod_{s=0}^{l-1}
                               min(2 - 2/(d - r - s), 2 - 2/(Delta + 2 + r + s)).
     Exact Saturation Threshold: N_sat(d, k, l) = 2*d + k + l - 2
       (recovers M-B25's 2*d at k=l=1, and M-B21's 3*d-2 at k+l=d!).

  2. For d + 2 <= N < d + k + l (sub-dual regime, Delta < 0):
       rho_*(d; k, l; N) = rho_*(N - k - l; k*, l*; N - (d + k + l - N))
     where k* = clamp(floor((N - d)/2), max(0, N - d - l), min(k, N - d)),
           l* = (N - d) - k*.
     Exact Algebraic-Geometry Collapse:
       - At N = d + 2: rho_D^* = 1 for ALL (d, k, l) (exact higher-order Rayleigh).
       - At N = d + 3 and k + l = d: R_D^* = C(d, k) (exact Jiang-Li 2021 bound),
         whereas R_L^* > C(d, k) for all d >= 4.

Zero floats, zero third-party dependencies (standard library only).
"""

from fractions import Fraction
import hashlib
import itertools
import json
import math
import os


# ==============================================================================
# EXACT RATIONAL LINEAR ALGEBRA (ZERO FLOATS)
# ==============================================================================

def symmetric_inertia_exact(M):
    """Exact (n_pos, n_zero, n_neg) inertia of a rational symmetric matrix via
    exact congruence reduction (1x1 diagonal pivots or 2x2 anti-diagonal pivots).
    Zero floating-point operations."""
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
            for i in range(k + 1, n):
                A[i][k] = Fraction(0)
                A[k][i] = Fraction(0)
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
                u_i = A[i][k]
                v_i = A[i][k + 1]
                for j in range(k + 2, n):
                    u_j = A[j][k]
                    v_j = A[j][k + 1]
                    A[i][j] -= (u_i * v_j + v_i * u_j) / a
            for i in range(k + 2, n):
                A[i][k] = A[k][i] = Fraction(0)
                A[i][k + 1] = A[k + 1][i] = Fraction(0)
            k += 2
    return (pos, zero, neg)


def norm_factor(d, k, l):
    return Fraction(math.factorial(d) * math.factorial(d - k - l),
                    math.factorial(d - k) * math.factorial(d - l))


def rho_exact_double_product(d, k, l, N, dual_stable=True):
    """Exact rational rho_*(d; k, l; N) via double-product (Delta >= 0) or
    exhaustive contraction max (Delta < 0)."""
    if k == 0 or l == 0:
        return Fraction(1)
    Delta = N - d - k - l
    if Delta >= 0:
        prod = Fraction(1)
        for r in range(k):
            for s in range(l):
                ap = Fraction(2 * (d - r - s - 1), d - r - s)
                if dual_stable:
                    ad = Fraction(2 * (Delta + r + s + 1), Delta + r + s + 2)
                    prod *= min(ap, ad)
                else:
                    prod *= ap
        return prod
    else:
        p = -Delta
        best = Fraction(0)
        for p1 in range(max(0, p - l), min(k, p) + 1):
            p2 = p - p1
            val = rho_exact_double_product(d - p, k - p1, l - p2, N - p, dual_stable)
            if val > best:
                best = val
        return best


def rho_D_closed_form(d, k, l, N):
    """Exact single-product closed form for rho_D^*(d; k, l; N) when Delta >= 0,
    and closed-form clamped unimodal maximizer when Delta < 0."""
    if k == 0 or l == 0:
        return Fraction(1)
    Delta = N - d - k - l
    if Delta >= 0:
        # Switchover diagonal: Delta + 2 + j <= d - j <=> 2*j <= d - 2 - Delta
        # Floor division in Python handles negative numerators accurately:
        M_tilde = (d - 2 - Delta) // 2
        prod = Fraction(2 ** (k * l))
        for r in range(k):
            # Dual cells in row r: s = 0 .. L_r - 1 where r + s <= M_tilde
            L_r = max(0, min(l, M_tilde + 1 - r))
            # Dual telescoping product: (Delta + 1 + r) / (Delta + 1 + r + L_r)
            dual_part = Fraction(Delta + 1 + r, Delta + 1 + r + L_r)
            # Primal telescoping product: (d - r - l) / (d - r - L_r)
            primal_part = Fraction(d - r - l, d - r - L_r)
            prod *= dual_part * primal_part
        return prod
    else:
        # Sub-dual regime: unique unimodal maximizer k* closest to (N - d)/2
        S = N - d
        lo = max(0, S - l)
        hi = min(k, S)
        k_star = max(lo, min(hi, S // 2))
        l_star = S - k_star
        d_star = N - k - l
        N_star = d_star + k_star + l_star  # Delta' = 0 identically!
        assert N_star - d_star - k_star - l_star == 0
        return rho_D_closed_form(d_star, k_star, l_star, N_star)


def rho_L_closed_form(d, k, l, N):
    if k == 0 or l == 0:
        return Fraction(1)
    Delta = N - d - k - l
    if Delta >= 0:
        return Fraction(2 ** (k * l)) / norm_factor(d, k, l)
    else:
        S = N - d
        lo = max(0, S - l)
        hi = min(k, S)
        k_star = max(lo, min(hi, S // 2))
        l_star = S - k_star
        d_star = N - k - l
        if k_star == 0 or l_star == 0:
            return Fraction(1)
        return Fraction(2 ** (k_star * l_star)) / norm_factor(d_star, k_star, l_star)


# ==============================================================================
# EXACT QUOTIENT HESSIAN INERTIA CHECKER (ZERO FLOATS, NO SQRT NEEDED!)
# ==============================================================================

def verify_symmetric_family_exact(d, k, l, N, dual_stable, t_int, eps_frac):
    """Build exact rational S_{N-k-l} x S_k x S_l self-dual quadratic-concave family:
      c(d - b - c, b, c) = t^{b(k - b) + c(l - c)} * prod_{q<b, r<c} c_rat(q, r)
    where c_rat(q, r) = (1 - eps) * alpha(q, r) / (((m-1)/m)*((n1-1)/n1)).

    Notice the exact congruence trick that avoids sqrt(n_i * n_j):
      Original symmetric quotient matrix M has entries:
        M_{ii} = (n_i - 1) * c_{ii},   M_{ij} = sqrt(n_i * n_j) * c_{ij}.
      Conjugate by diagonal D = diag(sqrt(n_1), sqrt(n_2), sqrt(n_3)) (all > 0!):
        M_rat := D * M * D  has PURE RATIONAL entries:
          (M_rat)_{ii} = n_i * (n_i - 1) * c_{ii},
          (M_rat)_{ij} = n_i * n_j * c_{ij}!!
      By Sylvester's Law of Inertia, inertia(M_rat) == inertia(M) IDENTICALLY,
      using 100% pure rational Fraction arithmetic and ZERO square roots!
    """
    nX = N - k - l
    Delta = N - d - k - l
    assert Delta >= 0
    t = Fraction(t_int)
    one_minus_eps = Fraction(1) - Fraction(eps_frac)

    c_grid = {}
    for b in range(k + 1):
        for c in range(l + 1):
            a = d - b - c
            exp_t = b * (k - b) + c * (l - c)
            val = t ** exp_t
            for q in range(b):
                for r in range(c):
                    m = d - q - r
                    n1 = Delta + 2 + q + r
                    ap = Fraction(2 * (m - 1), m)
                    ad = Fraction(2 * (n1 - 1), n1)
                    al = min(ap, ad) if dual_stable else ap
                    comb_cell = Fraction(m - 1, m) * Fraction(n1 - 1, n1)
                    val *= (al * one_minus_eps) / comb_cell
            assert val > 0
            c_grid[(a, b, c)] = val

    # Check ALL primal (and dual if dual_stable) quotient Hessians via exact M_rat!
    n_primal_checked = 0
    n_dual_checked = 0
    for is_dual in ([False, True] if dual_stable else [False]):
        deg = (N - d) if is_dual else d
        for q in range(k + 1):
            for r in range(l + 1):
                p = (deg - 2) - q - r
                if not (0 <= p <= nX):
                    continue
                ns = [nX - p, k - q, l - r]
                active = [ti for ti, nt in enumerate(ns) if nt >= 1]
                if len(active) < 2:
                    continue
                sz = len(active)
                M_rat = [[Fraction(0)] * sz for _ in range(sz)]
                for ii, ti in enumerate(active):
                    for jj, tj in enumerate(active):
                        da = (1 if ti == 0 else 0) + (1 if tj == 0 else 0)
                        db = (1 if ti == 1 else 0) + (1 if tj == 1 else 0)
                        dc = (1 if ti == 2 else 0) + (1 if tj == 2 else 0)
                        a_, b_, c_ = p + da, q + db, r + dc
                        key = (a_, b_, c_) if not is_dual else (nX - a_, k - b_, l - c_)
                        if ii == jj:
                            wt = Fraction(ns[ti] * (ns[ti] - 1))
                        else:
                            wt = Fraction(ns[ti] * ns[tj])
                        if key in c_grid and wt > 0:
                            M_rat[ii][jj] = wt * c_grid[key]
                inert = symmetric_inertia_exact(M_rat)
                # Strict Lorentzian inertia: (1, 0, sz - 1)!
                assert inert == (1, 0, sz - 1), (
                    f"Failed strict inertia at (d,k,l,N)=({d},{k},{l},{N}) "
                    f"dual={is_dual} (p,q,r)=({p},{q},{r}): got {inert}"
                )
                if is_dual:
                    n_dual_checked += 1
                else:
                    n_primal_checked += 1

    # Compute exact rational Rho and R at u = 1_X
    f_u = Fraction(math.comb(nX, d)) * c_grid[(d, 0, 0)]
    fV_u = Fraction(math.comb(nX, d - k)) * c_grid[(d - k, k, 0)]
    fW_u = Fraction(math.comb(nX, d - l)) * c_grid[(d - l, 0, l)]
    fVW_u = Fraction(math.comb(nX, d - k - l)) * c_grid[(d - k - l, k, l)]
    rho_obs = (f_u * fVW_u) / (fV_u * fW_u)
    rho_th = rho_D_closed_form(d, k, l, N) if dual_stable else rho_L_closed_form(d, k, l, N)
    # Exact algebraic check: rho_obs == rho_th * (1 - eps)^(k * l)
    assert rho_obs == rho_th * (one_minus_eps ** (k * l))
    R_obs = norm_factor(d, k, l) * rho_obs
    R_th = norm_factor(d, k, l) * rho_th
    return {
        "d": d, "k": k, "l": l, "N": N, "dual_stable": dual_stable,
        "t": t_int, "eps": str(eps_frac),
        "primal_quotient_hessians_strict_1_0_s_minus_1": n_primal_checked,
        "dual_quotient_hessians_strict_1_0_s_minus_1": n_dual_checked,
        "rho_obs": str(rho_obs),
        "rho_target": str(rho_th),
        "R_obs": str(R_obs),
        "R_target": str(R_th),
        "exact_ratio_obs_over_target": f"({one_minus_eps})^{k * l}",
    }


def main():
    payload = {
        "module": "M-B26_All_d_k_l_N_HigherOrder_Rayleigh_And_MultiDivisor_KT_V1",
        "date": "2026-12-22",
        "zero_float_arithmetic": True,
        "suites": {},
    }

    # ------------------------------------------------------------------
    # SUITE 0: Exact inertia engine self-test on rank-deficient matrix
    # ------------------------------------------------------------------
    test_rank3 = [
        [Fraction(2) if i == j else Fraction(-2, 3) for j in range(4)]
        for i in range(4)
    ]
    assert symmetric_inertia_exact(test_rank3) == (3, 1, 0)
    payload["suites"]["suite0_inertia_selftest"] = {
        "status": "PASS",
        "exact_inertia_2I4_minus_2over3_offdiag": [3, 1, 0],
    }

    # ------------------------------------------------------------------
    # SUITE 1: Exact 2D telescope, closed-form match, & phase thresholds
    # ------------------------------------------------------------------
    n_telescopes = 0
    n_closed_matches = 0
    n_saturation_checks = 0
    n_collapse_checks = 0
    for d in range(2, 9):
        for k in range(1, d):
            for l in range(1, d - k + 1):
                # 1a. Verify 2D grid telescope == 2^(k*l) / norm_factor(d, k, l)
                prod_L = Fraction(1)
                for r in range(k):
                    for s in range(l):
                        prod_L *= Fraction(2 * (d - r - s - 1), d - r - s)
                assert norm_factor(d, k, l) * prod_L == Fraction(2 ** (k * l))
                n_telescopes += 1

                # 1b. Verify closed form == double product for all N in [d+2, 3d-1]
                N_sat = 2 * d + k + l - 2
                for N in range(d + 2, 3 * d + 1):
                    rD_dp = rho_exact_double_product(d, k, l, N, True)
                    rD_cf = rho_D_closed_form(d, k, l, N)
                    rL_dp = rho_exact_double_product(d, k, l, N, False)
                    rL_cf = rho_L_closed_form(d, k, l, N)
                    assert rD_dp == rD_cf, f"D mismatch at {(d,k,l,N)}: {rD_dp} != {rD_cf}"
                    assert rL_dp == rL_cf, f"L mismatch at {(d,k,l,N)}: {rL_dp} != {rL_cf}"
                    assert rD_cf <= rL_cf
                    n_closed_matches += 1

                    # Check exact saturation threshold N_sat = 2d + k + l - 2
                    if N >= N_sat:
                        assert rD_cf == rL_cf
                        n_saturation_checks += 1
                    elif N == N_sat - 1 and d >= 3:
                        assert rD_cf < rL_cf
                        n_saturation_checks += 1

                # 1c. Check exact algebraic-geometry collapse at N = d + 2 (all k,l)
                # and N = d + 3 (all k + l == d)
                assert rho_D_closed_form(d, k, l, d + 2) == Fraction(1)
                n_collapse_checks += 1
                if k + l == d:
                    assert norm_factor(d, k, l) * rho_D_closed_form(d, k, l, d + 3) == Fraction(math.comb(d, k))
                    if d >= 4:
                        # Strict separation: L breaks C(d,k) at N=d+3, D stays == C(d,k), D breaks at N=d+4!
                        assert norm_factor(d, k, l) * rho_L_closed_form(d, k, l, d + 3) > Fraction(math.comb(d, k))
                        assert norm_factor(d, k, l) * rho_D_closed_form(d, k, l, d + 4) > Fraction(math.comb(d, k))
                    n_collapse_checks += 1

    # Verify M-B25 (k=1, l=1) and M-B21 (k=1, l=d-1) exact recovery!
    for d in range(2, 9):
        for N in range(d + 2, 3 * d):
            assert rho_L_closed_form(d, 1, 1, N) == Fraction(2 * d - 2, d)
            m_min = min(d, N - d)
            assert rho_D_closed_form(d, 1, 1, N) == Fraction(2 * m_min - 2, m_min)
        for N in range(2 * d, 3 * d):
            delta = N - 2 * d
            if delta <= d - 2:
                Md = (d - 1 - delta) // 2
                mb21 = Fraction(d * (delta + 1) * (2 ** (d - 1)), (delta + Md + 1) * (d - Md))
            else:
                mb21 = Fraction(2 ** (d - 1))
            assert norm_factor(d, 1, d - 1) * rho_D_closed_form(d, 1, d - 1, N) == mb21

    payload["suites"]["suite1_exact_telescopes_and_phase_transitions"] = {
        "status": "PASS",
        "range_d": "2..8 (all k,l >= 1, k+l <= d, N in [d+2, 3d])",
        "num_2d_telescopes_verified": n_telescopes,
        "num_closed_form_vs_double_product_matches": n_closed_matches,
        "num_saturation_threshold_checks": n_saturation_checks,
        "num_collapse_and_separation_checks": n_collapse_checks,
        "exact_recovery_MB25_and_MB21": True,
    }

    # ------------------------------------------------------------------
    # SUITE 2: Exact Mobius Contraction Monotonicity (all Delta >= 0)
    # ------------------------------------------------------------------
    n_contraction = 0
    for d in range(3, 9):
        for k in range(1, d):
            for l in range(1, d - k + 1):
                for N in range(d + k + l, 3 * d):
                    rD_cur = rho_D_closed_form(d, k, l, N)
                    rD_v = rho_D_closed_form(d - 1, k - 1, l, N - 1)
                    rD_w = rho_D_closed_form(d - 1, k, l - 1, N - 1)
                    assert rD_v <= rD_cur and rD_w <= rD_cur
                    n_contraction += 1
    payload["suites"]["suite2_exact_mobius_contraction_monotonicity"] = {
        "status": "PASS",
        "num_contraction_checks": n_contraction,
    }

    # ------------------------------------------------------------------
    # SUITE 3: Exact Zero-Float Strict-Interior Rational Attainment Family
    # (all primal + dual quotient Hessians certified strict (1, 0, sz-1)!)
    # ------------------------------------------------------------------
    witness_specs = [
        # M-B25 special cases
        (3, 1, 1, 5, True, 10, Fraction(1, 100)),
        (4, 1, 1, 6, True, 10, Fraction(1, 100)),
        (4, 1, 1, 7, True, 10, Fraction(1, 100)),
        # Strict partial higher-order Rayleigh (k + l < d)
        (4, 1, 2, 7, True, 100, Fraction(1, 1000)),
        (5, 2, 2, 9, True, 200, Fraction(1, 1000)),
        (5, 2, 2, 10, True, 200, Fraction(1, 1000)),
        (6, 2, 3, 11, True, 300, Fraction(1, 1000)),
        # Full multi-divisor Jiang-Li (k + l = d) across phase transitions
        (4, 2, 2, 8, False, 200, Fraction(1, 1000)),
        (4, 2, 2, 8, True, 200, Fraction(1, 1000)),
        (4, 2, 2, 9, True, 200, Fraction(1, 1000)),
        (4, 2, 2, 10, True, 200, Fraction(1, 1000)),
        (5, 2, 3, 10, False, 300, Fraction(1, 1000)),
        (5, 2, 3, 10, True, 300, Fraction(1, 1000)),
        (5, 2, 3, 11, True, 300, Fraction(1, 1000)),
        (5, 2, 3, 12, True, 300, Fraction(1, 1000)),
        (5, 2, 3, 13, True, 300, Fraction(1, 1000)),
        (6, 3, 3, 12, False, 500, Fraction(1, 1000)),
        (6, 3, 3, 12, True, 500, Fraction(1, 1000)),
        (6, 3, 3, 13, True, 500, Fraction(1, 1000)),
        (6, 3, 3, 16, True, 500, Fraction(1, 1000)),
    ]
    witness_out = []
    for spec in witness_specs:
        witness_out.append(verify_symmetric_family_exact(*spec))

    # Also verify exact coloop-extension attainment for sub-dual cases:
    # (4, 1, 3, 7) on L (R -> 16/3 > 4), (4, 2, 2, 7) on L (R -> 8 > 6),
    # (5, 2, 3, 9) on D (R -> 160/9 > 10)!
    coloop_cases = [
        # (d, k, l, N, dual_stable, base_d, base_k, base_l, base_N)
        (4, 1, 3, 7, False, 3, 1, 2, 6),
        (4, 2, 2, 7, False, 3, 1, 2, 6),
        (5, 2, 3, 9, True, 4, 2, 2, 8),
        (6, 3, 3, 10, True, 4, 2, 2, 8),
    ]
    coloop_out = []
    for (d, k, l, N, ds, bd, bk, bl, bN) in coloop_cases:
        base_res = verify_symmetric_family_exact(bd, bk, bl, bN, ds, 200, Fraction(1, 1000))
        rho_base = Fraction(base_res["rho_obs"])
        R_ext = norm_factor(d, k, l) * rho_base
        R_target = norm_factor(d, k, l) * (rho_D_closed_form(d, k, l, N) if ds else rho_L_closed_form(d, k, l, N))
        assert R_ext == R_target * (Fraction(999, 1000) ** (bk * bl))
        coloop_out.append({
            "target_quadruple": [d, k, l, N],
            "dual_stable": ds,
            "coloop_base": [bd, bk, bl, bN],
            "R_ext_exact": str(R_ext),
            "R_target_exact": str(R_target),
        })

    payload["suites"]["suite3_exact_strict_interior_and_coloop_witnesses"] = {
        "status": "PASS",
        "num_strict_interior_families_certified": len(witness_out),
        "num_subdual_coloop_witnesses_certified": len(coloop_out),
        "witnesses": witness_out,
        "coloop_witnesses": coloop_out,
    }

    # ------------------------------------------------------------------
    # SUITE 4: Exact Non-Symmetric Primal-Dual Invariance on Arbitrary u
    # Test f in Q[x_0..x_7] (deg 4, k=2, l=2, X={0,1,2,3}, V={4,5}, W={6,7})
    # AND non-full k+l < d: deg 4, N=7, k=1, l=2, X={0,1,2,3}, V={4}, W={5,6}!
    # ------------------------------------------------------------------
    asym_checks = []
    for (d, k, l, N, u_X) in [
        (4, 2, 2, 8, [Fraction(2), Fraction(3, 2), Fraction(5, 3), Fraction(7, 4)]),
        (4, 1, 2, 7, [Fraction(3), Fraction(5, 2), Fraction(7, 3), Fraction(11, 5)]),
    ]:
        nX = N - k - l
        X = list(range(nX))
        V = list(range(nX, nX + k))
        W = list(range(nX + k, N))
        allN = set(range(N))
        # Deterministic arbitrary non-symmetric rational coefficients c_S > 0
        c = {}
        for idx, S in enumerate(itertools.combinations(range(N), d)):
            c[S] = Fraction((idx * 17 + 13) % 97 + 1, (idx * 7 + 5) % 29 + 1)
        c_dual = {tuple(sorted(allN - set(S))): val for S, val in c.items()}

        def eval_partial(coeff_map, deg_total, diff_set, u_vec_X):
            diff_set = set(diff_set)
            tot = Fraction(0)
            for S, val in coeff_map.items():
                Ss = set(S)
                if diff_set.issubset(Ss):
                    rem = Ss - diff_set
                    if rem.issubset(set(X)):
                        prod = val
                        for i in rem:
                            prod *= u_vec_X[i]
                        tot += prod
            return tot

        P = Fraction(1)
        for val in u_X:
            P *= val
        y_X = [P / val for val in u_X]

        f_u = eval_partial(c, d, [], u_X)
        fV_u = eval_partial(c, d, V, u_X)
        fW_u = eval_partial(c, d, W, u_X)
        fVW_u = eval_partial(c, d, V + W, u_X)
        rho_primal = (f_u * fVW_u) / (fV_u * fW_u)

        fs_y = eval_partial(c_dual, N - d, [], y_X)
        fsV_y = eval_partial(c_dual, N - d, V, y_X)
        fsW_y = eval_partial(c_dual, N - d, W, y_X)
        fsVW_y = eval_partial(c_dual, N - d, V + W, y_X)
        rho_dual = (fs_y * fsVW_y) / (fsV_y * fsW_y)

        assert rho_primal == rho_dual, f"Primal-dual mismatch: {rho_primal} != {rho_dual}"
        asym_checks.append({
            "quadruple": [d, k, l, N],
            "u_X": [str(v) for v in u_X],
            "rho_primal_eq_rho_dual": str(rho_primal),
            "exact_diff": "0",
        })

    payload["suites"]["suite4_asymmetric_primal_dual_invariance"] = {
        "status": "PASS",
        "checks": asym_checks,
    }

    # Deterministic canonical payload hash (excluding elapsed time)
    canonical_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    canonical_sha = hashlib.sha256(canonical_bytes).hexdigest()
    out_obj = {
        "canonical_payload_sha256": canonical_sha,
        "payload": payload,
    }
    out_path = os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "verify_mb26_all_d_k_l_N_v1_ssot_20261222.json",
    )
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out_obj, f, indent=2, sort_keys=True)
    print(f"ALL 4/4 M-B26 ZERO-FLOAT SUITES PASSED!")
    print(f"SAVED: {out_path} ({os.path.getsize(out_path)} B)")
    print(f"canonical_payload_sha256 = {canonical_sha}")


if __name__ == "__main__":
    main()
