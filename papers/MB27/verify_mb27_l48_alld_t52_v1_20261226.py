#!/usr/bin/env python3
"""
M-B27 (v1.0.0) Standalone Zero-Float Verifier
All-Dimensional Sharp Triangular Hyperfield Representation of One-Sided Multiaffine
Lorentzian Polynomials: P L_d^{2d,ma} <= Union_M Gr_M^{str}(T_{1+(d-1)log_d 2}) for ALL d >= 2,
with Exact Rational Climax d = 4 (T_{5/2}) and Strict-Interior Supremum Family -> D = 32.

Strict Zero-Float Guarantee:
  - Zero float literals, zero float conversions, zero `import math`.
  - Pure Python 3 `int` and `fractions.Fraction` interval arithmetic (52-bit fixed-point scale S = 2^52
    with 12-bit internal guard precision G = 12 for certified transcendental series).
  - Run under `python3 -I -W error` for deterministic 0-Diff canonical JSON + SHA-256.
"""

from fractions import Fraction
from itertools import combinations
import hashlib
import json
import os
import sys

BITS = 52
S = 1 << BITS
GUARD = 12
SG = S << GUARD


def fp_from_frac(f: Fraction) -> tuple[int, int]:
    num = f.numerator << BITS
    den = f.denominator
    lo = num // den
    hi = lo if (num % den == 0) else (lo + 1)
    return (lo, hi)


def fp_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def fp_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def fp_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[1], -a[0])


def fp_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo_raw = min(p0, p1, p2, p3)
    hi_raw = max(p0, p1, p2, p3)
    return (lo_raw >> BITS, (hi_raw + S - 1) >> BITS)


def fp_div_pos(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    if b[0] <= 0:
        raise AssertionError("Division by non-positive interval")
    if a[0] >= 0:
        return ((a[0] << BITS) // b[1], ((a[1] << BITS) + b[0] - 1) // b[0])
    if a[1] <= 0:
        return ((a[0] << BITS) // b[0], ((a[1] << BITS) + b[1] - 1) // b[1])
    return ((a[0] << BITS) // b[0], ((a[1] << BITS) + b[0] - 1) // b[0])


def fp_ln_small_gt1(num: int, den: int, terms: int = 16) -> tuple[int, int]:
    """Certified [lo, hi] in S for ln(num/den) with 1 <= num/den <= 2."""
    if num == den:
        return (0, 0)
    if num < den or num > 2 * den:
        raise AssertionError("fp_ln_small_gt1 expects 1 <= num/den <= 2")
    u_num = num - den
    u_den = num + den
    u_lo = (u_num * SG) // u_den
    u_hi = (u_num * SG + u_den - 1) // u_den
    u2_lo = (u_lo * u_lo) >> (BITS + GUARD)
    u2_hi = ((u_hi * u_hi) + SG - 1) >> (BITS + GUARD)
    sum_lo = 0
    sum_hi = 0
    pw_lo = u_lo
    pw_hi = u_hi
    for k in range(terms):
        d_k = 2 * k + 1
        sum_lo += pw_lo // d_k
        sum_hi += (pw_hi + d_k - 1) // d_k
        pw_lo = (pw_lo * u2_lo) >> (BITS + GUARD)
        pw_hi = ((pw_hi * u2_hi) + SG - 1) >> (BITS + GUARD)
    denom_t = (2 * terms + 1) * (SG - u2_hi)
    tail_hi = (pw_hi * SG + denom_t - 1) // denom_t
    return ((2 * sum_lo) >> GUARD, (2 * (sum_hi + tail_hi) + (1 << GUARD) - 1) >> GUARD)


# Build certified fixed-point table LN[1..30]
LN: dict[int, tuple[int, int]] = {1: (0, 0)}
for _m in range(2, 31):
    LN[_m] = fp_add(LN[_m - 1], fp_ln_small_gt1(_m, _m - 1, terms=18))


def fp_ln_pos_int_ratio(num: int, den: int) -> tuple[int, int]:
    """Certified [lo, hi] in S for ln(num/den), ints num > 0, den > 0."""
    if num <= 0 or den <= 0:
        raise AssertionError("fp_ln_pos_int_ratio requires positive integers")
    bl_diff = num.bit_length() - den.bit_length()
    if bl_diff > 0:
        den_s = den << bl_diff
        if num < den_s:
            k = bl_diff - 1
            m_num, m_den = num, den << k
        else:
            k = bl_diff
            m_num, m_den = num, den_s
    elif bl_diff < 0:
        s = -bl_diff
        num_s = num << s
        if num_s < den:
            k = -(s + 1)
            m_num, m_den = num << (s + 1), den
        else:
            k = -s
            m_num, m_den = num_s, den
    else:
        if num < den:
            k = -1
            m_num, m_den = num << 1, den
        else:
            k = 0
            m_num, m_den = num, den
    m_iv = fp_ln_small_gt1(m_num, m_den, terms=16)
    k_iv = (k * LN[2][0], k * LN[2][1]) if k >= 0 else (k * LN[2][1], k * LN[2][0])
    return fp_add(k_iv, m_iv)


def fp_ln_iv(iv: tuple[int, int]) -> tuple[int, int]:
    if iv[0] <= 0:
        raise AssertionError("fp_ln_iv requires strictly positive interval")
    return (fp_ln_pos_int_ratio(iv[0], S)[0], fp_ln_pos_int_ratio(iv[1], S)[1])


def fp_exp_scalar(w: int) -> tuple[int, int]:
    """Certified [lo, hi] in S for exp(w / S) using exact interval halving + Taylor N=14."""
    lim = SG >> 2
    s = 0
    w_lo = w << GUARD
    w_hi = w << GUARD
    while max(abs(w_lo), abs(w_hi)) > lim:
        w_lo = w_lo >> 1
        w_hi = (w_hi + 1) >> 1
        s += 1

    def exp_tiny(z: int, is_upper: bool) -> int:
        tot_lo = SG
        tot_hi = SG
        t_lo = SG
        t_hi = SG
        for k in range(1, 15):
            if z >= 0:
                t_lo = (t_lo * z) // (k * SG)
                t_hi = (t_hi * z + k * SG - 1) // (k * SG)
            else:
                nt_lo = (t_hi * z) // (k * SG)
                nt_hi = (t_lo * z + k * SG - 1) // (k * SG)
                t_lo, t_hi = nt_lo, nt_hi
            tot_lo += t_lo
            tot_hi += t_hi
        if z >= 0:
            tot_hi += (2 * t_hi * z + 15 * SG - 1) // (15 * SG)
        else:
            tot_lo += (t_hi * z) // (15 * SG)
        return tot_hi if is_upper else max(0, tot_lo)

    lo = exp_tiny(w_lo, False)
    hi = exp_tiny(w_hi, True)
    for _ in range(s):
        lo = (lo * lo) >> (BITS + GUARD)
        hi = (hi * hi + SG - 1) >> (BITS + GUARD)
    return (lo >> GUARD, (hi + (1 << GUARD) - 1) >> GUARD)


def fmt_dec(val: int, places: int = 8) -> str:
    """Zero-float decimal formatting of val / S (truncated toward 0 for display only)."""
    sign = "-" if val < 0 else ""
    av = abs(val)
    scale = 10 ** places
    scaled = (av * scale) // S
    whole = scaled // scale
    frac = scaled % scale
    return f"{sign}{whole}.{frac:0{places}d}"


def get_fp_params(d: int):
    if d == 4:
        Q = fp_from_frac(Fraction(3, 2))
    elif d == 8:
        Q = fp_from_frac(Fraction(7, 3))
    elif d == 16:
        Q = fp_from_frac(Fraction(15, 4))
    else:
        Q = fp_div_pos(((d - 1) * LN[2][0], (d - 1) * LN[2][1]), LN[d])

    if d == 3:
        b = (S, S)
    elif d == 5:
        b = fp_from_frac(Fraction(3, 2))
    elif d == 9:
        b = fp_from_frac(Fraction(7, 3))
    elif d == 17:
        b = fp_from_frac(Fraction(15, 4))
    else:
        b = fp_div_pos(((d - 2) * LN[2][0], (d - 2) * LN[2][1]), LN[d - 1])

    c_k = fp_from_frac(Fraction(d * (d - 2), (d - 1) ** 2))
    kappa = fp_sub(fp_mul(c_k, fp_div_pos(LN[d], LN[d - 1])), (S, S))
    lam = fp_sub((S, S), ((d - 1) * kappa[0], (d - 1) * kappa[1]))
    return Q, b, kappa, lam


def T_iv_box(x_iv: tuple[int, int], y_iv: tuple[int, int], params) -> tuple[int, int]:
    Q, b, kappa, lam = params
    if y_iv[1] <= 0:
        return (0, 0)

    def eval_ub(x_pt: int, y_pt: int) -> int:
        if y_pt <= 0:
            return 0
        lny = fp_ln_pos_int_ratio(y_pt, S)
        t1 = fp_mul(Q, (lny[0], min(0, lny[1])))[1]
        num_hi = S - ((lam[0] * x_pt) >> BITS)
        den_lo = y_pt + ((kappa[0] * x_pt) >> BITS)
        lnr_hi = fp_ln_pos_int_ratio(num_hi, den_lo)[1]
        t2 = fp_mul(b, (lnr_hi, lnr_hi))[1]
        return fp_exp_scalar(t1 + t2)[1]

    def eval_lb(x_pt: int, y_pt: int) -> int:
        if y_pt <= 0:
            return 0
        lny = fp_ln_pos_int_ratio(y_pt, S)
        t1 = fp_mul(Q, (lny[0], min(0, lny[1])))[0]
        num_lo = S - ((lam[1] * x_pt + S - 1) >> BITS)
        if num_lo <= 0:
            return 0
        den_hi = y_pt + ((kappa[1] * x_pt + S - 1) >> BITS)
        lnr_lo = fp_ln_pos_int_ratio(num_lo, den_hi)[0]
        t2 = fp_mul(b, (lnr_lo, lnr_lo))[0]
        return fp_exp_scalar(t1 + t2)[0]

    return (eval_lb(x_iv[1], y_iv[0]), eval_ub(x_iv[0], y_iv[1]))


# ==============================================================================
# SUITE 1: Degenerate-Stratum Drop Identities, Monotonicity, & Naive Gaps
# ==============================================================================
def det4_exact(M: list[list[Fraction]]) -> Fraction:
    def det3(A):
        return (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )
    tot = Fraction(0)
    for c in range(4):
        sub = [[M[r][k] for k in range(4) if k != c] for r in range(1, 4)]
        sign = 1 if (c % 2 == 0) else -1
        tot += sign * M[0][c] * det3(sub)
    return tot


def run_suite1() -> dict:
    # 1. Verify 4x4 sparse zero-diagonal Gram determinant identity on deterministic rational grid
    samples = [
        (Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11), Fraction(13), Fraction(17)),
        (Fraction(1, 2), Fraction(3, 5), Fraction(7, 11), Fraction(13, 17), Fraction(19, 23), Fraction(0), Fraction(5, 3)),
        (Fraction(100), Fraction(1), Fraction(37), Fraction(41), Fraction(53), Fraction(59), Fraction(61)),
    ]
    for a, b_val, c_val, d_val, v1, w, u in samples:
        M = [
            [u, a, w, c_val],
            [a, Fraction(0), v1, Fraction(0)],
            [w, v1, Fraction(0), d_val],
            [c_val, Fraction(0), d_val, Fraction(0)],
        ]
        assert det4_exact(M) == (d_val * a - v1 * c_val) ** 2

    # 2. Verify naive M-B19 telescoping gaps at d = 4 (exact integer inequalities!)
    # 3-term: 12^2 < 3^5 < 16^2 (144 < 243 < 256); 2-term: 4^2 < 2^5 < 8^2 (16 < 32 < 64)
    assert 12 ** 2 < 3 ** 5 < 16 ** 2
    assert 4 ** 2 < 2 ** 5 < 8 ** 2

    # 3. Verify exact rational brackets on log_3(4) = b_4 and q_*(3) = log_3(12)
    assert 3 ** 29 < 4 ** 23 and 4 ** 61 < 3 ** 77
    assert 3 ** 52 < 12 ** 23 and 12 ** 61 < 3 ** 138

    # 4. Verify strict monotonicity q_*(2) < q_*(3) < ... < q_*(30) in exact fixed-point
    prev_hi = S  # Q_2 = 1
    q_table = {}
    for d in range(3, 31):
        Q_d, b_d, k_d, l_d = get_fp_params(d)
        assert Q_d[0] > prev_hi, f"Strict monotonicity failed at d={d}"
        prev_hi = Q_d[1]
        if d in (3, 4, 5, 6, 8, 9, 18, 30):
            q_table[str(d)] = {
                "q_star_lo": fmt_dec(Q_d[0] + S, 8),
                "q_star_hi": fmt_dec(Q_d[1] + S, 8),
                "kappa_lo": fmt_dec(k_d[0], 8),
                "lam_lo": fmt_dec(l_d[0], 8),
            }

    return {
        "status": "PASS",
        "det4_identity_samples_verified": len(samples),
        "d4_naive_3term_gap": "144 < 243 < 256",
        "d4_naive_2term_gap": "16 < 32 < 64",
        "log3_4_bracket": "29/23 < log_3(4) < 77/61",
        "strict_monotonicity_range": "d=2..30",
        "selected_critical_exponents": q_table,
    }


# ==============================================================================
# SUITE 2: d = 4 Strict-Interior Supremum Family -> D = 32 (All 28 Hessians)
# ==============================================================================
def inertia_exact_fraction(M: list[list[Fraction]]) -> tuple[int, int, int]:
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    pos = neg = zero = 0
    i = 0
    while i < n:
        piv = None
        for k in range(i, n):
            if A[k][k] != 0:
                piv = k
                break
        if piv is not None:
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
                for r in range(n):
                    A[r][i], A[r][piv] = A[r][piv], A[r][i]
            d_val = A[i][i]
            if d_val > 0:
                pos += 1
            else:
                neg += 1
            for r in range(i + 1, n):
                f = A[r][i] / d_val
                if f != 0:
                    for c in range(i + 1, n):
                        A[r][c] -= f * A[i][c]
            i += 1
        else:
            p2 = q2 = None
            for r in range(i, n):
                for c in range(r + 1, n):
                    if A[r][c] != 0:
                        p2, q2 = r, c
                        break
                if p2 is not None:
                    break
            if p2 is None:
                zero += n - i
                break
            if p2 != i:
                A[i], A[p2] = A[p2], A[i]
                for r in range(n):
                    A[r][i], A[r][p2] = A[r][p2], A[r][i]
                if q2 == i:
                    q2 = p2
            if q2 != i + 1:
                A[i + 1], A[q2] = A[q2], A[i + 1]
                for r in range(n):
                    A[r][i + 1], A[r][q2] = A[r][q2], A[r][i + 1]
            a_val = A[i][i + 1]
            pos += 1
            neg += 1
            for r in range(i + 2, n):
                v1 = A[r][i]
                v2 = A[r][i + 1]
                for c in range(i + 2, n):
                    u1 = A[c][i]
                    u2 = A[c][i + 1]
                    A[r][c] -= (v1 * u2 + v2 * u1) / a_val
            i += 2
    return (pos, zero, neg)


def run_suite2() -> dict:
    X_set = {0, 1, 2, 3}
    Z_set = {5, 6, 7}
    t_values = [4, 10, 100, 1000]
    results = {}
    total_hessians_checked = 0
    for t in t_values:
        A_v = Fraction(1)
        b_v = Fraction(1)
        u_v = Fraction(t ** 2)
        V_v = Fraction(4 * t ** 2 - t)
        W_v = Fraction(3 * t ** 3 - t ** 2)
        vt_v = Fraction(36 * t ** 3 - 24 * t ** 2)
        c_v = Fraction(1)
        D_v = Fraction(32) - Fraction(12, t)

        # Verify all 8 orbits strictly positive (full uniform matroid U_{4,8} support!)
        for v in (A_v, b_v, u_v, V_v, W_v, vt_v, c_v, D_v):
            assert v > 0

        vals = {
            (4, 0, 0): A_v, (3, 1, 0): b_v, (3, 0, 1): u_v, (2, 1, 1): V_v,
            (2, 0, 2): W_v, (1, 1, 2): vt_v, (1, 0, 3): c_v, (0, 1, 3): D_v,
        }

        def coeff(quad):
            nx = sum(1 for k in quad if k in X_set)
            h4 = 1 if 4 in quad else 0
            nz = sum(1 for k in quad if k in Z_set)
            return vals[(nx, h4, nz)]

        # Check ALL 28 primal 6x6 Hessians explicitly!
        pairs = list(combinations(range(8), 2))
        assert len(pairs) == 28
        for pair in pairs:
            rem = [k for k in range(8) if k not in pair]
            H = [[Fraction(0)] * 6 for _ in range(6)]
            for r in range(6):
                for c in range(r + 1, 6):
                    val = coeff(pair + (rem[r], rem[c]))
                    H[r][c] = H[c][r] = val
            inert = inertia_exact_fraction(H)
            assert inert == (1, 0, 5), f"t={t}, pair={pair} got inertia {inert}"
            total_hessians_checked += 1

        # Verify all 5 closed-form orbit determinant inequalities
        assert 12 * u_v * V_v - 3 * V_v ** 2 - 4 * W_v == Fraction(t ** 2)
        assert 9 * V_v ** 2 - 4 * vt_v > 0
        assert 12 * V_v * W_v * vt_v - 4 * u_v * vt_v ** 2 - 3 * V_v ** 2 > 0
        assert 8 * vt_v - 3 * W_v * D_v == Fraction(12 * t * (t - 3))
        assert 8 * vt_v ** 2 - 3 * V_v * D_v > 0

        results[str(t)] = {
            "D_exact": f"{D_v.numerator}/{D_v.denominator}",
            "primal_hessians_certified_1_0_5": 28,
        }

    return {
        "status": "PASS",
        "total_primal_hessians_certified": total_hessians_checked,
        "t_samples": results,
    }


# ==============================================================================
# SUITE 3: 2D Monotone Quadtree + Hessian Box + Corner Wedge for d = 3..8
# ==============================================================================
def certify_hessian_box(d: int, h_frac: Fraction, params, n_sub: int):
    Q, b, kappa, lam = params
    c_f = Fraction(1, d)
    step = (2 * h_frac) / n_sub
    worst_exx = -S * 10000
    worst_det = S * 1000000
    sub_boxes = 0
    for i in range(n_sub):
        xL = fp_from_frac(c_f - h_frac + i * step)[0]
        xU = fp_from_frac(c_f - h_frac + (i + 1) * step)[1]
        for j in range(i, n_sub):
            yL = fp_from_frac(c_f - h_frac + j * step)[0]
            yU = fp_from_frac(c_f - h_frac + (j + 1) * step)[1]

            def T_hess_iv(xi, yi):
                Tiv = T_iv_box(xi, yi, params)
                omlx = fp_sub((S, S), fp_mul(lam, xi))
                ykx = fp_add(yi, fp_mul(kappa, xi))
                omlx2 = fp_mul(omlx, omlx)
                ykx2 = fp_mul(ykx, ykx)
                y2 = fp_mul(yi, yi)
                Lx = fp_neg(fp_add(fp_div_pos(fp_mul(b, lam), omlx), fp_div_pos(fp_mul(b, kappa), ykx)))
                Ly = fp_sub(fp_div_pos(Q, yi), fp_div_pos(b, ykx))
                Lxx = fp_sub(fp_div_pos(fp_mul(b, fp_mul(kappa, kappa)), ykx2),
                             fp_div_pos(fp_mul(b, fp_mul(lam, lam)), omlx2))
                Lxy = fp_div_pos(fp_mul(b, kappa), ykx2)
                Lyy = fp_sub(fp_div_pos(b, ykx2), fp_div_pos(Q, y2))
                return (
                    fp_mul(Tiv, fp_add(fp_mul(Lx, Lx), Lxx)),
                    fp_mul(Tiv, fp_add(fp_mul(Lx, Ly), Lxy)),
                    fp_mul(Tiv, fp_add(fp_mul(Ly, Ly), Lyy)),
                )

            Txx1, Txy1, Tyy1 = T_hess_iv((xL, xU), (yL, yU))
            Txx2, Txy2, Tyy2 = T_hess_iv((yL, yU), (xL, xU))
            Exx = fp_add(Txx1, Tyy2)
            Eyy = fp_add(Tyy1, Txx2)
            Exy = fp_add(Txy1, Txy2)
            assert Exx[1] < 0 and Eyy[1] < 0
            det_iv = fp_sub(fp_mul(Exx, Eyy), fp_mul(Exy, Exy))
            assert det_iv[0] > 0
            if Exx[1] > worst_exx:
                worst_exx = Exx[1]
            if det_iv[0] < worst_det:
                worst_det = det_iv[0]
            sub_boxes += 1
    return sub_boxes, worst_exx, worst_det


def certify_corner_wedge(d: int, delta_f: Fraction, y0_f: Fraction, params):
    Q, b, kappa, lam = params
    alpha = fp_sub(Q, b)
    delta_iv = fp_from_frac(delta_f)
    y0_iv = fp_from_frac(y0_f)
    omd = fp_sub((S, S), delta_iv)
    c_cor_lo = fp_add(alpha, fp_mul(b, fp_add(fp_mul(lam, omd), kappa)))[0]
    assert c_cor_lo > 0
    slope_lb = fp_div_pos((c_cor_lo, c_cor_lo), fp_add((S, S), fp_mul((c_cor_lo, c_cor_lo), delta_iv)))[0]
    arg1 = fp_mul(fp_sub(Q, (S, S)), fp_ln_iv(delta_iv))[1]
    ratio_cor = fp_div_pos(fp_sub((S, S), fp_mul(lam, y0_iv)), fp_mul(kappa, y0_iv))
    arg2 = fp_mul(b, fp_ln_iv(ratio_cor))[1]
    term2_ub = fp_exp_scalar(arg1 + arg2)[1]
    assert term2_ub < slope_lb
    return term2_ub, slope_lb


def run_suite3() -> dict:
    configs = [
        (3, Fraction(1, 24), 12, Fraction(1, 256), Fraction(4, 5)),
        (4, Fraction(1, 24), 10, Fraction(1, 64), Fraction(4, 5)),
        (5, Fraction(1, 32), 10, Fraction(1, 64), Fraction(4, 5)),
        (6, Fraction(1, 40), 10, Fraction(1, 64), Fraction(4, 5)),
        (7, Fraction(1, 56), 12, Fraction(1, 64), Fraction(4, 5)),
        (8, Fraction(1, 64), 12, Fraction(1, 64), Fraction(4, 5)),
    ]
    out = {}
    total_tiles = 0
    for d, h_frac, n_sub, delta_f, y0_f in configs:
        params = get_fp_params(d)
        sub_boxes, w_exx, w_det = certify_hessian_box(d, h_frac, params, n_sub)
        t2_ub, sl_lb = certify_corner_wedge(d, delta_f, y0_f, params)
        B_lo = Fraction(1, d) - h_frac
        B_hi = Fraction(1, d) + h_frac
        stack = [(Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1))]
        tiles = 0
        max_ub = 0
        while stack:
            xL, xU, yL, yU = stack.pop()
            if xL >= yU or xL + yL >= 1:
                continue
            if xL >= B_lo and xU <= B_hi and yL >= B_lo and yU <= B_hi:
                continue
            if xU <= delta_f and yL >= y0_f:
                continue
            cxU = min(xU, yU, 1 - yL)
            cyL = max(yL, xL)
            cyU = min(yU, 1 - xL)
            if xL >= cxU or cyL >= cyU:
                continue
            xL_fp = fp_from_frac(xL)[0]
            cxU_fp = fp_from_frac(cxU)[1]
            cyL_fp = fp_from_frac(cyL)[0]
            cyU_fp = fp_from_frac(cyU)[1]
            ub = T_iv_box((xL_fp, cxU_fp), (cyL_fp, cyU_fp), params)[1] + T_iv_box((cyL_fp, cyU_fp), (xL_fp, cxU_fp), params)[1]
            if ub < S:
                tiles += 1
                if ub > max_ub:
                    max_ub = ub
            else:
                xm = (xL + xU) / 2
                ym = (yL + yU) / 2
                if (xU - xL) >= (yU - yL):
                    stack.append((xL, xm, yL, yU))
                    stack.append((xm, xU, yL, yU))
                else:
                    stack.append((xL, xU, yL, ym))
                    stack.append((xL, xU, ym, yU))
        total_tiles += tiles
        out[str(d)] = {
            "hessian_box_halfwidth": f"{h_frac.numerator}/{h_frac.denominator}",
            "hessian_sub_boxes": sub_boxes,
            "hessian_max_Exx_ub": fmt_dec(w_exx, 6),
            "hessian_min_det_lb": fmt_dec(w_det, 6),
            "corner_delta": f"{delta_f.numerator}/{delta_f.denominator}",
            "corner_term2_ub": fmt_dec(t2_ub, 6),
            "corner_slope_lb": fmt_dec(sl_lb, 6),
            "quadtree_tiles": tiles,
            "quadtree_max_ub": fmt_dec(max_ub, 8),
        }
    return {
        "status": "PASS",
        "dimensions_certified": "d=3..8",
        "total_quadtree_tiles": total_tiles,
        "per_dimension": out,
    }


# ==============================================================================
# SUITE 4: Descartes Cubic + 1D Monotone Interval Certification for d = 9..17
# ==============================================================================
def run_suite4() -> dict:
    out = {}
    total_segs = 0
    for d in range(9, 18):
        params = get_fp_params(d)
        Q, b, kappa, lam = params
        alpha = fp_sub(Q, b)
        # Descartes cubic c0 < 0 <=> (d-1)^2 * kappa > b
        assert (d - 1) ** 2 * kappa[0] > b[1]
        # 1D corner wedge on u in [0, 1/(20*d)]
        delta_f = Fraction(1, 20 * d)
        delta_iv = fp_from_frac(delta_f)
        omd = fp_sub((S, S), delta_iv)
        c_cor = fp_add(alpha, fp_mul(b, fp_add(fp_mul(lam, omd), kappa)))
        slope_lb = fp_div_pos((c_cor[0], c_cor[0]), fp_add((S, S), fp_mul((c_cor[0], c_cor[0]), delta_iv)))[0]
        log_ub_c = fp_add(
            fp_mul(b, fp_sub(fp_ln_iv(fp_add((S, S), kappa)), fp_ln_iv(kappa))),
            fp_sub(fp_mul(fp_sub(Q, (S, S)), fp_ln_iv(delta_iv)), fp_mul(Q, fp_ln_iv(omd))),
        )[1]
        t2_cor_ub = (fp_exp_scalar(log_ub_c)[1] + 1) >> 1
        assert t2_cor_ub < slope_lb

        def T2_ub_1d(u_f: Fraction) -> int:
            u_iv = fp_from_frac(u_f)
            omu = fp_sub((S, S), u_iv)
            r_iv = fp_div_pos(omu, u_iv)
            lg = fp_sub(
                fp_sub(fp_mul(b, fp_ln_iv(fp_add((S, S), kappa))), fp_mul(alpha, fp_ln_iv(r_iv))),
                fp_mul(b, fp_ln_iv(fp_add((S, S), fp_mul(kappa, r_iv)))),
            )
            return (fp_exp_scalar(lg[1])[1] + 1) >> 1

        stack1 = [(delta_f, Fraction(1, d))]
        segs = 0
        max_ub = 0
        while stack1:
            uL, uU = stack1.pop()
            uL_iv = fp_from_frac(uL)
            omuL = fp_sub((S, S), uL_iv)
            ub = T_iv_box(uL_iv, omuL, params)[1] + T2_ub_1d(uU)
            if ub < S:
                segs += 1
                if ub > max_ub:
                    max_ub = ub
            else:
                um = (uL + uU) / 2
                stack1.append((uL, um))
                stack1.append((um, uU))
        total_segs += segs
        out[str(d)] = {
            "segments": segs,
            "max_ub": fmt_dec(max_ub, 8),
            "corner_t2_ub": fmt_dec(t2_cor_ub, 6),
            "corner_slope_lb": fmt_dec(slope_lb, 6),
        }
    return {
        "status": "PASS",
        "dimensions_certified": "d=9..17",
        "total_1d_segments": total_segs,
        "per_dimension": out,
    }


# ==============================================================================
# SUITE 5: Descartes Cubic + Single-Point Closure for d = 18..29
# ==============================================================================
def run_suite5() -> dict:
    out = {}
    for d in range(18, 30):
        params = get_fp_params(d)
        Q, b, kappa, lam = params
        alpha = fp_sub(Q, b)
        assert (d - 1) ** 2 * kappa[0] > b[1]
        oml = fp_sub((S, S), lam)
        mono = fp_sub(fp_mul(fp_sub(Q, (S, S)), oml), fp_sub((S, S), alpha))
        assert mono[0] > 0
        c_d = fp_div_pos(
            fp_add(alpha, fp_mul(b, fp_add(fp_mul(lam, fp_from_frac(Fraction(d - 1, d))), kappa))),
            (d * S, d * S),
        )
        lb_alg = fp_div_pos(c_d, fp_add((S, S), c_d))[0]
        two_m_lam = fp_sub((2 * S, 2 * S), lam)
        lg_ub = fp_sub(fp_mul(b, fp_ln_iv(fp_div_pos(fp_add((S, S), kappa), two_m_lam))), fp_mul(alpha, LN[d - 1]))[1]
        ub_slope = (fp_exp_scalar(lg_ub)[1] + 1) >> 1
        assert ub_slope < lb_alg
        out[str(d)] = {
            "mono_margin_lb": fmt_dec(mono[0], 6),
            "ub_slope": fmt_dec(ub_slope, 6),
            "lb_alg": fmt_dec(lb_alg, 6),
        }
    return {
        "status": "PASS",
        "dimensions_certified": "d=18..29",
        "count": len(out),
        "per_dimension": out,
    }


# ==============================================================================
# SUITE 6: Elementary Analytic Tail Closure for ALL d >= 30
# ==============================================================================
def run_suite6() -> dict:
    # 1. d >= 7 Descartes threshold: 11/2 > 5*ln(2) + ln(7) AND exact integer 27^11 > 224^2 * 10^11
    assert 27 ** 11 > (224 ** 2) * (10 ** 11)
    assert fp_from_frac(Fraction(11, 2))[0] > 5 * LN[2][1] + LN[7][1]

    # 2. d >= 24 Monotonicity threshold: 24*ln(2) > ln(24)^2 + (1+ln 2)*ln(24) + (3/2)*ln(2)
    L24 = LN[24]
    lhs24 = 24 * LN[2][0]
    rhs24 = fp_add(
        fp_mul(L24, L24),
        fp_add(fp_mul(fp_add((S, S), LN[2]), L24), fp_mul(fp_from_frac(Fraction(3, 2)), LN[2])),
    )[1]
    assert lhs24 > rhs24
    # Derivative check at d = 24: 24*ln(2) > 2*ln(24) + 1 + ln(2)
    assert 24 * LN[2][0] > 2 * L24[1] + S + LN[2][1]

    # 3. d >= 30 Exponential Tail Threshold: E(30) > ln(2)/ln(30) + ln(K_rhs * ln(30))
    L30 = LN[30]
    L29 = LN[29]
    C_den = fp_add((S, S), fp_div_pos((S, S), L29))
    C_sq = fp_from_frac(Fraction(28 ** 2, 29 ** 2))
    C_fac = fp_div_pos(C_sq, C_den)
    K_c = fp_mul(fp_mul(fp_from_frac(Fraction(29, 30)), LN[2]), fp_div_pos(fp_sub(L30, (S, S)), L30))
    K_rhs = fp_div_pos(fp_add((S, S), fp_div_pos(K_c, L30)), (4 * K_c[0], 4 * K_c[1]))
    E30 = fp_div_pos(fp_mul(fp_mul(C_fac, LN[2]), fp_sub(fp_from_frac(Fraction(57, 2)), L30)), fp_mul(L30, L30))
    RHS30 = fp_add(fp_div_pos(LN[2], L30), fp_ln_iv(fp_mul(K_rhs, L30)))
    assert E30[0] > RHS30[1]

    # 4. Derivative positivity for ALL d >= 30:
    #    psi4(30) = C_fac * ln(2) * 30 * (ln(30) - 2) - ln(30)^2 > 0
    #    psi4'(30) = C_fac * ln(2) * (ln(30) - 1) - 2*ln(30)/30 > 0
    psi4_lhs = fp_mul(fp_mul(C_fac, LN[2]), fp_mul((30 * S, 30 * S), fp_sub(L30, (2 * S, 2 * S))))[0]
    psi4_rhs = fp_mul(L30, L30)[1]
    assert psi4_lhs > psi4_rhs
    psi4p_lhs = fp_mul(fp_mul(C_fac, LN[2]), fp_sub(L30, (S, S)))[0]
    psi4p_rhs = fp_div_pos((2 * L30[1], 2 * L30[1]), (30 * S, 30 * S))[1]
    assert psi4p_lhs > psi4p_rhs

    return {
        "status": "PASS",
        "d7_descartes_int_cert": "27^11 > 224^2 * 10^11",
        "d24_mono_lhs_lb": fmt_dec(lhs24, 6),
        "d24_mono_rhs_ub": fmt_dec(rhs24, 6),
        "d30_E30_lb": fmt_dec(E30[0], 6),
        "d30_RHS30_ub": fmt_dec(RHS30[1], 6),
        "d30_psi4_lhs_lb": fmt_dec(psi4_lhs, 6),
        "d30_psi4_rhs_ub": fmt_dec(psi4_rhs, 6),
        "d30_psi4p_lhs_lb": fmt_dec(psi4p_lhs, 6),
        "d30_psi4p_rhs_ub": fmt_dec(psi4p_rhs, 6),
    }


def main() -> int:
    payload = {
        "module": "M-B27",
        "version": "1.0.0",
        "date": "2026-12-26",
        "theorem": "All-d Sharp Triangular Hyperfield Inclusion P L_d^{2d,ma} <= Union_M Gr_M^{str}(T_{1+(d-1)log_d 2}) for all d >= 2 (Exact Rational Climax d=4: T_{5/2})",
        "arithmetic": "ZERO_FLOAT_PURE_INT_AND_FRACTION_52BIT_FIXED_POINT",
        "suites": {
            "suite1_degenerate_drop_and_brackets": run_suite1(),
            "suite2_d4_strict_interior_supremum_family": run_suite2(),
            "suite3_d3_to_d8_2d_monotone_quadtree": run_suite3(),
            "suite4_d9_to_d17_descartes_1d": run_suite4(),
            "suite5_d18_to_d29_single_point": run_suite5(),
            "suite6_all_d_ge_30_analytic_tail": run_suite6(),
        },
    }
    canon_bytes = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canon_bytes).hexdigest()
    result = {
        "canonical_payload_sha256": digest,
        "payload": payload,
    }
    out_path = os.environ.get("MB27_SSOT_OUT")
    if out_path:
        with open(out_path, "w", encoding="utf-8") as fh:
            json.dump(result, fh, indent=2, sort_keys=True)
            fh.write("\n")
    print(f"MB27_ZERO_FLOAT_VERIFIER: ALL 6/6 SUITES PASS | canonical_payload_sha256={digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
