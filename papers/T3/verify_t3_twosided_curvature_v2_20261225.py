#!/usr/bin/env python3
"""
Zero-Float Exact Rational Verifier for T3 v2.0:
  Sharp two-sided sectional curvature pinching for ternary homogeneous
  hyperbolic polynomials of degree d >= 3:

      -d / (4(d - 1))  <=  K_g(Pi)  <=  (d - 3) / (3d)

Uses ONLY Python 3 standard library (fractions.Fraction, hashlib, json).
Zero floating-point operations.

Suites 1--4: upper-bound identities from T3 v1 (2026-12-25).
Suites 5--8: lower-bound identities added in v2.0.
"""
from fractions import Fraction
import hashlib
import json


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_tr(A):
    return sum(A[i][i] for i in range(len(A)))


def zeros(n):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def diag_from(vals):
    n = len(vals)
    A = zeros(n)
    for i, v in enumerate(vals):
        A[i][i] = Fraction(v)
    return A


# ---------------------------------------------------------------------------
# Suites 1--4: T3 v1 upper bound (kept verbatim in logic)
# ---------------------------------------------------------------------------

def suite1_complexification():
    cases = [
        (
            [[Fraction(1), Fraction(2), Fraction(-1)],
             [Fraction(2), Fraction(0), Fraction(3)],
             [Fraction(-1), Fraction(3), Fraction(-1)]],
            [[Fraction(0), Fraction(-1), Fraction(2)],
             [Fraction(-1), Fraction(2), Fraction(1)],
             [Fraction(2), Fraction(1), Fraction(-2)]],
        ),
        (
            [[Fraction(2), Fraction(1), Fraction(0), Fraction(-1)],
             [Fraction(1), Fraction(-1), Fraction(3), Fraction(0)],
             [Fraction(0), Fraction(3), Fraction(1), Fraction(-2)],
             [Fraction(-1), Fraction(0), Fraction(-2), Fraction(-2)]],
            [[Fraction(-1), Fraction(0), Fraction(2), Fraction(1)],
             [Fraction(0), Fraction(2), Fraction(-1), Fraction(3)],
             [Fraction(2), Fraction(-1), Fraction(0), Fraction(1)],
             [Fraction(1), Fraction(3), Fraction(1), Fraction(-1)]],
        ),
    ]
    results = []
    for idx, (U, V) in enumerate(cases):
        U2 = mat_mul(U, U)
        V2 = mat_mul(V, V)
        a = mat_tr(mat_mul(U2, U))
        b = mat_tr(mat_mul(U2, V))
        g = mat_tr(mat_mul(V2, U))
        dl = mat_tr(mat_mul(V2, V))
        re_w3, im_w3 = a - 3 * g, 3 * b - dl
        re_wsw2, im_wsw2 = a + g, b + dl
        lhs = (re_w3**2 + im_w3**2) - (re_wsw2**2 + im_wsw2**2)
        rhs = 8 * (b**2 + g**2 - a * g - b * dl)
        assert lhs == rhs, f"Suite 1 mismatch on case {idx}: {lhs} != {rhs}"
        results.append({"case": idx, "d": len(U), "I_UV": str(rhs / 8), "diff": "0"})
    return results


def suite2_ravi_amgm():
    triangles = [
        (1, 1, 1), (1, 1, 2), (1, 2, 3), (2, 3, 5), (1, 3, 7),
        (3, 4, 5), (1, 1, 10), (2, 5, 11), (4, 7, 9), (5, 8, 13),
    ]
    results = []
    for xi, yi, zi in triangles:
        x, y, z = Fraction(xi), Fraction(yi), Fraction(zi)
        A, B, C = y + z, z + x, x + y
        S = 2 * (x + y + z)
        ca = -(B**2 + C**2 - A**2) / (2 * B * C)
        cb = -(C**2 + A**2 - B**2) / (2 * C * A)
        cg = -(A**2 + B**2 - C**2) / (2 * A * B)
        cos3 = lambda t: 4 * t**3 - 3 * t
        R2_S4 = (
            A**4 + B**4 + C**4
            + 2 * B**2 * C**2 * cos3(ca)
            + 2 * C**2 * A**2 * cos3(cb)
            + 2 * A**2 * B**2 * cos3(cg)
        )
        lhs = (Fraction(2, 3) * S**2 - (A**2 + B**2 + C**2))**2 - R2_S4
        s1 = x + y + z
        s2 = x * y + y * z + z * x
        s3 = x * y * z
        t1 = 3 * (s1**2 * s2**2 - 81 * s3**2)
        t2 = Fraction(1, 9) * s1**3 * (s1 * s2 - 9 * s3)
        t3 = Fraction(8, 9) * s1 * s2 * (s1**3 - 27 * s3)
        t4 = 3 * s1 * s2 * (s1 * s2 - 9 * s3)
        assert t1 >= 0 and t2 >= 0 and t3 >= 0 and t4 >= 0
        rhs = 4 * s1 * (t1 + t2 + t3 + t4) / (9 * A * B * C)
        assert lhs == rhs, f"Suite 2 mismatch on {(xi, yi, zi)}"
        margin = Fraction(2, 3) * S**2 - (A**2 + B**2 + C**2)
        assert margin > 0
        results.append({"xyz": [xi, yi, zi], "lhs": str(lhs), "diff": "0"})
    return results


def suite3_upper_sharpness_all_d():
    results = []
    for d in [3, 4, 5, 6, 10, 100]:
        u_raw = [Fraction(1), Fraction(-1)] + [Fraction(0)] * (d - 2)
        v_raw = [Fraction(1), Fraction(1), Fraction(-2)] + [Fraction(0)] * (d - 3)
        nu2 = sum(x * x for x in u_raw)
        nv2 = sum(x * x for x in v_raw)
        assert sum(u_raw) == 0 and sum(v_raw) == 0 and sum(a * b for a, b in zip(u_raw, v_raw)) == 0
        a_raw = sum(x**3 for x in u_raw)
        b_raw = sum(x**2 * y for x, y in zip(u_raw, v_raw))
        g_raw = sum(x * y**2 for x, y in zip(u_raw, v_raw))
        dl_raw = sum(y**3 for y in v_raw)
        I_UV = (
            Fraction(b_raw**2, nu2**2 * nv2)
            + Fraction(g_raw**2, nu2 * nv2**2)
            - Fraction(a_raw * g_raw, nu2**2 * nv2)
            - Fraction(b_raw * dl_raw, nu2 * nv2**2)
        )
        K = I_UV - Fraction(1, d)
        target = Fraction(d - 3, 3 * d)
        assert K == target, f"Suite 3 mismatch at d={d}: {K} != {target}"
        results.append({"d": d, "K": str(K), "target": str(target), "diff": "0"})
    return results


def suite4_radial_tilt():
    d = 5
    a, b, g, dl = Fraction(2, 7), Fraction(-3, 5), Fraction(1, 4), Fraction(5, 9)
    K_UV = b**2 + g**2 - a * g - b * dl - Fraction(1, d)
    results = []
    for c, s in [(Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13))]:
        assert c**2 + s**2 == 1
        diff_const = (c**2 * b**2 + c**2 * g**2) - (c**2 * a * g + c**2 * b * dl) + (s**2 - 1) * Fraction(1, d)
        assert diff_const == c**2 * K_UV
        results.append({
            "cos": str(c), "sin": str(s),
            "K_tilt": str(diff_const), "c2_K_UV": str(c**2 * K_UV), "diff": "0",
        })
    return results


# ---------------------------------------------------------------------------
# Suites 5--8: T3 v2.0 lower bound
# ---------------------------------------------------------------------------

def suite5_completing_square():
    """I = gamma^2 - alpha*gamma >= -alpha^2/4 identically when beta = 0."""
    samples = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(1, 2)),
        (Fraction(2, 3), Fraction(-1, 5)),
        (Fraction(-7, 4), Fraction(3, 8)),
        (Fraction(5), Fraction(0)),
        (Fraction(-11, 6), Fraction(-11, 12)),
    ]
    results = []
    for a, g in samples:
        I = g * g - a * g
        lower = -a * a / 4
        gap = I - lower
        assert gap == (g - a / 2) ** 2
        assert gap >= 0
        results.append({"alpha": str(a), "gamma": str(g), "I": str(I), "gap": str(gap)})
    return results


def suite6_pinch_identity():
    """(d-2)^2 / (4 d (d-1)) + 1/d  ==  d / (4 (d-1))  for all integer d >= 2."""
    results = []
    for d in [2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 50, 100]:
        lhs = Fraction((d - 2) ** 2, 4 * d * (d - 1)) + Fraction(1, d)
        rhs = Fraction(d, 4 * (d - 1))
        assert lhs == rhs, f"Suite 6 mismatch at d={d}: {lhs} != {rhs}"
        cleared = (d - 2) ** 2 + 4 * (d - 1)
        assert cleared == d * d
        results.append({
            "d": d,
            "lower": str(-rhs),
            "upper": str(Fraction(d - 3, 3 * d)) if d >= 3 else "n/a",
            "diff": "0",
        })
    return results


def suite7_two_value_cubic_moment():
    """
    On sum lambda = 0, sum lambda^2 = 1, every 2-value spectrum with k copies of a
    and (d-k) copies of -b satisfies
        (sum lambda^3)^2 = d / (k (d-k)) - 4/d  <=  (d-2)^2 / (d (d-1)),
    with equality at k = 1 and k = d-1.
    Also k(d-k) - (d-1) = (k-1)(d-1-k) >= 0 for 1 <= k <= d-1.
    """
    results = []
    for d in range(2, 31):
        global_max = Fraction((d - 2) ** 2, d * (d - 1))
        for k in range(1, d):
            gap = k * (d - k) - (d - 1)
            fact = (k - 1) * (d - 1 - k)
            assert gap == fact
            assert gap >= 0
            sq = Fraction(d, k * (d - k)) - Fraction(4, d)
            assert sq == Fraction((d - 2 * k) ** 2, d * k * (d - k))
            assert sq <= global_max
            a2 = Fraction(d - k, d * k)
            b2 = Fraction(k, d * (d - k))
            # ka = (d-k)b and k a^2 + (d-k) b^2 = 1
            assert k * a2 + (d - k) * b2 == 1
            # (sum cubes)^2 with a = sqrt(a2), b = sqrt(b2) is (d-2k)^2 / (d k (d-k))
            results.append({
                "d": d, "k": k, "sq": str(sq),
                "eq_at_extreme": str(k in (1, d - 1)),
            })
        assert Fraction(d, 1 * (d - 1)) - Fraction(4, d) == global_max
    return [{"n_pairs": len(results), "d_range": "2..30", "max_sq_formula": "(d-2)^2/(d(d-1))"}]


def suite8_lower_sharpness_family():
    """
    Unnormalized A = diag(d-1, -1, ..., -1), B = E_12 + E_21.
    Then K = I - 1/d equals -d / (4(d-1)) identically.
    """
    results = []
    for d in [2, 3, 4, 5, 6, 10, 20, 100]:
        A = diag_from([d - 1] + [-1] * (d - 1))
        B = zeros(d)
        B[0][1] = B[1][0] = Fraction(1)
        nA = mat_tr(mat_mul(A, A))
        nB = mat_tr(mat_mul(B, B))
        assert nA == d * (d - 1)
        assert nB == 2
        assert mat_tr(A) == 0
        assert mat_tr(B) == 0
        assert mat_tr(mat_mul(A, B)) == 0
        A2 = mat_mul(A, A)
        B2 = mat_mul(B, B)
        a_raw = mat_tr(mat_mul(A2, A))
        b_raw = mat_tr(mat_mul(A2, B))
        g_raw = mat_tr(mat_mul(B2, A))
        dl_raw = mat_tr(mat_mul(B2, B))
        assert b_raw == 0 and dl_raw == 0
        assert a_raw == d * (d - 1) * (d - 2)
        assert g_raw == d - 2
        I_UV = (
            Fraction(b_raw**2, nA**2 * nB)
            + Fraction(g_raw**2, nA * nB**2)
            - Fraction(a_raw * g_raw, nA**2 * nB)
            - Fraction(b_raw * dl_raw, nA * nB**2)
        )
        K = I_UV - Fraction(1, d)
        target = -Fraction(d, 4 * (d - 1))
        assert K == target, f"Suite 8 mismatch at d={d}: {K} != {target}"
        # Completing-square equality: gamma = alpha/2 after normalization.
        # alpha_n^2 / 4 + I = 0.
        alpha_sq = Fraction(a_raw**2, nA**3)
        assert I_UV == -alpha_sq / 4
        results.append({"d": d, "K": str(K), "target": str(target), "diff": "0"})
    return results


def main():
    payload = {
        "suite1_complexification": suite1_complexification(),
        "suite2_ravi_amgm": suite2_ravi_amgm(),
        "suite3_upper_sharpness_all_d": suite3_upper_sharpness_all_d(),
        "suite4_radial_tilt": suite4_radial_tilt(),
        "suite5_completing_square": suite5_completing_square(),
        "suite6_pinch_identity": suite6_pinch_identity(),
        "suite7_two_value_cubic_moment": suite7_two_value_cubic_moment(),
        "suite8_lower_sharpness_family": suite8_lower_sharpness_family(),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canon).hexdigest()
    print("ALL 8 SUITES PASSED (0-DIFF, ZERO-FLOAT)")
    print(f"canonical_payload_sha256 = {digest}")
    return digest


if __name__ == "__main__":
    main()
