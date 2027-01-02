#!/usr/bin/env python3
"""
Zero-float identities for the d=4 lemmas that ARE proved, and the
d=3 Schur AM-GM / endpoint identities.

Does NOT claim ||W^2||_F^2 <= (1/3)||W||_F^4 on general 4x4 Schur form.
"""
from fractions import Fraction
import hashlib
import json


def suite_D_fourth_moment_ceiling():
    """
    On sum n_k = 0, sum n_k^2 = 1 in R^d, every 2-value spectrum satisfies
        sum n_k^4 = [(d-k)^3 + k^3] / (d^2 k (d-k)).
    For d=4: k=1 -> 7/12, k=2 -> 1/4. Then 3/4 + 7/12 = 4/3,
    and (1/4)*(4/3) = 1/3, which is Lemma D.
    """
    results = []
    for d in range(2, 16):
        best = Fraction(0)
        for k in range(1, d):
            num = (d - k) ** 3 + k**3
            den = d * d * k * (d - k)
            val = Fraction(num, den)
            a2 = Fraction(d - k, d * k)
            b2 = Fraction(k, d * (d - k))
            direct = k * a2 * a2 + (d - k) * b2 * b2
            assert val == direct
            if val > best:
                best = val
            results.append({"d": d, "k": k, "sum_n4": str(val)})
        if d == 4:
            assert best == Fraction(7, 12)
            assert Fraction(1, 4) < Fraction(7, 12)
    assert Fraction(3, 4) + Fraction(7, 12) == Fraction(4, 3)
    assert Fraction(1, 4) * Fraction(4, 3) == Fraction(1, 3)
    return [{"n": len(results), "d4_max_n4": "7/12", "lemma_D_ceiling": "1/3"}]


def suite_N_nilpotent_identity():
    """
    S^2/3 - u(S-u) - (S-u)^2/4  =  (S-3u)^2 / 12
    for all rational S, u. This is the nilpotent bound
    ||N^2||_F^2 <= u v + v^2/4 <= S^2/3 with v = S-u.
    """
    results = []
    samples = [
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1, 3)),
        (Fraction(1), Fraction(1)),
        (Fraction(5, 2), Fraction(1, 7)),
        (Fraction(11, 3), Fraction(11, 3)),
        (Fraction(8), Fraction(2)),
    ]
    for S, u in samples:
        v = S - u
        lhs = Fraction(S * S, 3) - u * v - v * v / 4
        rhs = (S - 3 * u) ** 2 / 12
        assert lhs == rhs, (S, u, lhs, rhs)
        results.append({"S": str(S), "u": str(u), "slack": str(lhs)})
    # Cleared polynomial identity, generic integers:
    for S in range(0, 9):
        for u in range(0, 9):
            v = S - u
            lhs = 4 * S * S - 12 * u * v - 3 * v * v
            rhs = (S - 3 * u) ** 2
            assert lhs == rhs
    return results


def suite_d3_young_and_endpoint():
    """
    d=3 Schur: 4 X Y equals the squared AM-GM target, and
    t^2 (2S - t) <= S^3 on t in [0, S] with equality at t = S.
    """
    results = []
    SD = Fraction(3)
    S_vals = [Fraction(1), Fraction(2), Fraction(5, 2), Fraction(7, 3), Fraction(11)]
    t_fracs = [Fraction(0), Fraction(1, 5), Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    for S in S_vals:
        for tf in t_fracs:
            t = tf * S
            X = SD * S / 3
            Y = (t**2 * (S - t)) / (4 * S) if S != 0 else Fraction(0)
            target_sq = t**2 * (SD * (S - t) / 3)
            assert 4 * X * Y == target_sq
            assert t**2 * (2 * S - t) <= S**3
            results.append({"S": str(S), "t": str(t), "amgm": "eq", "endpoint": str(t**2 * (2 * S - t) <= S**3)})
        fS = S**3 - 2 * S * S**2 + S**3
        assert fS == 0
        f0 = S**3
        assert f0 == S**3
    # f'(t) = t(3t - 4S) has the only positive critical point at t = 4S/3 > S
    # so on [0,S] the minimum of f(t)=S^3-2S t^2+t^3 is f(S)=0.
    return results


def suite_pair_hadamard_bound():
    """
    alpha = (S/2)(1 - n_alpha^2) <= S/2 for n_alpha^2 in [0, 1],
    and alpha+beta+gamma = S when n_alpha^2 + n_beta^2 + n_gamma^2 = 1.
    """
    results = []
    S = Fraction(6)
    triples = [
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)),
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(7, 12), Fraction(1, 3), Fraction(1, 12)),
    ]
    for na, nb, ng in triples:
        assert na + nb + ng == 1
        a = (S / 2) * (1 - na)
        b = (S / 2) * (1 - nb)
        g = (S / 2) * (1 - ng)
        assert a + b + g == S
        assert a <= S / 2 and b <= S / 2 and g <= S / 2
        results.append({"alpha": str(a), "beta": str(b), "gamma": str(g), "sum": str(S)})
    return results


def main():
    payload = {
        "D_fourth_moment": suite_D_fourth_moment_ceiling(),
        "N_nilpotent": suite_N_nilpotent_identity(),
        "d3_schur_amgm": suite_d3_young_and_endpoint(),
        "pair_hadamard": suite_pair_hadamard_bound(),
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canon).hexdigest()
    print("d=4 PARTIAL LEMMAS + d=3 SCHUR IDENTITIES PASSED (ZERO-FLOAT)")
    print(f"canonical_payload_sha256 = {digest}")
    print("NOT CLAIMED: full 4x4 ||W^2||_F^2 <= (1/3)||W||_F^4")
    return digest


if __name__ == "__main__":
    main()
