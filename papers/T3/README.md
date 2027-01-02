# T3 v2.0 — ternary hyperbolic two-sided curvature pinching

Sharp bound for every ternary homogeneous hyperbolic polynomial of degree \(d \ge 3\):

\[
-\frac{d}{4(d-1)}\le K_g(\Pi)\le\frac{d-3}{3d}.
\]

This is an update of T3 v1 (upper bound only). It does not overwrite T3 v1 or M-B35B. Zenodo DOI: [10.5281/zenodo.25640674](https://doi.org/10.5281/zenodo.25640674) (v2.0.0).

## Run the verifier

```
python -I verify_t3_twosided_curvature_v2_20261225.py
```

Expected: `ALL 8 SUITES PASSED` and SHA-256 `c1a78c3b1d0f28ffcfe63f50af67422c57835d71b879177d9c2b5b8e34c5d481`.

## Files

- `T3_Ternary_Hyperbolic_TwoSided_Curvature_v2_0_20261225.tex` — preprint
- `T3_Ternary_Hyperbolic_TwoSided_Curvature_v2_0_20261225.md` — reading copy
- `verify_t3_twosided_curvature_v2_20261225.py` — zero-float Python 3
- `T3_Ternary_TwoSided_Curvature_Kernel_V1.lean` — pure-Init Lean 4
- `T3_COMPLETENESS_AND_LANE_20261225.md` — what is proved vs still open
- `T3_THEOREM_AUDIT_20261225.md` — independent check: Theorem A complete, \(4\times 4\) any-\(m\) **not** a theorem
- `verify_t3_d4_partial_lemmas.py` — zero-float identities for the proved \(d=4\) pieces (diagonal / nilpotent), not the full matrix-norm bound
