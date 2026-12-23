#!/usr/bin/env python3
"""
M-B35 V1 Independent Dual-Engine Replay & Audit Harness
=======================================================
Audits both:
  1. Standalone Pure-Python-3 Zero-Float Exact Verifier (twice, 0-Diff check)
  2. Zero-Import Pure-Init Lean 4.37.1 Formal Kernel (10/10 theorems, 0 warnings,
     0 Mathlib, 0 sorryAx, 0 Lean.ofReduceBool)
Outputs:
  - dual_engine_audit_mb35_v1_20261222.json
  - MB35_Dual_Engine_Replay_Report_v1_20261222.md
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
PY_FILE = os.path.join(BASE_DIR, "verify_mb35_lorentzian_sc_curvature_fisher_v1_20261222.py")
SSOT_FILE = os.path.join(BASE_DIR, "verify_mb35_lorentzian_sc_curvature_fisher_v1_ssot_20261222.json")
LEAN_FILE = os.path.join(BASE_DIR, "MB35_Lorentzian_SC_Curvature_Fisher_Kernel_V1.lean")
AUDIT_JSON = os.path.join(BASE_DIR, "dual_engine_audit_mb35_v1_20261222.json")
REPORT_MD = os.path.join(BASE_DIR, "MB35_Dual_Engine_Replay_Report_v1_20261222.md")

EXPECTED_THEOREMS = [
    "MB35.thm1_cayley_sc_master_identity",
    "MB35.thm2_cubic_violation_and_extremal_sos",
    "MB35.thm3_cubic_real_rooted_2sc_sufficiency",
    "MB35.thm4_deg_d_shift_invariance_identity",
    "MB35.thm5_universal_deg_d_2sc_sos",
    "MB35.thm6_universal_deg_d_strict_violation",
    "MB35.thm7_bl1_p3_d3_blowup_bounds",
    "MB35.thm8_harmonic_curvature_and_pinching_sos",
    "MB35.thm9_curvature_contrast_fc_and_hd",
    "MB35.thm10_monge_ampere_fisher_primal_dual",
]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def find_lean():
    for cand in ["/home/antigravity/.elan/bin/lean", shutil.which("lean")]:
        if cand and os.path.isfile(cand):
            return cand
    raise RuntimeError("lean binary not found")


def main():
    # 1. Python 3 zero-float verifier: run twice into temp files and assert 0-Diff with SSOT
    with tempfile.TemporaryDirectory() as td:
        out1 = os.path.join(td, "run1.json")
        out2 = os.path.join(td, "run2.json")
        r1 = subprocess.run([sys.executable, "-W", "error", PY_FILE, out1], capture_output=True, text=True)
        r2 = subprocess.run([sys.executable, "-W", "error", PY_FILE, out2], capture_output=True, text=True)
        assert r1.returncode == 0 and r2.returncode == 0, (r1.stderr, r2.stderr)
        with open(out1, "rb") as f:
            b1 = f.read()
        with open(out2, "rb") as f:
            b2 = f.read()
        with open(SSOT_FILE, "rb") as f:
            bssot = f.read()
        assert b1 == b2 == bssot, "0-Diff determinism check failed"
        ssot_data = json.loads(bssot.decode("ascii"))
        payload_sha = ssot_data["canonical_payload_sha256"]
        assert ssot_data["all_suites_passed"] is True
        assert ssot_data["suites_passed_count"] == 4

    # 2. Lean 4.37.1 pure-Init audit
    lean_bin = find_lean()
    lean_ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True).stdout.strip()
    with open(LEAN_FILE, "r", encoding="utf-8") as f:
        lean_src = f.read()
    # Zero imports check
    import_lines = [ln for ln in lean_src.splitlines() if ln.strip().startswith("import ")]
    assert len(import_lines) == 0, f"Unexpected imports: {import_lines}"
    rl = subprocess.run([lean_bin, LEAN_FILE], capture_output=True, text=True)
    assert rl.returncode == 0, (rl.stdout, rl.stderr)
    assert rl.stderr.strip() == "", f"Lean stderr non-empty: {rl.stderr}"
    out_lines = [ln.strip() for ln in rl.stdout.splitlines() if ln.strip()]
    assert "warning:" not in rl.stdout.lower(), f"Lean warning detected: {rl.stdout}"
    assert "sorryAx" not in rl.stdout, f"sorryAx detected: {rl.stdout}"
    assert "Lean.ofReduceBool" not in rl.stdout, f"ofReduceBool detected: {rl.stdout}"
    axiom_map = {}
    for thm in EXPECTED_THEOREMS:
        matches = [ln for ln in out_lines if ln.startswith(f"'{thm}' depends on axioms:")]
        assert len(matches) == 1, f"Missing axiom line for {thm}"
        axiom_map[thm] = matches[0]
    assert len(axiom_map) == len(EXPECTED_THEOREMS) == 10

    audit = {
        "module": "M-B35_V1_Lorentzian_SC_Curvature_Fisher_Bridge",
        "date": "2026-12-22",
        "standard": "QNS Standard B Dual-Engine Audit",
        "overall_status": "PASS",
        "python_engine": {
            "python_version": sys.version.split()[0],
            "verifier_file": os.path.basename(PY_FILE),
            "verifier_sha256": sha256_file(PY_FILE),
            "ssot_file": os.path.basename(SSOT_FILE),
            "ssot_sha256": sha256_file(SSOT_FILE),
            "canonical_payload_sha256": payload_sha,
            "suites_passed": "4/4",
            "zero_diff_determinism": True,
            "zero_float_pure_stdlib": True,
            "zero_warnings": True,
        },
        "lean_engine": {
            "lean_version": lean_ver,
            "kernel_file": os.path.basename(LEAN_FILE),
            "kernel_sha256": sha256_file(LEAN_FILE),
            "imports_count": 0,
            "theorems_verified": "10/10",
            "zero_warnings": True,
            "zero_sorryAx": True,
            "zero_ofReduceBool": True,
            "axioms_audit": axiom_map,
        },
    }
    with open(AUDIT_JSON, "w", encoding="ascii") as f:
        f.write(json.dumps(audit, indent=2, sort_keys=True, ensure_ascii=True) + "\n")

    md = [
        "# M-B35 V1 Dual-Engine Replay & Audit Report",
        "",
        "- **Paper**: *Exact Converse to Güler's Self-Concordance Theorem, Sectional Curvature Rigidity of Cubic Hessian Manifolds, and the Monge–Ampère–Fisher Bridge on Lorentzian Cones*",
        "- **Author**: Nanjie Ma (ORCID `0009-0002-4415-1209`)",
        "- **Date**: `2026-12-22`",
        "- **Overall Status**: **PASS (QNS Standard B)**",
        "",
        "## 1. Engine A — Standalone Pure-Python-3 Zero-Float Exact Verifier",
        f"- **Verifier**: `{os.path.basename(PY_FILE)}` (`SHA-256: {audit['python_engine']['verifier_sha256']}`)",
        f"- **SSOT JSON**: `{os.path.basename(SSOT_FILE)}` (`SHA-256: {audit['python_engine']['ssot_sha256']}`)",
        f"- **Canonical Payload SHA-256**: `{payload_sha}`",
        "- **Suites Passed**: `4/4` (`0-Diff` dual-run bit-identical, `-W error` zero warnings, zero floating-point arithmetic).",
        "",
        "## 2. Engine B — Zero-Import Pure-`Init` Lean 4.37.1 Formal Kernel",
        f"- **Lean Version**: `{lean_ver}`",
        f"- **Kernel**: `{os.path.basename(LEAN_FILE)}` (`SHA-256: {audit['lean_engine']['kernel_sha256']}`)",
        "- **Imports**: `0` (pure `Init`, `0` Mathlib)",
        "- **Theorems Audited**: `10/10` (`EXIT 0`, `0` warnings, `0` `sorryAx`, `0` `Lean.ofReduceBool`)",
        "",
        "### Public Theorems & Axiom Footprints",
    ]
    for thm in EXPECTED_THEOREMS:
        md.append(f"- `{axiom_map[thm]}`")
    md.append("")
    with open(REPORT_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(md))

    print("M-B35 V1 DUAL-ENGINE AUDIT: PASS (Python 4/4 0-Diff + Lean 10/10 EXIT 0)")
    print(f"canonical_payload_sha256 = {payload_sha}")
    print(f"audit_json = {AUDIT_JSON}")
    print(f"report_md  = {REPORT_MD}")


if __name__ == "__main__":
    main()
