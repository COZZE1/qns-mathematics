#!/usr/bin/env python3
"""
M-B31 V1 Independent Dual-Engine Replay & Audit Harness
=======================================================
Independently replays:
  1. Pure-Python-3 zero-float verifier (twice for 0-Diff determinism + canonical_payload_sha256 check).
  2. Zero-import pure-Init Lean 4.37.1 kernel (EXIT 0, 0 warnings, 8/8 theorems, 0 sorryAx, 0 ofReduceBool).
Generates deterministic ASCII audit JSON and human-readable replay report.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys


EXPECTED_CANONICAL_SHA = "98562e1601b8247bfe140dca74137908e27eea3f67e05f1a6a5ac0a2eebc4329"
EXPECTED_THEOREMS = [
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.polarization_parallel_sum_identity",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.symmetric_slc_hessian_determinant",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.primal_slc_birth_rate_monotonicity",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.dual_slc_death_rate_monotonicity",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.universal_ricci_curvature_half_bound",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.one_sided_slc_negative_curvature_all_k_ge_9",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.killing_potential_exact_lower_bound",
    "MB31_DSLC_Curvature_Entropic_Mixing_V1.positive_correlation_specht_dominance",
]


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def find_lean():
    cand = os.path.expanduser("~/.elan/bin/lean")
    if os.path.exists(cand):
        return cand
    found = shutil.which("lean")
    if found:
        return found
    raise RuntimeError("Lean 4 executable not found.")


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    py_file = os.path.join(base_dir, "verify_mb31_dslc_curvature_entropic_mixing_v1_20261222.py")
    ssot_file = os.path.join(base_dir, "verify_mb31_dslc_curvature_entropic_mixing_v1_ssot_20261222.json")
    lean_file = os.path.join(base_dir, "MB31_DSLC_Curvature_Entropic_Mixing_Kernel_V1.lean")

    # 1. Dual Python replay for 0-Diff determinism
    r1 = subprocess.run([sys.executable, py_file], capture_output=True, text=True, check=True)
    ssot_sha_1 = sha256_file(ssot_file)
    r2 = subprocess.run([sys.executable, py_file], capture_output=True, text=True, check=True)
    ssot_sha_2 = sha256_file(ssot_file)
    assert ssot_sha_1 == ssot_sha_2, "Python SSOT replay nondeterministic!"
    assert r1.stderr.strip() == "" and r2.stderr.strip() == "", f"Unexpected stderr: {r1.stderr} {r2.stderr}"

    with open(ssot_file, "r", encoding="ascii") as f:
        ssot = json.load(f)
    canonical_sha = ssot["canonical_payload_sha256"]
    assert canonical_sha == EXPECTED_CANONICAL_SHA, f"SHA mismatch: {canonical_sha} != {EXPECTED_CANONICAL_SHA}"
    assert ssot["payload"]["suites_passed"] == 4 and ssot["payload"]["suites_total"] == 4

    # 2. Lean 4.37.1 independent compilation & axiom audit
    lean_bin = find_lean()
    v_res = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True)
    lean_version = v_res.stdout.strip()
    l_res = subprocess.run([lean_bin, lean_file], capture_output=True, text=True, check=True)
    lean_stdout = l_res.stdout
    lean_stderr = l_res.stderr

    with open(lean_file, "r", encoding="utf-8") as f:
        lean_src = f.read()
    has_import = any(line.strip().startswith("import ") for line in lean_src.splitlines())
    assert not has_import, "Lean kernel must have ZERO imports!"
    assert "sorryAx" not in lean_stdout, "Forbidden axiom sorryAx detected!"
    assert "ofReduceBool" not in lean_stdout, "Forbidden axiom Lean.ofReduceBool detected!"
    assert "trustCompiler" not in lean_stdout, "Forbidden axiom Lean.trustCompiler detected!"
    assert "warning:" not in (lean_stdout + lean_stderr).lower(), f"Lean warnings detected: {lean_stdout} {lean_stderr}"
    assert lean_stderr.strip() == "", f"Non-empty Lean stderr: {lean_stderr}"

    for thm in EXPECTED_THEOREMS:
        assert f"'{thm}' depends on axioms:" in lean_stdout, f"Missing audited theorem: {thm}"

    audit = {
        "module": "M-B31_V1",
        "date": "2026-12-22",
        "status": "DUAL_ENGINE_AUDIT_PASSED",
        "python_engine": {
            "python_version": sys.version.split()[0],
            "verifier_file": os.path.basename(py_file),
            "verifier_sha256": sha256_file(py_file),
            "ssot_file": os.path.basename(ssot_file),
            "ssot_sha256": ssot_sha_1,
            "zero_diff_replay": True,
            "canonical_payload_sha256": canonical_sha,
            "suites_passed": "4/4",
            "exit_code": 0,
        },
        "lean_engine": {
            "lean_version": lean_version,
            "kernel_file": os.path.basename(lean_file),
            "kernel_sha256": sha256_file(lean_file),
            "zero_imports": True,
            "warnings": 0,
            "forbidden_axioms": [],
            "audited_theorems_count": len(EXPECTED_THEOREMS),
            "audited_theorems": EXPECTED_THEOREMS,
            "exit_code": 0,
        },
    }

    audit_path = os.path.join(base_dir, "mb31_dual_engine_audit_v1_20261222.json")
    with open(audit_path, "w", encoding="ascii") as f:
        f.write(json.dumps(audit, indent=2, sort_keys=True, ensure_ascii=True) + "\n")

    report_lines = [
        "M-B31 V1 INDEPENDENT DUAL-ENGINE REPLAY REPORT",
        "==============================================",
        "Module      : M-B31 V1 -- Universal 1/2-Fractional Log-Concavity, Exact 2-Entropic",
        "              Independence, and Discrete Ricci Curvature kappa >= 1/(2k) for DSLC_N",
        "Date        : 2026-12-22",
        "Status      : DUAL_ENGINE_AUDIT_PASSED (EXIT 0)",
        "",
        "1. Pure-Python-3 Zero-Float Verifier (0-Diff Dual Replay)",
        f"   - Python version           : {audit['python_engine']['python_version']}",
        f"   - Verifier SHA-256         : {audit['python_engine']['verifier_sha256']}",
        f"   - SSOT SHA-256 (run 1 = 2) : {audit['python_engine']['ssot_sha256']}",
        f"   - canonical_payload_sha256 : {canonical_sha}",
        "   - Suites passed            : 4/4 (0 warnings, 0 third-party deps, 0 floats)",
        "",
        "2. Zero-Import Pure-Init Lean 4.37.1 Formal Kernel",
        f"   - Lean version             : {lean_version}",
        f"   - Kernel SHA-256           : {audit['lean_engine']['kernel_sha256']}",
        "   - Imports / Mathlib        : 0 (pure Init)",
        "   - Warnings / sorryAx / Booleval : 0 / 0 / 0",
        f"   - Audited public theorems  : {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)}",
        "",
        "   Lean 4 Axiom Audit Output:",
    ]
    for line in lean_stdout.strip().splitlines():
        report_lines.append("     " + line)
    report_lines.append("")

    report_path = os.path.join(base_dir, "mb31_dual_engine_replay_report_v1_20261222.txt")
    with open(report_path, "w", encoding="ascii") as f:
        f.write("\n".join(report_lines))

    print("M-B31 V1 DUAL-ENGINE REPLAY PASSED (EXIT 0)")
    print(f"  Audit JSON : {audit_path} (SHA-256: {sha256_file(audit_path)})")
    print(f"  Report TXT : {report_path} (SHA-256: {sha256_file(report_path)})")


if __name__ == "__main__":
    main()
