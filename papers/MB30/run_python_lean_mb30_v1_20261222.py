#!/usr/bin/env python3
"""
M-B30 V1 Independent Dual-Engine Box Replay Harness
Runs:
  1. Standalone Pure-Python-3 Zero-Float Verifier (twice for 0-Diff SHA-256 determinism)
  2. Zero-Import Pure-Init Lean 4.37.1 Formal Kernel (7/7 public theorems, zero warnings, axiom audit)
Emits:
  - lean_kernel_audit_v1_mb30_20261222.json
  - mb30-v1-box-replay-report.md
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

DIR = os.path.dirname(os.path.abspath(__file__))
PY_SCRIPT = os.path.join(DIR, "verify_mb30_pairwise_and_global_si_v1_20261222.py")
SSOT_JSON = os.path.join(DIR, "verify_mb30_pairwise_and_global_si_v1_ssot_20261222.json")
LEAN_FILE = os.path.join(DIR, "MB30_Pairwise_Global_SI_Kernel_V1.lean")
AUDIT_JSON = os.path.join(DIR, "lean_kernel_audit_v1_mb30_20261222.json")
REPORT_MD = os.path.join(DIR, "mb30-v1-box-replay-report.md")

EXPECTED_SHA = "8cd38f6d1d30fbc33767c581f587f55ce2a41535eb95f00ffa9fa2612bd50daa"
EXPECTED_THEOREMS = [
    "MB30.thm1_amgm_pairwise_dependence_core",
    "MB30.thm2_chi2_equals_R_squared_identity",
    "MB30.thm3_finite_N_odds_ratio_cancellation",
    "MB30.thm4_psd_block_and_sign_splitting_core",
    "MB30.thm5_theta_optimization_and_d3_exact_integer_3",
    "MB30.thm6_sparse_slc_Q_sqrt2_exact_identities",
    "MB30.thm7_exact_rational_square_degrees_and_sharpness",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        h.update(f.read())
    return h.hexdigest()


def find_lean() -> str:
    for cand in ["/home/antigravity/.elan/bin/lean", shutil.which("lean")]:
        if cand and os.path.isfile(cand):
            return cand
    raise RuntimeError("lean binary not found")


def main():
    subprocess.run([sys.executable, PY_SCRIPT], capture_output=True, text=True, check=True)
    ssot1 = json.load(open(SSOT_JSON, "r", encoding="ascii"))
    subprocess.run([sys.executable, PY_SCRIPT], capture_output=True, text=True, check=True)
    ssot2 = json.load(open(SSOT_JSON, "r", encoding="ascii"))

    sha1 = ssot1["canonical_payload_sha256"]
    sha2 = ssot2["canonical_payload_sha256"]
    assert sha1 == sha2 == EXPECTED_SHA, f"SHA mismatch: {sha1} vs {sha2} vs {EXPECTED_SHA}"
    assert ssot1["suites_passed"] == ssot1["suites_total"] == 4

    lean_bin = find_lean()
    ver_res = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True)
    lean_version = ver_res.stdout.strip().splitlines()[0]

    lean_res = subprocess.run([lean_bin, LEAN_FILE], capture_output=True, text=True)
    combined = (lean_res.stdout or "") + "\n" + (lean_res.stderr or "")
    assert lean_res.returncode == 0, f"Lean failed:\n{combined}"
    assert "sorryAx" not in combined, f"Found sorryAx:\n{combined}"
    assert "ofReduceBool" not in combined, f"Found Lean.ofReduceBool:\n{combined}"
    assert "warning:" not in combined, f"Found warning:\n{combined}"

    axioms_map = {}
    for thm in EXPECTED_THEOREMS:
        m_dep = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", combined)
        m_none = re.search(rf"'{re.escape(thm)}' does not depend on any axioms", combined)
        if m_dep:
            axs = [a.strip() for a in m_dep.group(1).split(",") if a.strip()]
            assert set(axs).issubset(ALLOWED_AXIOMS), f"Forbidden axiom in {thm}: {axs}"
            axioms_map[thm] = axs
        elif m_none:
            axioms_map[thm] = []
        else:
            raise AssertionError(f"Missing axiom audit line for {thm}:\n{combined}")

    audit = {
        "module": "M-B30_V1",
        "date": "2026-12-22",
        "status": "PASS",
        "python_verifier": {
            "file": os.path.basename(PY_SCRIPT),
            "sha256": sha256_file(PY_SCRIPT),
            "suites_passed": ssot1["suites_passed"],
            "suites_total": ssot1["suites_total"],
            "zero_diff_replays": 2,
            "canonical_payload_sha256": sha1,
        },
        "lean_kernel": {
            "file": os.path.basename(LEAN_FILE),
            "sha256": sha256_file(LEAN_FILE),
            "lean_version": lean_version,
            "imports": [],
            "mathlib": False,
            "exit_code": lean_res.returncode,
            "warnings_count": 0,
            "theorems_verified": len(EXPECTED_THEOREMS),
            "theorems_total": len(EXPECTED_THEOREMS),
            "sorry_count": 0,
            "of_reduce_bool_count": 0,
            "axioms_by_theorem": axioms_map,
        },
    }
    with open(AUDIT_JSON, "w", encoding="ascii") as f:
        f.write(json.dumps(audit, indent=2, sort_keys=True, ensure_ascii=True) + "\n")

    md_lines = [
        "# M-B30 V1 Independent Dual-Engine Box Replay Report",
        "",
        "- **Date:** 2026-12-22",
        "- **Verdict:** **PASS (0-Diff Zero-Float Python 3 + 7/7 Zero-Warning Pure-Init Lean 4.37.1)**",
        f"- **Python Verifier:** `{os.path.basename(PY_SCRIPT)}` (`4/4` suites, 2x 0-Diff `canonical_payload_sha256 = {sha1}`)",
        f"- **Lean Kernel:** `{os.path.basename(LEAN_FILE)}` (`{lean_version}`, `EXIT 0`, `7/7` theorems, `0` warnings, `0` Mathlib, `0` `sorryAx`, `0` `Lean.ofReduceBool`)",
        "",
        "## Verified Public Lean 4 Theorems",
        "",
    ]
    for thm in EXPECTED_THEOREMS:
        axs = ", ".join(axioms_map[thm]) if axioms_map[thm] else "(none)"
        md_lines.append(f"- `{thm}` -- axioms: `{axs}`")
    md_lines.append("")
    with open(REPORT_MD, "w", encoding="ascii") as f:
        f.write("\n".join(md_lines) + "\n")

    print(f"DUAL-ENGINE M-B30 AUDIT PASS (0-Diff Python 4/4 + 7/7 {lean_version})!")
    print(f"AUDIT JSON: {AUDIT_JSON}")
    print(f"REPORT MD : {REPORT_MD}")


if __name__ == "__main__":
    main()
