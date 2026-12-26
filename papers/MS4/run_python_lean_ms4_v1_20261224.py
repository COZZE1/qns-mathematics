#!/usr/bin/env python3
"""Local Python + Lean 4.37.1 Audit Runner for Grand Synthesis Monograph M-S4 V1 (2026-12-24)."""
from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = Path(r"C:\Users\Administrator\.elan\bin\lean.exe")
if not LEAN.is_file():
    for cand in ["/home/antigravity/.elan/bin/lean", shutil.which("lean")]:
        if cand and Path(cand).is_file():
            LEAN = Path(cand)
            break
PYTHON = sys.executable

EXPECTED_PY_SHA = "c60619129a40d5685da132c18f6689bd43955c69f4a1f0e34194ac2b1eeb9313"
PY_SCRIPT = "verify_ms4_phase3_hopf_quantum_group_stam_synthesis_v1_20261224.py"
PY_LOCAL_SSOT = "verify_ms4_phase3_hopf_quantum_group_stam_synthesis_v1_ssot_20261224_THIS_MACHINE.json"
LEAN_KERNEL = "MS4_Phase3_Hopf_Quantum_Group_Stam_Synthesis_Kernel_V1.lean"
LEAN_OUT = "lean_kernel_audit_v1_ms4_20261224_THIS_MACHINE.json"
LEAN_SCHEMA = "lean_kernel_audit_v1_ms4_this_machine_v1"
LEAN_NOTE = "Grand Synthesis Monograph M-S4 kernel V1 (8 public theorems, 0 warnings, 0 imports, 0 Mathlib; 60th pure-Init kernel / 463 theorems)."


def sha(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run_python() -> int:
    script = HERE / PY_SCRIPT
    if not script.is_file():
        print("MISSING_SCRIPT", PY_SCRIPT)
        return 1
    out = HERE / PY_LOCAL_SSOT
    t0 = time.perf_counter()
    proc = subprocess.run(
        [PYTHON, "-I", str(script), "--out", str(out)],
        cwd=str(HERE), capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    elapsed = round(time.perf_counter() - t0, 6)
    obj = json.loads(out.read_text(encoding="utf-8")) if out.is_file() else {}
    local_p = obj.get("canonical_payload_sha256")
    match = (local_p == EXPECTED_PY_SHA)
    print("PY", PY_SCRIPT, "EXIT", proc.returncode, "elapsed", elapsed,
          "0_diff_match", match, "payload_sha", local_p)
    return 0 if (proc.returncode == 0 and match) else 1


def run_lean() -> int:
    if not LEAN.is_file():
        print("MISSING_LEAN", LEAN)
        return 1
    ver_proc = subprocess.run([str(LEAN), "--version"], capture_output=True, text=True)
    toolchain = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else "unknown"
    kernel = HERE / LEAN_KERNEL
    if not kernel.is_file():
        print("MISSING_KERNEL", LEAN_KERNEL)
        return 1
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(LEAN), str(kernel)],
        cwd=str(HERE), capture_output=True, text=True, encoding="utf-8", errors="replace",
    )
    elapsed = round(time.perf_counter() - t0, 3)
    combined = (proc.stdout or "") + (proc.stderr or "")
    sorry_ax = "sorryAx" in combined
    reduce_bool = "Lean.ofReduceBool" in combined
    has_warn = "warning:" in combined.lower()
    n_pub = sum(1 for ln in combined.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln)
    n_zero = sum(1 for ln in combined.splitlines() if "does not depend on any axioms" in ln)
    audit = {
        "schema": LEAN_SCHEMA,
        "date_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "machine": "THIS_MACHINE",
        "lean_toolchain": toolchain,
        "kernel": {
            "file": LEAN_KERNEL,
            "exists": True,
            "bytes": kernel.stat().st_size,
            "sha256": sha(kernel),
            "exit_code": proc.returncode,
            "elapsed_sec": elapsed,
            "compile_ok": proc.returncode == 0,
            "zero_warnings": not has_warn,
            "sorryAx": sorry_ax,
            "Lean_ofReduceBool": reduce_bool,
            "n_public_theorems": n_pub,
            "n_zero_axiom_public": n_zero,
            "stdout_stderr_tail": combined[-3000:],
        },
        "honest_note": LEAN_NOTE,
    }
    (HERE / LEAN_OUT).write_text(json.dumps(audit, indent=2, ensure_ascii=True) + "\n", encoding="ascii")
    print("LEAN", LEAN_KERNEL, "EXIT", proc.returncode, "elapsed", elapsed,
          "warn", has_warn, "sorryAx", sorry_ax, "ofReduceBool", reduce_bool, "theorems", n_pub, "zero_ax", n_zero)
    if proc.returncode != 0 or sorry_ax or reduce_bool:
        print(combined[-1500:].encode("ascii", "replace").decode("ascii"))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(0 if (run_python() == 0 and run_lean() == 0) else 1)
