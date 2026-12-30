#!/usr/bin/env python3
"""One-command local Python + Lean 4.37.1 audit runner for M-H4-ALLDIM (v1.0.1)."""
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED_SHA = "29a9da7b8b8f0824dd201caf0fa620269ae0ec142f48e56c1294e538fed0877e"
PY_VER = "verify_mh4_alldim_d3_d4_hyperbolic_curvature_v1_20261230.py"
LEAN_KER = "MH4_AllDim_d3_d4_Hyperbolic_Curvature_Kernel_V1_0_1.lean"


def main() -> int:
    t0 = time.perf_counter()
    p = subprocess.run(
        [sys.executable, "-I", "-W", "error", str(HERE / PY_VER)],
        capture_output=True, text=True, encoding="utf-8",
    )
    out = p.stdout.strip()
    print(f"PYTHON EXIT {p.returncode} ({time.perf_counter()-t0:.3f}s): {out}")
    if p.returncode != 0 or EXPECTED_SHA not in out:
        print("PYTHON VERIFICATION FAILED!", p.stderr)
        return 1

    lean = shutil.which("lean")
    if not lean:
        print("LEAN NOT FOUND IN PATH (install Lean 4.37.1 to run formal replay).")
        return 0

    t1 = time.perf_counter()
    lp = subprocess.run(
        [lean, str(HERE / LEAN_KER)],
        capture_output=True, text=True, encoding="utf-8",
    )
    comb = (lp.stdout or "") + (lp.stderr or "")
    sorry = "sorryAx" in comb
    red = "Lean.ofReduceBool" in comb
    n_thm = sum(
        1 for ln in comb.splitlines()
        if "depends on axioms:" in ln or "does not depend on any axioms" in ln
    )
    print(
        f"LEAN EXIT {lp.returncode} ({time.perf_counter()-t1:.3f}s) | "
        f"theorems={n_thm}/10 | sorryAx={sorry} | ofReduceBool={red}"
    )
    if lp.returncode != 0 or sorry or red or n_thm != 10:
        print(comb[-2000:])
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
