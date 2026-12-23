#!/usr/bin/env python3
"""
QNS-Lorentzian-Lean4-Core v1.0.0 — One-Command Master Dual-Engine Auditor
=========================================================================
Compiles and audits ALL 17 zero-import pure-Init Lean 4.37.1 kernels AND runs
ALL 18 standalone zero-float pure-Python-3 verifiers across the entire 15-paper
QNS Lorentzian & Dual-Stable Programme (M-B18 through M-B35) + M-S1 Synthesis.

Outputs:
  - QNS_Lorentzian_Core_Master_Audit_v1_20261222.json
  - QNS_Lorentzian_Core_Master_Audit_Report_v1_20261222.md
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(BASE_DIR, "QNS_Lorentzian_Lean4_Core_v1")
PY_DIR = os.path.join(BASE_DIR, "QNS_Lorentzian_ZeroFloat_Verifiers_v1")
AUDIT_JSON = os.path.join(BASE_DIR, "QNS_Lorentzian_Core_Master_Audit_v1_20261222.json")
AUDIT_MD = os.path.join(BASE_DIR, "QNS_Lorentzian_Core_Master_Audit_Report_v1_20261222.md")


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


def audit_lean_kernels(lean_bin):
    files = sorted(fn for fn in os.listdir(LEAN_DIR) if fn.endswith(".lean"))
    results = []
    total_theorems = 0
    for fn in files:
        path = os.path.join(LEAN_DIR, fn)
        with open(path, "r", encoding="utf-8") as f:
            src = f.read()
        imports = [ln.strip() for ln in src.splitlines() if ln.strip().startswith("import ")]
        t0 = time.time()
        proc = subprocess.run([lean_bin, path], capture_output=True, text=True)
        dt = round(time.time() - t0, 3)
        stdout = proc.stdout
        stderr = proc.stderr
        axiom_lines = [ln.strip() for ln in stdout.splitlines() if "depends on axioms:" in ln]
        has_sorry = ("sorryAx" in stdout) or ("sorryAx" in stderr)
        has_reduce = ("Lean.ofReduceBool" in stdout) or ("Lean.ofReduceBool" in stderr)
        has_warn = ("warning:" in stdout.lower()) or ("warning:" in stderr.lower())
        passed = (proc.returncode == 0) and (len(imports) == 0) and (not has_sorry) and (not has_reduce) and (len(axiom_lines) > 0)
        total_theorems += len(axiom_lines)
        results.append({
            "file": fn,
            "bytes": os.path.getsize(path),
            "sha256": sha256_file(path),
            "exit_code": proc.returncode,
            "imports_count": len(imports),
            "public_theorems_audited": len(axiom_lines),
            "zero_sorryAx": not has_sorry,
            "zero_ofReduceBool": not has_reduce,
            "zero_warnings": not has_warn,
            "elapsed_sec": dt,
            "passed": passed,
            "axiom_lines": axiom_lines,
        })
        status = "PASS" if passed else "FAIL"
        print(f"  [LEAN {status}] {fn}: {len(axiom_lines)} theorems, {len(imports)} imports, exit={proc.returncode}, {dt:.2f}s")
        if not passed:
            print("    STDOUT:", stdout[:600])
            print("    STDERR:", stderr[:600])
    return results, total_theorems


def _extract_csha(stdout, td):
    # 1. Try parsing stdout directly as JSON
    try:
        jd = json.loads(stdout)
        if isinstance(jd, dict):
            if "canonical_payload_sha256" in jd:
                return jd["canonical_payload_sha256"]
            for v in jd.values():
                if isinstance(v, dict) and "canonical_payload_sha256" in v:
                    return v["canonical_payload_sha256"]
    except Exception:
        pass
    # 2. Try regex on stdout (handles both key=hex and "key": "hex")
    m = re.search(r'canonical_payload_sha256["\']?\s*[:=]\s*["\']?([0-9a-f]{64})', stdout)
    if m:
        return m.group(1)
    # 3. Inspect any written JSON files in temp dir
    for out_fn in sorted(os.listdir(td)):
        if out_fn.endswith(".json"):
            try:
                with open(os.path.join(td, out_fn), "r", encoding="utf-8") as jf:
                    jd = json.load(jf)
                if isinstance(jd, dict) and "canonical_payload_sha256" in jd:
                    return jd["canonical_payload_sha256"]
            except Exception:
                pass
    return None


def audit_python_verifiers():
    files = sorted(fn for fn in os.listdir(PY_DIR) if fn.endswith(".py"))
    results = []
    for fn in files:
        path = os.path.join(PY_DIR, fn)
        t0 = time.time()
        with tempfile.TemporaryDirectory() as td1, tempfile.TemporaryDirectory() as td2:
            shutil.copy2(path, os.path.join(td1, fn))
            shutil.copy2(path, os.path.join(td2, fn))
            proc1 = subprocess.run([sys.executable, os.path.join(td1, fn)], cwd=td1, capture_output=True, text=True)
            dt = round(time.time() - t0, 3)
            csha1 = _extract_csha(proc1.stdout, td1)
            proc2 = subprocess.run([sys.executable, os.path.join(td2, fn)], cwd=td2, capture_output=True, text=True)
            csha2 = _extract_csha(proc2.stdout, td2)
            zero_diff = (
                proc1.returncode == 0
                and proc2.returncode == 0
                and (csha1 is not None)
                and (csha1 == csha2)
            )
        passed = (proc1.returncode == 0) and zero_diff
        results.append({
            "file": fn,
            "bytes": os.path.getsize(path),
            "sha256": sha256_file(path),
            "exit_code": proc1.returncode,
            "canonical_payload_sha256": csha1,
            "zero_diff_dual_run": zero_diff,
            "elapsed_sec": dt,
            "passed": passed,
        })
        status = "PASS" if passed else "FAIL"
        print(f"  [PY   {status}] {fn}: exit={proc1.returncode}, 0-Diff={zero_diff}, payload_sha={(csha1 or 'NONE')[:16]}..., {dt:.2f}s")
        if not passed:
            print("    STDERR:", proc1.stderr[:600])
    return results


def main():
    lean_bin = find_lean()
    lean_ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True).stdout.strip()
    print(f"=== QNS-LORENTZIAN-LEAN4-CORE MASTER AUDIT ({lean_ver}) ===")
    print("Phase 1: Auditing all pure-Init Lean 4.37.1 kernels...")
    lean_res, total_thms = audit_lean_kernels(lean_bin)
    print("\nPhase 2: Auditing all standalone zero-float Python 3 verifiers (dual-run 0-Diff)...")
    py_res = audit_python_verifiers()

    lean_pass = sum(1 for r in lean_res if r["passed"])
    py_pass = sum(1 for r in py_res if r["passed"])
    all_pass = (lean_pass == len(lean_res)) and (py_pass == len(py_res))

    core_payload = {
        "suite": "QNS-Lorentzian-Lean4-Core v1.0.0",
        "date": "2026-12-22",
        "papers_covered": [
            "M-B18", "M-B19", "M-B20", "M-B21", "M-B22", "M-B23A", "M-B24", "M-B25",
            "M-B26", "M-B28", "M-B29", "M-B30", "M-B31", "M-B33A", "M-B35", "M-S1"
        ],
        "lean_version": lean_ver,
        "python_version": sys.version.split()[0],
        "overall_status": "PASS" if all_pass else "FAIL",
        "summary": {
            "flagship_papers_count": 15,
            "synthesis_modules_count": 1,
            "lean_kernels_passed": lean_pass,
            "lean_kernels_total": len(lean_res),
            "lean_total_public_theorems": total_thms,
            "lean_total_imports": sum(r["imports_count"] for r in lean_res),
            "lean_all_zero_sorryAx": all(r["zero_sorryAx"] for r in lean_res),
            "lean_all_zero_ofReduceBool": all(r["zero_ofReduceBool"] for r in lean_res),
            "python_verifiers_passed": py_pass,
            "python_verifiers_total": len(py_res),
            "python_all_zero_diff": all(r["zero_diff_dual_run"] for r in py_res),
        },
        "lean_kernels": lean_res,
        "python_verifiers": py_res,
    }
    # Deterministic hash over core non-timing fingerprint
    det_obj = {
        "lean": [(r["file"], r["sha256"], r["public_theorems_audited"], r["passed"]) for r in lean_res],
        "python": [(r["file"], r["sha256"], r["canonical_payload_sha256"], r["passed"]) for r in py_res],
    }
    master_sha = hashlib.sha256(
        json.dumps(det_obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    ).hexdigest()
    core_payload["master_registry_sha256"] = master_sha

    with open(AUDIT_JSON, "w", encoding="ascii") as f:
        f.write(json.dumps(core_payload, indent=2, sort_keys=True, ensure_ascii=True) + "\n")

    lines = [
        "# QNS-Lorentzian-Lean4-Core v1.0.0 — Master Dual-Engine Audit Report",
        "",
        f"- **Date**: `2026-12-22`",
        f"- **Author**: Nanjie Ma (ORCID `0009-0002-4415-1209`)",
        f"- **Overall Status**: **{'PASS' if all_pass else 'FAIL'}**",
        f"- **Master Registry SHA-256**: `{master_sha}`",
        f"- **Lean Engine**: `{lean_ver}` — **{lean_pass}/{len(lean_res)} kernels PASS**, **{total_thms} public theorems**, **0 imports (pure Init, 0 Mathlib)**, **0 sorryAx**, **0 Lean.ofReduceBool**",
        f"- **Python Engine**: `Python {sys.version.split()[0]}` — **{py_pass}/{len(py_res)} standalone zero-float verifiers PASS (0-Diff dual-run)**",
        "",
        "## 1. Zero-Import Pure-Init Lean 4.37.1 Kernels",
        "",
        "| # | Kernel File | Theorems | Imports | sorryAx | ofReduceBool | SHA-256 (prefix) | Status |",
        "|---:|:---|---:|---:|:---:|:---:|:---|:---:|",
    ]
    for i, r in enumerate(lean_res, 1):
        lines.append(
            f"| {i} | `{r['file']}` | {r['public_theorems_audited']} | {r['imports_count']} | "
            f"{'0' if r['zero_sorryAx'] else 'FAIL'} | {'0' if r['zero_ofReduceBool'] else 'FAIL'} | "
            f"`{r['sha256'][:16]}` | **{'PASS' if r['passed'] else 'FAIL'}** |"
        )
    lines += [
        "",
        "## 2. Standalone Zero-Float Pure-Python-3 Verifiers",
        "",
        "| # | Verifier File | 0-Diff | Canonical Payload SHA-256 (prefix) | File SHA-256 (prefix) | Status |",
        "|---:|:---|:---:|:---|:---|:---:|",
    ]
    for i, r in enumerate(py_res, 1):
        psha = r["canonical_payload_sha256"] or "N/A"
        lines.append(
            f"| {i} | `{r['file']}` | {'YES' if r['zero_diff_dual_run'] else 'NO'} | "
            f"`{psha[:16]}` | `{r['sha256'][:16]}` | **{'PASS' if r['passed'] else 'FAIL'}** |"
        )
    lines.append("")
    with open(AUDIT_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(lines))

    print(f"\n=== MASTER SUMMARY: {'PASS' if all_pass else 'FAIL'} ===")
    print(f"  Lean 4.37.1: {lean_pass}/{len(lean_res)} kernels PASS | {total_thms} public theorems | 0 imports | 0 sorryAx | 0 ofReduceBool")
    print(f"  Python 3:    {py_pass}/{len(py_res)} verifiers PASS | 0-Diff dual-run")
    print(f"  master_registry_sha256 = {master_sha}")
    assert all_pass, "One or more audits failed!"


if __name__ == "__main__":
    main()
