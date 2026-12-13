#!/usr/bin/env python3
"""Standalone audit and multi-kernel replay verifier for the SchauzAbsence Lean 4 formalization.

Checks source hygiene (zero `sorry`, `admit`, custom `axiom`, `native_decide`, `sorryAx`,
`unsafe`, or `@[implemented_by]`/`@[extern]`), runs `lake --wfail build SchauzAbsence`,
verifies `#print axioms` for every numbered result and rfl spec-gate, exports the closed
proof terms via `leanexport`, audits the NDJSON export closure, and replays it independently
through `leanchecker`, `leanchecker-paranoid`, optional `leanchecker --fresh`, and `nanoda_bin`.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "SchauzAbsence.Audit"
NUMBERED_RESULTS = (
    "appendixA", "offline_le_online", "lemma3_1", "lemma3_2", "theorem1",
    "lemma4_1", "theorem2", "lemma5_1", "theorem3a", "theorem3b", "theorem3c",
    "theorem2_full",
    "prop4_1_join",
    "prop7_1_palette",
    "lemma7_1_split",
    "lemma7_1_sharpness",
    "theorem6_lower",
    "transition_matching",
    "typical_count",
    "theorem4_deletion",
    "special_selection",
    "theorem4_repair",
    "cor5_1_transition",
    "theorem5_typical",
    "theorem6_three",
    "theorem6_sharp",
    "theorem6_grouped_lower",
)
EXPORT_TARGETS = (
    "SchauzAbsence.Audit.verified_bundle",
    "SchauzAbsence.FinalTheorem.all_results",
    *(f"SchauzAbsence.FinalTheorem.{name}" for name in NUMBERED_RESULTS),
    *(f"SchauzAbsence.Audit.{name}_{kind}" for name in NUMBERED_RESULTS
      for kind in ("rfl", "export")),
    "SchauzAbsence.Audit.all_results_rfl",
)
AXIOM_CHECK_TARGETS = EXPORT_TARGETS
PINNED_SHA256 = {
    "lake-manifest.json": "8289cf893f5308f4e4af0dae78204d9482bc28adf4c26c6d87bd1ea90c6264a7",
    "lakefile.toml": "e5a2030cb3a9e0fcd4ac22ef5ae8bbee49b8222581d068d79acf3e627eb8614a",
    "lean-toolchain": "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c",
}
FORBIDDEN_PATTERN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b"
    r"|\bset_option\s+linter\s*\."
)
HEADER = re.compile(r"\Amodule\s+(?:public import [\w.]+\s+)+@\[expose\] public section\b")
AXIOM_LINE_RE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
NO_AXIOM_LINE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def check_imports(sources: dict[str, str]) -> None:
    visited: set[str] = set()
    pending: set[str] = set()

    def visit(module: str) -> None:
        if module in visited:
            return
        if module in pending:
            raise RuntimeError(f"Cyclic import through {module}")
        if module not in sources:
            raise RuntimeError(f"Missing project module: {module}")
        pending.add(module)
        for dep in re.findall(r"^public import (SchauzAbsence(?:\.\w+)*)$", sources[module], re.M):
            visit(dep)
        pending.remove(module)
        visited.add(module)

    visit(MAIN_MODULE)
    orphaned = set(sources) - visited - {"SchauzAbsence"}
    if orphaned:
        raise RuntimeError(f"Modules unreachable from {MAIN_MODULE}: {sorted(orphaned)}")
    if f"public import {MAIN_MODULE}" not in sources["SchauzAbsence"].splitlines():
        raise RuntimeError("Root module does not import the audit")
    visit("SchauzAbsence")


def check_registration(sources: dict[str, str]) -> None:
    if len(set(EXPORT_TARGETS)) != len(EXPORT_TARGETS):
        raise RuntimeError("Duplicate export target")
    for target in EXPORT_TARGETS:
        module, name = target.rsplit(".", 1)
        if len(re.findall(rf"^theorem\s+{re.escape(name)}\s*:", sources[module], re.M)) != 1:
            raise RuntimeError(f"Missing or duplicated target: {target}")
    final = sources["SchauzAbsence.FinalTheorem"]
    spec = sources["SchauzAbsence.SpecGate"]
    audit = sources[MAIN_MODULE]
    statements = []
    for name in NUMBERED_RESULTS:
        result = re.search(rf"^theorem {name}\s*:\s*(\w+Stmt)(?:\.\{{u\}})?\s*:=\s*@?(\w+)\.{name}\b",
                           final, re.M)
        if not result:
            raise RuntimeError(f"Missing proof export for {name}")
        statement, provider = result.groups()
        body = sources.get(f"SchauzAbsence.{provider}", "")
        if not re.search(rf"^theorem {name}\s*:\s*{statement}\b", body, re.M):
            raise RuntimeError(f"Missing proof declaration for {provider}.{name}")
        if not re.search(rf"^def {statement}\s*:\s*Prop\b", spec, re.M):
            raise RuntimeError(f"Missing statement {statement}")
        statements.append(statement)
        # Compare the written statements as well as the declaration names. The full
        # checker separately asks Lean to elaborate each of these two equalities.
        raw = spec.split(f"def {statement} : Prop :=", 1)[-1].split("\n\n", 1)[0]
        expanded = re.sub(r"^\s*by\s+classical\s+exact\s+", "", raw).strip()
        suffix = ".{u}" if f"{statement}.{{u}}" in result.group() else ""
        ref = ("@" if suffix else "") + name + suffix
        typ = statement + suffix
        expected_gates = {
            "rfl": f"{typ} = ({expanded}) := rfl",
            "export": f"({ref} : {typ}) = {ref} := rfl",
        }
        for kind, expected in expected_gates.items():
            gate = audit.split(f"theorem {name}_{kind} :", 1)[-1].split("\n\n", 1)[0]
            if gate.split() != expected.split():
                raise RuntimeError(f"Missing or mismatched reflexivity check for {name}_{kind}")
    conjunction = spec.split("def AllResultsStmt :", 1)[-1].split("\n\n", 1)[0]
    if re.findall(r"\b\w+Stmt\b", conjunction) != statements:
        raise RuntimeError("AllResultsStmt is out of sync with the result list")
    bundle = final.split("theorem all_results :", 1)[-1].split("⟨", 1)[-1].split("⟩", 1)[0]
    if tuple(re.findall(r"\b\w+\b", bundle.replace(".{u}", ""))) != NUMBERED_RESULTS:
        raise RuntimeError("The proof bundle is out of sync with the result list")
    if not re.search(r"^theorem verified_bundle : SpecGate\.AllResultsStmt\.\{u\} := "
                     r"FinalTheorem\.all_results\.\{u\}$", audit, re.M):
        raise RuntimeError("The audit does not export the full conjunction")


def scan_sources(root: Path) -> tuple[int, int]:
    for name, expected in PINNED_SHA256.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Modified pinned file: {name}")
    files = sorted(path for path in root.rglob("*.lean")
                   if not {".git", ".lake"}.intersection(path.relative_to(root).parts))
    total_lines = 0
    hits: list[str] = []
    sources: dict[str, str] = {}
    for path in files:
        text = path.read_text(encoding="utf-8")
        if not HEADER.match(text):
            raise RuntimeError(f"Wrong Lean module header: {path.relative_to(root)}")
        lines = text.splitlines()
        total_lines += len(lines)
        module = ".".join(path.relative_to(root).with_suffix("").parts)
        sources[module] = re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", text), flags=re.S)
        for lineno, line in enumerate(lines, start=1):
            if FORBIDDEN_PATTERN.search(line.partition("--")[0]):
                hits.append(f"{path.relative_to(root)}:{lineno}: {line.strip()}")
    if hits:
        preview = "\n".join(hits[:20])
        raise RuntimeError(f"Forbidden Lean constructs found ({len(hits)} hits):\n{preview}")
    check_imports(sources)
    check_registration(sources)
    return len(files), total_lines


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> dict[str, list[str]]:
    snippet_lines = ["import SchauzAbsence"]
    for target in AXIOM_CHECK_TARGETS:
        snippet_lines.append(f"#print axioms {target}")
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for line in proc.stdout.splitlines():
        m = AXIOM_LINE_RE.match(line.strip())
        if m:
            name, raw_ax = m.group(1), m.group(2).strip()
            reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
            continue
        m0 = NO_AXIOM_LINE_RE.match(line.strip())
        if m0:
            reported[m0.group(1)] = []
    missing = [t for t in AXIOM_CHECK_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def write_gzip_archive(src: Path, dest: Path) -> str:
    dest.parent.mkdir(parents=True, exist_ok=True)
    h = hashlib.sha256()
    with src.open("rb") as inp, dest.open("wb") as out:
        with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=5) as gz:
            while chunk := inp.read(1 << 20):
                gz.write(chunk)
    with dest.open("rb") as out:
        while chunk := out.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Check source hygiene, pins, and target registration without running Lean or Lake")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--allow-missing-nanoda", action="store_true")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--json-out", type=Path)
    return parser.parse_args()


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parse_args()
    root = Path(__file__).resolve().parent
    t0 = time.monotonic()

    file_count, total_lines = scan_sources(root)
    print(f"[1/6] Source audit OK: {file_count} files, {total_lines} lines, 0 forbidden constructs", flush=True)

    if args.static_only:
        print(f"Static checks passed: 0 errors, {len(NUMBERED_RESULTS)} results, "
              f"{len(EXPORT_TARGETS)} registered targets. No elaboration or kernel checks run.")
        return 0

    env = build_base_env()
    bins = resolve_lake_binaries(root, env)
    for required in ("lean", "leanexport", "leanchecker", "leanchecker-paranoid"):
        if required not in bins:
            raise FileNotFoundError(f"Required Lean binary `{required}` not found in `lake env`")

    if args.skip_build:
        print("[2/6] Build skipped (--skip-build)", flush=True)
    else:
        run_checked([str(bins["lake"]), "--wfail", "build", "SchauzAbsence"], root, env, "lake --wfail build")
        print("[2/6] `lake --wfail build SchauzAbsence` exited 0 (0 warnings)", flush=True)

    axioms_map = check_print_axioms(root, env, bins["lake"])
    print("[3/6] `#print axioms` OK:", flush=True)
    for name in AXIOM_CHECK_TARGETS:
        print(f"      - {name}: {axioms_map[name]}", flush=True)

    report: dict[str, object] = {
        "file_count": file_count,
        "total_lines": total_lines,
        "axioms": axioms_map,
    }

    with tempfile.TemporaryDirectory(prefix="schauz-absence-lean-") as tmp:
        workdir = Path(tmp)
        ndjson_path = workdir / "schauz_absence.ndjson"
        with ndjson_path.open("wb") as out:
            subprocess.run(
                [str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                cwd=root,
                env=env,
                stdout=out,
                check=True,
            )
        summary = audit_ndjson_export(ndjson_path, EXPORT_TARGETS)
        report["export"] = summary
        print(
            "[4/6] `leanexport` OK: "
            f"{summary['bytes']} bytes, {summary['total_exported_decls']} declarations, "
            f"axioms={summary['axioms']}, sha256={summary['sha256']}",
            flush=True,
        )

        lc_out = run_checked(
            [str(bins["leanchecker"]), "--from-export", str(ndjson_path)],
            root,
            env,
            "leanchecker --from-export",
        )
        lc_line = lc_out.strip().splitlines()[-1] if lc_out.strip() else "exit 0"
        print(f"[5/6] `leanchecker --from-export`: {lc_line}", flush=True)
        report["leanchecker_from_export"] = lc_line

        if "leanchecker-paranoid" in bins:
            lcp_out = run_checked(
                [str(bins["leanchecker-paranoid"]), "--from-export", str(ndjson_path)],
                root,
                env,
                "leanchecker-paranoid --from-export",
            )
            lcp_line = lcp_out.strip().splitlines()[-1] if lcp_out.strip() else "exit 0"
            print(f"      `leanchecker-paranoid --from-export`: {lcp_line}", flush=True)
            report["leanchecker_paranoid_from_export"] = lcp_line

        if args.fresh:
            run_checked(
                [str(bins["lake"]), "env", str(bins["leanchecker"]), "--fresh", MAIN_MODULE],
                root,
                env,
                "lake env leanchecker --fresh",
            )
            print(f"      `lake env leanchecker --fresh {MAIN_MODULE}`: exit 0", flush=True)
            report["leanchecker_fresh"] = "exit 0"

        if "nanoda_bin" in bins:
            cfg_path = workdir / "nanoda_config.json"
            cfg_path.write_text(
                json.dumps(
                    {
                        "export_file_path": str(ndjson_path),
                        "permitted_axioms": sorted(ALLOWED_AXIOMS),
                        "unpermitted_axiom_hard_error": True,
                        "nat_extension": True,
                        "string_extension": True,
                        "pp_to_stdout": True,
                        "print_success_message": True,
                        "num_threads": args.threads,
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
            nanoda_out = run_checked([str(bins["nanoda_bin"]), str(cfg_path)], root, env, "nanoda_bin")
            last_line = nanoda_out.strip().splitlines()[-1] if nanoda_out.strip() else "exit 0"
            print(f"[6/6] `nanoda_bin`: {last_line}", flush=True)
            report["nanoda_bin"] = last_line
        elif args.allow_missing_nanoda:
            print("[6/6] `nanoda_bin` skipped (--allow-missing-nanoda and binary not found)", flush=True)
        else:
            raise FileNotFoundError("`nanoda_bin` not found in `lake env`")

        if args.archive:
            gz_sha = write_gzip_archive(ndjson_path, args.archive.resolve())
            print(f"      Wrote archive {args.archive} (sha256={gz_sha})", flush=True)
            report["archive_sha256"] = gz_sha

    elapsed = time.monotonic() - t0
    report["elapsed_seconds"] = round(elapsed, 2)
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"ALL CHECKS PASSED in {elapsed:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
