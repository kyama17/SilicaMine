#!/usr/bin/env python3
"""Claims ledger for SilicaMine.

One JSONL record per task, derived from the frozen contract, the G4 audit log,
the registry and git.  Manual fields (issue, prior art, TCB notes) are preserved
across `sync`.

Usage:
    python3 scripts/claims.py sync
    python3 scripts/claims.py list
    python3 scripts/claims.py show softmax-l1
    python3 scripts/claims.py check
    python3 scripts/claims.py annotate softmax-l1 --issue 2 \
        --prior-art "rlib/MDP/SoftmaxSmoothness.lean (constant 2)" \
        --tcb "real-valued single-row softmax"
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TASKS = ROOT / "research" / "tasks"
LEDGER = ROOT / "research" / "memory" / "claims.jsonl"
PROOF_LOG = ROOT / "research" / "logs" / "proof_log.jsonl"
REGISTRY = ROOT / "mine_registry.json"

KILL = {"KILL", "DUPLICATE"}


def read_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            out.append(json.loads(line))
    return out


def git_commit(paths: list[Path]) -> str | None:
    for path in paths:
        if not path.exists():
            continue
        try:
            out = subprocess.check_output(
                ["git", "log", "-1", "--format=%h", "--", str(path.relative_to(ROOT))],
                cwd=ROOT,
                text=True,
                stderr=subprocess.DEVNULL,
            ).strip()
        except (subprocess.CalledProcessError, FileNotFoundError):
            continue
        if out:
            return out
    return None


def latest_audit() -> dict[str, dict]:
    out: dict[str, dict] = {}
    for entry in read_jsonl(PROOF_LOG):
        if entry.get("phase") == "G4_adversarial_audit":
            out[entry["task_id"]] = entry
    return out


def registry_index() -> dict[str, dict]:
    data = json.loads(REGISTRY.read_text(encoding="utf-8"))
    out = {}
    for target in data.get("targets", []):
        if target.get("module"):
            out[target["module"]] = target
    return out


def module_path(module: str) -> Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def crosscheck_script(task_id: str) -> Path | None:
    local = TASKS / task_id / "audit" / "crosscheck.py"
    if local.exists():
        return local
    shared = ROOT / "scripts" / "crosscheck" / f"{task_id}.py"
    if shared.exists():
        return shared
    return None


def build_record(task_dir: Path, old: dict, audits: dict[str, dict],
                 registry: dict[str, dict]) -> dict:
    contract_path = task_dir / "contract.json"
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    task_id = contract.get("task_id", task_dir.name)
    formal = contract.get("formal") or {}
    # The contract may separate the emitted model (`module`) from the file that
    # carries the theorems (`theorem_module`); index the latter when present.
    module = formal.get("theorem_module") or formal.get("module", "")
    theorem = formal.get("theorem", "")
    novelty = contract.get("novelty_status", "")
    mod_path = module_path(module) if module else None
    has_module = bool(mod_path and mod_path.exists())
    target = registry.get(module) if module else None
    audit = audits.get(task_id, {})
    crosscheck = audit.get("crosscheck") or {}
    crosscheck_pass = crosscheck.get("pass") if crosscheck.get("ran") else None
    crosscheck_summary = None
    if crosscheck.get("ran"):
        crosscheck_summary = {
            "pass": bool(crosscheck.get("pass")),
            "checks": crosscheck.get("checks", 0),
            "script": crosscheck.get("script"),
        }
    g0 = task_dir / "G0_novelty.md"
    skeleton = task_dir / "sketches" / "Skeleton.lean"
    blueprint = task_dir / "blueprint.md"

    if novelty in KILL:
        status = "killed"
    elif has_module and target:
        status = "merged"
    elif has_module:
        status = "implemented"
    else:
        status = "in-progress"

    checks = {
        "g0": g0.exists(),
        "g1": contract_path.exists() and blueprint.exists(),
        "g2": skeleton.exists(),
        "g3": has_module,
        "g4": bool(audit.get("pass")),
        "registry": target is not None,
        "crosscheck": crosscheck_pass,
    }
    record = {
        "id": task_id,
        "title": contract.get("title", ""),
        "issue": old.get("issue"),
        "novelty": novelty,
        "module": module,
        "theorem": theorem,
        "status": status,
        "commit": git_commit([mod_path] if has_module else [task_dir]),
        "registry_target": target.get("id") if target else None,
        "paper": target.get("paper") if target else None,
        "checks": checks,
        "g4": {
            "pass": bool(audit.get("pass")),
            "vacuity_ok": bool(audit.get("vacuity_ok")),
            "mutants": f"{audit.get('mutants_killed', 0)}/{audit.get('mutants_total', 0)}",
            "independent_mutants": (f"{audit.get('independent_mutants_killed', 0)}"
                                    f"/{audit.get('independent_mutants_total', 0)}"
                                    if audit.get("independent_mutants_total") else None),
            "crosscheck": crosscheck_summary,
        },
        "prior_art": old.get("prior_art", []),
        "tcb": old.get("tcb", []),
        "notes": old.get("notes", ""),
        "paths": {
            "g0": str(g0.relative_to(ROOT)) if g0.exists() else None,
            "contract": str(contract_path.relative_to(ROOT)),
            "blueprint": str(blueprint.relative_to(ROOT)) if blueprint.exists() else None,
            "audit": str((task_dir / "audit").relative_to(ROOT))
                     if (task_dir / "audit").exists() else None,
        },
        "updated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
    }
    return record


def load_old() -> dict[str, dict]:
    return {r["id"]: r for r in read_jsonl(LEDGER)}


def cmd_sync(args: argparse.Namespace) -> None:
    old = load_old()
    audits = latest_audit()
    registry = registry_index()
    records = []
    for task_dir in sorted(p for p in TASKS.iterdir() if p.is_dir()):
        if not (task_dir / "contract.json").exists():
            continue
        records.append(build_record(task_dir, old.get(task_dir.name, {}), audits, registry))
    LEDGER.parent.mkdir(parents=True, exist_ok=True)
    LEDGER.write_text(
        "\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in records) + "\n",
        encoding="utf-8",
    )
    print(f"wrote {len(records)} claims -> {LEDGER.relative_to(ROOT)}")


def cmd_list(args: argparse.Namespace) -> None:
    records = read_jsonl(LEDGER)
    if args.json:
        print(json.dumps(records, ensure_ascii=False, indent=2))
        return
    print(f"{'id':<24} {'status':<12} {'novelty':<22} {'G4':<6} module")
    print("-" * 90)
    for r in records:
        g4 = r.get("g4", {})
        print(f"{r['id']:<24} {r['status']:<12} {r['novelty']:<22} "
              f"{g4.get('mutants', '-'):<6} {r.get('module', '')}")


def cmd_show(args: argparse.Namespace) -> None:
    for r in read_jsonl(LEDGER):
        if r["id"] == args.id:
            print(json.dumps(r, ensure_ascii=False, indent=2))
            return
    raise SystemExit(f"no claim: {args.id}")


def cmd_annotate(args: argparse.Namespace) -> None:
    records = read_jsonl(LEDGER)
    found = False
    for r in records:
        if r["id"] == args.id:
            found = True
            if args.issue is not None:
                r["issue"] = args.issue
            if args.prior_art:
                r["prior_art"] = args.prior_art
            if args.tcb:
                r["tcb"] = args.tcb
            if args.notes is not None:
                r["notes"] = args.notes
            r["updated_at"] = dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")
    if not found:
        raise SystemExit(f"no claim: {args.id}")
    LEDGER.write_text(
        "\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in records) + "\n",
        encoding="utf-8",
    )
    print(f"annotated {args.id}")


def cmd_check(args: argparse.Namespace) -> None:
    records = read_jsonl(LEDGER)
    errors: list[str] = []
    seen: set[str] = set()
    registry = registry_index()
    audits = latest_audit()
    for r in records:
        rid = r.get("id", "")
        if not rid:
            errors.append("record without id")
            continue
        if rid in seen:
            errors.append(f"{rid}: duplicate id")
        seen.add(rid)
        contract = TASKS / rid / "contract.json"
        if not contract.exists():
            errors.append(f"{rid}: missing contract.json")
            continue
        c = json.loads(contract.read_text(encoding="utf-8"))
        if c.get("task_id") != rid:
            errors.append(f"{rid}: contract task_id mismatch")
        if r.get("status") == "merged":
            module = r.get("module", "")
            if not module_path(module).exists():
                errors.append(f"{rid}: merged but module missing ({module})")
            if module not in registry:
                errors.append(f"{rid}: merged but no registry target")
            if not audits.get(rid, {}).get("pass"):
                errors.append(f"{rid}: merged but no passing G4 audit")
            script = crosscheck_script(rid)
            if script is not None:
                cc = audits.get(rid, {}).get("crosscheck") or {}
                if not cc.get("pass"):
                    errors.append(f"{rid}: crosscheck {script.name} exists but the "
                                  f"latest G4 audit did not pass it")
        if r.get("status") == "killed" and r.get("module") and module_path(r["module"]).exists():
            errors.append(f"{rid}: killed but module exists ({r['module']})")
    print(f"claims: {len(records)}")
    for e in errors:
        print(f"  error: {e}")
    print("PASS" if not errors else "FAIL")
    raise SystemExit(0 if not errors else 1)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("sync")
    p.set_defaults(func=cmd_sync)

    p = sub.add_parser("list")
    p.add_argument("--json", action="store_true")
    p.set_defaults(func=cmd_list)

    p = sub.add_parser("show")
    p.add_argument("id")
    p.set_defaults(func=cmd_show)

    p = sub.add_parser("annotate")
    p.add_argument("id")
    p.add_argument("--issue", type=int)
    p.add_argument("--prior-art", action="append")
    p.add_argument("--tcb", action="append")
    p.add_argument("--notes")
    p.set_defaults(func=cmd_annotate)

    p = sub.add_parser("check")
    p.set_defaults(func=cmd_check)

    args = parser.parse_args(argv)
    args.func(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
