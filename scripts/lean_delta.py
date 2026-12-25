"""Check additive pull requests and pushes against the base. Never reuse PR build objects.

The nightly run checks the combined package.
"""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

import plan_accepted_lean as plan
import replay_lean as replay

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = "lean/Conjectures.lean"
AUDIT = "lean/ProofAudit.lean"
VERIFY = "scripts/verify_lean.sh"
CONTROLS = {"scripts/audit_lean_all_owned.py", ".github/workflows/lean.yml", "scripts/lean_delta.py",
            "scripts/test_lean_delta.py", "scripts/test_lean_workflow.py",
            "scripts/test_verify_lean_config.py"}
SMOKE = (["Conjectures.LiangSlicePeriod"], ["LiangSlicePeriod.exact_periods"])


def appended(old, new, marker, pattern):
    """Only allow a nonempty sequence of complete records before a fixed suffix."""
    if marker:
        if old.count(marker) != 1:
            return None
        start = old.index(marker)
    else:
        start = len(old)
    prefix, suffix = old[:start], old[start:]
    if not new.startswith(prefix) or not new.endswith(suffix):
        return None
    extra = new[start:len(new) - len(suffix)]
    if not re.fullmatch("(?:" + pattern + ")+", extra):
        return None
    return re.findall(pattern, extra)


def select(repo, base, files, event):
    if not files or event not in ("push", "pull_request"):
        return "full", None
    inputs = {f for f in files if not f.endswith(".md") or
              f.startswith(("lean/", "scripts/", ".github/"))}
    # The planner skips Lean for files it doesn't know, so a changed control needs its own check.
    others = sorted(inputs - CONTROLS)
    if inputs & CONTROLS and not (others and plan.select(repo, others, event)["run_full"]):
        return "smoke", SMOKE
    shared = {IMPORTS, AUDIT, VERIFY}
    if not shared <= inputs:
        return "full", None
    added = inputs - shared
    notices = {p for p in added if re.fullmatch(r"lean/(LICENSE|NOTICE)-[A-Za-z0-9-]+", p)}
    if added == notices or any(not re.fullmatch(r"lean/Conjectures/[A-Za-z0-9_/]+\.lean", p)
                               for p in added - notices) or any((repo / p).is_symlink() for p in added):
        return "full", None

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=repo, timeout=30).decode()

    if git("ls-tree", "-r", base, "--", *sorted(added)):
        return "full", None
    plan.check_layout(repo)

    def records(path, marker, pattern):
        return appended(git("show", base + ":" + path), (repo / path).read_bytes().decode(),
                        marker, pattern)

    imports = records(IMPORTS, "", r"import (Conjectures\.[A-Za-z0-9_.]+)\n")
    required = records(AUDIT, "]\n  for name in required do", r",\n    `([A-Za-z0-9_.]+'*)")
    modules = records(VERIFY, "\n)\n# Build proof modules", r"\n  (Conjectures\.[A-Za-z0-9_.]+)")
    if not imports or not required or not modules:
        return "full", None
    expected = {p[5:-5].replace("/", ".") for p in added - notices}
    if not set(imports) <= expected:
        return "full", None
    if set(modules) != expected:
        raise ValueError(f"New replay registrations differ from new sources: {expected ^ set(modules)}")
    registry = (repo / VERIFY).read_text().split("\nmodules=(\n", 1)[1].split("\n)\n", 1)[0]
    replay.replay_plan(repo / "lean", registry.split())
    closure = replay.local_closure(repo / "lean", imports)
    if not expected <= closure or not all(m.startswith("Conjectures.") for m in closure):
        return "full", None
    print(f"Checking {len(expected)} new modules in a closure of {len(closure)}")
    return "delta", (imports, required)


def cache_inputs(lean, imports):
    external = set()
    for module in replay.local_closure(lean, imports):
        path = lean / (module.replace(".", "/") + ".lean")
        for dep in replay.imports_of(path):
            if dep.startswith("Mathlib.") or dep == "Mathlib":
                external.add(dep)
            elif not replay.project_namespace(dep) and dep.split(".")[0] not in {"Init", "Lean", "Std"}:
                return []  # Fall back to the complete Mathlib cache for other packages.
    return sorted(external)


def verify(repo, targets):
    imports, required = targets
    lean = repo / "lean"
    subprocess.run(["lake", "exe", "cache", "get", *cache_inputs(lean, imports)],
                   cwd=lean, check=True)
    with tempfile.TemporaryDirectory() as out:
        def check(root):
            subprocess.run([sys.executable, str(repo / "scripts/verify_lean_target.py"),
                            "--root", root, "--out", out,
                            *(arg for name in required for arg in ("--require", name))], check=True)

        if len(imports) == 1:
            check(imports[0])
            return
        with tempfile.NamedTemporaryFile(mode="w", dir=lean / "Conjectures",
                                         prefix="CiImports", suffix=".lean") as source:
            source.writelines(f"import {name}\n" for name in imports)
            source.flush()
            check("Conjectures." + Path(source.name).stem)


def main():
    event = os.environ["GITHUB_EVENT_NAME"]
    path = Path(os.environ["GITHUB_EVENT_PATH"])
    head = os.environ["GITHUB_SHA"]
    files, _ = plan.changed_files(ROOT, event, path, head)
    mode, targets = "full", None
    if files:
        base = plan.diff_base(ROOT, event, json.loads(path.read_text()), head)
        mode, targets = select(ROOT, base, files, event)
    print("Verification mode", mode, flush=True)
    if len(sys.argv) == 1:
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("mode=" + mode, file=output)
    elif targets and sys.argv[1:] == [mode]:
        verify(ROOT, targets)
    else:
        raise SystemExit("Scoped check could not reproduce the plan")


if __name__ == "__main__":
    main()
