#!/usr/bin/env python3
"""Verify the two original Li structure sources and retain replayable evidence."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

import audit_lean_all_owned as audit
import audit_lean_raw_occurrences as raw
import replay_lean

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
# Cinna Davis, f4599a87838a74d08388b30dc70454d77494bcfd, issue 41.
SOURCES = {
    "Conjectures.LiBasic": "db9ef588d196a4842be654cd68d8b44e2424ca2c2f4343efabe75d60024acda9",
    "Conjectures.LiStructure": "f6bc9dd884337b381b4bb6059fec46356c032e19391e13d610a3d6eaf9a5efaa",
}
REQUIRED = [
    "Li.rankOf_eq_dist", "Li.degree_eight", "Li.branch_vertex_iff", "Li.branch_vertices",
    "Li.mem_sideA_iff_dist_odd", "Li.mem_sideB_iff_dist_even",
    "Li.oddDistanceVertices_eq_sideA", "Li.evenDistanceVertices_eq_sideB",
    "Li.card_oddDistanceVertices", "Li.card_evenDistanceVertices",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    out = parser.parse_args().out.resolve()
    modules = list(SOURCES)
    closure, _ = replay_lean.replay_plan(LEAN, [], "Conjectures.LiStructure")
    if set(modules) != closure:
        raise ValueError("Li structure import closure changed")
    sources = {m: Path(m.replace(".", "/") + ".lean") for m in modules}
    if {m: digest(LEAN / p) for m, p in sources.items()} != SOURCES:
        raise ValueError("Source differs from the original Li candidate")
    out.mkdir(parents=True, exist_ok=False)
    (out / "Conjectures").mkdir()
    for p in [*sources.values(), Path("lean-toolchain"), Path("lake-manifest.json"),
              Path("lakefile.toml")]:
        shutil.copyfile(LEAN / p, out / p)

    # The only visible project objects are the ones compiled here.
    packages = (LEAN / ".lake/packages").resolve()
    imports = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    external = [str(p) for p in imports if p.is_relative_to(packages)]
    if not external:
        raise ValueError("Run through lake env from lean/ with Mathlib installed")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), *external]), LEAN_NUM_THREADS="1")
    commands = []

    def run(log, *cmd):
        print("Running", *cmd, flush=True)
        with (out / log).open("w") as stream:
            subprocess.run(cmd, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           check=True)
        commands.append({"command": cmd, "log": log})

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if not version.startswith("Lean (version " + (out / "lean-toolchain").read_text().strip().split(":v")[-1] + ","):
        raise ValueError("Unexpected Lean version")
    for m, p in sources.items():
        run(m + ".build.log", "lean", "-j1", "-DwarningAsError=true", "-o",
            str(p.with_suffix(".olean")), str(p))

    def snapshot():
        return {str(q): digest(out / q) for p in sources.values()
                for q in (p, p.with_suffix(".olean"))}

    before = snapshot()
    spec = dict(modules=modules, required=REQUIRED, legacy_prefixes=["Li."])
    modern = {m: False for m in modules}
    root = raw.augment_source(audit.audit_source(**spec), modules, modern,
                              flavor="all_owned", legacy_prefixes=spec["legacy_prefixes"])
    (out / "StructureAudit.lean").write_text(root)
    run("audit.log", "lean", "-j1", "-t0", "-DwarningAsError=true", "StructureAudit.lean")
    checked = raw.validate_all_owned_log((out / "audit.log").read_text(), spec, modern)
    for m in modules:
        run(m + ".replay.log", "leanchecker", "-v", m)
    if before != snapshot() or any(digest(out / p) != SOURCES[m] for m, p in sources.items()):
        raise ValueError("Source or object changed during verification")
    receipt = {
        "scope": "Li structure supplement only", "lean": version,
        "git_commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT,
                                              text=True).strip(),
        "required": REQUIRED, "commands": commands,
        "owned": checked["summary"], "raw": checked["raw_occurrence_graph"]["summary"],
        "sha256": {str(p.relative_to(out)): digest(p) for p in sorted(out.rglob("*"))
                   if p.is_file()},
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps([receipt["owned"], receipt["raw"]]))


if __name__ == "__main__":
    main()
