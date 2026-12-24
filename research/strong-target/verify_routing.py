"""Verify the Strong Target extension in a clean directory. Run under lake env from lean/."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = (
    "PebblingBase",
    "PebblingMoves",
    "PebblingHall",
    "PebblingCut",
    "PebblingRoute",
    "PebblingUpper",
    "PebblingPotential",
    "StrongTarget",
    "PebblingSemantics",
    "PebblingFamilies",
    "PebblingStatements",
)
AUDIT = (
    "strong_target",
    "strong_moves",
    "solves_iff",
    "target_iff",
    "single_iff",
    "single_exact",
    "complete_exact",
    "singleton_exact",
    "common_join",
    "common_universal",
    "common_complement",
    "cycle_complement",
    "cycle_no_universal",
    "cycle_nonmultipartite",
)


def verify(work):
    # The dependency paths must not include an old build of a project module.
    package = Path.cwd()
    for filename in ("lean-toolchain", "lake-manifest.json"):
        if (package / filename).read_bytes() != (ROOT / "lean" / filename).read_bytes():
            raise SystemExit(f"Unexpected {filename}. Run under lake env from lean/.")
    version = (package / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {version}," not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Unexpected Lean version")
    manifest = json.loads((package / "lake-manifest.json").read_text())
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    packages = (package / manifest["packagesDir"]).resolve()
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True
    ).strip()
    if revision != mathlib["rev"]:
        raise SystemExit("Mathlib revision differs from the manifest")
    print(f"Lean {version}, Mathlib {revision}", flush=True)
    deps = [
        str(Path(p).resolve())
        for p in os.environ["LEAN_PATH"].split(os.pathsep)
        if Path(p).resolve().is_relative_to(packages)
    ]
    if not deps:
        raise SystemExit("Missing dependency paths. Run under lake env from lean/.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    for name in MODULES:
        file = f"{name}.lean"
        shutil.copyfile(HERE / file, work / file)
        print("Checking", file, flush=True)
        subprocess.run([*lean, "-o", f"{name}.olean", file], cwd=work, env=env, check=True)

    names = [f"StrongTarget.{name}" for name in AUDIT]
    code = "import PebblingStatements\n" + "".join(f"#print axioms {name}\n" for name in names)
    (work / "Check.lean").write_text(code, encoding="utf-8")
    result = subprocess.run(
        [*lean, "Check.lean"],
        cwd=work,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        pattern = rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])$"
        reports = re.findall(pattern, result.stdout, flags=re.MULTILINE)
        if len(reports) != 1:
            raise ValueError(f"Missing or duplicate axiom report for {name}")
        axioms = {s.strip() for s in reports[0].split(",")} if reports[0] else set()
        if not axioms <= allowed:
            raise ValueError(f"Unexpected axioms for {name}: {axioms - allowed}")
    print(f"Statement checks and {len(names)} axiom reports passed.", flush=True)
    env["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["leanchecker", "-v", *MODULES], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for {len(MODULES)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="strong-target-") as folder:
        verify(Path(folder))
