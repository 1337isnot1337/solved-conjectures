"""Rebuild the metric-line proof from lean/ under lake env, then replay its modules."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PINS = HERE.parents[1] / "lean"
MODULES = (
    "MetricLinesBase",
    "MetricLinesCounting",
    "MetricLinesMatching",
    "MetricLinesForks",
    "MetricLinesPruning",
    "MetricLinesWitness",
    "MetricLinesCover",
    "MetricLinesLower",
    "MetricLinesSharp",
    "MetricLinesAudit",
)
TARGETS = (
    "lower",
    "upper",
    "sharp_order",
    "Audit.aspect_iff",
    "Audit.count_eq",
    "Audit.checked",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def dependencies():
    """Use only package dependencies. Never read an older build of a proof module."""
    package = Path.cwd()
    for name in ("lean-toolchain", "lake-manifest.json"):
        if (package / name).read_bytes() != (PINS / name).read_bytes():
            raise SystemExit(f"Unexpected {name}. Run under lake env from lean/.")
    version = (PINS / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {version}," not in subprocess.check_output(["lean", "--version"], text=True):
        raise SystemExit("Unexpected Lean version")
    manifest = json.loads((PINS / "lake-manifest.json").read_text())
    mathlib = next(item for item in manifest["packages"] if item["name"] == "mathlib")
    packages = (package / manifest["packagesDir"]).resolve()
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=packages / "mathlib", text=True
    ).strip()
    if revision != mathlib["rev"]:
        raise SystemExit("Mathlib revision differs from the manifest")
    deps = [
        str(Path(p).resolve())
        for p in os.environ["LEAN_PATH"].split(os.pathsep)
        if Path(p).resolve().is_relative_to(packages)
    ]
    if not deps:
        raise SystemExit("Missing dependencies. Run under lake env from lean/.")
    print(f"Lean {version}, Mathlib {revision}", flush=True)
    return deps


def verify(work):
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join([str(work), *dependencies()]),
        LEAN_NUM_THREADS="2",
    )
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    for name in MODULES:
        source = f"{name}.lean"
        shutil.copyfile(HERE / source, work / source)
        print(f"Checking {name}", flush=True)
        subprocess.run([*lean, "-o", f"{name}.olean", source], cwd=work, env=env, check=True)

    commands = ["import MetricLinesAudit", "#check MetricLines.Audit.checked"]
    commands.extend(f"#print axioms MetricLines.{name}" for name in TARGETS)
    (work / "Report.lean").write_text("\n".join(commands) + "\n", encoding="utf-8")
    report = subprocess.check_output([*lean, "Report.lean"], cwd=work, env=env, text=True)
    print(report, end="", flush=True)
    for name in TARGETS:
        term = re.escape(f"MetricLines.{name}")
        match = re.search(rf"'{term}' depends on axioms:\s*\[([^\]]+)\]", report)
        if not match or not {s.strip() for s in match[1].split(",")} <= ALLOWED:
            raise ValueError(f"Missing or unexpected axiom report for {name}")

    env["LEAN_NUM_THREADS"] = "1"
    subprocess.run(["leanchecker", "-v", *MODULES], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for all {len(MODULES)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="metric-lines-") as folder:
        verify(Path(folder))
