"""Run in the repository's lean/ directory with lake env python3."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PUBLISHED = "1ea657114da93b36ff5a5b780c601d69a7ad281c"
DEPENDENCIES = (
    "Conjectures.Erdos866PairwiseSums.Basic",
    "Conjectures.Erdos866PairwiseSums.Incidence",
    "Conjectures.Erdos866PairwiseSums.Partition",
    "Conjectures.Erdos866PairwiseSums.Extension",
    "Conjectures.Erdos866PairwiseSums.Seven",
)
MODULES = ("QuartetSpacing",)
THEOREMS = (
    "rich_midpoint",
    "pick_three",
    "quartet_avoiding",
    "cross_obstruction",
    "endpoint_spacing",
    "mixed_spacing",
    "tail_packing",
)


def verify(work):
    # Resolve relative Lake paths before changing the working directory.
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-DwarningAsError=true"]
    for mod in DEPENDENCIES:
        name = mod.replace(".", "/") + ".lean"
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(sp.check_output(["git", "show", f"{PUBLISHED}:lean/{name}"], cwd=HERE))
    for mod in MODULES:
        (work / f"{mod}.lean").write_bytes((HERE / f"{mod}.lean").read_bytes())
    modules = DEPENDENCIES + MODULES
    for mod in modules:
        name = mod.replace(".", "/")
        print("Compiling", mod, flush=True)
        sp.run([*lean, "-o", name + ".olean", name + ".lean"], env=env, cwd=work, check=True)

    decls = ["Erdos866PairwiseSums." + name for name in THEOREMS]
    lines = [f"import {mod}" for mod in MODULES] + [f"#print axioms {d}" for d in decls]
    (work / "Audit.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    report = sp.check_output([*lean, "Audit.lean"], env=env, cwd=work, text=True)
    print(report, end="", flush=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for d in decls:
        match = re.search(rf"'{re.escape(d)}' depends on axioms:\s*\[([^\]]*)\]", report)
        if f"'{d}' does not depend on any axioms" in report:
            continue
        if not match or not set(map(str.strip, match[1].split(","))) <= allowed:
            raise SystemExit(f"Check the axiom report for {d}")
    sp.run(["leanchecker", "-v", *modules], env=env, cwd=work, check=True)
    print(f"Verified {len(decls)} declarations and replayed {len(modules)} modules.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
