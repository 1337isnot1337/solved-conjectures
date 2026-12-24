"""Run from lean/ with lake env python3. Rebuild in a fresh directory."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
DEPENDENCIES = (
    "Conjectures.FiscusGridGame",
)
MODULES = ("Saturation", "PackingExample")
THEOREMS = (
    "cost_le",
    "gamma_le",
    "minimum",
    "gamma_bounds",
    "mass",
    "full_mass",
    "column",
    "projection",
    "weighted",
    "uniform",
    "vizing",
    "equality",
    "join_of_equality",
    "strict",
    "corona_gamma",
    "envelope_mem",
    "center_count",
    "packing_max",
    "corona_strict",
)


def verify(work):
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    modules = DEPENDENCIES + MODULES
    for module in modules:
        name = module.replace(".", "/") + ".lean"
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if module in DEPENDENCIES:
            path.write_bytes((LEAN / name).read_bytes())
        else:
            path.write_bytes((HERE / name).read_bytes())
        print("Compiling", module, flush=True)
        sp.run([*lean, "-o", str(path.with_suffix(".olean")), name], cwd=work, env=env, check=True)

    names = ["VizingSaturation." + name for name in THEOREMS]
    lines = [f"import {m}" for m in MODULES] + [f"#print axioms {d}" for d in names]
    (work / "Audit.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    report = sp.check_output([*lean, "Audit.lean"], env=env, cwd=work, text=True)
    print(report, end="", flush=True)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for d in names:
        if f"'{d}' does not depend on any axioms" in report:
            continue
        match = re.search(rf"'{re.escape(d)}' depends on axioms:\s*\[([^\]]*)\]", report)
        if not match or not set(map(str.strip, match[1].split(","))) <= allowed:
            raise SystemExit(f"Check the axiom report for {d}")
    sp.run(["leanchecker", "-v", *modules], cwd=work, env=env, check=True)
    print(f"Verified {len(names)} theorems and replayed {len(modules)} modules.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
