"""Run in the repository's lean/ directory with lake env python3."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("FivePosition",)
THEOREMS = (
    "pair_cancel",
    "twice_zero",
    "vanish",
    "cancellation_iff",
    "integer_vanish",
)


def verify(work):
    # Resolve relative Lake paths before changing the working directory.
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-DwarningAsError=true"]
    for mod in MODULES:
        (work / f"{mod}.lean").write_bytes((HERE / f"{mod}.lean").read_bytes())
    modules = MODULES
    for mod in modules:
        name = mod.replace(".", "/")
        print("Compiling", mod, flush=True)
        sp.run([*lean, "-o", name + ".olean", name + ".lean"], env=env, cwd=work, check=True)

    decls = ["EdgeReconstruction.FivePosition." + name for name in THEOREMS]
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
    print(f"Verified {len(decls)} declarations and replayed FivePosition.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
