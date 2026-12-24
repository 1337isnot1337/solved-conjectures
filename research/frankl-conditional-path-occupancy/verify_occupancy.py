"""Run from lean/ with lake env python3. Rebuild in a fresh directory."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = (
    "PathWords",
    "PathFibres",
    "PathExamples",
)
THEOREMS = (
    "push_zero",
    "push_succ",
    "bit_push",
    "valid_push",
    "split_words",
    "count_eq",
    "total_eq",
    "eleven_table",
    "fourteen_table",
    "count_adjacent",
    "count_empty",
    "remove_first",
    "propagate",
    "half_bound",
    "strict_bound",
    "local_rule",
    "gate_increasing",
    "neighboring",
    "completion_iff",
    "ways_eq",
    "boundary",
    "path_pair",
    "half",
    "strict",
    "eleven",
    "fourteen",
    "sixteen",
    "line_corridor",
    "outer_bits",
    "outer_test",
    "line_count",
    "lower_table",
    "line_bipartite",
    "shorter_paths",
    "middle_attained",
    "guarantee_of_bound",
    "half_iff",
    "strict_iff",
)


def verify(work):
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    modules = MODULES
    for module in modules:
        name = module.replace(".", "/") + ".lean"
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes((HERE / name).read_bytes())
        print("Compiling", module, flush=True)
        sp.run([*lean, "-o", str(path.with_suffix(".olean")), name], cwd=work, env=env, check=True)

    names = ["PathOccupancy." + name for name in THEOREMS]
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
