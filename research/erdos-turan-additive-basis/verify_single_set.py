"""Run from lean/ with lake env python3. Rebuild in a fresh directory."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PUBLISHED = "881379f2e434ec64d831e08d3cca420ffdb59c87"
DEPENDENCIES = (
    "Conjectures.ErdosTuranReflectedPatterns",
)
MODULES = (
    "Payload",
    "Tags",
    "MixedTransfer",
    "AffineCopies",
    "SingleSet",
)
THEOREMS = (
    "spread_zero",
    "spread_step",
    "spread_digit",
    "spread_lt",
    "center_lt",
    "cover",
    "large_fiber",
    "pascal_bound",
    "word_step",
    "peel",
    "recover",
    "unordered",
    "stamp_recover",
    "label_interval",
    "label_lt",
    "label_injective",
    "sources",
    "self_cap",
    "label_bound",
    "stamp_bound",
    "consecutive",
    "cap_attained",
    "choose_pattern",
    "interval_transfer",
    "prefix_many",
    "dense_residue",
    "lift_count",
    "limit_eq",
    "affine_scale",
    "limit_mono",
    "choose_scale",
    "scale_bound",
    "simultaneous",
    "rep_mono",
    "containing_copy",
    "pool_infinite",
    "copy_one_zero",
    "quantitative_reflected_patterns",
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
            path.write_bytes(sp.check_output(["git", "show", f"{PUBLISHED}:lean/{name}"], cwd=HERE))
        else:
            path.write_bytes((HERE / name).read_bytes())
        print("Compiling", module, flush=True)
        sp.run([*lean, "-o", str(path.with_suffix(".olean")), name], cwd=work, env=env, check=True)

    names = ["ErdosTuranReflectedPatterns.Quantitative." + name for name in THEOREMS]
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
