"""Run from lean/ with lake env python3. Rebuild in a fresh directory."""

import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PUBLISHED = "e7623cef6c2ce324007221c367b67f6ec15c78ed"
DEPENDENCIES = (
    "Conjectures.ConwayNinetyNineTransport.Basic",
    "Conjectures.ConwayNinetyNineTransport.Levels",
    "Conjectures.ConwayNinetyNineTransport.Exceptional",
    "Conjectures.ConwayNinetyNineTransport.Unordered",
    "Conjectures.ConwayNinetyNineTransport.Ordered",
)
MODULES = ("SquareSpans", "SquareDimensions", "Defects", "Parity")
THEOREMS = (
    "mem_across",
    "first_sum",
    "second_sum",
    "max_edge",
    "neg_orth",
    "peak_zero",
    "orthogonal_zero",
    "off_dart",
    "rev_dart",
    "dart_row",
    "squares_le",
    "dot_dart",
    "span_eq",
    "signed_span",
    "alternating_span",
    "half_card",
    "edges_rank",
    "kernel_rank",
    "relation",
    "point_eq",
    "detect",
    "skew_nullity",
    "symm_nullity",
    "ranks",
    "signed_dimension",
    "alternating_dimension",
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
            folder = HERE / "defects" if module in {"Defects", "Parity"} else HERE
            path.write_bytes((folder / name).read_bytes())
        print("Compiling", module, flush=True)
        sp.run([*lean, "-o", str(path.with_suffix(".olean")), name], cwd=work, env=env, check=True)

    names = ["ConwayNinetyNineTransport.SquareSpans." + name for name in THEOREMS]
    names.extend([
        "Conway99.Transport.square_mass",
        "Conway99.Transport.square_defects",
        "Conway99.Transport.forced_reversal",
        "Conway99.Transport.Parity.both_parities",
        "ConwayNinetyNineTransport.dart_parities",
    ])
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
