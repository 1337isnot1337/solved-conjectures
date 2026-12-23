"""Rebuild the extension on the unchanged published module. Run from lean/ under lake env."""

import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "771568fb6027580e55cb890dc08eb4b76682cced"
SOURCE = Path("Conjectures/TriangleFreeIndependenceRatio.lean")
MODULES = (
    "TriangleFreeThinning",
    "TriangleFreeResidual",
    "TriangleFreeCounts",
    "TriangleFreeTenth",
)
QUALIFIER = "TriangleFreeIndependenceRatio.Thinning."
TARGETS = {
    "linear_bound_of_radziszowskiKreher": (
        ("289 *", "1480 *"),
        ("(Fintype.card V : ℚ) + 208", "7 * (Fintype.card V : ℚ) + 1040"),
    ),
    "linear_bound_nat_of_radziszowskiKreher": (
        ("289 *", "1480 *"),
        ("Fintype.card V + 208", "7 * Fintype.card V + 1040"),
    ),
    "four_thirds_of_density_of_radziszowskiKreher": (("(4 : ℚ) / 35", "(1 : ℚ) / 10"),),
}


def check_source(original):
    """Turn the published types into examples changing just the constants."""
    code = """import TriangleFreeTenth
open Finset SimpleGraph TriangleFreeIndependenceRatio
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
"""
    for name, changes in TARGETS.items():
        signature = original.split(f"theorem {name} ", 1)[1].split(":=", 1)[0]
        for old, new in changes:
            if signature.count(old) != 1:
                raise ValueError(f"Unexpected source for {name}")
            signature = signature.replace(old, new)
        args = "hRK hG hdens" if "hdens" in signature else "hRK hG"
        code += f"\nexample {signature}:=\n  {QUALIFIER}{name} {args}\n"
    return code


def check_axioms(output):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in TARGETS:
        term = re.escape(QUALIFIER + name)
        match = re.search(rf"'{term}' depends on axioms:\s*\[([^\]]+)\]", output)
        if not match or not {s.strip() for s in match[1].split(",")} <= allowed:
            raise ValueError(f"Missing or unexpected axiom report for {name}")


def verify(work):
    original = subprocess.check_output(
        ["git", "show", f"{BASE}:lean/{SOURCE}"], cwd=ROOT, text=True
    )
    (work / SOURCE.parent).mkdir()
    (work / SOURCE).write_text(original, encoding="utf-8")
    for name in MODULES:
        shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
    (work / "Check.lean").write_text(check_source(original), encoding="utf-8")

    # The dependency paths must not include an old build of a project module.
    package = Path.cwd()
    for filename in ("lean-toolchain", "lake-manifest.json"):
        if (package / filename).read_bytes() != (ROOT / "lean" / filename).read_bytes():
            raise SystemExit(f"Unexpected {filename}. Run under lake env from lean/.")
    packages = (package / ".lake" / "packages").resolve()
    deps = [
        str(Path(p).resolve())
        for p in os.environ["LEAN_PATH"].split(os.pathsep)
        if Path(p).resolve().is_relative_to(packages)
    ]
    if not deps:
        raise SystemExit("Missing dependency paths. Run under lake env from lean/.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    files = [SOURCE, *(Path(f"{name}.lean") for name in MODULES)]
    for file in files:
        print("Checking", file, flush=True)
        result = subprocess.run(
            [*lean, "-o", file.with_suffix(".olean"), file],
            cwd=work,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if file.stem == MODULES[-1]:
            check_axioms(result.stdout)
    subprocess.run([*lean, "Check.lean"], cwd=work, env=env, check=True)
    print("All three updated types match. The edge bound is still a hypothesis.", flush=True)
    env["LEAN_NUM_THREADS"] = "1"
    names = [".".join(f.with_suffix("").parts) for f in files]
    subprocess.run(["leanchecker", "-v", *names], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for {len(names)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="thinning-") as folder:
        verify(Path(folder))
