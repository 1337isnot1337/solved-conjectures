"""Rebuild the extension on the unchanged published module. Run from lean/ under lake env."""

import json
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
    "TriangleEdgeBase",
    "TriangleEdgeStep",
    "TriangleEdgeLow",
    "TriangleEdgeSquare",
    "TriangleEdgeCubic",
    "TriangleEdgeSplit",
    "TriangleEdgeTight",
    "TriangleEdgeBound",
    "TriangleDegreeWeights",
    "TriangleDegreeSum",
    "TriangleFreeThinning",
    "TriangleFreeResidual",
    "TriangleFreeCounts",
    "TriangleFreeTenth",
    "TriangleFreeDegrees",
    "TriangleResidualMoves",
    "TriangleResidualBounds",
    "TriangleResidualTests",
    "TriangleResidualDegrees",
    "TriangleOrder",
)
QUALIFIER = "TriangleFreeIndependenceRatio."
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


AUDIT = (
    "Edge.radziszowskiKreher",
    "Thinning.linear_bound",
    "Thinning.linear_bound_nat",
    "Thinning.four_thirds_of_density",
    "Thinning.four_thirds_of_degree",
    "Thinning.four_thirds_of_order",
    "Moves.transport",
    "Moves.linear_29",
    "Moves.linear_30",
    "Moves.linear_32",
    "Moves.four_thirds_of_excess",
    "Moves.four_thirds_of_degree",
    "Moves.four_thirds_of_order",
    "Moves.four_thirds_of_average",
    "Moves.order_at_29",
    "Moves.four_thirds_of_order_309",
)


def check_source(original):
    """Check the original edge statement, the new constants and the removal of the premise."""
    code = """import TriangleOrder
open Finset SimpleGraph TriangleFreeIndependenceRatio
universe u
example : ∀ (W : Type u) [Finite W] (H : SimpleGraph W) (k : ℕ),
    H.CliqueFree 3 → H.indepNum ≤ k → 6 * Nat.card W ≤ Nat.card H.edgeSet + 13 * k :=
  Edge.radziszowskiKreher

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
"""
    for name, changes in TARGETS.items():
        signature = original.split(f"theorem {name} ", 1)[1].split(":=", 1)[0]
        premise = "(hRK : RadziszowskiKreherBound.{u})"
        if not signature.startswith(premise):
            raise ValueError(f"Unexpected edge premise for {name}")
        signature = signature.removeprefix(premise)
        for old, new in changes:
            if signature.count(old) != 1:
                raise ValueError(f"Unexpected source for {name}")
            signature = signature.replace(old, new)
        args = "hG hdens" if "hdens" in signature else "hG"
        theorem = "Thinning." + name.removesuffix("_of_radziszowskiKreher")
        code += f"\nexample {signature}:=\n  {theorem} {args}\n"
    code += """
example [Nonempty V] [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hd : G.maxDegree ≤ 26) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Thinning.four_thirds_of_degree hG hd

example [Nonempty V] (hG : G.CliqueFree 3) (hn : Fintype.card V ≤ 270) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Thinning.four_thirds_of_order hG hn

open scoped Classical
example (ht : G.CliqueFree 3) (w : ℕ → ℕ) (hw : Antitone w) :
    (∑ I ∈ indepSets G, ∑ v ∈ avail G I, (nbr G I v).card *
      (2 ^ ((nbr G I v).card - 1) - 1) * w ((nbr G I v).card - 1)) ≤
    ∑ J ∈ indepSets G, ∑ v ∈ avail G J,
      ((univ.filter (G.Adj v)).card - (nbr G J v).card) * w (nbr G J v).card :=
  Moves.transport ht w hw

example [Nonempty V] (ht : G.CliqueFree 3) :
    916896 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3648 * (Fintype.card V : ℚ) + 123 * ((∑ v, ((univ.filter (G.Adj v)).card - 29)) : ℕ) :=
  Moves.linear_29 ht

example [Nonempty V] (ht : G.CliqueFree 3) :
    916744 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3644 * (Fintype.card V : ℚ) + 121 * ((∑ v, ((univ.filter (G.Adj v)).card - 30)) : ℕ) :=
  Moves.linear_30 ht

example [Nonempty V] (ht : G.CliqueFree 3) :
    916460 * meanIndepSize G < 650000 * (G.indepNum : ℚ) +
      3635 * (Fintype.card V : ℚ) + 118 * ((∑ v, ((univ.filter (G.Adj v)).card - 32)) : ℕ) :=
  Moves.linear_32 ht

example [Nonempty V] (ht : G.CliqueFree 3)
    (he : 14592 * Fintype.card V + 492 * (∑ v, ((univ.filter (G.Adj v)).card - 29)) ≤
      150688 * G.indepNum) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Moves.four_thirds_of_excess ht he

example [Nonempty V] [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hd : G.maxDegree ≤ 28) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Moves.four_thirds_of_degree ht hd

example [Nonempty V] (ht : G.CliqueFree 3) (hn : Fintype.card V ≤ 299) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Moves.four_thirds_of_order ht hn

example [Nonempty V] [DecidableRel G.Adj] (ht : G.CliqueFree 3)
    (hd : 10 * (∑ v, G.degree v) ≤ 271 * Fintype.card V) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Moves.four_thirds_of_average ht hd

example (ht : G.CliqueFree 3) (ha : G.indepNum ≤ 29) : Fintype.card V ≤ 298 :=
  Moves.order_at_29 ht ha

example [Nonempty V] (ht : G.CliqueFree 3) (hn : Fintype.card V ≤ 309) :
    4 * meanIndepSize G / 3 < (G.indepNum : ℚ) :=
  Moves.four_thirds_of_order_309 ht hn
"""
    for name in AUDIT:
        code += f"#check {QUALIFIER}{name}\n#print axioms {QUALIFIER}{name}\n"
    return code


def check_axioms(output):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in AUDIT:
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
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]), LEAN_NUM_THREADS="1")
    lean = ["lean", "-j1", "-M2500", "-DwarningAsError=true"]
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
    check_axioms(result.stdout)
    print(f"All {len(AUDIT)} theorem types and axiom reports passed.", flush=True)
    env["LEAN_NUM_THREADS"] = "1"
    names = [".".join(f.with_suffix("").parts) for f in files]
    subprocess.run(["leanchecker", "-v", *names], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for {len(names)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="thinning-") as folder:
        verify(Path(folder))
