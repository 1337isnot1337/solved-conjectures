"""Replay GapOL with an offline checkout of twinheterodox/combinatorics-and-probability.

Use Lean 4.35.0 from this repository's lean/ directory:
  lake env python3 ../research/letac-unfair-dice/verify_ol.py /path/to/checkout

Only LightLabel.Symmetric and its dependencies are needed. Their source is
pinned by content, so a source archive at the same revision also works.
No downloaded binaries or build products from the supplied tree are used.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


COMMIT = "7520f4de1644b031ab164fe6f3b81a6daf8699f5"
ORIGINAL = "8048396bb14121500ead1ecf426820c4311e6d4d4623a28b44b134339bdf8ec7"
PORT = "d5696a1c2cdd3f5c6e4771ac9e9248a9d2e0cb38b4d8e7d7833f6bdc47d3d26d"
LOCAL = ("GapExcess", "GapSetup", "GapMatrix", "GapAdvance", "GapConclusion", "GapOL")
CHECK = ["lean", "-j1", "-M3000", "-s64000", "-DwarningAsError=true"]


def digest(files):
    """Hash sorted relative POSIX paths and raw bytes, each NUL-terminated."""
    result = hashlib.sha256()
    for path, source in sorted(files.items()):
        result.update(path.encode() + b"\0" + source + b"\0")
    return result.hexdigest()


def dependencies(root):
    files = {}
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        path = name.replace(".", "/") + ".lean"
        source = (root / path).read_bytes()
        for dep in re.findall(r"^(?:public )?import (LightLabel(?:\.\w+)+)$",
                              source.decode(), re.MULTILINE):
            visit(dep)
        files[path] = source

    visit("LightLabel.Symmetric")
    if len(files) != 52 or digest(files) != ORIGINAL:
        raise SystemExit(f"Expected the 52 pinned sources at {COMMIT}")
    return files


def compatibility(files):
    """Three proof-only adaptations from Lean/Mathlib 4.36 to 4.35."""
    def change(name, old, new):
        path = f"LightLabel/{name}.lean"
        if files[path].count(old.encode()) != 1:
            raise SystemExit(f"Unexpected patch site in {path}")
        files[path] = files[path].replace(old.encode(), new.encode())

    # Renamed strong induction case and reversed coefficient equality.
    change("Letac/Rigid", "| ind k ih =>", "| h k ih =>")
    change("LetacValues/Integral", "simp [coeff_monomial]", "simp")
    change("LetacValues/Integral", "coeff_monomial,Ne.symm ne", "coeff_monomial,ne")
    # Prove evaluation at one by induction in place of two later Mathlib lemmas.
    change("Binary", "  rw [AddMonoidAlgebra.coeff_mul_apply_left,ev,eval₂_eq_smeval,smeval_eq_sum]",
           """  have he : ev f = f.coeff.sum (fun _ x => x) := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    | C_mul_T n a =>
      rw [ev, eval₂_C_mul_T, ← single_eq_C_mul_T]
      simp [-single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
  rw [AddMonoidAlgebra.coeff_mul_apply_left, he]""")
    if digest(files) != PORT:
        raise SystemExit("Unexpected compatibility changes")


def replay(work, files):
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=str(work) + os.pathsep + os.environ["LEAN_PATH"])

    def run(*cmd, capture=False):
        return subprocess.run(cmd, cwd=work, env=env, check=True,
                              stdout=subprocess.PIPE if capture else None, text=True).stdout

    if "version 4.35.0," not in run("lean", "--version", capture=True):
        raise SystemExit("Use this repository's Lean 4.35.0 environment")
    modules = []
    for path, source in files.items():
        target = work / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
        name = path[:-5].replace("/", ".")
        print("Checking", name, flush=True)
        run(*CHECK, "-o", path[:-5] + ".olean", path)
        modules.append(name)

    names = ["LetacGapExcess.OL." + s for s in ("exists_setup", "gap_excess", "no_successor")]
    audit = "import GapOL\n" + "".join(f"#print axioms {n}\n" for n in names)
    (work / "Audit.lean").write_text(audit)
    reports = run(*CHECK, "Audit.lean", capture=True).splitlines()
    for report in reports:
        print(report, flush=True)
    if reports != [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]:
        raise SystemExit("Unexpected axiom audit")
    # A single prefix lets leanchecker discover the entire external namespace
    # without rescanning Mathlib separately for every external file.
    output = run("leanchecker", "-v", "LightLabel", *LOCAL, capture=True)
    print(output, end="")
    if sorted(output.splitlines()) != sorted("replaying " + m for m in modules):
        raise SystemExit("Unexpected set of replayed modules")
    print(f"Replayed {len(modules)} modules and checked all three axiom reports.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help=f"external checkout at {COMMIT}")
    args = parser.parse_args()
    files = dependencies(args.checkout / "letac-one-lighter-label" / "lean")
    compatibility(files)
    for name in LOCAL:
        path = name + ".lean"
        files[path] = Path(__file__).with_name(path).read_bytes()
    with tempfile.TemporaryDirectory() as work:
        replay(Path(work), files)


if __name__ == "__main__":
    main()
