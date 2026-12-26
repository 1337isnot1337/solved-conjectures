"""From lean/ run lake env python3 -I -B ../research/boyer-zero-forcing/verify_five.py."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = """
BoyerForts FortForcing FortPath
FortJensen FortLogJensen FortSample FortFiveRate FortFiveLog FortFiveLow
MoonMoserSets FortPartition FortCut FortConflict FortBridge
FortOmissions FortHighRate FortEntropy FortFiveHigh BoyerDegreeFive
""".split()
LEAN = ["lean", "-s64000", "-j1", "-M3400", "-DwarningAsError=true"]
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Check the full conclusions against the operations in the source problem.
AUDIT = """import BoyerDegreeFive
open SimpleGraph Boyer
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (hd : ∀ v, 5 ≤ G.degree v) (k : ℕ)
example : z G k ≤ z (pathGraph (Fintype.card V)) k := degree_five_path G hd k
example : (Fintype.card V - k).choose k ≤ (blockedSets G k).card :=
  degree_five_count G hd k
example (hk : 0 < k) (hle : 2*k ≤ Fintype.card V) :
    z G k + (Fintype.card V - k - 1).choose (k-1) ≤ z (pathGraph (Fintype.card V)) k :=
  degree_five_gap G hd hk hle
example (hk : 0 < k) (hle : 2*k ≤ Fintype.card V) :
    z G k < z (pathGraph (Fintype.card V)) k := degree_five_strict G hd hk hle
"""


def verify(work):
    package = Path.cwd()
    version = (package / "lean-toolchain").read_text().strip()
    installed = subprocess.check_output(["lean", "--version"], text=True)
    manifest = json.loads((package / "lake-manifest.json").read_text())
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if version != "leanprover/lean4:v4.35.0" or "version 4.35.0," not in installed:
        raise SystemExit("Run under the pinned Lean 4.35.0 toolchain.")
    if rev != MATHLIB:
        raise SystemExit("Unexpected Mathlib revision.")
    packages = package / manifest["packagesDir"]
    deps = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
            if p and Path(p).resolve().is_relative_to(packages.resolve())]
    if not deps:
        raise SystemExit("Run under lake env from lean/ with Mathlib built.")
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=os.pathsep.join([str(work)] + deps))
    print(f"Lean 4.35.0, Mathlib {rev}", flush=True)
    names = []
    for name in MODULES:
        src = name + ".lean"
        shutil.copyfile(HERE / src, work / src)
        ns = "MoonMoserSets" if name == "MoonMoserSets" else "Boyer"
        public = re.findall(r"^(?:@\[simp\] )?(?:theorem|lemma) (\w+)",
                            (work / src).read_text(), re.M)
        names.extend(f"{ns}.{decl}" for decl in public)
        print("Checking", name, flush=True)
        subprocess.run(LEAN + ["-o", name + ".olean", src], cwd=work, env=env, check=True)
    if len(set(names)) != len(names) or len(names) != 32:
        raise SystemExit("Check the list of public declarations.")
    audit = AUDIT + "".join(f"#print axioms {name}\n" for name in names)
    (work / "Audit.lean").write_text(audit)
    result = subprocess.run(LEAN + ["Audit.lean"], cwd=work, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end="")
    result.check_returncode()
    for name in names:
        line = re.search(rf"^'{re.escape(name)}' (.+)$", result.stdout, re.M)
        if line and line[1] == "does not depend on any axioms":
            continue
        match = line and re.fullmatch(r"depends on axioms: \[([^]]*)\]", line[1])
        if not match or set(match[1].split(", ")) - ALLOWED:
            raise SystemExit(f"Unexpected axiom report for {name}")
    print(f"Checked four signatures and {len(names)} axiom reports.", flush=True)
    subprocess.run(["leanchecker", "-v", *MODULES], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for {len(MODULES)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        verify(Path(tmp))
