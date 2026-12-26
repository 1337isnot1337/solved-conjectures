"""Run under the repository's Lean package with lake env python3 -I -B."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

AUDIT = """import TwinRepresentatives
open SimpleGraph
example {V ι τ : Type*} [Finite ι] (G : SimpleGraph V) {k : ℕ}
    (hmax : Maximal (fun J : SimpleGraph V => J.CliqueFree k) G)
    (B : ι → Finset V) (hne : ∀ i, (B i).Nonempty)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsingle : ∀ i, ∀ x ∈ B i, ∀ y, G.neighborSet x = G.neighborSet y → x = y)
    (H : SimpleGraph τ) (T : V → τ)
    (hedge : ∀ ⦃x y⦄, G.Adj x y → H.Adj (T x) (T y))
    (hfull : ∀ i, ∀ x ∈ B i, ∀ y ∉ B i, H.Adj (T x) (T y) → G.Adj x y) :
    ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ Function.Injective (fun i => T (f i)) :=
  TwinRepresentatives.exists_distinct_types G hmax B hne hdis hsingle H T hedge hfull
#print axioms TwinRepresentatives.exists_distinct_types
"""


def verify(work):
    src = Path(__file__).resolve().with_name("TwinRepresentatives.lean")
    shutil.copyfile(src, work / src.name)
    env = os.environ.copy()
    paths = [work, *map(Path, env["LEAN_PATH"].split(os.pathsep))]
    env["LEAN_PATH"] = os.pathsep.join(str(p.resolve()) for p in paths)
    env["LEAN_NUM_THREADS"] = "1"

    def run(*cmd):
        result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            print(result.stdout, end="")
            result.check_returncode()
        return result.stdout

    print(run("lean", "--version").strip())
    lean = ["lean", "-j1", "-M2600", "-DwarningAsError=true"]
    print(run(*lean, "-o", "TwinRepresentatives.olean", src.name), end="")
    (work / "Audit.lean").write_text(AUDIT, encoding="utf-8")
    report = run(*lean, "Audit.lean")
    print(report, end="")
    match = re.fullmatch(
        r"'TwinRepresentatives\.exists_distinct_types' depends on axioms:\s*\[([^]]*)\]",
        report.strip(),
    )
    expected = {"propext", "Classical.choice", "Quot.sound"}
    if not match or set(re.split(r",\s*", match[1])) != expected:
        raise SystemExit("unexpected axiom report")
    print(run("leanchecker", "-v", "TwinRepresentatives"), end="")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
