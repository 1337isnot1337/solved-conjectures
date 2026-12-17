#!/usr/bin/env python3
"""Check the checked-in Féray statements using the repository Lean toolchain.

Run the scoped Féray verifier first. No Prove2Me service or credentials are
used. Import the conclusion module in place of the umbrella Mathlib import.
"""
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "integrations" / "prove2me"
MISSION = INTEGRATION / "missions" / "feray-conjugate-power-mixing"
NS = "FerayConjugatePowerWord.Mixture"
POSTED = "Prove2MeConjugatePower"
DEFINITIONS = (
    "wordMass", "wordTV", "cycleLength", "markedCycleCDF",
    "rankedCycles", "unitUniform", "stickWeights", "rankedSticks",
)
STATEMENTS = (
    ("goal", "total_variation_mixing", ""),
    ("mixing-rate", "sharp_rate", ""),
    ("marked-cycle-uniform", "marked_cycle_uniform", " x"),
    ("ranked-cycles-poisson-dirichlet", "ranked_cycles_poisson_dirichlet", " f"),
)


def readback():
    definitions = (INTEGRATION / "Definitions" / f"Def_{POSTED}.lean").read_text()
    if not definitions.startswith("import Mathlib\n"):
        raise ValueError("Review the posted definition imports")
    yield definitions.replace("import Mathlib", "import Conjectures.FerayWordConclusions", 1)
    yield f"example {{n : ℕ}} (s t : {POSTED}.Perm n) : {POSTED}.word s t = s * t * s^2 * t^2 := rfl"
    for name in DEFINITIONS:
        yield f"example : @{POSTED}.{name} = @{NS}.{name} := rfl"
    for filename, name, args in STATEMENTS:
        source = (MISSION / f"{filename}.lean").read_text().strip()
        preamble = f"import Definitions.Def_{POSTED}\n"
        hole = ":= by sorry"
        if (not source.startswith(preamble) or not source.endswith(hole)
                or source.count("theorem ") != 1 or f"theorem {POSTED}.{name} " not in source):
            raise ValueError(f"Review the posted theorem in {filename}.lean")
        statement = source.removeprefix(preamble).removesuffix(hole)
        yield f"{statement}:= {NS}.{name}{args}"


def main():
    with tempfile.TemporaryDirectory(dir=ROOT / "lean" / ".lake") as folder:
        path = Path(folder) / "FerayStatements.lean"
        path.write_text("\n\n".join(readback()) + "\n")
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-M4500", "-DwarningAsError=true", str(path)],
            cwd=ROOT / "lean", check=True,
        )
    print("PASS: exact word, eight definition identities and four posted statements")


if __name__ == "__main__":
    main()
