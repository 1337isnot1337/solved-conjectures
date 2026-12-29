"""Check the two analytic supplements on the pinned mission toolchain."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from check_external_proofs import PROOFS, ROOT, check_axioms, compile_lean, lean_env
from sync import compatibility

SERIES = "Prove2MeDvoretzkyErdosSeries"
AREA = "Prove2MeErdosLemniscate"
FREQUENCIES = "random-fourier-series-full-dimensional-fibers"
RESULTS = ("monomial_admissible", "monomial_integral", "degree_one_integral",
           "integrable_weight", "shifted_admissible", "disk_bound",
           "improves", "half_shift", "quarter_shift")


def audit_source(series=True, area=True):
    lines = []
    if area:
        lines.append("import lemniscate_shift")
    if series:
        lines.extend(["import explicit_majorant", f"open Filter Topology {SERIES}"])
        lines.extend(series_goals())
    if area:
        lines.extend(f"#print axioms {AREA}.Counterexample.{name}" for name in RESULTS)
    return "\n".join(lines) + "\n"


def series_goals():
    # Check the exact types without importing the challenge files.
    lines = []
    for slug, name in [(FREQUENCIES, "distinct_integer_frequencies"), ("goal", "explicit_majorant")]:
        path = ROOT / "missions" / "dvoretzky-erdos-random-power-series" / f"{slug}.lean"
        theorem = f"{SERIES}.{name}"
        _, body = path.read_text(encoding="utf-8").split(f"theorem {theorem}", 1)
        if not body.rstrip().endswith(":= by sorry"):
            raise ValueError(f"Unexpected goal format in {path}")
        binders, conclusion = body.rstrip().removesuffix(":= by sorry").split(":\n", 1)
        lines.append(f"example : ∀ {binders.strip()},\n{conclusion} := @{theorem}")
        lines.append(f"#print axioms {theorem}")
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", nargs="?", choices=("series", "area", "both"), default="both")
    target = parser.parse_args().target
    series, area = target != "area", target != "series"
    print("Checking Mathlib", compatibility()[0], flush=True)
    with tempfile.TemporaryDirectory(prefix="analytic-proofs-") as tmp:
        build = Path(tmp)
        (build / "Definitions").mkdir()
        env = lean_env(build)
        modules = []
        if series:
            modules.extend([f"Definitions.Def_{SERIES}", "distinct_integer_frequencies", "explicit_majorant"])
        if area:
            modules.extend([f"Definitions.Def_{AREA}", "lemniscate_shift"])
        for name in modules:
            rel = Path(*name.split(".")).with_suffix(".lean")
            source = (ROOT if rel.parent.name == "Definitions" else PROOFS) / rel
            target = build / rel
            target.write_bytes(source.read_bytes())
            flags = ["-DwarningAsError=true"] if name in ("explicit_majorant", "lemniscate_shift") else []
            print("Compiling", name, flush=True)
            compile_lean(build, env, target, *flags, "-o", str(target.with_suffix(".olean")))
        audit = build / "Audit.lean"
        audit.write_text(audit_source(series, area), encoding="utf-8")
        try:
            result = compile_lean(build, env, audit, capture_output=True)
        except subprocess.CalledProcessError as error:
            print(error.stdout)
            raise
        reports = [line for line in result.stdout.splitlines() if "axioms" in line]
        if len(reports) != 2 * series + len(RESULTS) * area:
            raise ValueError(result.stdout)
        for report in reports:
            check_axioms(report, report.split()[0])
        for name in modules:
            print("Replaying", name, flush=True)
            subprocess.run(["leanchecker", name], cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
