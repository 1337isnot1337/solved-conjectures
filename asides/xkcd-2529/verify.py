"""Match the original inputs, optionally recheck the complete marble-walk import closure."""
import argparse
import hashlib
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TARGET = "Conjectures.Asides.Xkcd2529"
INPUTS = "242aebc8e07a973022fca07272e0315dde8df20808e1133c0f20645591ba9725"
ENDPOINTS = (
    "law_formula", "mean_formula", "Polynomial.matrix_law", "illustrated",
    "logarithmic_lower", "uniform_exponential", "uniform_ratio",
    "Quantitative.conditional", "Approx.uniform_grouping",
)


def check_inputs():
    paths = list((ROOT / "lean/Conjectures/Asides").glob("Xkcd2529*.lean"))
    if len(paths) != 178:
        raise SystemExit(f"Expected 178 Lean files, found {len(paths)}")
    paths.extend(ROOT / name for name in (
        "lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.toml",
        "scripts/audit_lean_all_owned.py", "scripts/replay_lean.py",
        "scripts/verify_lean_target.py",
    ))
    digest = hashlib.sha256()
    for path in sorted(paths, key=lambda p: p.relative_to(ROOT).as_posix()):
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        name = path.relative_to(ROOT).as_posix()
        digest.update(f"{file_hash}  {name}\n".encode())
    if digest.hexdigest() != INPUTS:
        raise SystemExit("The inputs differ from the December 16 check. See README.md for the pinned revision.")
    print(f"Matched {len(paths)} inputs. This checks files only.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", metavar="OUTPUT", type=Path,
                        help="build, audit and replay the Lean target, saving logs in OUTPUT")
    args = parser.parse_args()
    check_inputs()
    if args.rebuild is None:
        return
    cmd = [sys.executable, "-B", str(ROOT / "scripts/verify_lean_target.py"),
           "--root", TARGET, "--out", str(args.rebuild.resolve())]
    for endpoint in ENDPOINTS:
        cmd.extend(["--require", "MarbleWalk." + endpoint])
    subprocess.run(cmd, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
