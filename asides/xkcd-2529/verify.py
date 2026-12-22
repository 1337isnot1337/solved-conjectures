"""Check the recorded sources and audit obligations. Optionally recompile and replay Lean."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = "Conjectures.Asides.Xkcd2529"
# Ordered lists of path digests. The second revision admits primes in required names.
INPUTS = {
    "242aebc8e07a973022fca07272e0315dde8df20808e1133c0f20645591ba9725": "December 16",
    "40d9f35928753e932a817b135372824d48cbe697fe99e7357c1d19d3e9cea77d": "after PR #2619",
}
NAMES = "7cde1c0af7d67b70a1912ad3144cb8fb1b494f55cded3dd842ba552d30d2e39d"
AUDIT = "fa29bf06375146c4be4dbd651f3cf70856d8875e15b15bb9898e29a661c7bfbc"


def check_inputs():
    lean = ROOT / "lean"
    sources = list((lean / "Conjectures/Asides").glob("Xkcd2529*.lean"))
    if len(sources) != 178:
        raise SystemExit(f"Expected 178 Lean files, found {len(sources)}")
    paths = sources + [ROOT / name for name in (
        "lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.toml",
        "scripts/audit_lean_all_owned.py", "scripts/replay_lean.py",
        "scripts/verify_lean_target.py",
    )]
    digest = hashlib.sha256()
    for path in sorted(paths):
        file_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        name = path.relative_to(ROOT).as_posix()
        digest.update(f"{file_hash}  {name}\n".encode())
    revision = INPUTS.get(digest.hexdigest())
    if revision is None:
        raise SystemExit("Unrecognized proof or checker inputs. See README.md for the pinned revision.")

    raw = (HERE / "endpoints.txt").read_bytes()
    if hashlib.sha256(raw).hexdigest() != NAMES:
        raise SystemExit("The required names differ from the December 16 audit.")
    names = raw.decode().splitlines()
    sys.path.insert(0, str(ROOT / "scripts"))
    import audit_lean_all_owned as audit
    import replay_lean as replay

    modules, _ = replay.replay_plan(lean, [], TARGET)
    expected = {p.relative_to(lean).with_suffix("").as_posix().replace("/", ".") for p in sources}
    if set(modules) != expected:
        raise SystemExit("The imports differ from the recorded module set.")
    source = audit.audit_source(sorted(modules), names, [])
    if hashlib.sha256(source.encode()).hexdigest() != AUDIT:
        raise SystemExit("The generated Lean audit differs from the original.")
    print(f"Matched {len(paths)} inputs ({revision}) and the original {len(names)}-name audit.")
    print("File and audit-source check only. No Lean build or replay in this step.", flush=True)
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", metavar="OUTPUT", type=Path,
                        help="build, audit and replay the Lean target, saving logs in OUTPUT")
    args = parser.parse_args()
    names = check_inputs()
    if args.rebuild is None:
        return
    cmd = [sys.executable, "-B", str(ROOT / "scripts/verify_lean_target.py"),
           "--root", TARGET, "--out", str(args.rebuild.resolve())]
    for name in names:
        cmd.extend(["--require", name])
    subprocess.run(cmd, cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
