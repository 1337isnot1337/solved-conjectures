"""Rebuild and replay the standalone odd-cycle proof. Run under lake env."""
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "771568fb6027580e55cb890dc08eb4b76682cced"
PREFIX = Path("Conjectures/Erdos609ShortOddCycles")
SUPPORT = ("Tensor", "Graph", "Clifford", "Blocks", "Cauchy", "Dimension", "Labels", "Construction")
LOCAL = ("Erdos609Moment", "Erdos609Estimates", "Erdos609Weights", "Erdos609Centered", "Erdos609Full")
BOUNDS = {
    "32": "32 * k ^ 2",
    "refined": "min (32 * k ^ 2) (24 * k ^ 2 + 104 * k)",
}
TARGETS = {
    "exists_short_odd_cycle_of_cover": "k hk hV G hcover",
    "erdos609_short_odd_cycle": "k hk hV C",
}


def original(module):
    obj = f"{BASE}:lean/{PREFIX}/{module}.lean"
    return subprocess.check_output(["git", "show", obj], cwd=ROOT, text=True)


def check_statements():
    """Use the published types verbatim with only the length bound changed."""
    main = original("Main")
    code = "import Erdos609Full\nopen SimpleGraph Erdos609ShortOddCycles\n"
    for name, args in TARGETS.items():
        signature = main.split(f"theorem {name} ", 1)[1].split(":=", 1)[0]
        if signature.count("16384 * k ^ 2") != 1:
            raise RuntimeError(f"Unexpected original statement for {name}")
        for suffix, bound in BOUNDS.items():
            goal = signature.replace("16384 * k ^ 2", bound)
            code += f"\nexample {goal}:=\n  {name}_{suffix} {args}\n"
    return code


def check_axioms(output):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in TARGETS:
        for suffix in BOUNDS:
            full = f"Erdos609ShortOddCycles.{name}_{suffix}"
            match = re.search(rf"'{re.escape(full)}' depends on axioms:\s*\[([^\]]*)\]", output)
            if not match or not {s.strip() for s in match[1].split(",")} <= allowed:
                raise RuntimeError(f"Missing or unexpected axiom report for {full}")


def verify(work):
    (work / PREFIX).mkdir(parents=True)
    modules = [PREFIX / name for name in SUPPORT]
    for module in modules:
        (work / module.with_suffix(".lean")).write_text(original(module.name), encoding="utf-8")
    subprocess.run(["git", "apply", "--no-index", HERE / "support.patch"],
                   cwd=work, check=True)
    for name in LOCAL:
        shutil.copyfile(HERE / f"{name}.lean", work / f"{name}.lean")
        modules.append(Path(name))
    (work / "Check.lean").write_text(check_statements(), encoding="utf-8")

    # Only the pinned dependency builds and the fresh objects are visible.
    packages = ROOT / "lean" / ".lake" / "packages"
    deps = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
            if Path(p).resolve().is_relative_to(packages)]
    if not deps:
        raise SystemExit("Run from lean/ with lake env python3 and the pinned dependencies.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]), LEAN_NUM_THREADS="2")
    lean = ["lean", "-j2", "-M4500", "-DwarningAsError=true"]
    for module in modules:
        print("Checking", module, flush=True)
        result = subprocess.run([*lean, "-o", module.with_suffix(".olean"),
                                 module.with_suffix(".lean")], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if result.stdout:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        if module.name == "Erdos609Full":
            check_axioms(result.stdout)
    subprocess.run([*lean, "Check.lean"], cwd=work, env=env, check=True)
    print("All four statements match the published types with the new length bounds.", flush=True)
    env["LEAN_NUM_THREADS"] = "1"
    targets = [".".join(m.parts) for m in modules]
    subprocess.run(["leanchecker", "-v", *targets], cwd=work, env=env, check=True)
    print(f"Kernel replay passed for {len(targets)} modules.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="erdos609-") as directory:
        verify(Path(directory))
