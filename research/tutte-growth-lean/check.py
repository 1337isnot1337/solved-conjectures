"""Check the candidate against the repository's Lean environment in a fresh directory."""

from graphlib import TopologicalSorter
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SCRIPTS = REPO / "scripts"
sys.path.insert(0, str(SCRIPTS))

import audit_lean_all_owned as audit
import replay_lean as replay

ROOT = "Conjectures.TutteGrowth"
REQUIRED = [
    "TutteGrowth.cs_split",
    "TutteGrowth.hull",
    "TutteGrowth.Z_pos",
    "TutteGrowth.pP_pos",
    "TutteGrowth.pR_le",
    "TutteGrowth.root_step",
    "TutteGrowth.root_step_bridge",
    "TutteGrowth.root_step_decay",
    "TutteGrowth.rootMap_error",
    "TutteGrowth.response_mono",
    "TutteGrowth.fixed_unique_below",
    "TutteGrowth.fixed_unique",
    "TutteGrowth.leastRoot_spec",
    "TutteGrowth.leastRoot_le",
    "TutteGrowth.tree_squeeze",
    "TutteGrowth.leastRoot_endpoint",
    "TutteGrowth.pressure_factor_pos",
    "TutteGrowth.Geometry.stay",
    "TutteGrowth.Geometry.move",
    "TutteGrowth.Marks.stay",
    "TutteGrowth.Marks.move",
    "TutteGrowth.Marks.star",
    "TutteGrowth.Marks.valid",
    "TutteGrowth.Marks.step_error",
    "TutteGrowth.Regime.stable",
    "TutteGrowth.Regime.iteration",
    "TutteGrowth.Regime.local_limit",
    "TutteGrowth.Regime.ordinary_limit",
    "TutteGrowth.geometry_of_girth",
    "TutteGrowth.Regime.regular_limit",
]


def verify(work):
    shutil.copytree(HERE / "Conjectures", work / "Conjectures")
    shutil.copyfile(REPO / "lean/lean-toolchain", work / "lean-toolchain")
    build = work / ".lake/build/lib/lean"
    build.mkdir(parents=True)
    project = (REPO / "lean/.lake/build/lib/lean").resolve()
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    search = [str(build)] + [str(p) for p in paths if p != project]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_NUM_THREADS="1")

    def run(*cmd, **kwargs):
        return subprocess.run(cmd, cwd=work, env=env, check=True, **kwargs)

    run("lean", "--version")
    files = {
        ".".join(path.relative_to(work).with_suffix("").parts): path
        for path in sorted((work / "Conjectures").rglob("*.lean"))
    }
    modules = sorted(replay.local_closure(work, {ROOT}))
    if set(modules) != files.keys():
        raise ValueError("Some candidate modules are outside the root import closure")
    dependencies = {m: set(replay.imports_of(files[m])) & files.keys() for m in modules}
    lean = ["lean", "-j1", "-DmaxHeartbeats=200000", "-DwarningAsError=true"]
    for m in TopologicalSorter(dependencies).static_order():
        source = files[m].relative_to(work)
        target = build / source.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        print("Checking", m, flush=True)
        run(*lean, "-o", target, source)

    spec = {"modules": modules, "required": REQUIRED, "legacy_prefixes": []}
    modern = {m: next(replay.header_tokens(files[m].read_text()), None) == "module"
              for m in modules}
    script = work / "Audit.lean"
    script.write_text(audit.audit_source(modules, REQUIRED, []))
    result = run(*lean, script, text=True, stdout=subprocess.PIPE)
    print(audit.validate_log(result.stdout, spec, modern)["summary"], flush=True)
    run(sys.executable, "-B", SCRIPTS / "replay_lean.py", "--lean-dir", work, "--root", ROOT)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tutte-lean-") as tmp:
        verify(Path(tmp))
