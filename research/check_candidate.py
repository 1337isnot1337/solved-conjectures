"""Check the candidate against the repository's Lean environment in a fresh directory."""

from graphlib import TopologicalSorter
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[1]
SCRIPTS = REPO / "scripts"
sys.path.insert(0, str(SCRIPTS))

import audit_lean_all_owned as audit
import replay_lean as replay

def _verify(work, source, root, required):
    shutil.copytree(source / "Conjectures", work / "Conjectures")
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
    modules = sorted(replay.local_closure(work, {root}))
    if set(modules) != files.keys():
        raise ValueError("Some candidate modules are outside the root import closure")
    dependencies = {m: set(replay.imports_of(files[m])) & files.keys() for m in modules}
    lean = ["lean", "-j1", "-DmaxHeartbeats=200000", "-DwarningAsError=true"]
    for m in TopologicalSorter(dependencies).static_order():
        relative = files[m].relative_to(work)
        target = build / relative.with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        print("Checking", m, flush=True)
        run(*lean, "-o", target, relative)

    spec = {"modules": modules, "required": required, "legacy_prefixes": []}
    modern = {m: next(replay.header_tokens(files[m].read_text()), None) == "module"
              for m in modules}
    script = work / "Audit.lean"
    script.write_text(audit.audit_source(modules, required, []))
    result = run(*lean, script, text=True, stdout=subprocess.PIPE)
    print(audit.validate_log(result.stdout, spec, modern)["summary"], flush=True)
    run(sys.executable, "-B", SCRIPTS / "replay_lean.py", "--lean-dir", work, "--root", root)

def verify(source, root, required):
    with tempfile.TemporaryDirectory(prefix="candidate-lean-") as tmp:
        _verify(Path(tmp), source, root, required)
