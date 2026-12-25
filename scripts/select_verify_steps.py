#!/usr/bin/env python3
"""Select the verify.yml steps that a pull request can affect, and shard them.

Each verifier step in .github/workflows/verify.yml carries

    if: ${{ !contains(steps.scope.outputs.skip, ',vNNN,') }}

On a pull request this script writes ``skip=,vA,vB,...`` to GITHUB_OUTPUT for
the steps whose inputs the change does not touch. Push, schedule and manual
runs pass ``--all``, which selects every step. Every doubt also runs the step,
or the whole workflow:

* A step runs when a changed path is inside one of its inputs. Its inputs are
  the package of every repository path in its block (results/<slug>/,
  docs/research-results/<slug>/, docs/verification/<run>/, docs/<dir>/, or
  the exact file under lean/ and scripts/), its working directory, and every
  existing file, glob or package that the package's non-Markdown files name.
  Code that names another package and one of its files as separate words, as
  in HERE.parent / "tight-six-speeds" / "modular.cpp", counts as naming it.
* A step with no repository path, or one that installs a package this script
  does not know, always runs. A step that only installs known packages runs
  when a selected step relies on it.
* A selected step also selects the earlier steps it relies on: the latest
  step that installs (or pins) a Python module, library or tool that the code
  the step runs uses without the step installing it by name, and the first
  step that names a $RUNNER_TEMP or /tmp path the step also names. The code a
  step runs is the code files its commands name, after plain NAME=value shell
  variables, and the files and local modules those name or import.
* A step without a key, or with a key another step also uses, runs whenever
  any step with that key does; the log warns about both and names the next
  free key.
* Newly inserted steps run, with every step that shares an input with them.
  A new step that installs anything, uses sudo, writes GITHUB_ENV or
  GITHUB_PATH, or names a temporary path another step names runs everything,
  as do any other change to the workflow outside its ``on:`` triggers, a
  change to this selector or its test, and a change to a scripts/ file that
  some step reads.

``--shard I N`` splits the selected steps over N parallel jobs. Every job
computes the same plan from the workflow file, so a new step joins a shard
without being registered anywhere:

* Each selected step is assigned to exactly one shard. The script stops, and
  the job fails, if a step is unassigned, assigned twice, or separated from an
  earlier step it relies on.
* Steps whose commands name the same package stay together, in order.
* A shard repeats the earlier steps that its own steps rely on. Steps without
  a key, and steps that install an unknown package, run in every shard.
* SECONDS only balances the shards. A stale or missing entry costs time, not
  coverage.

The script only chooses which steps a job skips. It never changes a step's
command, order or environment.
"""

from __future__ import annotations

import argparse
import bisect
import fnmatch
import os
import posixpath
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ".github/workflows/verify.yml"
SELF = ("scripts/select_verify_steps.py", "scripts/test_select_verify_steps.py")
SETUP_STEPS = ("Test the step selector", "Select this shard's steps")

STEP_START = "      - "
STEP_BODY = "        "
KEY = re.compile(r"^        if: \$\{\{ !contains\(steps\.scope\.outputs\.skip, ',(v[0-9]+),'\) \}\}$", re.M)
TOP = r"(?:results|docs|research|lean|scripts|tests|site|integrations)"
PATH = re.compile(r"(?<![\w./-])(?:\./)?(" + TOP + r"/[^\s'\"`;|&<>(){}$,\\]*)")
RELATIVE = re.compile(r"(?<![\w.])((?:\.\./)+[\w.*-][\w.*/-]*)")
WORKDIR = re.compile(r"^        working-directory: *['\"]?([^'\"\n]+?)['\"]? *$", re.M)
TEMP = re.compile(r"(?:\$RUNNER_TEMP|\$\{RUNNER_TEMP\}|\$\{\{ *runner\.temp *\}\}|/tmp)/([\w.-]+)")
GLOB = set("*?[")
TEXT_SKIP = (".md", ".markdown", ".mdx")
CODE = (".py", ".pyx", ".sh", ".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp", ".sage", ".gp", ".ps1")

# Installed package -> (what it provides, what it pulls in as a dependency).
# A step that installs a package missing here runs on every pull request.
PACKAGES = {
    "z3-solver": ("z3", ()), "cvc5": ("cvc5", ()), "python-sat": ("pysat", ()),
    "networkx": ("networkx", ()), "python-flint": ("flint", ()),
    "sympy": ("sympy", ("mpmath",)), "mpmath": ("mpmath", ()), "numpy": ("numpy", ()),
    "scipy": ("scipy", ("numpy",)),
    "libboost-dev": ("boost", ()), "nauty": ("nauty", ()), "libgmp-dev": ("gmp", ()),
}
IMPLIES = {"scipy": {"numpy"}, "sympy": {"mpmath"}}
INSTALLED = {provided for provided, _ in PACKAGES.values()} | {"mpmath"}
PIP_INSTALL = re.compile(r"\bpip3? +install\b([^\n]*)")
APT_INSTALL = re.compile(r"\bapt(?:-get)? +install\b([^\n]*)")
WORD = re.compile(r"\w[\w.-]*")
CODE_FILE = re.compile(r"[\w./-]*[\w-]\.(?:py|pyx|sh|c|cc|cpp|cxx|h|hh|hpp|sage|gp|ps1)\b")
C_INCLUDE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)
PY_IMPORT = re.compile(r"^[ \t]*(?:from[ \t]+([A-Za-z_]\w*)|import[ \t]+([A-Za-z_][\w., \t]*))", re.M)
ENVIRONMENT = re.compile(r"GITHUB_ENV|GITHUB_PATH|\bsudo\b|\bpip3? +install\b|\bapt(?:-get)? +install\b")
ASSIGNMENT = re.compile(r"^[ \t]*(?:export[ \t]+)?([A-Za-z_]\w*)=([^\s$;`|&()]+)[ \t]*$", re.M)
INSTALL_LINE = re.compile(r"(?:sudo +)?(?:apt(?:-get)? +(?:update|install)|python3? +-m +pip +install|pip3? +install)\b[^;&|<>`$()]*")
STANDARD = set(sys.stdlib_module_names)
DYN_IMPORT = re.compile(r"(?:__import__|import_module)\(\s*['\"]([A-Za-z_]\w*)")
NATIVE = {
    "boost": re.compile(r"#\s*include\s*[<\"]boost/"),
    "gmp": re.compile(r"#\s*include\s*[<\"]gmp(?:xx)?\.h|-lgmp\b"),
    "nauty": re.compile(r"\bnauty|\bgeng\b"),
}

# Median seconds on GitHub's hosted runners over 19 complete runs, 15-24
# December 2026, for steps of at least 20 seconds. Other steps average 2.
# v426, v429 and v438 are means of two runs from 25 December, after #2903.
SECONDS = {
    "v563": 1092, "v453": 542, "v304": 522, "v058": 355, "v119": 328, "v308": 309,
    "v426": 223, "v196": 210, "v451": 182, "v413": 179, "v311": 126, "v383": 124, "v312": 116, "v438": 116,
    "v434": 110, "v106": 102, "v260": 94, "v424": 93, "v163": 85, "v467": 83, "v348": 79, "v369": 77,
    "v261": 62, "v291": 58, "v004": 56, "v128": 51, "v303": 47, "v062": 46, "v232": 46, "v429": 45,
    "v379": 44, "v174": 42, "v491": 41, "v162": 40, "v398": 38, "v059": 32, "v392": 32, "v384": 31,
    "v091": 29, "v470": 27, "v142": 26, "v153": 26, "v277": 25, "v167": 24, "v200": 24, "v390": 24,
    "v455": 24, "v430": 21, "v060": 20,
}
DEFAULT_SECONDS = 2


@dataclass
class Step:
    index: int
    text: str
    name: str = ""
    key: str | None = None
    own: frozenset[str] = frozenset()
    roots: set[str] = field(default_factory=set)
    files: set[str] = field(default_factory=set)
    globs: set[str] = field(default_factory=set)
    primary: set[str] = field(default_factory=set)
    pulled: set[str] = field(default_factory=set)
    uses: set[str] = field(default_factory=set)
    temps: set[str] = field(default_factory=set)
    always: str = ""


def split_workflow(text: str) -> tuple[str, list[str]]:
    """Return the text before the single job's steps and the step blocks."""
    head, marker, body = text.partition("\n    steps:\n")
    if not marker or "\n    steps:\n" in body:
        raise ValueError("expected exactly one steps list")
    blocks: list[str] = []
    for line in body.splitlines(keepends=True):
        if line.startswith(STEP_START):
            blocks.append(line)
        elif not blocks:
            raise ValueError("steps list does not start with a step")
        elif line.strip() and not line.startswith(STEP_BODY) and not line.lstrip().startswith("#"):
            raise ValueError(f"unexpected line in steps list: {line.rstrip()}")
        else:
            blocks[-1] += line
    return head + marker, blocks


def without_triggers(head: str) -> str:
    """Drop the top-level on: section, which cannot change any step."""
    return re.sub(r"(?ms)^on:\n.*?(?=^\S)", "", head)


def package_root(path: str, files: set[str]) -> str:
    """Return the package directory of a path, or the path for a lone file."""
    parts = path.split("/")
    depth = 2 if parts[0] in ("results", "research") else None
    if parts[0] == "docs":
        depth = 3 if len(parts) > 1 and parts[1] in ("research-results", "verification") else 2
    if depth and (len(parts) > depth or (len(parts) == depth and path not in files)):
        return "/".join(parts[:depth]) + "/"
    return path


def clean(token: str) -> str:
    token = posixpath.normpath(token.rstrip(".:"))
    return "" if token in (".", "") or token.startswith("..") else token


def tracked_dirs(paths: list[str]) -> set[str]:
    dirs = set()
    for path in paths:
        parts = path.split("/")
        for k in range(1, len(parts)):
            dirs.add("/".join(parts[:k]))
    return dirs


class Repository:
    def __init__(self, root: Path, files: list[str]):
        self.root = root
        self.files = sorted(files)
        self.file_set = set(files)
        self.dirs = tracked_dirs(files)
        self.modules: dict[str, list[str]] = {}
        for path in self.files:
            if path.endswith(".py"):
                self.modules.setdefault(posixpath.basename(path)[:-3], []).append(path)
        self._text: dict[str, str] = {}
        self._mentioned: dict[str, set[str]] = {}

    def read(self, path: str) -> str:
        if path not in self._text:
            try:
                self._text[path] = (self.root / path).read_text(encoding="utf-8", errors="replace")
            except OSError:
                self._text[path] = ""
        return self._text[path]

    def mentioned(self, path: str) -> set[str]:
        """Files of other results packages when code has both names as words."""
        if path not in self._mentioned:
            words = set(WORD.findall(self.read(path)))
            self._mentioned[path] = {
                other for word in words if f"results/{word}" in self.dirs and not path.startswith(f"results/{word}/")
                for other in self.under(f"results/{word}/")
                if not other.endswith(TEXT_SKIP)
                and (posixpath.basename(other) in words or posixpath.basename(other).removesuffix(".py") in words)}
        return self._mentioned[path]

    def under(self, root: str) -> list[str]:
        if any(c in GLOB for c in root):
            return [f for f in self.files if fnmatch.fnmatchcase(f, root + "*")]
        start = bisect.bisect_left(self.files, root)
        end = bisect.bisect_left(self.files, root[:-1] + chr(ord(root[-1]) + 1))
        return self.files[start:end]


def add_dependency(step: Step, token: str, repo: Repository) -> None:
    """Record a path named inside a package's files."""
    token = clean(token)
    if not token:
        return
    if any(c in GLOB for c in token):
        step.globs.add(token)
    elif token in repo.file_set:
        step.files.add(token)
    elif token in repo.dirs and package_root(token, repo.file_set) == token + "/":
        step.roots.add(token + "/")


def python_imports(text: str) -> set[str]:
    found = set()
    for frm, imp in PY_IMPORT.findall(text):
        names = [frm] if frm else [n.strip().split(" ")[0] for n in imp.split(",")]
        found.update(n.split(".")[0] for n in names if n)
    found.update(DYN_IMPORT.findall(text))
    return found


def capabilities(text: str) -> set[str]:
    found = python_imports(text)
    found.update(name for name, pattern in NATIVE.items() if pattern.search(text))
    return found


def installs(text: str) -> tuple[set[str], set[str], set[str]]:
    """Return (provided, pulled-in, unknown packages) for a step's installs."""
    primary, pulled, unknown = set(), set(), set()
    for pattern in (PIP_INSTALL, APT_INSTALL):
        for arguments in pattern.findall(text):
            for word in arguments.split():
                if word.startswith("-") or word in ("&&", "||", ";", "\\"):
                    continue
                name = re.split(r"[=<>!~\[]", word, maxsplit=1)[0].lower()
                if name in PACKAGES:
                    primary.add(PACKAGES[name][0])
                    pulled.update(PACKAGES[name][1])
                else:
                    unknown.add(name)
    return primary, pulled - primary, unknown


def analyse(blocks: list[str], repo: Repository) -> list[Step]:
    steps = []
    for index, text in enumerate(blocks):
        step = Step(index, text)
        name = re.match(r"      - name: *(.*)", text)
        step.name = name.group(1).strip() if name else text.splitlines()[0].strip()
        keys = KEY.findall(text)
        step.key = keys[0] if len(keys) == 1 else None
        body = "\n".join(line for line in text.splitlines() if not line.startswith("      - name:"))
        tokens = [clean(t) for t in PATH.findall(body)]
        tokens += [clean(w.rstrip("/")) + "/" for w in WORKDIR.findall(text)]
        for token in filter(None, tokens):
            root = package_root(token, repo.file_set)
            if any(c in GLOB for c in root) and not root.endswith("/"):
                step.globs.add(root)
            elif root.endswith("/"):
                step.roots.add(root)
            else:
                step.files.add(root)
        own_roots = sorted(step.roots)
        step.own = frozenset(own_roots)
        for root in own_roots:
            for path in repo.under(root):
                if path.endswith(TEXT_SKIP):
                    continue
                content = repo.read(path)
                base = posixpath.dirname(path)
                for token in PATH.findall(content):
                    add_dependency(step, token, repo)
                for token in RELATIVE.findall(content):
                    add_dependency(step, posixpath.join(base, token), repo)
                if path.endswith(CODE):
                    step.files |= repo.mentioned(path)
        workdirs = [clean(w) for w in WORKDIR.findall(text)]
        code = [step.text] + [repo.read(f) for f in executed(step, workdirs, own_roots, repo)]
        step.primary, step.pulled, unknown = installs(step.text)
        step.uses = set().union(*(capabilities(text) for text in code))
        step.uses |= set().union(*(IMPLIES.get(c, set()) for c in step.uses))
        step.temps = set(TEMP.findall(step.text))
        if unknown:
            step.always = "installs " + ", ".join(sorted(unknown))
        elif not (step.roots or step.files or step.globs or only_installs(step)):
            step.always = "names no repository path"
        steps.append(step)
    return steps


def only_installs(step: Step) -> bool:
    """Whether a step's whole command is a plain install of known packages."""
    _, marker, command = step.text.partition("\n        run:")
    lines = [line.strip() for line in command.removeprefix(" |").splitlines()]
    lines = [line for line in lines if line and not line.startswith("#")]
    return bool(marker and lines and (step.primary or step.pulled)
                and all(INSTALL_LINE.fullmatch(line) for line in lines))


def executed(step: Step, workdirs: list[str], roots: list[str], repo: Repository) -> set[str]:
    """Code files a step may run: those it names, and what they import or name.

    Only these files decide which installed modules a step uses, so research
    scripts that sit in a package but never run in CI add no requirement.
    """
    def resolve(token: str, bases: list[str]) -> list[str]:
        found = []
        for base in bases:
            path = clean(posixpath.join(base, token.lstrip("/")))
            if path in repo.file_set and path.endswith(CODE):
                found.append(path)
        return found

    def named(token: str, bases: list[str]) -> list[str]:
        """A named code file, or the package's files of that name; None if absent."""
        found = resolve(token, bases)
        if not found:
            name = posixpath.basename(token)
            found = [f for root in roots for f in repo.under(root) if posixpath.basename(f) == name]
        return found or None

    bases = workdirs + [""]
    pending = [f for f in step.files if f.endswith(CODE)]
    for token in CODE_FILE.findall(expand_variables(step.text)):
        found = named(token, bases)
        if found is None:
            # A file the step builds or locates some other way: assume it may
            # run any code in its packages.
            return {f for root in roots for f in repo.under(root) if f.endswith(CODE)}
        pending += found
    seen: set[str] = set()
    while pending:
        path = pending.pop()
        if path in seen:
            continue
        seen.add(path)
        content = repo.read(path)
        here = posixpath.dirname(path)
        for token in CODE_FILE.findall(content):
            pending += resolve(token, [here] + bases)
        for include in C_INCLUDE.findall(content):
            pending += resolve(include, [here])
        if path.endswith((".py", ".pyx", ".sage")):
            for module in python_imports(content) - STANDARD:
                local = resolve(module + ".py", [here]) + resolve(module + "/__init__.py", [here])
                if not local:
                    local = [f for root in roots for f in repo.under(root)
                             if posixpath.basename(f) == module + ".py"]
                if not local and module not in INSTALLED:
                    local = repo.modules.get(module, [])
                pending += local
    return seen


def expand_variables(text: str) -> str:
    """Substitute plain NAME=value shell assignments into the rest of a step."""
    for name, value in ASSIGNMENT.findall(text):
        value = value.strip("'\"")
        text = re.sub(r"\$(?:\{" + name + r"\}|" + name + r"\b)", lambda _: value, text)
    return text


def matches(step: Step, path: str) -> bool:
    if path in step.files:
        return True
    if any(path.startswith(root) or fnmatch.fnmatchcase(path, root + "*")
           for root in step.roots):
        return True
    return any(fnmatch.fnmatchcase(path, pattern) for pattern in step.globs)


def overlaps(step: Step, root: str) -> bool:
    """Whether a package directory or glob holds one of the step's inputs."""
    if not root.endswith("/") and not any(c in GLOB for c in root):
        return False
    pattern = root + "*" if root.endswith("/") else root
    return any(inputs.startswith(root) or fnmatch.fnmatchcase(inputs, pattern)
               for inputs in step.files | step.roots | step.globs)


def requirements(steps: list[Step]) -> dict[int, set[int]]:
    """Map each step to the earlier steps it relies on.

    A step that uses, or pulls in, a module it does not install by name needs
    the latest earlier step that installs or pulls in that module: in a full
    run that step decides the version it sees. A step that names a temporary
    path needs the first step that names it.
    """
    provider: dict[str, int] = {}
    writer: dict[str, int] = {}
    needs: dict[int, set[int]] = {}
    for step in steps:
        need = {writer[t] for t in step.temps if t in writer}
        need |= {provider[c] for c in (step.uses | step.pulled) - step.primary if c in provider}
        needs[step.index] = need
        for capability in step.primary | step.pulled:
            provider[capability] = step.index
        for temp in step.temps:
            writer.setdefault(temp, step.index)
    return needs


def inserted_blocks(base: list[str], head: list[str]) -> set[int] | None:
    """Indices of head blocks added to base, or None if base blocks changed."""
    added, position = set(), 0
    for index, block in enumerate(head):
        if position < len(base) and block == base[position]:
            position += 1
        else:
            added.add(index)
    return added if position == len(base) else None


def select(base_text: str, head_text: str, changed: list[str], repo: Repository):
    """Return (skip keys, run indices, steps, reason for a full run or '')."""
    head_prefix, head_blocks = split_workflow(head_text)
    steps = analyse(head_blocks, repo)
    everything = set(range(len(steps)))
    if any(path in SELF for path in changed):
        return set(), everything, steps, "the step selector changed"
    try:
        base_prefix, base_blocks = split_workflow(base_text)
    except ValueError as error:
        return set(), everything, steps, f"the base workflow is not comparable: {error}"
    if without_triggers(base_prefix) != without_triggers(head_prefix):
        return set(), everything, steps, "the workflow changed outside its triggers and steps"
    added = inserted_blocks(base_blocks, head_blocks)
    if added is None:
        return set(), everything, steps, "an existing step changed or was removed"
    shared = sorted(path for path in changed if path.startswith("scripts/")
                    and any(matches(step, path) for step in steps))
    if shared:
        return set(), everything, steps, "a script that verifiers read changed: " + ", ".join(shared)
    for index in sorted(added):
        step = steps[index]
        if step.primary or step.pulled or step.always or ENVIRONMENT.search(step.text):
            return set(), everything, steps, f"new step {step.name!r} changes the environment"
        if any(step.temps & other.temps for other in steps if other.index != index):
            return set(), everything, steps, f"new step {step.name!r} shares a temporary path"
    # A new step reads its own inputs; other steps that read any of them run too.
    touched = list(changed) + [p for i in added for p in sorted(steps[i].files | steps[i].roots | steps[i].globs)]
    run = set(added)
    run |= {s.index for s in steps if s.always or s.key is None}
    run |= {s.index for s in steps if any(matches(s, path) or overlaps(s, path) for path in touched)}
    needs = requirements(steps)
    pending = list(run)
    while pending:
        for required in needs[pending.pop()] - run:
            run.add(required)
            pending.append(required)
    keys: dict[str, bool] = {}
    for step in steps:
        if step.key:
            keys[step.key] = keys.get(step.key, False) or step.index in run
    skip = {key for key, needed in keys.items() if not needed}
    run = {s.index for s in steps if not (s.key in skip)}
    return skip, run, steps, ""


def assign(steps: list[Step], run: set[int], count: int) -> tuple[list[set[int]], list[set[int]]]:
    """Split the selected steps over count shards.

    Return the steps assigned to each shard, which partition ``run``, and the
    steps each shard executes: its own, the earlier steps they rely on, and the
    steps that every shard runs.
    """
    if count < 1:
        raise ValueError("expected at least one shard")
    needs = requirements(steps)

    def closed(indices: set[int]) -> set[int]:
        found, pending = set(indices), list(indices)
        while pending:
            for required in needs[pending.pop()] - found:
                found.add(required)
                pending.append(required)
        return found

    def seconds(indices: set[int]) -> int:
        return sum(SECONDS.get(steps[i].key or "", DEFAULT_SECONDS) for i in indices)

    # Join steps that share a key, or a package their commands name.
    parent = {i: i for i in run}

    def find(i: int) -> int:
        while parent[i] != i:
            i = parent[i]
        return i

    first: dict[str, int] = {}
    for i in sorted(run):
        for label in sorted(steps[i].own | ({steps[i].key} if steps[i].key else set())):
            a, b = find(first.setdefault(label, i)), find(i)
            parent[max(a, b)] = min(a, b)
    units: dict[int, set[int]] = {}
    for i in sorted(run):
        units.setdefault(find(i), set()).add(i)

    # Heaviest first, to the shard that ends up with the least work. A unit
    # that a shard already repeats as a requirement belongs to that shard.
    everywhere = {i for i in run if steps[i].key is None or steps[i].always.startswith("installs ")}
    assigned: list[set[int]] = [set() for _ in range(count)]
    executes = [closed(everywhere) for _ in range(count)]
    for unit in sorted(units.values(), key=lambda u: (-seconds(u), min(u))):
        shard = min(range(count), key=lambda k: (not unit <= executes[k] or unit <= everywhere,
                                                 seconds(executes[k] | closed(unit)), k))
        assigned[shard] |= unit
        executes[shard] |= closed(unit)

    if sorted(i for part in assigned for i in part) != sorted(run):
        raise RuntimeError("the shards do not contain every selected step exactly once")
    for part, everything in zip(assigned, executes):
        if not part <= everything or closed(everything) != everything:
            raise RuntimeError("a shard is missing a step it relies on")
    return assigned, executes


def key_problems(steps: list[Step]) -> tuple[list[str], str]:
    """Warnings about missing or repeated keys, and the next free key."""
    keys = [s.key for s in steps if s.key]
    free = f"v{max((int(k[1:]) for k in keys), default=0) + 1:03d}"
    warnings = [f"step {s.name!r} has no scope key, so it runs on every pull request"
                for s in steps if s.key is None and s.text.startswith("      - name: ")
                and s.name not in SETUP_STEPS]
    warnings += [f"scope key {k} is used by {keys.count(k)} steps"
                 for k in sorted(set(keys)) if keys.count(k) > 1]
    return warnings, free


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE, timeout=120).stdout


def tracked_files() -> list[str]:
    return [p for p in git("ls-files", "-z").decode("utf-8").split("\0") if p]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--base", default="HEAD^1",
                        help="commit to compare with HEAD (default: the merge base parent)")
    parser.add_argument("--all", action="store_true",
                        help="select every step instead of comparing with a base commit")
    parser.add_argument("--shard", nargs=2, type=int, metavar=("INDEX", "COUNT"), default=(0, 1),
                        help="skip the steps that belong to the other zero-based shards")
    parser.add_argument("--list", action="store_true",
                        help="print every step's inputs instead of selecting")
    args = parser.parse_args()
    shard, count = args.shard
    if not 0 <= shard < count:
        parser.error("--shard needs 0 <= INDEX < COUNT")
    repo = Repository(ROOT, tracked_files())
    head_text = (ROOT / WORKFLOW).read_text(encoding="utf-8")
    if args.list:
        _, blocks = split_workflow(head_text)
        steps = analyse(blocks, repo)
        needs = requirements(steps)
        for step in steps:
            inputs = sorted(step.roots | step.files | step.globs)
            print(f"{step.key or '-'}\t{step.name}\t{step.always or ' '.join(inputs)}"
                  f"\t{' '.join(steps[i].key or str(i) for i in sorted(needs[step.index]))}")
        warnings, free = key_problems(steps)
        for warning in warnings:
            print("warning: " + warning, file=sys.stderr)
        print(f"next free key: {free}", file=sys.stderr)
        return 0
    if args.all:
        steps = analyse(split_workflow(head_text)[1], repo)
        run, reason = set(range(len(steps))), "every step was requested"
    else:
        base_text = git("show", f"{args.base}:{WORKFLOW}").decode("utf-8")
        raw = git("diff", "--no-renames", "--name-only", "-z", args.base, "HEAD", "--")
        changed = [p for p in raw.decode("utf-8").split("\0") if p]
        print(f"{len(changed)} changed files.")
        _, run, steps, reason = select(base_text, head_text, changed, repo)
    assigned, executes = assign(steps, run, count)
    mine = executes[shard]
    skip = {s.key for s in steps if s.key} - {steps[i].key for i in mine}
    warnings, free = key_problems(steps)
    for warning in warnings:
        print(f"::warning file={WORKFLOW}::{warning}; the next free key is {free}")
    print(f"Running {len(run)} of {len(steps)} steps in {count} shards, each step assigned once.")
    print("Full run: " + reason if reason else "Skipping steps whose inputs did not change.")
    print(f"Shard {shard} of {count} runs {len(assigned[shard])} assigned steps "
          f"and repeats {len(mine - assigned[shard])} that they rely on.")
    for step in steps:
        if step.index in mine and step.key:
            print(f"  run {step.key}: {step.name}" + ("" if step.index in assigned[shard] else " (repeated)"))
    output = os.environ.get("GITHUB_OUTPUT")
    if output:
        with open(output, "a", encoding="utf-8") as handle:
            handle.write("skip=," + ",".join(sorted(skip)) + ",\n" if skip else "skip=\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
