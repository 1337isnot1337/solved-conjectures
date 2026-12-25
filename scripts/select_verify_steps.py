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
  the exact file under lean/ and scripts/), its working directory, every
  existing file, glob or package that its commands or package's non-Markdown
  files reference (by literal path, relative path, Python Path/os.path/sys.path
  expressions, shell variables, or C/C++ includes), and transitive inputs of
  external code files those code files reference.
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
import ast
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
C_CODE = (".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp")
TOP_DIRS = frozenset(("results", "docs", "research", "lean", "scripts", "tests", "site", "integrations"))
COARSE_DIRS = frozenset(("lean/Conjectures", "lean/Solitaire", "docs/research-results", "docs/verification"))
CD_DIR = re.compile(r"""(?:^|[;&|(\s])cd\s+['"]?([^'"\s;&|()]+)['"]?""")
PYTHONPATH_RE = re.compile(r"""\bPYTHONPATH=['"]?([^'"\s;&|()]+)['"]?""")
INCLUDE_FLAG = re.compile(r"""(?:^|\s)-I\s*['"]?([^'"\s;&|()]+)['"]?""")
PY_PATH_HINT = re.compile(
    r"\b(?:Path|PurePath|PurePosixPath|__file__|dirname|abspath|realpath|normpath|"
    r"pardir|with_name|joinpath|iterdir|listdir|scandir|walk|rglob)\b"
    r"|\.(?:parent|parents|glob)\b|(?:os\.path|posixpath|path)\.join\b"
    r"|from\s+(?:os\.path|posixpath)\s+import\b|\bsys\.path\b|\.\."
)
FMT_SPEC = re.compile(r"%(?:\([^)]+\))?[#0\- +]?(?:\*|\d+)?(?:\.(?:\*|\d+))?[hlL]?[diouxXeEfFgGcrsab%]")
BRACE_SPEC = re.compile(r"\{[^{}]*\}")
MAX_EXPAND = 32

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
SECONDS = {
    "v426": 1341, "v563": 1092, "v453": 542, "v304": 522, "v438": 439, "v429": 397,
    "v058": 355, "v119": 328, "v308": 309, "v196": 210, "v451": 182, "v413": 179,
    "v311": 126, "v383": 124, "v312": 116, "v434": 110, "v425": 105, "v106": 102,
    "v260": 94, "v424": 93, "v163": 85, "v467": 83, "v428": 82, "v348": 79,
    "v369": 77, "v261": 62, "v291": 58, "v004": 56, "v427": 55, "v128": 51,
    "v303": 47, "v062": 46, "v232": 46, "v379": 44, "v174": 42, "v491": 41,
    "v162": 40, "v398": 38, "v059": 32, "v392": 32, "v384": 31, "v091": 29,
    "v470": 27, "v142": 26, "v153": 26, "v277": 25, "v167": 24, "v200": 24,
    "v390": 24, "v455": 24, "v437": 23, "v430": 21, "v060": 20,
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
        self._deps: dict[str, tuple[set[str], set[str], set[str]]] = {}

    def read(self, path: str) -> str:
        if path not in self._text:
            try:
                self._text[path] = (self.root / path).read_text(encoding="utf-8", errors="replace")
            except OSError:
                self._text[path] = ""
        return self._text[path]

    def under(self, root: str) -> list[str]:
        if any(c in GLOB for c in root):
            return [f for f in self.files if fnmatch.fnmatchcase(f, root + "*")]
        start = bisect.bisect_left(self.files, root)
        end = bisect.bisect_left(self.files, root[:-1] + chr(ord(root[-1]) + 1))
        return self.files[start:end]

    def matches_glob(self, pattern: str) -> bool:
        prefix = re.split(r"[*?\[]", pattern, maxsplit=1)[0]
        if prefix:
            start = bisect.bisect_left(self.files, prefix)
            end = bisect.bisect_left(self.files, prefix[:-1] + chr(ord(prefix[-1]) + 1))
            candidates = self.files[start:end]
        else:
            candidates = self.files
        return any(fnmatch.fnmatchcase(f, pattern) for f in candidates)


def norm_rel(token: str) -> str | None:
    """Normalize a repo-relative path or glob; return None if it escapes repo root."""
    if not token:
        return ""
    if token.startswith("/"):
        return None
    parts: list[str] = []
    for seg in token.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            if not parts:
                return None
            parts.pop()
        else:
            parts.append(seg)
    return "/".join(parts)


def is_specific_dir(token: str, repo: Repository) -> bool:
    """Whether a tracked directory is a package or deeper (not a top container)."""
    if token not in repo.dirs or token in TOP_DIRS or token in COARSE_DIRS:
        return False
    return package_root(token, repo.file_set) == token + "/" or "/" in token


def add_dependency(step: Step, token: str, repo: Repository, *, skip_own: bool = False) -> None:
    """Record a path named or constructed by a step or its files."""
    as_dir = token.endswith("/")
    token = clean(token.rstrip("/"))
    if not token:
        return
    if skip_own and any(token.startswith(r) or (token + "/") == r for r in step.own):
        return
    if any(c in GLOB for c in token):
        step.globs.add(token)
    elif token in repo.file_set:
        step.files.add(token)
    elif token in repo.dirs:
        if as_dir:
            if is_specific_dir(token, repo):
                step.roots.add(token + "/")
        elif package_root(token, repo.file_set) == token + "/":
            step.roots.add(token + "/")


def _parent_of(path: str, levels: int = 1) -> str | None:
    cur = norm_rel(path)
    if cur is None:
        return None
    for _ in range(levels):
        if not cur:
            return None
        cur = posixpath.dirname(cur)
    return cur


def _join_paths(bases: set[str], parts_list: list[set[str]]) -> set[str]:
    cur = set(bases)
    for parts in parts_list:
        nxt: set[str] = set()
        for base in cur:
            for seg in parts:
                if not seg:
                    nxt.add(base)
                elif seg.startswith("/"):
                    continue
                else:
                    joined = norm_rel(f"{base}/{seg}" if base else seg)
                    if joined is not None:
                        nxt.add(joined)
                if len(nxt) >= MAX_EXPAND:
                    break
            if len(nxt) >= MAX_EXPAND:
                break
        cur = nxt
        if not cur:
            break
    return cur


def _combine_str(left: set[str], right: set[str]) -> set[str]:
    out: set[str] = set()
    for a in left:
        for b in right:
            out.add(a + b)
            if len(out) >= MAX_EXPAND:
                return out
    return out


def _collapse_stars(value: str) -> str:
    return re.sub(r"\*{2,}", "*", value)


def _resolve_module_paths(module_name: str, dirs: set[str], repo: Repository) -> set[str]:
    found: set[str] = set()
    rel = module_name.replace(".", "/")
    for directory in dirs:
        for suffix in (".py", "/__init__.py"):
            cand = norm_rel(f"{directory}/{rel}{suffix}" if directory else f"{rel}{suffix}")
            if cand and cand in repo.file_set:
                found.add(cand)
    return found


def python_ast_dependencies(file_path: str, content: str, repo: Repository) -> tuple[set[str], set[str]]:
    """Extract repo paths, globs, directories and sys.path imports via Python AST."""
    try:
        tree = ast.parse(content)
    except SyntaxError:
        return set(), set()

    func_yields: dict[str, list[ast.expr]] = {}
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            yields = [n.value for n in ast.walk(node) if isinstance(n, ast.Yield) and n.value is not None]
            if yields:
                func_yields[node.name] = yields

    path_env: dict[str, set[str]] = {}
    str_env: dict[str, set[str]] = {}

    def eval_str(node: ast.expr) -> set[str] | None:
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return {node.value}
        if isinstance(node, ast.Name):
            if node.id == "__file__":
                return {file_path}
            return str_env.get(node.id)
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "os" and node.attr == "pardir":
                return {".."}
            return None
        if isinstance(node, ast.JoinedStr):
            cur = {""}
            for part in node.values:
                if isinstance(part, ast.Constant) and isinstance(part.value, str):
                    cur = _combine_str(cur, {part.value})
                elif isinstance(part, ast.FormattedValue):
                    sub = eval_str(part.value)
                    cur = _combine_str(cur, sub if (sub and len(sub) <= 8) else {"*"})
                else:
                    cur = _combine_str(cur, {"*"})
            return {_collapse_stars(s) for s in cur}
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            a, b = eval_str(node.left), eval_str(node.right)
            if a is None and b is None:
                return None
            return {_collapse_stars(s) for s in _combine_str(a or {"*"}, b or {"*"})}
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            left = eval_str(node.left)
            if not left:
                return None
            rhs = eval_str(node.right)
            out: set[str] = set()
            for fmt in left:
                specs = FMT_SPEC.findall(fmt)
                if rhs and len(specs) == 1 and specs[0] == "%s":
                    for item in rhs:
                        out.add(_collapse_stars(fmt.replace("%s", item, 1)))
                else:
                    out.add(_collapse_stars(FMT_SPEC.sub(lambda m: "%" if m.group(0) == "%%" else "*", fmt)))
            return out
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "format":
            base = eval_str(node.func.value)
            if base:
                return {_collapse_stars(BRACE_SPEC.sub("*", s)) for s in base}
        return None

    def is_path_ctor(func: ast.expr) -> bool:
        if isinstance(func, ast.Name) and func.id in ("Path", "PurePath", "PurePosixPath"):
            return True
        return isinstance(func, ast.Attribute) and func.attr in ("Path", "PurePath", "PurePosixPath")

    def is_os_path_call(func: ast.expr, names: tuple[str, ...]) -> bool:
        if isinstance(func, ast.Attribute) and func.attr in names:
            if isinstance(func.value, ast.Attribute) and func.value.attr == "path":
                return True
            if isinstance(func.value, ast.Name) and func.value.id in ("path", "posixpath", "os"):
                return True
        return isinstance(func, ast.Name) and func.id in names

    def eval_path(node: ast.expr) -> set[str] | None:
        if isinstance(node, ast.Name):
            if node.id == "__file__":
                return {file_path}
            return path_env.get(node.id)
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("str", "fspath") and len(node.args) == 1:
                return eval_path(node.args[0])
            if isinstance(node.func, ast.Attribute) and node.func.attr == "fspath" and len(node.args) == 1:
                return eval_path(node.args[0])
            if is_path_ctor(node.func):
                if not node.args:
                    return {""}
                first = eval_path(node.args[0])
                if first is None:
                    first_s = eval_str(node.args[0])
                    if first_s is None:
                        return None
                    first = {p for s in first_s if (p := norm_rel(s)) is not None}
                if not first:
                    return None
                rest = [eval_path(a) or eval_str(a) or {"*"} for a in node.args[1:]]
                return _join_paths(first, rest) if rest else first
            if is_os_path_call(node.func, ("abspath", "realpath", "normpath")) and len(node.args) == 1:
                return eval_path(node.args[0])
            if is_os_path_call(node.func, ("dirname",)) and len(node.args) == 1:
                sub = eval_path(node.args[0])
                if not sub:
                    return None
                return {p for s in sub if (p := _parent_of(s, 1)) is not None} or None
            if is_os_path_call(node.func, ("join",)) and node.args:
                first = eval_path(node.args[0])
                if first is None:
                    first_s = eval_str(node.args[0])
                    if first_s is None:
                        return None
                    first = {p for s in first_s if (p := norm_rel(s)) is not None}
                if not first:
                    return None
                rest = [eval_path(a) or eval_str(a) or {"*"} for a in node.args[1:]]
                return _join_paths(first, rest)
            if isinstance(node.func, ast.Attribute):
                attr = node.func.attr
                if attr in ("resolve", "absolute") and not node.args:
                    return eval_path(node.func.value)
                if attr == "with_name" and len(node.args) == 1:
                    base = eval_path(node.func.value)
                    name = eval_str(node.args[0])
                    if base and name:
                        parents = {p for s in base if (p := _parent_of(s, 1)) is not None}
                        return _join_paths(parents, [name]) if parents else None
                if attr == "joinpath" and node.args:
                    base = eval_path(node.func.value)
                    if base:
                        rest = [eval_path(a) or eval_str(a) or {"*"} for a in node.args]
                        return _join_paths(base, rest)
                if attr in ("glob", "rglob") and len(node.args) == 1:
                    base = eval_path(node.func.value)
                    pat = eval_str(node.args[0]) or {"*"}
                    if base:
                        if attr == "rglob":
                            return {f"{b}/" for b in base if b}
                        return _join_paths(base, [pat])
                if attr == "iterdir" and not node.args:
                    base = eval_path(node.func.value)
                    if base:
                        return {f"{b}/" for b in base if b}
                if (attr in ("listdir", "scandir", "walk")
                        and isinstance(node.func.value, ast.Name) and node.func.value.id == "os"
                        and node.args):
                    base = eval_path(node.args[0])
                    if base:
                        return {f"{b}/" for b in base if b}
        if isinstance(node, ast.Attribute) and node.attr == "parent":
            sub = eval_path(node.value)
            if not sub:
                return None
            return {p for s in sub if (p := _parent_of(s, 1)) is not None} or None
        if isinstance(node, ast.Subscript):
            if isinstance(node.value, ast.Attribute) and node.value.attr == "parents":
                if (isinstance(node.slice, ast.Constant)
                        and isinstance(node.slice.value, int) and node.slice.value >= 0):
                    sub = eval_path(node.value.value)
                    if sub:
                        return {p for s in sub if (p := _parent_of(s, node.slice.value + 1)) is not None} or None
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            lhs = eval_path(node.left)
            if lhs is not None:
                rhs = eval_path(node.right) or eval_str(node.right) or {"*"}
                return _join_paths(lhs, [rhs])
        return None

    def bind_target(target: ast.expr, expr: ast.expr) -> None:
        if isinstance(target, ast.Name):
            pv = eval_path(expr)
            if pv is not None:
                path_env.setdefault(target.id, set()).update(pv)
            sv = eval_str(expr)
            if sv is not None:
                str_env.setdefault(target.id, set()).update(sv)
        elif isinstance(target, (ast.Tuple, ast.List)) and isinstance(expr, (ast.Tuple, ast.List)):
            for t, e in zip(target.elts, expr.elts):
                bind_target(t, e)

    for _ in range(3):
        for node in ast.walk(tree):
            if isinstance(node, ast.Assign):
                for t in node.targets:
                    bind_target(t, node.value)
            elif isinstance(node, ast.AnnAssign) and node.value is not None:
                bind_target(node.target, node.value)
            elif isinstance(node, ast.For):
                it = node.iter
                if isinstance(it, (ast.Tuple, ast.List)):
                    for elt in it.elts:
                        bind_target(node.target, elt)
                elif isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id in func_yields:
                    for yielded in func_yields[it.func.id]:
                        bind_target(node.target, yielded)

    parent_map: dict[int, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parent_map[id(child)] = parent

    def is_intermediate(node: ast.AST) -> bool:
        p = parent_map.get(id(node))
        if p is None:
            return False
        if isinstance(p, ast.BinOp) and isinstance(p.op, ast.Div) and p.left is node:
            return True
        if isinstance(p, ast.Attribute) and p.value is node and p.attr in (
            "parent", "parents", "resolve", "absolute", "with_name", "joinpath", "glob", "rglob", "iterdir",
        ):
            return True
        if isinstance(p, ast.Subscript) and isinstance(p.value, ast.Attribute) and p.value.attr == "parents":
            return True
        if isinstance(p, ast.Call):
            if isinstance(p.func, ast.Name) and p.func.id in ("str", "fspath", "Path", "PurePath", "PurePosixPath"):
                return True
            if is_os_path_call(p.func, ("abspath", "realpath", "normpath", "dirname", "join")):
                return True
            if (isinstance(p.func, ast.Attribute) and p.func.attr in ("listdir", "scandir", "walk")
                    and isinstance(p.func.value, ast.Name) and p.func.value.id == "os"):
                return True
        return isinstance(p, (ast.Assign, ast.AnnAssign)) and p.value is node

    deps: set[str] = set()
    sys_path_dirs: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if (isinstance(node.func.value, ast.Attribute)
                    and isinstance(node.func.value.value, ast.Name)
                    and node.func.value.value.id == "sys"
                    and node.func.value.attr == "path"
                    and node.func.attr in ("insert", "append", "extend")):
                args = node.args[1:] if node.func.attr == "insert" else node.args
                for arg in args:
                    elts = arg.elts if isinstance(arg, (ast.List, ast.Tuple)) else [arg]
                    for elt in elts:
                        pv = eval_path(elt)
                        if pv:
                            sys_path_dirs.update(p.rstrip("/") for p in pv)
        elif isinstance(node, (ast.Assign, ast.AugAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for target in targets:
                base = target.value if isinstance(target, ast.Subscript) else target
                if (isinstance(base, ast.Attribute) and isinstance(base.value, ast.Name)
                        and base.value.id == "sys" and base.attr == "path"):
                    val = node.value
                    elts = val.elts if isinstance(val, (ast.List, ast.Tuple)) else [val]
                    for elt in elts:
                        pv = eval_path(elt)
                        if pv:
                            sys_path_dirs.update(p.rstrip("/") for p in pv)

        if not isinstance(node, ast.expr) or isinstance(getattr(node, "ctx", None), (ast.Store, ast.Del)):
            continue
        pv = eval_path(node)
        if not pv:
            continue
        intermediate = is_intermediate(node)
        for candidate in pv:
            if not candidate or candidate == "*":
                continue
            as_dir = candidate.endswith("/")
            stripped = candidate.rstrip("/")
            if not as_dir and stripped in repo.file_set:
                deps.add(stripped)
            elif any(c in GLOB for c in stripped):
                if not stripped.startswith("*") and repo.matches_glob(stripped):
                    deps.add(stripped)
            elif not intermediate and is_specific_dir(stripped, repo):
                deps.add(stripped + "/")

    import_files: set[str] = set()
    # Resolve dotted imports against repo root (e.g. `from scripts import x`) and sys.path dirs.
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".", 1)[0]
                if top in TOP_DIRS:
                    import_files |= _resolve_module_paths(alias.name, {""}, repo)
                if sys_path_dirs and top not in STANDARD and top not in INSTALLED:
                    import_files |= _resolve_module_paths(alias.name, sys_path_dirs, repo)
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            top = node.module.split(".", 1)[0]
            dirs = set()
            if top in TOP_DIRS:
                dirs.add("")
            if sys_path_dirs and top not in STANDARD and top not in INSTALLED:
                dirs |= sys_path_dirs
            if dirs:
                import_files |= _resolve_module_paths(node.module, dirs, repo)
                for alias in node.names:
                    if alias.name != "*":
                        import_files |= _resolve_module_paths(f"{node.module}.{alias.name}", dirs, repo)
    if sys_path_dirs:
        for mod in DYN_IMPORT.findall(content):
            if mod not in STANDARD and mod not in INSTALLED:
                import_files |= _resolve_module_paths(mod, sys_path_dirs, repo)
    return deps, import_files


def file_dependencies(path: str, repo: Repository) -> tuple[set[str], set[str], set[str]]:
    """Return (literal tokens, constructed tokens, referenced code files) for one file."""
    cached = repo._deps.get(path)
    if cached is not None:
        return cached
    content = repo.read(path)
    base = posixpath.dirname(path)
    literal: set[str] = set()
    extra: set[str] = set()
    code_deps: set[str] = set()
    is_code = path.endswith(CODE)

    def record(raw: str, bucket: set[str], *, from_code: bool = False) -> None:
        as_dir = raw.endswith("/")
        cleaned = clean(raw.rstrip("/"))
        if not cleaned:
            return
        if any(c in GLOB for c in cleaned):
            bucket.add(cleaned)
        elif cleaned in repo.file_set:
            bucket.add(cleaned)
            if from_code and cleaned.endswith(CODE):
                code_deps.add(cleaned)
        elif cleaned in repo.dirs:
            if as_dir:
                if is_specific_dir(cleaned, repo):
                    bucket.add(cleaned + "/")
            elif package_root(cleaned, repo.file_set) == cleaned + "/":
                bucket.add(cleaned + "/")

    for token in PATH.findall(content):
        record(token, literal, from_code=is_code)
    for token in RELATIVE.findall(content):
        record(posixpath.join(base, token), literal, from_code=is_code)

    if path.endswith(".sh"):
        expanded = expand_variables(content)
        cd_bases = [base] + [d for raw in CD_DIR.findall(expanded)
                             if (d := norm_rel(posixpath.join(base, raw))) is not None]
        for token in PATH.findall(expanded):
            record(token, extra, from_code=True)
        for token in RELATIVE.findall(expanded):
            for cbase in cd_bases:
                record(posixpath.join(cbase, token), extra, from_code=True)
        for inc_dir in INCLUDE_FLAG.findall(expanded):
            for cbase in cd_bases:
                joined = norm_rel(posixpath.join(cbase, inc_dir))
                if joined and is_specific_dir(joined, repo):
                    extra.add(joined + "/")

    if path.endswith(C_CODE):
        for inc in C_INCLUDE.findall(content):
            joined = norm_rel(posixpath.join(base, inc))
            if joined:
                record(joined, extra, from_code=True)

    if path.endswith((".py", ".pyx")):
        if PY_PATH_HINT.search(content):
            ast_deps, imp_files = python_ast_dependencies(path, content, repo)
            for dep in ast_deps:
                record(dep, extra, from_code=True)
            for imp in imp_files:
                record(imp, extra, from_code=True)
        else:
            for frm, imp in PY_IMPORT.findall(content):
                names = [frm] if frm else [n.strip().split(" ")[0] for n in imp.split(",")]
                for name in names:
                    if name and name.split(".", 1)[0] in TOP_DIRS:
                        for found in _resolve_module_paths(name, {""}, repo):
                            record(found, extra, from_code=True)
        for mod in python_imports(content) - STANDARD - INSTALLED:
            for found in _resolve_module_paths(mod, {base}, repo):
                if found != path:
                    record(found, extra, from_code=True)

    result = (literal, extra, code_deps)
    repo._deps[path] = result
    return result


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
        expanded_body = expand_variables(body)
        workdirs = [clean(w) for w in WORKDIR.findall(text)]
        cmd_bases = list(dict.fromkeys(workdirs + [
            d for raw in CD_DIR.findall(expanded_body)
            for base in (workdirs or [""])
            if (d := norm_rel(posixpath.join(base, raw))) is not None and d
        ]))
        tokens = [clean(t) for t in PATH.findall(body) + PATH.findall(expanded_body)]
        tokens += [w + "/" for w in workdirs if w]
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
        direct_files = set(step.files)
        # Relative paths, -I include dirs and PYTHONPATH in the step command itself.
        cmd_extra_py: set[str] = set()
        cmd_extra_inc: set[str] = set()
        for rel in RELATIVE.findall(expanded_body):
            for base in cmd_bases:
                add_dependency(step, posixpath.join(base, rel), repo)
        for raw_pp in PYTHONPATH_RE.findall(expanded_body):
            for entry in raw_pp.split(":"):
                for base in (cmd_bases or [""]):
                    joined = norm_rel(posixpath.join(base, entry))
                    if joined is not None and (joined == "" or joined in repo.dirs):
                        cmd_extra_py.add(joined)
                        if joined:
                            add_dependency(step, joined + "/", repo)
        for inc_dir in INCLUDE_FLAG.findall(expanded_body):
            for base in (cmd_bases or [""]):
                joined = norm_rel(posixpath.join(base, inc_dir))
                if joined and joined in repo.dirs:
                    cmd_extra_inc.add(joined)
                    add_dependency(step, joined + "/", repo)
        # Walk every non-Markdown file in own packages and directly invoked files,
        # and follow external code files they compile, run, or import transitively.
        pending = [path for root in own_roots for path in repo.under(root)
                   if not path.endswith(TEXT_SKIP)]
        pending += [f for f in sorted(direct_files)
                    if f in repo.file_set and f not in SELF and not f.endswith(TEXT_SKIP)]
        visited: set[str] = set()
        while pending:
            path = pending.pop()
            if path in visited:
                continue
            visited.add(path)
            literal_tokens, extra_tokens, code_deps = file_dependencies(path, repo)
            for token in literal_tokens:
                add_dependency(step, token, repo)
            for token in extra_tokens:
                add_dependency(step, token, repo, skip_own=True)
            for dep in code_deps:
                if dep not in visited:
                    pending.append(dep)
            if cmd_extra_py and path.endswith((".py", ".pyx")):
                for mod in python_imports(repo.read(path)) - STANDARD - INSTALLED:
                    for found in _resolve_module_paths(mod, cmd_extra_py, repo):
                        add_dependency(step, found, repo)
                        if found not in visited:
                            pending.append(found)
            if cmd_extra_inc and path.endswith(C_CODE):
                for inc in C_INCLUDE.findall(repo.read(path)):
                    for inc_dir in cmd_extra_inc:
                        joined = norm_rel(posixpath.join(inc_dir, inc))
                        if joined and joined in repo.file_set:
                            add_dependency(step, joined, repo)
                            if joined not in visited:
                                pending.append(joined)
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
