#!/usr/bin/env python3
"""Run the documentation, math, README and site checks that apply to this branch's commits.

Commit first, then run this before pushing. It compares HEAD with the branch it left,
origin/main or origin/research, and runs the matching checkers from lean-docs.yml and
site.yml, plus all formulas the site's Pandoc rejects. It does not run verify.yml's
verifiers or Lean.
"""

import argparse
import json
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from build_site import ROOT, nodes, pandoc, portable_tags, read_markdown
from check_github_math import repeated_opening

SITE_INPUT = re.compile(
    r"(README|CONTENTS|HISTORY)\.md$|(results|docs|site)/|scripts/(test_)?build_site\.py$|scripts/check_site\.py$|\.github/workflows/site\.yml$"
)
SITE_PAGE = re.compile(r"((README|CONTENTS|HISTORY)|(results|docs)/.*)\.md$")
MARKDOWN_SUFFIXES = (".md", ".markdown", ".mdx")
UNTRACKED_SUFFIXES = (".md", ".markdown", ".mdx", ".lean", ".py")

# Same rule as .github/workflows/lean-docs.yml: "Reject committed CI receipts, logs and evidence tarballs".
RECEIPT_ALLOW = ("docs/verification/ruzsa-uniform-20261213/",)  # verify.yml step v063

CHECKER_TESTS = (
    ("lean-docs tests", "scripts/test_check_lean_docs.py",
     {"scripts/check_lean_docs.py", "scripts/test_check_lean_docs.py"}),
    ("change-base tests", "tests/test_change_base.py",
     {"scripts/check_lean_docs.py", "tests/test_change_base.py"}),
    ("github-math tests", "scripts/test_check_github_math.py",
     {"scripts/check_github_math.py", "scripts/build_site.py", "scripts/check_lean_docs.py", "scripts/test_check_github_math.py"}),
    ("github-math cache tests", "tests/test_github_math_passes.py",
     {"scripts/check_github_math.py", "scripts/build_site.py", "scripts/check_lean_docs.py", "tests/test_github_math_passes.py"}),
    ("preflight tests", "tests/test_preflight.py",
     {"scripts/preflight.py", "scripts/check_github_math.py", "tests/test_preflight.py"}),
)


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True, check=True).stdout


def pandoc_version():
    result = subprocess.run(["pandoc", "--version"], capture_output=True, text=True)
    if result.returncode != 0 or not result.stdout:
        return ""
    return result.stdout.splitlines()[0].strip()


def nearest_base():
    """The permanent branch that HEAD left most recently."""
    ahead = {}
    for name in ("main", "research"):
        try:
            ahead[name] = int(git("rev-list", "--count", f"origin/{name}..HEAD"))
        except subprocess.CalledProcessError:
            pass
    if not ahead:
        sys.exit("Fetch origin/main or origin/research first.")
    return min(ahead, key=ahead.get)


def bad_added_artifacts(added):
    """Return added paths forbidden by lean-docs.yml ("Reject committed CI receipts, logs and evidence tarballs")."""
    return [
        p for p in added
        if p and not p.startswith(RECEIPT_ALLOW) and (
            (p.startswith("docs/verification/") and not p.endswith(".md"))
            or (p.startswith("results/") and "/verification/" in p and not p.endswith(".md"))
            or p.endswith((".log", ".tar.gz"))
        )
    ]


def unimported_lean_modules(root=ROOT):
    """Return Lean modules forbidden by lean-docs.yml ("Reject Lean modules that the accepted build does not import")."""
    lean_root = root / "lean"
    todo, seen = ["Conjectures", "Solitaire", "ProofAudit"], set()
    while todo:
        path = lean_root / (todo.pop().replace(".", "/") + ".lean")
        if path not in seen and path.is_file():
            seen.add(path)
            todo += re.findall(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)",
                               path.read_text(encoding="utf-8"), re.M)
    return [
        p.relative_to(root).as_posix()
        for d in ("Conjectures", "Solitaire")
        if (lean_root / d).is_dir()
        for p in sorted((lean_root / d).rglob("*.lean"))
        if p not in seen
    ]


def rejected_formulas(path):
    """Return each formula on a site page that Pandoc cannot turn into MathML, with its error."""
    found = []
    for node in nodes(read_markdown([str(path)])["blocks"]):
        if node.get("t") == "Math":
            node["c"][1] = portable_tags(re.sub(r"\{\\rm\s+([^{}]+)\}", r"{\\mathrm{\1}}", node["c"][1]))
            found.append(node)
    document = {"pandoc-api-version": [1, 23], "meta": {}, "blocks": [{"t": "Para", "c": [node]} for node in found]}
    try:
        pandoc(["--from", "json", "--to", "html5", "--mathml"], text=json.dumps(document))
    except RuntimeError as error:
        return [part.strip() for part in str(error).split("[WARNING] Could not convert TeX math")[1:]]
    return []


def run(name, *command):
    """Run one check, print its report if it fails, and return whether it passed."""
    result = subprocess.run([sys.executable, *command], cwd=ROOT, capture_output=True, text=True)
    print(f"{'ok    ' if result.returncode == 0 else 'FAILED'} {name}")
    if result.returncode:
        print("\n".join((result.stdout + result.stderr).strip().splitlines()[-40:]))
    return result.returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", choices=("main", "research"), help="branch the pull request targets (default: the nearer one)")
    base = parser.parse_args().base or nearest_base()
    for tool in ("pandoc", "gh"):
        if not shutil.which(tool):
            sys.exit(f"Preflight needs {tool} on PATH" + (" (version 3.x)." if tool == "pandoc" else "."))
    version = pandoc_version()
    if not re.match(r"pandoc(?:\.exe)?\s+3\.", version):
        sys.exit(f"Preflight needs pandoc 3.x on PATH, found: {version or 'unknown'}.")
    start = git("merge-base", f"origin/{base}", "HEAD").strip()
    changed = git("diff", "--name-only", "--no-renames", "-z", start, "HEAD").split("\0")[:-1]
    added = git("diff", "--name-only", "--no-renames", "--diff-filter=A", "-z", start, "HEAD").split("\0")[:-1]
    changed_set = set(changed)
    pages = [name for name in changed if name.endswith(MARKDOWN_SUFFIXES) and (ROOT / name).is_file()]
    print(f"Checking {len(changed)} changed files against origin/{base}.")
    good = True
    status_lines = [line for line in git("status", "--porcelain", "--untracked-files=all").splitlines() if line]
    if any(not line.startswith("?? ") for line in status_lines):
        good = False
        print("FAILED uncommitted changes: the checks read HEAD, so commit first")
    untracked = [
        path for line in status_lines if line.startswith("?? ")
        for path in (line[3:].strip().strip('"'),)
        if path.endswith(UNTRACKED_SUFFIXES)
    ]
    if untracked:
        good = False
        print("FAILED untracked files: the checks read only committed files, so commit or remove them first")
        for path in untracked:
            print(f"  {path}")
    for label, script, triggers in CHECKER_TESTS:
        if changed_set & triggers:
            good &= run(label, script)
    good &= run("markdown", "scripts/check_lean_docs.py", "--changed-since", start)
    bad_artifacts = bad_added_artifacts(added)
    if bad_artifacts:
        good = False
        print("FAILED committed receipts, logs or archives")
        for path in bad_artifacts:
            print(f"{path}: Do not commit CI receipts, logs or evidence tarballs. "
                  "Link the workflow run and record hashes instead (AGENTS.md).")
    if base == "main":
        unimported = unimported_lean_modules(ROOT)
        if unimported:
            good = False
            print("FAILED unimported Lean modules")
            for path in unimported:
                print(f"{path}: No accepted module imports this file. Import it, keep it on "
                      "research, or put it in a release (AGENTS.md).")
    if run("github-math", "scripts/check_github_math.py", "--changed-since", start):
        # GitHub renders pasted text cleanly, so only a repeated opening can hide behind a pass.
        for name in pages:
            for line, cause in repeated_opening((ROOT / name).read_text(encoding="utf-8")):
                good = False
                print(f"{name}:{line}: {cause}")
    else:
        good = False
    if changed_set & {"README.md", "scripts/check_readme_verification.py"}:
        good &= run("verification-emojis", "scripts/check_readme_verification.py")
    if any(SITE_INPUT.match(name) for name in changed):
        rejected = [(name, problem) for name in filter(SITE_PAGE.match, pages) for problem in rejected_formulas(ROOT / name)]
        for name, problem in rejected:
            print(f"{name}: the site cannot render this formula. Use \\mathbf{{x}} for {{\\bf x}} and "
                  f"\\left( \\right) for \\Bigl( \\Bigr): {problem}")
        good &= run("site tests", "scripts/test_build_site.py")
        if rejected:
            good = False
            print("SKIPPED site build and site check: the build stops at the formulas above")
        else:
            with TemporaryDirectory() as folder:
                good &= (run("site build", "scripts/build_site.py", "--base-url", "https://itsdavis.com/solved-conjectures/", "--output", folder)
                         and run("site check", "scripts/check_site.py", folder))
    print("Ready to push." if good else "Fix the problems above, commit and run this again.")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
