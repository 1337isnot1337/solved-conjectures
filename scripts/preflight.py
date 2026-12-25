#!/usr/bin/env python3
"""Run the checks that apply to this branch's commits and list every problem at once.

Commit first, then run this before pushing. It compares HEAD with the branch it left,
origin/main or origin/research, and runs the same checkers as the hosted checks. It also
lists every formula that the site's Pandoc rejects, because the site build stops at the first.
"""

import argparse
import json
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from build_site import ROOT, nodes, pandoc, portable_tags, read_markdown
from check_github_math import dropped_formulas

SITE_INPUT = re.compile(r"(README|CONTENTS|HISTORY)\.md$|(results|docs|site)/|scripts/(test_)?build_site\.py$|scripts/check_site\.py$")
SITE_PAGE = re.compile(r"((README|CONTENTS|HISTORY)|(results|docs)/.*)\.md$")


def git(*arguments):
    return subprocess.run(["git", *arguments], cwd=ROOT, capture_output=True, text=True, check=True).stdout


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
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--base", choices=("main", "research"), help="branch the pull request targets (default: the nearer one)")
    base = parser.parse_args().base or nearest_base()
    for tool in ("pandoc", "gh"):
        if not shutil.which(tool):
            sys.exit(f"Preflight needs {tool} on PATH" + (" (version 3.x)." if tool == "pandoc" else "."))
    start = git("merge-base", f"origin/{base}", "HEAD").strip()
    changed = git("diff", "--name-only", "--no-renames", "-z", start, "HEAD").split("\0")[:-1]
    pages = [name for name in changed if name.endswith(".md") and (ROOT / name).is_file()]
    print(f"Checking {len(changed)} changed files against origin/{base}.")
    good = True
    if git("status", "--porcelain", "--untracked-files=no").strip():
        good = False
        print("FAILED uncommitted changes: the checks read HEAD, so commit first")
    good &= run("markdown", "scripts/check_lean_docs.py", "--changed-since", start)
    if run("github-math", "scripts/check_github_math.py", "--changed-since", start):
        # GitHub and Pandoc can misread a page the same way, and then the comparison passes.
        for name in pages:
            for line, cause in dropped_formulas((ROOT / name).read_text(encoding="utf-8")):
                good = False
                print(f"{name}:{line}: {cause}")
    else:
        good = False
    if "README.md" in changed:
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
