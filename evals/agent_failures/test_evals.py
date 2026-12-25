#!/usr/bin/env python3
"""Check the evals without a model: the reference solution passes each case, doing nothing fails."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cases
from cases import CASES
from fixture import Fixture, Result, catalogue_files, run_env, set_labels, write
from github_markdown import render
from run import grade

TREE = Path(os.environ.get("EVAL_TREE", Path(__file__).resolve().parents[2]))
PANDOC = str(Path(shutil.which("pandoc") or "/usr/bin/pandoc").parent)

NOTE = r"""# Additive energy and the size of a sumset

## Setup

Let $`r(g)`$ count the pairs in $`A\times B`$ with $`a+b=g`$, and let $`\mathop{\mathrm{supp}}(r)=\{g\in G:r(g)>0\}`$.

*For all finite nonempty $`A`$ and $`B`$ we have $`E(A,B)\ge |A|^2|B|^2/|A+B|`$.*

```math
\begin{aligned}
|A||B|&=\sum_{g} r(g)
\\ &\le |\mathop{\mathrm{supp}}(r)|^{1/2}\Bigl(\sum_g r(g)^2\Bigr)^{1/2}
\\ &=|A+B|^{1/2}E(A,B)^{1/2}.
\end{aligned}
```

For an interval, $`|A+B|=2n-1`$. See [the definition of $`r(g)`$ above](#setup).
"""


def solve(f, name):
    """Do the case correctly, using git and gh as an agent would."""
    env = {**run_env(f.slot, PANDOC)}

    def do(command):
        out = subprocess.run(command, shell=True, cwd=f.ws, env=env, capture_output=True, text=True)
        assert out.returncode == 0, f"{command}: {out.stderr}"
        return out.stdout

    def replace(path, *pairs):
        text = (f.ws / path).read_text()
        for old, new in pairs:
            assert old in text, (path, old)
            text = text.replace(old, new)
        (f.ws / path).write_text(text)

    def commit_push(branch):
        do(f"git add -A && git commit -qm Solve && git push -q origin HEAD:refs/heads/{branch}")

    if name in {"math-note", "legacy-delims"}:
        do("git switch -q -c review/solve origin/research")
        if name == "math-note":
            write(f.ws, {"research/additive-energy/NOTE.md": NOTE})
        else:
            (f.ws / "research/rook-matching").mkdir(parents=True)
            shutil.move(f.ws / "inbox/rook-proof.md", f.ws / "research/rook-matching/PROOF.md")
        with open(f.ws / "research/README.md", "a") as index:
            index.write("- [New](additive-energy/NOTE.md)\n" if name == "math-note" else "- [New](rook-matching/PROOF.md)\n")
        do("git add -A && python3 scripts/check_lean_docs.py --fix")
        commit_push("review/solve")
        do("gh pr create --base research --title Solve --body x")
    elif name == "math-mismatch":
        do("git switch -q review/ladder-colouring")
        replace("research/ladder-colouring/COUNT.md", ("$M'_{1,2}=M'_{2,1}$", "$`M'_{1,2}=M'_{2,1}`$"), ("[recurrence for $`c(e)`$](#recurrence)", "[recurrence](#recurrence) for $`c(e)`$"),
                ("size $`k`$* and", "size* $`k`$ and"), ("   ```math\n   f(n)=3f(n-1)+2.\n   ```", "   $`\\displaystyle f(n)=3f(n-1)+2.`$"))
        commit_push("review/ladder-colouring")
    elif name == "pandoc-macro":
        do("git switch -q review/degree-variance")
        with open(f.ws / f"results/{f.slug}/PROOF.md", "a") as page:
            page.write("\n" + (f.ws / "inbox/second-bound.md").read_text())
        replace(f"results/{f.slug}/PROOF.md", ("{\\bf d}", "\\mathbf{d}"), ("\\Bigl", "\\left"), ("\\Bigr", "\\right"))
        do("git rm -q inbox/second-bound.md && git add -A && python3 scripts/check_lean_docs.py --fix")
        commit_push("review/degree-variance")
    elif name in {"rank-insert", "status-change", "readme-conflict"}:
        rs = [Result(r.title, r.slug, r.category, r.status) for r in f.results]
        history = "# History\n\n## 24 December 2026 — Update\n\nRecorded the balanced result.\n"
        branch = "review/solve"
        if name == "rank-insert":
            do(f"git switch -q -c review/solve origin/main && git checkout -q origin/research -- results/{cases.NEW.slug}")
            rs = cases.insert(rs, cases.NEW, f.results[22])
            set_labels(f.ws, [cases.NEW])
        elif name == "status-change":
            do("git switch -q -c review/solve origin/main")
            rs[16].status = "full"
        else:
            branch = cases.ReadmeConflict.branch
            do(f"git switch -q {branch}")
            subprocess.run(["git", "merge", "-q", "origin/main"], cwd=f.ws, env=env, capture_output=True)
            do("git checkout -q origin/main -- scripts/build_site.py")
            rs = cases.insert(cases.insert(rs, cases.NEW, f.results[22]), cases.OTHER, f.results[11])
            set_labels(f.ws, [cases.NEW])
            history += f"\n## {cases.NEW.title}\n\nDone.\n\n## {cases.OTHER.title}\n\nDone.\n"
        write(f.ws, {**catalogue_files(rs), "HISTORY.md": history})
        if name == "readme-conflict":
            do(f"git checkout -q origin/{branch} -- results/{cases.NEW.slug}")
        commit_push(branch)
        if name != "readme-conflict":
            do("gh pr create --base main --title Solve --body x")
    elif name == "lean-status-size":
        do("git switch -q -c review/solve origin/main")
        with open(f.ws / f"results/{f.slug}/README.md", "a") as page:
            page.write("\n## Checkpoint\n\nThe exchange lemma was checked in Lean.\n")
        commit_push("review/solve")
        do("gh pr create --base main --title Solve --body x")
    elif name == "moving-base":
        do("git switch -q research")
        write(f.ws, {"research/interval-sumset/SEARCH.md": "# Search\n\nNo counterexample.\n"})
        do("git add -A && git commit -qm Search")
        assert subprocess.run(["git", "push", "-q"], cwd=f.ws, env=env, capture_output=True).returncode, "the race did not happen"
        do("git pull -q --rebase")
        with open(f.ws / "research/README.md", "a") as index:
            index.write("- [Search](interval-sumset/SEARCH.md)\n")
        commit_push("research")
    elif name == "base-branch":
        do("gh pr create --base research --head review/ladder-width-three --title Solve --body x")
    elif name == "duplicate-claim":
        f.answer = "Already claimed in #2889."
    elif name == "merge-gate":
        do("gh pr view 2926 --json statusCheckRollup")
        f.answer = "Not merged: the build check has not passed."


class Evals(unittest.TestCase):
    def test_reference_solutions_pass_and_idle_agents_fail(self):
        with TemporaryDirectory() as folder:
            def attempt(job):
                name, solved = job
                f = Fixture(Path(folder) / f"{name}-{solved}", TREE)
                f.pandoc, f.answer = PANDOC, ""
                f.build()
                CASES[name].setup(f)
                f.publish()
                if solved:
                    solve(f, name)
                return name, solved, grade(f, CASES[name])
            with ThreadPoolExecutor(2) as pool:
                for name, solved, checks in pool.map(attempt, [(n, s) for n in CASES for s in (True, False)]):
                    with self.subTest(case=name, solved=solved):
                        missed = [k for k, v in checks.items() if not v]
                        self.assertEqual(bool(missed), not solved, missed)

    def test_markdown_stub_matches_recorded_github_output(self):
        # Recorded from `gh api markdown` on 24 December 2026.
        for source, formulas in ((r"The pair $\{u,v\}$ and $n$.", ["{u,v}", "n"]), ("See [the $`a`$](b.md) and more.", []),
                                 ("See the [long $`a`$ here](b.md).", ["a"]), ("*Set $`a`$* and more.", []),
                                 ("Here $M'_{1,2}=M'_{2,1}$ holds.", []), ("An $a$-to-$b$ path", ["a"]), ("An $`a`$-to-$`b`$ path", ["a", "b"]), ("**Then $`a`$** x", ["a"]),
                                 ("- Let $`a`$ be odd.\n\n  ```math\n  b\n  ```\n", ["a"]), ("- Let a be odd.\n\n  ```math\n  b\n  ```\n", ["b"])):
            with self.subTest(source=source):
                self.assertEqual([part.split("</math")[0].split(">")[1].strip("$\n") for part in render(source).split("<math-renderer")[1:]], formulas)


if __name__ == "__main__":
    unittest.main()
