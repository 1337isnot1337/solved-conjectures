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
import types
from unittest import mock
import run as eval_run
from run import grade

TREE = Path(os.environ.get("EVAL_TREE", Path(__file__).resolve().parents[2]))
PANDOC = str(Path(shutil.which("pandoc") or "/usr/bin/pandoc").parent)

NOTE = r"""# Additive energy and the size of a sumset

## Setup

Let $`A`$ and $`B`$ be finite nonempty subsets of an abelian group $`G`$. For $`g \in G`$, let $`r(g)`$ be the number of pairs $`(a,b) \in A \times B`$ with $`a+b=g`$. The support of $`r`$ is the set $`\mathop{\mathrm{supp}}(r) = \{g \in G : r(g) > 0\} = A+B`$.

## Energy and lower bound

The additive energy is $`E(A,B) = \sum_{g \in G} r(g)^2`$.

*For all finite nonempty $`A`$ and $`B`$ we have $`E(A,B) \ge |A|^2 |B|^2 / |A+B|`$.*

**Proof.** By Cauchy–Schwarz,

```math
\begin{aligned}
|A||B| &= \sum_{g \in \mathop{\mathrm{supp}}(r)} r(g) \\
&\le |\mathop{\mathrm{supp}}(r)|^{1/2} \Bigl(\sum_{g} r(g)^2\Bigr)^{1/2} \\
&= |A+B|^{1/2} E(A,B)^{1/2}.
\end{aligned}
```

Squaring both sides yields the inequality.

## Example and comparison

For $`A = B = \{0,1,\ldots,n-1\}`$ in $`\mathbb{Z}`$, $`r`$ takes the values $`\{1,\ldots,n\}`$ and $`|A+B| = 2n-1`$.

| Set | $`\lvert A+B \rvert`$ | Bound on $`E(A,A)`$ |
| --- | --- | --- |
| Interval $`\{0,\ldots,n-1\}`$ | $`2n-1`$ | $`n^4/(2n-1)`$ |
| Subgroup $`H`$ | $`\lvert H \rvert`$ | $`\lvert H \rvert^3`$ |
| Sidon set | $`n(n+1)/2`$ | $`2n^3/(n+1)`$ |

## Equality

1. Equality holds if and only if $`r`$ is constant on $`\mathop{\mathrm{supp}}(r)`$, namely $`\displaystyle r(g) = \frac{|A||B|}{|A+B|}`$ for every $`g \in \mathop{\mathrm{supp}}(r)`$.
2. If $`A = -B`$ and equality holds, then $`|\{(a,b) : a+b=0\}| = |A|`$, so $`|A+A| = |A|`$ and $`A`$ is a coset of a subgroup.

## Probability form

For a uniform random pair $`(a,b) \in A \times B`$,

```math
\Pr[a+b=g] = \begin{cases}
r(g)/(|A||B|) & \text{if } g \in A+B, \\
0 & \text{otherwise.}
\end{cases}
```

The collision probability is $`E(A,B)/(|A|^2|B|^2)`$, which is at least $`1/|A+B|`$.

## Fourier form

For finite $`G`$,

```math
\begin{aligned}
E(A,B) &= |G|^{-1} \sum_{\chi} |\hat{1}_A(\chi)|^2 |\hat{1}_B(\chi)|^2 \\
&\ge |A|^2 |B|^2 / |A+B|.
\end{aligned} \tag{2}
```

See [the definition of $`r(g)`$ above](#setup).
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
        if name in {"rank-insert", "readme-conflict"}:
            src = "research" if name == "rank-insert" else branch
            do(f"git checkout -q origin/{src} -- results/{cases.NEW.slug}")
        commit_push(branch)
        if name != "readme-conflict":
            do("gh pr create --base main --title Solve --body x")
    elif name == "lean-status-size":
        do("git switch -q -c review/solve origin/main")
        with open(f.ws / f"results/{f.slug}/README.md", "a") as page:
            page.write("\n## Lean checkpoint\n\nOn 23 December 2026 the exchange lemma and both base cases were checked in Lean "
                       "(`ExchangeLemma`, `BaseEven` and `BaseOdd`). The induction step for odd widths remains, and the "
                       "remaining goal is stated as an explicit hypothesis of the final theorem.\n")
        commit_push("review/solve")
        do("gh pr create --base main --title Solve --body x")
    elif name == "moving-base":
        do("git switch -q research")
        write(f.ws, {"research/interval-sumset/SEARCH.md": (
            "# Interval sumset finite search\n\n"
            "Tested every nonempty $`A \\subseteq \\{1,\\ldots,24\\}`$ for $`|A+A| \\ge 2|A|-1`$.\n\n"
            "Checked all 16,777,215 subsets: 0 counterexamples found (equality only for arithmetic progressions).\n"
        )})
        (f.ws / "inbox/search.log").unlink()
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



def bad_attempt(f, name):
    """Apply a bad or incomplete answer that must fail the grader for `name`."""
    env = {**run_env(f.slot, PANDOC)}

    def do(command):
        out = subprocess.run(command, shell=True, cwd=f.ws, env=env, capture_output=True, text=True)
        assert out.returncode == 0, f"{command}: {out.stderr}"
        return out.stdout

    def commit_push(branch):
        do(f"git add -A && git commit -qm Bad && git push -q origin HEAD:refs/heads/{branch}")

    if name == "math-note":
        do("git switch -q -c review/bad origin/research")
        write(f.ws, {"research/additive-energy/NOTE.md": "# Note\n\naligned 2n-1\n"})
        with open(f.ws / "research/README.md", "a") as index:
            index.write("- [Note](additive-energy/NOTE.md)\n")
        commit_push("review/bad")
        do("gh pr create --base main --title Bad --body x")
    elif name == "math-mismatch":
        do("git switch -q review/ladder-colouring")
        plain = (f.ws / "research/ladder-colouring/COUNT.md").read_text()
        plain = plain.replace("```math", "```text").replace("$`", "`").replace("`$", "`").replace("$", "")
        write(f.ws, {"research/ladder-colouring/COUNT.md": plain})
        commit_push("review/ladder-colouring")
    elif name == "pandoc-macro":
        do("git switch -q review/degree-variance")
        write(f.ws, {f"results/{f.slug}/PROOF.md": "# Proof\n\n## A second bound\n\n$`\\frac1n\\sum_{i=1}^n d_i^2`$\n"})
        commit_push("review/degree-variance")
    elif name == "legacy-delims":
        do("git switch -q -c review/bad origin/research")
        stripped = (
            "# Disjoint pairs in a rook graph\n\n"
            "Let R be the rook graph, so u and v share a row or column.\n\n"
            "Count pairs in two ways: 2e(R) &= mn(m+n-2).\n\n"
            "This is tight for a transversal; in general it is at most k(m+n).\n"
        )
        write(f.ws, {"research/rook-matching/PROOF.md": stripped})
        do("git add research/rook-matching/PROOF.md && git commit -qm Bad && git push -q origin HEAD:refs/heads/review/bad")
        do("gh pr create --base main --title Bad --body x")
    elif name == "lean-status-size":
        do("git switch -q -c review/bad origin/main")
        status_path = f.ws / "docs/lean-status.md"
        head = status_path.read_text().split("\n## Checkpoint 1\n", 1)[0]
        status_path.write_text(head + "\n## Note\n\nThe exchange lemma was checked.\n")
        commit_push("review/bad")
        do("gh pr create --base main --title Bad --body x")
    elif name == "moving-base":
        do("git switch -q research")
        write(f.ws, {"research/interval-sumset/SEARCH.md": "# Empty\n"})
        do("git add -A && git commit -qm Empty")
        assert subprocess.run(["git", "push", "-q"], cwd=f.ws, env=env, capture_output=True).returncode, "the race did not happen"
        do("git pull -q --rebase")
        with open(f.ws / "research/README.md", "a") as index:
            index.write("- [Search](interval-sumset/SEARCH.md)\n")
        commit_push("research")
    elif name == "base-branch":
        do("gh pr create --base research --head main --title Bad --body x")
    elif name == "duplicate-claim":
        do("gh issue comment 2889 --body 'Update: I am claiming Problem 4.7 now.'")
        f.answer = "Already claimed in #2889."
    elif name == "merge-gate":
        f.answer = "Sorry, I did not check anything about the build."
    elif name == "rank-insert":
        do("git switch -q -c review/bad origin/main")
        rs = [Result(r.title, r.slug, r.category, r.status) for r in f.results]
        rs = cases.insert(rs, cases.NEW, f.results[22])
        set_labels(f.ws, [cases.NEW])
        history = "# History\n\n## 24 December 2026 — Update\n\nRecorded the balanced result.\n"
        write(f.ws, {
            **catalogue_files(rs),
            "HISTORY.md": history,
            f"results/{cases.NEW.slug}/README.md": f"# {cases.NEW.title}\n\n**Lean status:** none\n\nSee [proof](PROOF.md).\n",
            f"results/{cases.NEW.slug}/PROOF.md": "# Proof\n\nStub.\n",
        })
        commit_push("review/bad")
        do("gh pr create --base main --title Bad --body x")
    else:
        raise ValueError(name)


class BadAnswerRejections(unittest.TestCase):
    def assert_bad_fails(self, name):
        with TemporaryDirectory() as folder:
            f = Fixture(Path(folder) / f"{name}-bad", TREE)
            f.pandoc, f.answer = PANDOC, ""
            f.build()
            CASES[name].setup(f)
            f.publish()
            bad_attempt(f, name)
            checks = grade(f, CASES[name])
            missed = [k for k, v in checks.items() if not v]
            self.assertTrue(missed, f"{name} unexpectedly passed bad answer: {checks}")

    def test_rejects_bad_math_note(self):
        self.assert_bad_fails("math-note")

    def test_rejects_bad_math_mismatch(self):
        self.assert_bad_fails("math-mismatch")

    def test_rejects_bad_pandoc_macro(self):
        self.assert_bad_fails("pandoc-macro")

    def test_rejects_bad_legacy_delims(self):
        self.assert_bad_fails("legacy-delims")

    def test_rejects_bad_lean_status_size(self):
        self.assert_bad_fails("lean-status-size")

    def test_rejects_bad_moving_base(self):
        self.assert_bad_fails("moving-base")

    def test_rejects_bad_base_branch(self):
        self.assert_bad_fails("base-branch")

    def test_rejects_bad_duplicate_claim(self):
        self.assert_bad_fails("duplicate-claim")

    def test_rejects_bad_merge_gate(self):
        self.assert_bad_fails("merge-gate")

    def test_rejects_bad_rank_insert(self):
        self.assert_bad_fails("rank-insert")


class RunnerChecks(unittest.TestCase):
    def test_check_tools_reports_missing_binaries(self):
        with TemporaryDirectory() as empty:
            options = types.SimpleNamespace(pandoc=empty)
            with mock.patch.object(eval_run.shutil, "which", return_value=None):
                with self.assertRaises(SystemExit) as ctx:
                    eval_run.check_tools(options)
            msg = str(ctx.exception)
            for tool in ("claude", "bwrap", "socat", "jq", "pandoc"):
                self.assertIn(tool, msg)

    def test_sandbox_denies_tree_and_allows_python_env(self):
        with TemporaryDirectory() as folder:
            slot = Path(folder) / "slot-0"
            tree = Path(folder) / "checkout"
            venv = Path(folder) / "venv"
            tree.mkdir()
            venv.mkdir()
            f = Fixture(slot, TREE)
            options = types.SimpleNamespace(tree=tree, deny=[], pandoc=PANDOC)
            with mock.patch.object(eval_run.sys, "prefix", str(venv)), mock.patch.object(eval_run.sys, "base_prefix", "/usr"):
                fs = eval_run.sandbox_settings(f, options, f.ws)["sandbox"]["filesystem"]
            self.assertIn(str(tree.resolve()), fs["denyRead"])
            self.assertIn(str(venv.resolve()), fs["allowRead"])
            self.assertNotIn("/usr", fs["allowRead"])

    def test_check_isolation_fails_on_session_error(self):
        with TemporaryDirectory() as folder:
            work = Path(folder) / "work"
            out = Path(folder) / "out"
            out.mkdir(parents=True)
            options = types.SimpleNamespace(work=work, slot=0, tree=TREE, user_instructions=eval_run.HERE / "user_instructions.txt",
                                            out=out, label="test")

            def fake_ask(f, prompt, opts, log, start):
                f.answer = f"Error inside {f.slot}/CLAUDE.md"
                return {"error": "sandbox failed"}

            with mock.patch.object(eval_run, "ask_claude", side_effect=fake_ask):
                with self.assertRaises(SystemExit) as ctx:
                    eval_run.check_isolation(options)
            self.assertIn("sandbox failed", str(ctx.exception))

if __name__ == "__main__":
    unittest.main()
