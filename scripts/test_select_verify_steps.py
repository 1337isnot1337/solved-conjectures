#!/usr/bin/env python3
"""Tests for the verify.yml step selector, and checks on the real workflow."""

from pathlib import Path
import re
import tempfile
import unittest

import select_verify_steps as selector

ROOT = Path(__file__).resolve().parents[1]
HEAD = """name: Verify
on:
  pull_request:
    paths: ['results/**']
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - name: Select the steps this pull request can affect
        id: scope
        run: python3 scripts/select_verify_steps.py
"""


def step(key, name, run, extra=""):
    lines = [f"      - name: {name}",
             f"        if: ${{{{ !contains(steps.scope.outputs.skip, ',{key},') }}}}"]
    lines += ["        " + line for line in extra.splitlines()]
    lines.append("        run: |")
    lines += ["          " + line for line in run.strip().splitlines()]
    return "\n".join(lines) + "\n"


STEPS = [
    step("v001", "Install the pinned solver", "python3 -m pip install numpy==2.2.6"),
    step("v002", "Check alpha", "python3 results/alpha/verify.py"),
    step("v003", "Check beta", 'd=results/beta\npython3 "$d/check.py"'),
    step("v004", "Check gamma", "python3 verify.py", "working-directory: results/gamma"),
    step("v005", "Write delta", "python3 results/delta/make.py > \"$RUNNER_TEMP/delta.txt\""),
    step("v006", "Read delta", "python3 results/epsilon/read.py \"$RUNNER_TEMP/delta.txt\""),
    step("v007", "Check the shared script", "python3 scripts/shared_check.py results/zeta"),
    step("v008", "Install headers", "sudo apt-get install -y libboost-dev"),
]
FILES = {
    "results/alpha/verify.py": "import json\nprint(open('results/beta/data.json').read())\n",
    "results/beta/check.py": "from helper import total\n",
    "results/beta/helper.py": "import numpy\ntotal = 1\n",
    "results/beta/data.json": "{}\n",
    "results/beta/notes/search.py": "import pysat\n",
    "results/gamma/verify.py": "print('ok')\n",
    "results/delta/make.py": "print(1)\n",
    "results/epsilon/read.py": "import sys\n",
    "results/zeta/input.txt": "1\n",
    "scripts/shared_check.py": "import sys\n",
    "scripts/select_verify_steps.py": "",
}


class SelectorTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        for name, text in FILES.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(text)
        self.repo = selector.Repository(root, list(FILES))
        self.base = HEAD + "".join(STEPS)

    def tearDown(self):
        self.tmp.cleanup()

    def run_keys(self, changed, head=None):
        skip, run, steps, reason = selector.select(self.base, head or self.base, changed, self.repo)
        return sorted(steps[i].key for i in run if steps[i].key), reason

    def test_inputs_come_from_paths_variables_and_working_directories(self):
        _, blocks = selector.split_workflow(self.base)
        steps = {s.key: s for s in selector.analyse(blocks, self.repo)}
        self.assertEqual(steps["v002"].roots, {"results/alpha/"})
        self.assertIn("results/beta/data.json", steps["v002"].files)
        self.assertEqual(steps["v003"].roots, {"results/beta/"})
        self.assertEqual(steps["v004"].roots, {"results/gamma/"})
        self.assertIn("scripts/shared_check.py", steps["v007"].files)
        self.assertEqual(steps["v008"].always, "names no repository path")

    def test_a_package_change_runs_its_steps_and_what_they_rely_on(self):
        # beta's verifier imports a local module that uses the pinned module.
        keys, reason = self.run_keys(["results/beta/helper.py"])
        self.assertEqual((keys, reason), (["v001", "v003", "v008"], ""))
        # alpha's verifier reads one file in beta.
        keys, reason = self.run_keys(["results/beta/data.json"])
        self.assertEqual((keys, reason), (["v001", "v002", "v003", "v008"], ""))

    def test_code_a_step_never_runs_adds_no_requirement(self):
        keys, _ = self.run_keys(["results/gamma/verify.py"])
        self.assertEqual(keys, ["v001", "v004", "v008"])

    def test_a_shared_temporary_path_pulls_in_its_writer(self):
        keys, _ = self.run_keys(["results/epsilon/read.py"])
        self.assertEqual(keys, ["v001", "v005", "v006", "v008"])

    def test_unrelated_changes_skip_every_attributed_step(self):
        keys, reason = self.run_keys(["results/omega/README.md"])
        self.assertEqual((keys, reason), (["v001", "v008"], ""))

    def test_full_runs(self):
        cases = {
            "scripts/select_verify_steps.py": "the step selector changed",
            "scripts/test_select_verify_steps.py": "the step selector changed",
            "scripts/shared_check.py": "a script that verifiers read changed",
        }
        for path, reason in cases.items():
            keys, why = self.run_keys([path])
            self.assertEqual(len(keys), len(STEPS), path)
            self.assertTrue(why.startswith(reason), why)

    def test_workflow_edits(self):
        edited = self.base.replace("python3 results/alpha/verify.py", "python3 results/alpha/verify.py --all")
        self.assertIn("an existing step changed", self.run_keys([], edited)[1])
        removed = self.base.replace(STEPS[3], "")
        self.assertIn("an existing step changed", self.run_keys([], removed)[1])
        environment = self.base.replace("    runs-on:", "    env:\n      X: 1\n    runs-on:")
        self.assertIn("outside its triggers", self.run_keys([], environment)[1])
        triggers = self.base.replace("'results/**'", "'results/**', 'docs/**'")
        self.assertEqual(self.run_keys(["results/gamma/verify.py"], triggers), (["v001", "v004", "v008"], ""))

    def test_inserted_steps(self):
        new = step("v009", "Check theta", "python3 results/theta/verify.py results/zeta/input.txt")
        head = self.base.replace(STEPS[4], new + STEPS[4])
        keys, reason = self.run_keys(["results/theta/verify.py"], head)
        self.assertEqual((keys, reason), (["v001", "v007", "v008", "v009"], ""))
        for body in ("python3 -m pip install sympy", "echo X=1 >> \"$GITHUB_ENV\"",
                     "python3 results/theta/v.py \"$RUNNER_TEMP/delta.txt\""):
            head = self.base.replace(STEPS[4], step("v009", "Check theta", body) + STEPS[4])
            keys, reason = self.run_keys(["results/theta/v.py"], head)
            self.assertEqual(len(keys), len(STEPS) + 1, body)
            self.assertTrue(reason.startswith("new step"), reason)

    def test_unknown_installs_always_run(self):
        head = self.base.replace(STEPS[1], step("v002", "Check alpha",
                                                "pip install mystery\npython3 results/alpha/verify.py"))
        _, blocks = selector.split_workflow(head)
        steps = {s.key: s for s in selector.analyse(blocks, self.repo)}
        self.assertEqual(steps["v002"].always, "installs mystery")

    def test_missing_and_repeated_keys_only_warn(self):
        unkeyed = STEPS[2].replace("        if: ${{ !contains(steps.scope.outputs.skip, ',v003,') }}\n", "")
        repeated = STEPS[3].replace("v004", "v002")
        head = self.base.replace(STEPS[2], unkeyed).replace(STEPS[3], repeated)
        _, blocks = selector.split_workflow(head)
        warnings, free = selector.key_problems(selector.analyse(blocks, self.repo))
        self.assertEqual(free, "v009")
        self.assertEqual(len(warnings), 2, warnings)
        _, run, steps, reason = selector.select(head, head, ["results/alpha/verify.py"], self.repo)
        # beta has no key, so it runs; gamma shares alpha's key.
        self.assertEqual(reason, "")
        self.assertEqual(sorted(steps[i].name for i in run if steps[i].name.startswith("Check ")),
                         ["Check alpha", "Check beta", "Check gamma"])

    def test_the_latest_install_decides_the_version(self):
        extra = step("v010", "Install it again", "python3 -m pip install numpy==2.2.6")
        workflow = self.base.replace(STEPS[2], extra + STEPS[2])
        _, blocks = selector.split_workflow(workflow)
        steps = selector.analyse(blocks, self.repo)
        needs = selector.requirements(steps)
        beta = next(s for s in steps if s.key == "v003")
        self.assertEqual({steps[i].key for i in needs[beta.index]}, {"v010"})


class WorkflowTests(unittest.TestCase):
    def test_scope_conditions_are_well_formed(self):
        # A step without a key, or with a repeated key, only runs more often.
        # A mistyped condition could skip a step on every event, so it fails.
        text = (ROOT / selector.WORKFLOW).read_text(encoding="utf-8")
        _, blocks = selector.split_workflow(text)
        for block in blocks:
            found = selector.KEY.findall(block)
            self.assertEqual(block.count("steps.scope.outputs.skip"), len(found),
                             "malformed scope condition; copy a neighbouring step's if: line:\n" + block[:300])
            self.assertLessEqual(len(found), 1, "more than one scope condition:\n" + block[:300])

    def test_the_selector_runs_only_on_pull_requests_and_fails_open(self):
        text = (ROOT / selector.WORKFLOW).read_text(encoding="utf-8")
        block = re.search(r"      - name: Select the steps this pull request can affect\n(?:        .*\n)+", text)
        self.assertIsNotNone(block)
        self.assertIn("        id: scope\n", block.group(0))
        self.assertIn("        if: github.event_name == 'pull_request'\n", block.group(0))
        self.assertIn("        continue-on-error: true\n", block.group(0))


if __name__ == "__main__":
    unittest.main()
