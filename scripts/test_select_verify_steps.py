#!/usr/bin/env python3
"""Tests for the verify.yml step selector, and checks on the real workflow."""

import ast
from pathlib import Path
import posixpath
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
      - name: Select this shard's steps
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
        self.assertEqual(steps["v008"].always, "")

    def test_a_package_change_runs_its_steps_and_what_they_rely_on(self):
        # beta's verifier imports a local module that uses the pinned module.
        keys, reason = self.run_keys(["results/beta/helper.py"])
        self.assertEqual((keys, reason), (["v001", "v003"], ""))
        # alpha's verifier reads one file in beta.
        keys, reason = self.run_keys(["results/beta/data.json"])
        self.assertEqual((keys, reason), (["v001", "v002", "v003"], ""))

    def test_code_a_step_never_runs_adds_no_requirement(self):
        keys, _ = self.run_keys(["results/gamma/verify.py"])
        self.assertEqual(keys, ["v004"])

    def test_a_shared_temporary_path_pulls_in_its_writer(self):
        keys, _ = self.run_keys(["results/epsilon/read.py"])
        self.assertEqual(keys, ["v005", "v006"])

    def test_unrelated_changes_skip_every_attributed_step(self):
        keys, reason = self.run_keys(["results/omega/README.md"])
        self.assertEqual((keys, reason), ([], ""))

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
        self.assertEqual(self.run_keys(["results/gamma/verify.py"], triggers), (["v004"], ""))

    def test_inserted_steps(self):
        new = step("v009", "Check theta", "python3 results/theta/verify.py results/zeta/input.txt")
        head = self.base.replace(STEPS[4], new + STEPS[4])
        keys, reason = self.run_keys(["results/theta/verify.py"], head)
        self.assertEqual((keys, reason), (["v007", "v009"], ""))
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

    def test_only_a_plain_install_of_known_packages_waits_to_be_needed(self):
        for body in ("echo ready", "pip install numpy && echo ready", "pip install numpy\necho ready",
                     "pip install $(cat list.txt)", "sudo apt-get update -qq"):
            head = self.base + step("v009", "Prepare", body)
            _, blocks = selector.split_workflow(head)
            self.assertTrue(selector.analyse(blocks, self.repo)[-1].always, body)

    def shards(self, workflow, count, changed=None):
        """Return the keys each shard is assigned and the keys it executes."""
        if changed is None:
            steps = selector.analyse(selector.split_workflow(workflow)[1], self.repo)
            run = set(range(len(steps)))
        else:
            _, run, steps, _ = selector.select(workflow, workflow, changed, self.repo)
        assigned, executes = selector.assign(steps, run, count)
        self.assertEqual(sorted(i for part in assigned for i in part), sorted(run))
        return [[[steps[i].key for i in sorted(part) if steps[i].key] for part in parts]
                for parts in (assigned, executes)]

    def test_shards_partition_the_steps_and_repeat_only_what_they_rely_on(self):
        everything = [f"v{n:03d}" for n in range(1, 9)]
        for count in range(1, 12):
            assigned, executes = self.shards(self.base, count)
            self.assertEqual(sorted(k for part in assigned for k in part), everything, count)
            for own, run in zip(assigned, executes):
                self.assertLessEqual(set(own), set(run))
                # beta imports NumPy, and epsilon reads what delta wrote.
                for needed, user in (("v001", "v003"), ("v005", "v006")):
                    if user in run:
                        self.assertLess(run.index(needed), run.index(user))
                self.assertLessEqual(set(run) - set(own), {"v001", "v005"})
        self.assertEqual(self.shards(self.base, 1)[1], [everything])

    def test_a_new_step_joins_exactly_one_shard(self):
        head = self.base + step("v009", "Check theta", "python3 results/theta/verify.py")
        assigned, _ = self.shards(head, 3)
        self.assertEqual(sum(part.count("v009") for part in assigned), 1)

    def test_steps_of_one_package_and_steps_with_one_key_share_a_shard(self):
        head = (self.base + step("v009", "Check gamma again", "python3 results/gamma/verify.py --again")
                + step("v002", "Check iota", "python3 results/iota/verify.py"))
        for count in (2, 5, 9):
            assigned, _ = self.shards(head, count)
            self.assertTrue(any({"v004", "v009"} <= set(part) for part in assigned))
            self.assertTrue(any(part.count("v002") == 2 for part in assigned))

    def test_unkeyed_steps_and_unknown_installs_run_in_every_shard(self):
        head = self.base + step("v009", "Install it", "pip install mystery")
        steps = selector.analyse(selector.split_workflow(head)[1], self.repo)
        _, executes = selector.assign(steps, set(range(len(steps))), 4)
        shared = {s.index for s in steps if s.key in (None, "v009")}
        self.assertEqual(len(shared), 3)
        self.assertTrue(all(shared <= part for part in executes))

    def test_a_scoped_pull_request_is_sharded_too(self):
        assigned, executes = self.shards(self.base, 4, ["results/beta/data.json"])
        self.assertEqual(sorted(k for part in assigned for k in part), ["v001", "v002", "v003"])
        self.assertEqual(sum(bool(part) for part in executes), 2)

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


    def test_paths_built_from_parts_and_parents_select_the_step(self):
        root = Path(self.tmp.name)
        extra = {
            "results/libpkg/tool.cpp": "int main() { return 0; }\n",
            "results/libpkg/helper.cpp": "int main() { return 0; }\n",
            "results/seven-data/table.txt": "1\n",
            "results/eight-data/table.txt": "2\n",
            "lean/Conjectures/Gen18To22.lean": "-- data\n",
            "lean/Conjectures/GenRoot.lean": "-- root\n",
            "lean/Conjectures/Unrelated.lean": "-- other\n",
            "results/consumer/verify.py": (
                "import os\n"
                "from pathlib import Path\n"
                "HERE = Path(__file__).resolve().parent\n"
                "ROOT = Path(__file__).resolve().parents[1]\n"
                "LEAN = HERE.parents[1] / 'lean' / 'Conjectures'\n"
                "def names():\n"
                "    for a, b in ((18, 22),):\n"
                "        yield f'Gen{a}To{b}', ''\n"
                "    yield 'GenRoot', ''\n"
                "a = HERE.parent / 'libpkg' / 'tool.cpp'\n"
                "b = ROOT / 'libpkg/helper.cpp'\n"
                "for word in ('seven', 'eight'):\n"
                "    c = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'results', '%s-data' % word, 'table.txt')\n"
                "for name, _ in names():\n"
                "    d = LEAN / (name + '.lean')\n"
            ),
        }
        for name, content in extra.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(content)
        repo = selector.Repository(root, list(FILES) + list(extra))
        workflow = self.base + step("v009", "Check consumer", "python3 results/consumer/verify.py")
        for target in ("results/libpkg/tool.cpp", "results/libpkg/helper.cpp",
                       "results/seven-data/table.txt", "results/eight-data/table.txt",
                       "lean/Conjectures/Gen18To22.lean", "lean/Conjectures/GenRoot.lean"):
            _, run, steps, reason = selector.select(workflow, workflow, [target], repo)
            keys = sorted(steps[i].key for i in run if steps[i].key)
            self.assertIn("v009", keys, target)
            self.assertEqual(reason, "")
        _, run, steps, _ = selector.select(workflow, workflow, ["lean/Conjectures/Unrelated.lean"], repo)
        self.assertNotIn("v009", {steps[i].key for i in run if steps[i].key})

    def test_sys_path_and_pythonpath_imports_select_the_step(self):
        root = Path(self.tmp.name)
        extra = {
            "results/libpkg/shared_mod.py": "VALUE = 7\n",
            "results/libpkg/env_mod.py": "VALUE = 8\n",
            "results/consumer_sys/verify.py": (
                "import sys\n"
                "from pathlib import Path\n"
                "sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'libpkg'))\n"
                "import shared_mod\n"
            ),
            "results/consumer_env/verify.py": "import env_mod\n",
        }
        for name, content in extra.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(content)
        repo = selector.Repository(root, list(FILES) + list(extra))
        workflow = (self.base
                    + step("v009", "Check sys.path consumer", "python3 results/consumer_sys/verify.py")
                    + step("v010", "Check PYTHONPATH consumer",
                           "PYTHONPATH=results/libpkg python3 results/consumer_env/verify.py"))
        _, run, steps, _ = selector.select(workflow, workflow, ["results/libpkg/shared_mod.py"], repo)
        self.assertIn("v009", {steps[i].key for i in run if steps[i].key})
        _, run, steps, _ = selector.select(workflow, workflow, ["results/libpkg/env_mod.py"], repo)
        self.assertIn("v010", {steps[i].key for i in run if steps[i].key})

    def test_transitive_external_code_and_includes_select_the_step(self):
        root = Path(self.tmp.name)
        extra = {
            "results/libpkg/detail.hpp": "constexpr int K = 1;\n",
            "results/libpkg/shared.cpp": '#include "detail.hpp"\nint main() { return 0; }\n',
            "results/libpkg/util.py": "X = 1\n",
            "results/libpkg/table.json": "{}\n",
            "results/libpkg/driver.py": (
                "from pathlib import Path\n"
                "import util\n"
                "DATA = (Path(__file__).resolve().parent / 'table.json').read_text()\n"
            ),
            "results/consumer/verify.py": (
                "import runpy\n"
                "from pathlib import Path\n"
                "HERE = Path(__file__).resolve().parent\n"
                "SRC = HERE.parent / 'libpkg' / 'shared.cpp'\n"
                "runpy.run_path(str(HERE.parent / 'libpkg' / 'driver.py'))\n"
            ),
            "scripts/receipt_tool.py": "import other_tool\n",
            "scripts/other_tool.py": "Y = 2\n",
            "results/gamma/receipt.json": '{"script": "scripts/receipt_tool.py"}\n',
        }
        for name, content in extra.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(content)
        repo = selector.Repository(root, list(FILES) + list(extra))
        workflow = self.base + step("v009", "Check consumer", "python3 results/consumer/verify.py")
        for target in ("results/libpkg/detail.hpp", "results/libpkg/util.py", "results/libpkg/table.json"):
            _, run, steps, _ = selector.select(workflow, workflow, [target], repo)
            self.assertIn("v009", {steps[i].key for i in run if steps[i].key}, target)
        # Non-code JSON receipts mentioning a script must not transitively crawl that script's imports.
        _, _, steps, reason = selector.select(workflow, workflow, ["scripts/other_tool.py"], repo)
        self.assertEqual(reason, "")

    def test_relative_command_paths_and_shell_variables_select_the_step(self):
        root = Path(self.tmp.name)
        extra = {
            "results/libpkg/shared.cpp": "int main() { return 0; }\n",
            "results/consumer_rel/verify.py": "print('ok')\n",
            "results/consumer_sh/run.sh": 'SHARED=results/libpkg\nc++ "$SHARED/shared.cpp" -o /tmp/x\n',
        }
        for name, content in extra.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(content)
        repo = selector.Repository(root, list(FILES) + list(extra))
        workflow = (self.base
                    + step("v009", "Check relative cmd", "c++ ../libpkg/shared.cpp -o /tmp/x",
                           "working-directory: results/consumer_rel")
                    + step("v010", "Check shell script", "sh results/consumer_sh/run.sh"))
        _, run, steps, _ = selector.select(workflow, workflow, ["results/libpkg/shared.cpp"], repo)
        keys = {steps[i].key for i in run if steps[i].key}
        self.assertIn("v009", keys)
        self.assertIn("v010", keys)

    def test_external_compiled_code_pulls_in_its_install_requirements(self):
        root = Path(self.tmp.name)
        extra = {
            "results/libpkg/boost_tool.cpp": "#include <boost/multiprecision/cpp_int.hpp>\nint main() {}\n",
            "results/consumer/verify.py": (
                "from pathlib import Path\n"
                "SRC = Path(__file__).resolve().parents[1] / 'libpkg' / 'boost_tool.cpp'\n"
            ),
        }
        for name, content in extra.items():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_text(content)
        repo = selector.Repository(root, list(FILES) + list(extra))
        workflow = self.base + step("v009", "Check boost consumer", "python3 results/consumer/verify.py")
        _, run, steps, _ = selector.select(workflow, workflow, ["results/libpkg/boost_tool.cpp"], repo)
        keys = sorted(steps[i].key for i in run if steps[i].key)
        self.assertEqual(keys, ["v008", "v009"])


class WorkflowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.repo = selector.Repository(ROOT, selector.tracked_files())
        cls.workflow = (ROOT / selector.WORKFLOW).read_text(encoding="utf-8")
        _, cls.blocks = selector.split_workflow(cls.workflow)
        cls.steps = selector.analyse(cls.blocks, cls.repo)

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

    def test_every_shard_runs_and_a_failure_fails_the_workflow(self):
        text = (ROOT / selector.WORKFLOW).read_text(encoding="utf-8")
        block = re.search(r"      - name: Select this shard's steps\n(?:        .*\n)+", text)
        self.assertIsNotNone(block)
        self.assertIn("        id: scope\n", block.group(0))
        self.assertNotIn("        if:", block.group(0))
        self.assertIn("github.event_name == 'pull_request' && '--base=HEAD^1' || '--all'", block.group(0))
        count = int(re.search(r'--shard "\$SHARD" (\d+)\n', block.group(0)).group(1))
        self.assertIn("        shard: " + str(list(range(count))) + "\n", text)
        self.assertIn("      fail-fast: false\n", text)
        self.assertNotIn("continue-on-error", text)


    def test_known_cross_package_inputs_are_selected(self):
        steps = {s.key: s for s in self.steps if s.key}
        expected = {
            "v414": ["results/seven-speed-spectrum/sporadic.txt", "results/eight-speed-spectrum/sporadic.txt"],
            "v420": ["results/circular-index-complete-minus-edges/check_lean_data.py"],
            "v421": ["results/circular-index-complete-minus-edges/check_lean_data.py"],
            "v426": ["results/tight-six-speeds/modular.cpp", "results/five-speed-spectrum/sieve.cpp"],
            "v427": ["results/tight-six-speeds/modular.cpp"],
            "v428": ["results/tight-six-speeds/modular.cpp"],
            "v429": ["results/tight-six-speeds/modular.cpp", "results/tight-eight-speeds/lifts.cpp"],
            "v432": ["lean/Conjectures/ShiftedLonelyRunner.lean",
                     "lean/Conjectures/ShiftedLonelyRunnerData18To22.lean"],
            "v437": ["results/tight-six-speeds/modular.cpp"],
            "v438": ["results/tight-six-speeds/modular.cpp", "results/seven-speed-spectrum/lift.cpp"],
            "v441": ["results/circular-index-upper-half-delta-2-mod-4/certificates.json",
                     "results/circular-index-upper-half-delta-3-mod-4/certificates.json",
                     "lean/Conjectures/CircularInsertionDegree21.lean",
                     "lean/Conjectures/CircularDeletedWitness07.lean"],
        }
        for key, targets in expected.items():
            for target in targets:
                self.assertTrue(selector.matches(steps[key], target),
                                f"{key} did not select outside input {target}")

    def test_no_step_uses_an_outside_file_the_selector_misses(self):
        """Fail if any step's code references another package or escapes its package without a matching input."""
        repo, steps = self.repo, self.steps
        pkg_roots = sorted({r for f in repo.files if (r := selector.package_root(f, repo.file_set)).endswith("/")})
        slug_to_roots: dict[str, list[str]] = {}
        for pkg in pkg_roots:
            slug = pkg.rstrip("/").split("/")[-1]
            if len(slug) >= 5:
                slug_to_roots.setdefault(slug, []).append(pkg)
        slug_set = set(slug_to_roots)
        plain_slugs = sorted(s for s in slug_set if "-" not in s)
        hyphen_re = re.compile(r"[A-Za-z0-9]+(?:-[A-Za-z0-9]+)+")
        token_re = re.compile(r"[A-Za-z0-9_-]{5,}")

        # Cache per-Python-file code string literals (excluding docstrings) and parent-escape checks.
        py_audit: dict[str, tuple[list[str], bool]] = {}

        def audit_py(path: str) -> tuple[list[str], bool]:
            if path in py_audit:
                return py_audit[path]
            content = repo.read(path)
            has_slug = (("-" in content and any(tok in slug_set for tok in hyphen_re.findall(content)))
                        or any(s in content for s in plain_slugs))
            if not (has_slug or ".parent" in content or ".parents" in content or ".." in content):
                py_audit[path] = ([], False)
                return py_audit[path]
            try:
                tree = ast.parse(content)
            except SyntaxError:
                py_audit[path] = ([], False)
                return py_audit[path]
            doc_ids: set[int] = set()
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    if (node.body and isinstance(node.body[0], ast.Expr)
                            and isinstance(node.body[0].value, ast.Constant)
                            and isinstance(node.body[0].value.value, str)):
                        doc_ids.add(id(node.body[0].value))
            strings: list[str] = []
            escapes_pkg = False
            depth_in_pkg = len(path.split("/")) - 2  # results/<slug>/file.py -> 1; results/<slug>/sub/file.py -> 2
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in doc_ids:
                    if not node.value.startswith(("http://", "https://")):
                        strings.append(node.value)
                elif isinstance(node, ast.Subscript) and isinstance(node.value, ast.Attribute) and node.value.attr == "parents":
                    if isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int):
                        # Path(__file__).resolve().parents[k] escapes package when k >= depth_in_pkg;
                        # HERE.parents[k] escapes package when k >= depth_in_pkg - 1.
                        base_is_file = (
                            isinstance(node.value.value, ast.Call)
                            and isinstance(node.value.value.func, ast.Attribute)
                            and node.value.value.func.attr in ("resolve", "absolute")
                        )
                        threshold = depth_in_pkg if base_is_file else max(0, depth_in_pkg - 1)
                        if node.slice.value >= threshold:
                            escapes_pkg = True
            py_audit[path] = (strings, escapes_pkg)
            return py_audit[path]

        missing: list[str] = []
        for s in steps:
            if not s.key:
                continue
            own_slugs = {r.rstrip("/").split("/")[-1] for r in s.own}
            pkg_files = [f for r in s.own for f in repo.under(r)]
            escapes_candidates: list[str] = []
            for path in pkg_files:
                if not path.endswith(".py"):
                    continue
                strings, escapes_pkg = audit_py(path)
                for literal in strings:
                    for slug in {tok for tok in token_re.findall(literal) if tok in slug_set}:
                        if slug in own_slugs:
                            continue
                        if not any(selector.matches(s, f)
                                   for pkg in slug_to_roots[slug] for f in repo.under(pkg)):
                            missing.append(f"{s.key} ({path}) references package {slug!r} ({literal!r})")
                if escapes_pkg:
                    escapes_candidates.append(path)
            c_exts = (".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp")
            need_exec = bool(escapes_candidates) or any(f.endswith(c_exts) for f in pkg_files) or any(f.endswith(c_exts) for f in s.files)
            if need_exec:
                workdirs = [selector.clean(w) for w in selector.WORKDIR.findall(s.text)]
                exec_files = selector.executed(s, workdirs, sorted(s.own), repo)
                has_outside = bool(
                    (s.roots - s.own)
                    or any(not any(f.startswith(r) for r in s.own) for f in s.files)
                    or any(not any(g.startswith(r) for r in s.own) for g in s.globs)
                )
                for path in escapes_candidates:
                    if path in exec_files and not has_outside:
                        missing.append(f"{s.key} ({path}) escapes its package via .parents[] with no outside input")
                for path in sorted(exec_files):
                    if path.endswith(c_exts):
                        base = posixpath.dirname(path)
                        for inc in selector.C_INCLUDE.findall(repo.read(path)):
                            resolved = selector.clean(posixpath.join(base, inc))
                            if resolved in repo.file_set and not selector.matches(s, resolved):
                                missing.append(f"{s.key} ({path}) #include {inc!r} -> {resolved}")
        self.assertEqual(missing, [], "steps reference outside files the selector missed:\n" + "\n".join(missing))


if __name__ == "__main__":
    unittest.main()
