#!/usr/bin/env python3
"""Guard the Lean workflow's fail-closed artifact handoff."""

from pathlib import Path
import os
import re
import subprocess
import tarfile
import tempfile
import textwrap
import unittest
from unittest.mock import patch

from plan_accepted_lean import always_full
import plan_lean_prebuild
from plan_lean_prebuild import partition, plan

ROOT = Path(__file__).resolve().parents[1]


def jobs(source: str) -> dict[str, str]:
    """Read top-level job blocks without adding a CI YAML dependency."""
    return dict(re.findall(r"^  ([\w-]+):\n(.*?)(?=^  [\w-]+:\n|\Z)",
                           source.split("\njobs:\n", 1)[1], re.M | re.S))


class LeanWorkflowTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.workflow = (ROOT / ".github/workflows/lean.yml").read_text()
        cls.stage = (ROOT / ".github/workflows/lean-prebuild.yml").read_text()
        cls.jobs = jobs(cls.workflow)

    def test_eight_independent_groups_build_sequentially_per_runner(self):
        job = self.jobs["prebuild"]
        self.assertIn("    needs: plan\n", job)
        self.assertIn("    uses: ./.github/workflows/lean-prebuild.yml\n", job)
        self.assertIn("      fail-fast: false\n", job)
        self.assertIn("        shard: [0, 1, 2, 3, 4, 5, 6, 7]\n", job)
        self.assertIn("      shard: ${{ matrix.shard }}\n", job)
        steps = [self.stage.index(step) for step in (
            'run: scripts/verify_lean.sh --prebuild-group "$SHARD" 8\n',
            'run: scripts/verify_lean.sh --replay-group "$SHARD" 8\n',
            "- name: Archive project build", "- uses: actions/upload-artifact@v4")]
        self.assertEqual(steps, sorted(steps))
        self.assertNotIn("actions/download-artifact", self.stage)
        self.assertNotIn("strategy:", self.stage)

    def test_reusable_stage_changes_run_the_full_gate(self):
        self.assertTrue(always_full(".github/workflows/lean-prebuild.yml"))
        self.assertTrue(always_full("scripts/plan_lean_prebuild.py"))

    def test_planner_and_final_check_fail_closed(self):
        condition = "if: ${{ !cancelled() && (needs.plan.result != 'success' || needs.plan.outputs.run != 'false' || needs.plan.outputs.mode == 'smoke') }}"
        self.assertIn("success() && needs.plan.outputs.run != 'false'", self.jobs["prebuild"])
        self.assertIn('test "$PLAN_RESULT" = success', self.jobs["lean"])
        final = self.jobs["lean"]
        self.assertIn(condition, final)
        self.assertIn("needs: [plan, prebuild]", final)
        self.assertIn("PREBUILD_RESULT: ${{ needs.prebuild.result }}", final)
        self.assertIn('run: test "$PREBUILD_RESULT" = success', final)
        self.assertLess(final.index('test "$PREBUILD_RESULT"'), final.index("actions/checkout"))
        self.assertIn("run: scripts/verify_lean.sh --finalize 8\n", final)
        for source in (self.workflow, self.stage):
            self.assertNotIn("continue-on-error:", source)

    def test_scoped_jobs_bypass_only_the_full_gate(self):
        scoped = "needs.plan.outputs.mode == 'delta' || needs.plan.outputs.mode == 'smoke'"
        full = "needs.plan.outputs.mode != 'delta' && needs.plan.outputs.mode != 'smoke'"
        self.assertIn(full, self.jobs["prebuild"])
        self.assertIn('run: python3 scripts/lean_delta.py', self.jobs["plan"])
        final = self.jobs["lean"]
        self.assertIn('run: python3 scripts/lean_delta.py "$MODE"', final)
        self.assertIn("if: " + scoped, final)
        for step in ("Require all prebuild groups", "actions/download-artifact@v4",
                     "Restore project build", "Audit all project axioms and require every group replay"):
            self.assertIn(step + "\n        if: " + full, final)

    def test_artifacts_are_current_run_only_and_support_failed_job_reruns(self):
        prefix = "lean-prebuild-${{ github.run_id }}-"
        self.assertIn("pattern: " + prefix + "*", self.jobs["lean"])
        self.assertIn("RUN_ID: ${{ github.run_id }}", self.jobs["lean"])
        self.assertIn("name: " + prefix + "${{ inputs.shard }}", self.stage)
        for source in (self.workflow, self.stage):
            self.assertNotIn("github.run_attempt", source)
            self.assertNotIn("run-id:", source)
            self.assertNotIn("github-token:", source)
            self.assertNotIn("if: always()", source)
        self.assertIn("if-no-files-found: error", self.stage)
        self.assertIn("overwrite: true", self.stage)

    def test_only_project_outputs_are_transferred(self):
        self.assertIn('tar -cf "$RUNNER_TEMP/build.tar" -C lean .lake/build', self.stage)
        for source in (self.jobs["lean"], self.stage):
            self.assertIn("lake-package-directory: lean", source)
            self.assertIn("use-github-cache: false", source)
            self.assertIn("build: false", source)
            self.assertIn("timeout-minutes: 360", source)
            self.assertIn('LEAN_NUM_THREADS: "1"', source)
        self.assertIn("concurrency:", self.workflow.split("\njobs:\n")[0])
        self.assertIn("python3 scripts/test_lean_workflow.py", self.jobs["plan"])
        self.assertIn("python3 scripts/test_lean_all_owned.py", self.jobs["plan"])
        self.assertIn("python3 scripts/test_replay_lean.py", self.jobs["plan"])

    def test_restore_requires_eight_disjoint_archives_from_this_run(self):
        final = self.jobs["lean"]
        script = textwrap.dedent(final.split("RUN_ID: ${{ github.run_id }}", 1)[1]
                                 .split("run: |", 1)[1].split("\n      - ", 1)[0])
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "source"
            source.write_bytes(b"test")

            def archive(index, name):
                path = root / "lean-prebuild" / f"lean-prebuild-42-{index}" / "build.tar"
                path.parent.mkdir(parents=True, exist_ok=True)
                with tarfile.open(path, "w") as out:
                    out.add(source, arcname=f".lake/build/lib/lean/{name}.olean")

            def restore(name):
                workspace = root / name
                (workspace / "lean").mkdir(parents=True)
                return subprocess.run(["bash", "-c", script], cwd=workspace,
                                      env={**os.environ, "RUNNER_TEMP": temp, "RUN_ID": "42"},
                                      capture_output=True, text=True)

            for case in ("missing", "collision", "ok"):
                for index in range(7):
                    archive(index, index)
                if case != "missing":
                    archive(7, 1 if case == "collision" else 7)
                result = restore(case)
                if case != "ok":
                    self.assertNotEqual(result.returncode, 0, case)
                if case == "collision":
                    self.assertTrue((root / "collision/lean/.lake/build/lib/lean/1.olean").is_file())
                    self.assertTrue((root / "lean-prebuild/lean-prebuild-42-7/build.tar").is_file())
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertFalse(list((root / "lean-prebuild").glob("*/build.tar")))
            names = {f.stem for f in (root / "ok/lean/.lake/build/lib/lean").glob("*.olean")}
            self.assertEqual(names, {str(i) for i in range(8)})

    def test_a_failed_nightly_run_is_reported_once(self):
        job = self.jobs["report"]
        self.assertIn("needs: [plan, prebuild, lean]", job)
        self.assertIn("!cancelled() && github.event_name == 'schedule' && needs.lean.result != 'success'", job)
        script = textwrap.dedent(job.split("run: |\n", 1)[1])
        with tempfile.TemporaryDirectory() as temp:
            log = Path(temp) / "log"
            fake = Path(temp) / "gh"
            fake.write_text('#!/bin/bash\n[[ $2 == list ]] && printf %s "$OPEN" || printf "%s\\n" "$2 $3" >> "$LOG"\n')
            fake.chmod(0o755)
            for number, call in (("", "create --title"), ("12", "comment 12")):
                log.write_text("")
                subprocess.run(["bash", "-c", script], check=True, env={
                    "PATH": f"{temp}:{os.environ['PATH']}", "OPEN": number, "LOG": str(log),
                    "GITHUB_SHA": "abc", "RUN_URL": "https://example.test/run", "TITLE": "Failing"})
                self.assertEqual(log.read_text().splitlines(), [call])


class ImportGroupTests(unittest.TestCase):
    def test_shared_dependencies_and_stable_ties(self):
        modules = ["L", "X", "Base", "Y", "R", "Z", "Extra"]
        graph = {"L": {"Base"}, "R": {"Base"}, "X": {"Y"},
                 "Y": set(), "Z": set(), "Extra": set(), "Base": set()}
        expected = [["L", "Base", "R", "Extra"], ["X", "Y", "Z"]]
        self.assertEqual(partition(modules, graph, 2), expected)
        self.assertEqual(partition(modules, dict(reversed(list(graph.items()))), 2), expected)

    def test_measured_seconds_move_components_but_never_drop_one(self):
        modules = ["A", "B", "C", "D", "E"]
        graph = {"A": set(), "B": {"A"}, "C": set(), "D": set(), "E": set()}
        self.assertEqual(partition(modules, graph, 2), [["A", "B", "E"], ["C", "D"]])
        slow = {"D": 1000, "Retired": 9000}
        with patch.object(plan_lean_prebuild, "COMPONENT_SECONDS", slow):
            groups = partition(modules, graph, 2)
        self.assertEqual(groups, [["D"], ["A", "B", "C", "E"]])
        with patch.object(plan_lean_prebuild, "COMPONENT_SECONDS", slow), \
                patch.object(plan_lean_prebuild, "GROUP_MODULES", 3):
            groups = partition(modules, graph, 2)
        self.assertEqual(groups, [["D", "E"], ["A", "B", "C"]])

    def test_malformed_groups_fail_closed(self):
        for modules, graph, count in (
            (["A"], {"A": set()}, 0),
            (["A", "B"], {"A": {"B"}, "B": set()}, 2),
            (["A", "A"], {"A": set()}, 1),
            (["A"], {"B": set()}, 1),
            (["A"], {"A": {"Conjectures"}}, 1),
            (["A", "B"], {"A": {"B"}, "B": {"A"}}, 1),
        ):
            with self.subTest(graph=graph, count=count), self.assertRaises(ValueError):
                partition(modules, graph, count)

    def test_full_registry_must_match_the_roots(self):
        with tempfile.TemporaryDirectory() as temp:
            lean = Path(temp)
            for module, source in {
                "Conjectures": "import Conjectures.A",
                "Conjectures.A": "module\npublic import Conjectures.B",
                "Conjectures.B": "import Std",
                "Solitaire": "import Solitaire.C",
                "Solitaire.C": "import Std",
            }.items():
                path = lean / (module.replace(".", "/") + ".lean")
                path.parent.mkdir(exist_ok=True)
                path.write_text(source + "\n")
            names = ["Conjectures.A", "Solitaire.C", "Conjectures.B"]
            self.assertEqual(plan(lean, names, 2), [[names[0], names[2]], [names[1]]])
            with self.assertRaises(ValueError):
                plan(lean, names[:2], 2)


if __name__ == "__main__":
    unittest.main()
