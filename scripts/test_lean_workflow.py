#!/usr/bin/env python3
"""Guard the sequential Lean workflow's fail-closed artifact handoff."""

from pathlib import Path
import re
import unittest

from plan_accepted_lean import always_full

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

    def test_four_stages_are_sequential(self):
        for shard in range(4):
            block = self.jobs[f"prebuild-{shard}"]
            dependency = "plan" if shard == 0 else f"prebuild-{shard - 1}"
            self.assertIn(f"    needs: {dependency}\n", block)
            self.assertIn("    uses: ./.github/workflows/lean-prebuild.yml\n", block)
            self.assertIn(f"      shard: {shard}\n", block)
            if shard > 0:
                self.assertNotIn("    if:", block)
        self.assertIn('scripts/verify_lean.sh --prebuild-shard "$SHARD" 4', self.stage)
        self.assertNotIn("strategy:", self.stage)

    def test_reusable_stage_changes_run_the_full_gate(self):
        self.assertTrue(always_full(".github/workflows/lean-prebuild.yml"))

    def test_planner_and_final_check_fail_closed(self):
        condition = "if: ${{ !cancelled() && (needs.plan.result != 'success' || needs.plan.outputs.run != 'false' || needs.plan.outputs.mode == 'smoke') }}"
        self.assertIn("success() && needs.plan.outputs.run != 'false'", self.jobs["prebuild-0"])
        self.assertIn('test "$PLAN_RESULT" = success', self.jobs["lean"])
        final = self.jobs["lean"]
        self.assertIn(condition, final)
        self.assertIn("needs: [plan, prebuild-3]", final)
        self.assertIn("PREBUILD_RESULT: ${{ needs.prebuild-3.result }}", final)
        self.assertIn('run: test "$PREBUILD_RESULT" = success', final)
        self.assertLess(final.index('test "$PREBUILD_RESULT"'), final.index("actions/checkout"))
        self.assertIn("run: scripts/verify_lean.sh --finalize", final)
        for source in (self.workflow, self.stage):
            self.assertNotIn("continue-on-error:", source)

    def test_scoped_jobs_bypass_only_the_full_chain(self):
        scoped = "needs.plan.outputs.mode == 'delta' || needs.plan.outputs.mode == 'smoke'"
        full = "needs.plan.outputs.mode != 'delta' && needs.plan.outputs.mode != 'smoke'"
        self.assertIn(full, self.jobs["prebuild-0"])
        self.assertIn('run: python3 scripts/lean_delta.py', self.jobs["plan"])
        final = self.jobs["lean"]
        self.assertIn('run: python3 scripts/lean_delta.py "$MODE"', final)
        self.assertIn("if: " + scoped, final)
        for step in ("Require successful prebuild chain", "actions/download-artifact@v4",
                     "Restore project build", "Audit all project axioms and recheck compiled proofs"):
            self.assertIn(step + "\n        if: " + full, final)

    def test_artifacts_are_current_run_only_and_support_failed_job_reruns(self):
        prefix = "lean-prebuild-${{ github.run_id }}-"
        self.assertIn("name: " + prefix + "3", self.jobs["lean"])
        self.assertIn("name: " + prefix + "${{ steps.previous.outputs.shard }}", self.stage)
        self.assertIn("name: " + prefix + "${{ inputs.shard }}", self.stage)
        self.assertIn('echo "shard=$((SHARD - 1))"', self.stage)
        self.assertEqual(self.stage.count("if: ${{ inputs.shard > 0 }}"), 2)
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
            self.assertIn('tar -xf "$RUNNER_TEMP/lean-prebuild/build.tar" -C lean', source)
            self.assertIn("lake-package-directory: lean", source)
            self.assertIn("use-github-cache: false", source)
            self.assertIn("build: false", source)
            self.assertIn("timeout-minutes: 360", source)
            self.assertIn('LEAN_NUM_THREADS: "1"', source)
        self.assertIn("concurrency:", self.workflow.split("\njobs:\n")[0])
        self.assertIn("python3 scripts/test_lean_workflow.py", self.jobs["plan"])


if __name__ == "__main__":
    unittest.main()
