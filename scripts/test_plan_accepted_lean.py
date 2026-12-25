#!/usr/bin/env python3
"""Negative controls for the accepted-source CI selection boundary."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from plan_accepted_lean import GATE_INPUTS, ROOTS, changed_files, plan, select


class AcceptedPlanTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.lean = Path(self.temp.name)
        for name, text in {
            "Conjectures.lean": "import Conjectures.Middle\n",
            "Solitaire.lean": "import Solitaire.Checked\n",
            "ProofAudit.lean": "import Conjectures\nimport Solitaire\n",
            "Conjectures/Middle.lean": "module\npublic meta import all Conjectures.Leaf\n",
            "Conjectures/Leaf.lean": "theorem leaf : True := True.intro\n",
            "Solitaire/Checked.lean": "theorem checked : True := True.intro\n",
            "Conjectures/Candidate.lean": "import Conjectures.Leaf\n",
        }.items():
            path = self.lean / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def tearDown(self):
        self.temp.cleanup()

    def test_transitive_and_root_changes_cannot_skip(self):
        for path in ["Conjectures.lean", "Solitaire.lean", "ProofAudit.lean",
                     "Conjectures/Middle.lean", "Conjectures/Leaf.lean", "Solitaire/Checked.lean"]:
            with self.subTest(path=path):
                self.assertTrue(plan(self.lean, {"lean/" + path})["run"])

    def test_only_unregistered_or_documentation_changes_skip(self):
        self.assertFalse(plan(self.lean, {"lean/Conjectures/Candidate.lean", "README.md"})["run"])
        self.assertTrue(plan(self.lean, {"lean/generated-data.json"})["run"])
        for path in GATE_INPUTS:
            with self.subTest(path=path):
                self.assertTrue(plan(self.lean, {path})["run"])

    def test_missing_information_and_missing_sources_cannot_skip(self):
        self.assertTrue(plan(self.lean, None)["run"])
        (self.lean / "Conjectures/Leaf.lean").unlink()
        self.assertTrue(plan(self.lean, {"README.md"})["run"])
        (self.lean / "ProofAudit.lean").unlink()
        self.assertTrue(plan(self.lean, set())["run"])

    def test_registering_a_candidate_changes_the_boundary(self):
        path = "lean/Conjectures/Candidate.lean"
        self.assertFalse(plan(self.lean, {path})["run"])
        with (self.lean / "Conjectures.lean").open("a") as handle:
            handle.write("import Conjectures.Candidate\n")
        self.assertTrue(plan(self.lean, {path})["run"])


class PullRequestDiffBaseTests(unittest.TestCase):
    """Real-git tests for pull-request merge-parent diff base selection."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="plan-accepted-git-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.origin = self.root / "origin"
        self.origin.mkdir()
        self._git(self.origin, "init", "-q", "-b", "main")
        self._write_layout(self.origin)
        self.stale_base = self._commit(self.origin, "initial")

    def _git(self, cwd, *args):
        return subprocess.check_output(
            ["git", "-c", "user.name=test", "-c", "user.email=test@example.org",
             "-c", "commit.gpgsign=false", "-c", "core.fsync=none", *args],
            cwd=cwd, text=True, stderr=subprocess.PIPE,
        ).strip()

    def _write(self, repo, relative, content):
        target = repo / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(content, encoding="utf-8")
        return target

    def _write_layout(self, repo):
        config = (
            'name = "fixture"\nversion = "0.1.0"\n'
            'defaultTargets = ["Solitaire", "Conjectures", "ProofAudit"]\n'
            '[[require]]\nname = "mathlib"\n'
            'git = "https://github.com/leanprover-community/mathlib4.git"\n'
            'rev = "v4.35.0"\n'
            + "".join(f'[[lean_lib]]\nname = "{name}"\n' for name in ROOTS)
        )
        manifest = {
            "version": "1.3.0", "packagesDir": ".lake/packages", "lakeDir": ".lake",
            "packages": [{
                "name": "mathlib", "type": "git", "subDir": None,
                "url": "https://github.com/leanprover-community/mathlib4.git",
                "rev": "a" * 40, "manifestFile": "lake-manifest.json",
                "configFile": "lakefile.lean",
            }],
        }
        self._write(repo, "lean/lakefile.toml", config)
        self._write(repo, "lean/lean-toolchain", "leanprover/lean4:v4.35.0\n")
        self._write(repo, "lean/lake-manifest.json", json.dumps(manifest))
        for relative, content in {
            "README.md": "initial\n",
            "scripts/plan_accepted_lean.py": "# planner\n",
            "lean/Solitaire.lean": "import Solitaire.Base\n",
            "lean/Solitaire/Base.lean": "def base : Nat := 1\n",
            "lean/Conjectures.lean": "import Conjectures.A\n",
            "lean/Conjectures/A.lean": "import Conjectures.B\nnamespace A\n",
            "lean/Conjectures/B.lean": "def b : Nat := 1\n",
            "lean/ProofAudit.lean": "import Conjectures\nimport Solitaire\n",
            "lean/Conjectures/Candidate.lean": "def cand : Nat := 1\n",
        }.items():
            self._write(repo, relative, content)

    def _commit(self, repo, message):
        self._git(repo, "add", "-A")
        self._git(repo, "commit", "-q", "-m", message)
        return self._git(repo, "rev-parse", "HEAD")

    def _make_pr_merge(self, pr_changes, *, advance_main=True, ref="refs/pull/1/merge"):
        self._git(self.origin, "checkout", "-q", "-b", "pr", self.stale_base)
        for relative, content in pr_changes.items():
            self._write(self.origin, relative, content)
        pr_head = self._commit(self.origin, "pr change")
        self._git(self.origin, "checkout", "-q", "main")
        main_tip = self.stale_base
        if advance_main:
            # Advance main on an accepted file so a stale-base diff would differ
            # from HEAD^1..HEAD even if the stale base were present.
            self._write(self.origin, "lean/Conjectures/B.lean", "def b : Nat := 2\n")
            main_tip = self._commit(self.origin, "main moved")
        self._git(self.origin, "merge", "-q", "--no-ff", "-m", "Merge pr into main", "pr")
        merge_sha = self._git(self.origin, "rev-parse", "HEAD")
        self._git(self.origin, "update-ref", ref, merge_sha)
        return main_tip, pr_head, merge_sha

    def _shallow_checkout(self, name, ref, depth=2):
        checkout = self.root / name
        checkout.mkdir()
        self._git(checkout, "init", "-q")
        self._git(checkout, "remote", "add", "origin", self.origin.as_uri())
        self._git(checkout, "fetch", "--no-tags", f"--depth={depth}", "origin", f"+{ref}:{ref}")
        self._git(checkout, "checkout", "-q", "--force", ref)
        return checkout

    def _write_event(self, name, payload):
        event_path = self.root / f"{name}.json"
        event_path.write_text(json.dumps(payload), encoding="utf-8")
        return event_path

    def test_stale_base_missing_from_depth_2_checkout_uses_first_parent(self):
        _, pr_head, merge_sha = self._make_pr_merge({"README.md": "updated\n"}, advance_main=True)
        checkout = self._shallow_checkout("stale-depth2", "refs/pull/1/merge", depth=2)
        missing = subprocess.run(
            ["git", "cat-file", "-e", self.stale_base + "^{commit}"],
            cwd=checkout, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        )
        self.assertNotEqual(missing.returncode, 0)
        event_path = self._write_event("stale", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head}},
        })
        files, reason = changed_files(checkout, "pull_request", event_path, merge_sha)
        self.assertEqual(reason, "")
        self.assertEqual(files, ["README.md"])
        decision = select(checkout, files, "pull_request", reason)
        self.assertFalse(decision["run_full"])

    def test_base_present_in_checkout(self):
        main_tip, pr_head, merge_sha = self._make_pr_merge(
            {"README.md": "updated\n"}, advance_main=False,
        )
        self.assertEqual(main_tip, self.stale_base)
        checkout = self._shallow_checkout("present-depth2", "refs/pull/1/merge", depth=2)
        event_path = self._write_event("present", {
            "pull_request": {"base": {"sha": main_tip}, "head": {"sha": pr_head}},
        })
        files, reason = changed_files(checkout, "pull_request", event_path, merge_sha)
        self.assertEqual(reason, "")
        self.assertEqual(files, ["README.md"])
        self.assertFalse(select(checkout, files, "pull_request", reason)["run_full"])

    def test_non_merge_head_keeps_existing_behavior(self):
        self._git(self.origin, "checkout", "-q", "-b", "pr", self.stale_base)
        self._write(self.origin, "README.md", "first\n")
        self._commit(self.origin, "pr commit 1")
        self._write(self.origin, "lean/Conjectures/Candidate.lean", "def cand : Nat := 2\n")
        pr_head = self._commit(self.origin, "pr commit 2")
        event_path = self._write_event("non-merge", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head}},
        })
        # When the base is present, non-merge HEAD still diffs against base.sha.
        files, reason = changed_files(self.origin, "pull_request", event_path, pr_head)
        self.assertEqual(reason, "")
        self.assertEqual(sorted(files), ["README.md", "lean/Conjectures/Candidate.lean"])
        # In a depth-2 checkout where stale_base is missing, non-merge HEAD must fail closed.
        checkout = self._shallow_checkout("non-merge-depth2", "refs/heads/pr", depth=2)
        files, reason = changed_files(checkout, "pull_request", event_path, pr_head)
        self.assertIsNone(files)
        self.assertIn("Changed-file diff is unavailable", reason)
        self.assertTrue(select(checkout, files, "pull_request", reason)["run_full"])

    def test_mismatched_second_parent_keeps_existing_behavior(self):
        _, pr_head, merge_sha = self._make_pr_merge({"README.md": "updated\n"}, advance_main=True)
        wrong_head = ("1" if pr_head[0] != "1" else "2") + pr_head[1:]
        event_path = self._write_event("mismatch", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": wrong_head}},
        })
        # Missing stale base in depth-2 checkout must fall back to full run.
        checkout = self._shallow_checkout("mismatch-depth2", "refs/pull/1/merge", depth=2)
        files, reason = changed_files(checkout, "pull_request", event_path, merge_sha)
        self.assertIsNone(files)
        self.assertTrue(select(checkout, files, "pull_request", reason)["run_full"])
        # Present stale base keeps comparing against base.sha rather than narrowing to HEAD^1.
        files, reason = changed_files(self.origin, "pull_request", event_path, merge_sha)
        self.assertEqual(reason, "")
        self.assertEqual(sorted(files), ["README.md", "lean/Conjectures/B.lean"])
        self.assertTrue(select(self.origin, files, "pull_request", reason)["run_full"])

    def test_expected_head_mismatch_and_octopus_merge_fail_closed(self):
        _, pr_head, merge_sha = self._make_pr_merge({"README.md": "updated\n"}, advance_main=True)
        checkout = self._shallow_checkout("head-mismatch", "refs/pull/1/merge", depth=2)
        event_path = self._write_event("head-mismatch", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head}},
        })
        wrong_merge = ("3" if merge_sha[0] != "3" else "4") + merge_sha[1:]
        files, reason = changed_files(checkout, "pull_request", event_path, wrong_merge)
        self.assertIsNone(files)
        self.assertTrue(select(checkout, files, "pull_request", reason)["run_full"])
        # Without expected_head we cannot verify HEAD is GitHub's merge commit.
        files, reason = changed_files(checkout, "pull_request", event_path, None)
        self.assertIsNone(files)
        self.assertTrue(select(checkout, files, "pull_request", reason)["run_full"])
        # A three-parent octopus merge must not use HEAD^1.
        self._git(self.origin, "checkout", "-q", "-b", "extra", self.stale_base)
        self._write(self.origin, "docs/extra.md", "extra\n")
        extra_head = self._commit(self.origin, "extra")
        self._git(self.origin, "checkout", "-q", "main")
        self._git(self.origin, "merge", "-q", "--no-ff", "-m", "octopus", "pr", extra_head)
        octopus_sha = self._git(self.origin, "rev-parse", "HEAD")
        self._git(self.origin, "update-ref", "refs/pull/2/merge", octopus_sha)
        octo_checkout = self._shallow_checkout("octopus-depth2", "refs/pull/2/merge", depth=2)
        files, reason = changed_files(octo_checkout, "pull_request", event_path, octopus_sha)
        self.assertIsNone(files)
        self.assertTrue(select(octo_checkout, files, "pull_request", reason)["run_full"])

    def test_push_event_behavior_is_unchanged(self):
        _, _, merge_sha = self._make_pr_merge({"README.md": "updated\n"}, advance_main=True)
        event_path = self._write_event("push", {"before": self.stale_base})
        # Present before SHA diffs before..HEAD (includes main's commit, not just HEAD^1..HEAD).
        files, reason = changed_files(self.origin, "push", event_path, merge_sha)
        self.assertEqual(reason, "")
        self.assertEqual(sorted(files), ["README.md", "lean/Conjectures/B.lean"])
        self.assertTrue(select(self.origin, files, "push", reason)["run_full"])
        # Missing before SHA in depth-2 checkout still fails closed even on a merge commit.
        checkout = self._shallow_checkout("push-depth2", "refs/pull/1/merge", depth=2)
        files, reason = changed_files(checkout, "push", event_path, merge_sha)
        self.assertIsNone(files)
        self.assertTrue(select(checkout, files, "push", reason)["run_full"])

    def test_new_lean_file_and_changed_planner_input_selection(self):
        # 1. New unregistered Lean file alone still skips the full gate.
        _, pr_head, merge_sha = self._make_pr_merge(
            {"lean/Conjectures/NewCandidate.lean": "def fresh : Nat := 1\n"},
            advance_main=True, ref="refs/pull/10/merge",
        )
        checkout = self._shallow_checkout("new-cand", "refs/pull/10/merge", depth=2)
        event_path = self._write_event("new-cand", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head}},
        })
        files, reason = changed_files(checkout, "pull_request", event_path, merge_sha)
        self.assertEqual(reason, "")
        self.assertEqual(files, ["lean/Conjectures/NewCandidate.lean"])
        self.assertFalse(select(checkout, files, "pull_request", reason)["run_full"])

        # 2. New Lean file imported by an accepted root still runs the full gate.
        self._git(self.origin, "checkout", "-q", "main")
        self._git(self.origin, "branch", "-D", "pr")
        self._git(self.origin, "reset", "--hard", "-q", self.stale_base)
        _, pr_head2, merge_sha2 = self._make_pr_merge({
            "lean/Conjectures/NewAccepted.lean": "def accepted : Nat := 1\n",
            "lean/Conjectures/A.lean": (
                "import Conjectures.B\nimport Conjectures.NewAccepted\nnamespace A\n"
            ),
        }, advance_main=True, ref="refs/pull/11/merge")
        checkout2 = self._shallow_checkout("new-acc", "refs/pull/11/merge", depth=2)
        event_path2 = self._write_event("new-acc", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head2}},
        })
        files2, reason2 = changed_files(checkout2, "pull_request", event_path2, merge_sha2)
        self.assertEqual(reason2, "")
        self.assertEqual(sorted(files2), [
            "lean/Conjectures/A.lean", "lean/Conjectures/NewAccepted.lean",
        ])
        decision2 = select(checkout2, files2, "pull_request", reason2)
        self.assertTrue(decision2["run_full"])
        self.assertEqual(decision2["matched_files"], [
            "lean/Conjectures/A.lean", "lean/Conjectures/NewAccepted.lean",
        ])

        # 3. New unregistered Lean file plus changed planner input still runs the full gate.
        self._git(self.origin, "checkout", "-q", "main")
        self._git(self.origin, "branch", "-D", "pr")
        self._git(self.origin, "reset", "--hard", "-q", self.stale_base)
        _, pr_head3, merge_sha3 = self._make_pr_merge({
            "lean/Conjectures/NewCandidate.lean": "def fresh : Nat := 1\n",
            "scripts/plan_accepted_lean.py": "# planner updated\n",
        }, advance_main=True, ref="refs/pull/12/merge")
        checkout3 = self._shallow_checkout("planner-input", "refs/pull/12/merge", depth=2)
        event_path3 = self._write_event("planner-input", {
            "pull_request": {"base": {"sha": self.stale_base}, "head": {"sha": pr_head3}},
        })
        files3, reason3 = changed_files(checkout3, "pull_request", event_path3, merge_sha3)
        self.assertEqual(reason3, "")
        self.assertEqual(sorted(files3), [
            "lean/Conjectures/NewCandidate.lean", "scripts/plan_accepted_lean.py",
        ])
        decision3 = select(checkout3, files3, "pull_request", reason3)
        self.assertTrue(decision3["run_full"])
        self.assertEqual(decision3["matched_files"], ["scripts/plan_accepted_lean.py"])


if __name__ == "__main__":
    unittest.main()
