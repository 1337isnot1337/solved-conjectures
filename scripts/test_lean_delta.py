"""Regression checks for the narrow additive proof path."""
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import audit_lean_all_owned as audit
import lean_delta as d


class DeltaTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.git("init", "-q")
        self.write("lean/Solitaire.lean", "")
        self.write("lean/Conjectures/Base.lean", "import Mathlib.Data.Nat.Basic\n")
        self.write(d.IMPORTS, "import Conjectures.Base\n")
        self.write(d.AUDIT, "open Lean in\nrun_cmd do\n  let required := #[`Base.x]\n  for name in required do\n")
        self.write(d.VERIFY, "#!/bin/bash\nmodules=(\n  Conjectures.Base\n)\n# Build proof modules\n")
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "base")
        self.added = "lean/Conjectures/Extra.lean"
        self.write(self.added, "import Conjectures.Base\n")
        self.replace(d.IMPORTS, "Base\n", "Base\nimport Conjectures.Extra\n")
        self.replace(d.AUDIT, "x]", "x,\n    `Extra.y']")
        self.replace(d.VERIFY, "Base\n", "Base\n  Conjectures.Extra\n")
        self.files = [self.added, d.IMPORTS, d.VERIFY, d.AUDIT, "docs/test.md"]

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.repo, check=True)

    def write(self, path, content):
        target = self.repo / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_text(content)

    def replace(self, path, old, new):
        self.write(path, (self.repo / path).read_text().replace(old, new))

    def select(self, event="pull_request"):
        with patch.object(d.plan, "check_layout"):
            return d.select(self.repo, "HEAD", self.files, event)

    def test_addition_checks_transitive_imports_and_primed_names(self):
        mode, (roots, required) = self.select()
        self.assertEqual(mode, "delta")
        self.assertEqual(required, ["Extra.y'"])
        body = (self.repo / d.AUDIT).read_text().split("#[", 1)[1].split("]", 1)[0]
        self.assertEqual(audit._names(body), ["Base.x", *required])
        self.assertIn("`Extra.y'", audit.audit_source(roots, required, []))
        self.assertEqual(d.cache_inputs(self.repo / "lean", roots), ["Mathlib.Data.Nat.Basic"])
        with self.assertRaises(ValueError):
            audit.audit_source(roots, ["Extra.y' ]"], [])

    def test_primed_names_preserve_spelling_and_reject_invalid_tokens(self):
        self.assertEqual(audit._names("`Extra.y, `Extra.y', `Extra.y''"),
                         ["Extra.y", "Extra.y'", "Extra.y''"])
        for body in ("`Extra.y', `Extra.y'", "`Extra'.y", "`Extra.y'x", "`Extra.y' ]"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                audit._names(body)

    def test_new_licence_text_stays_additive(self):
        self.write("lean/LICENSE-source", "terms\n")
        self.files.append("lean/LICENSE-source")
        self.assertEqual(self.select()[0], "delta")
        self.git("add", "lean/LICENSE-source")
        self.git("-c", "user.name=test", "-c", "user.email=test@example.org",
                 "commit", "-qm", "licence", "--", "lean/LICENSE-source")
        self.assertEqual(self.select()[0], "full")

    def test_licence_text_alone_or_elsewhere_forces_full(self):
        for path in ("lean/LICENSE", "lean/Conjectures/LICENSE-source", "lean/LICENSE-source.toml"):
            self.files.append(path)
            self.assertEqual(self.select()[0], "full")
            self.files.pop()

    def test_manual_and_schedule_keep_full_gate(self):
        for event in ("schedule", "workflow_dispatch"):
            self.assertEqual(self.select(event)[0], "full")

    def test_push_is_scoped_only_when_additive(self):
        self.assertEqual(self.select("push"), self.select())
        self.assertEqual(self.select("push")[0], "delta")
        self.files.append("lean/Conjectures/Base.lean")
        self.assertEqual(self.select("push")[0], "full")

    def test_existing_edit_or_config_forces_full(self):
        for path in ("lean/Conjectures/Base.lean", "lean/lakefile.toml", "scripts/replay_lean.py"):
            self.files.append(path)
            self.assertEqual(self.select()[0], "full")
            self.files.pop()

    def test_audit_body_or_script_edits_force_full(self):
        for path in (d.AUDIT, d.VERIFY, d.IMPORTS):
            original = (self.repo / path).read_text()
            self.write(path, original + "other code\n")
            self.assertEqual(self.select()[0], "full")
            self.write(path, original)

    def test_missing_registration_fails_before_compilation(self):
        self.write("lean/Conjectures/Helper.lean", "")
        self.files.append("lean/Conjectures/Helper.lean")
        with self.assertRaisesRegex(ValueError, "Helper"):
            self.select()

    def test_additive_pr_whose_event_base_is_missing_stays_delta(self):
        def git(cwd, *args):
            identity = ("-c", "user.name=test", "-c", "user.email=test@example.org")
            return subprocess.check_output(["git", *identity, *args], cwd=cwd, text=True).strip()

        stale = git(self.repo, "rev-parse", "HEAD")
        git(self.repo, "checkout", "-qb", "pr")
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "add a proof")
        pr_head = git(self.repo, "rev-parse", "HEAD")
        git(self.repo, "checkout", "-qb", "moved", stale)
        self.write("README.md", "main moved\n")
        git(self.repo, "add", ".")
        git(self.repo, "commit", "-qm", "main moved")
        git(self.repo, "merge", "-q", "--no-ff", "-m", "merge", "pr")
        with tempfile.TemporaryDirectory() as tmp:
            checkout, event, output = (Path(tmp) / name for name in ("repo", "event", "output"))
            git(tmp, "clone", "-q", "--depth=2", "--branch=moved", self.repo.as_uri(), str(checkout))
            self.assertNotEqual(subprocess.run(["git", "cat-file", "-e", stale], cwd=checkout,
                                               stderr=subprocess.DEVNULL).returncode, 0)
            event.write_text(json.dumps({"pull_request": {"base": {"sha": stale},
                                                          "head": {"sha": pr_head}}}))
            env = {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_EVENT_PATH": str(event),
                   "GITHUB_SHA": git(checkout, "rev-parse", "HEAD"), "GITHUB_OUTPUT": str(output)}
            with patch.dict(os.environ, env), patch.object(d, "ROOT", checkout), \
                    patch.object(d.plan, "check_layout"), patch.object(d.sys, "argv", ["lean_delta.py"]):
                d.main()
            self.assertEqual(output.read_text(), "mode=delta\n")

    def test_control_with_unrelated_files_still_runs_the_smoke_check(self):
        for control in ("scripts/lean_delta.py", "scripts/audit_lean_all_owned.py"):
            for other in ("scripts/test_lean_all_owned.py", "docs/some-sources.json"):
                self.files = [control, other]
                with self.subTest(control=control, other=other):
                    self.assertEqual(self.select()[0], "smoke")
            for proof in (d.VERIFY, "lean/Conjectures/Base.lean", "lean/lakefile.toml"):
                self.files = [control, proof]
                with self.subTest(control=control, proof=proof):
                    self.assertEqual(self.select()[0], "full")

    def test_workflow_only_does_not_override_proof_change(self):
        self.files = [".github/workflows/lean.yml"]
        self.assertEqual(self.select()[0], "smoke")
        self.files.append(self.added)
        self.assertEqual(self.select()[0], "full")


if __name__ == "__main__":
    unittest.main()
