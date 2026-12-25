"""Dropped formulas are explained with their line, and preflight reports every failed check."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_github_math import dropped_formulas, repeated_opening
import preflight


def lines(source):
    return [line for line, _ in dropped_formulas(source)]


class Formulas(unittest.TestCase):
    # GitHub's own output for these forms was read with `gh api markdown` on 24 December 2026.
    def test_formula_ending_a_link_or_italic_span_is_reported(self):
        self.assertEqual(lines("Text.\n\nSee [the $`a`$](b.md) and $`c`$.\n"), [3])
        self.assertEqual(lines("*Set $`a`$* and more.\n"), [1])
        self.assertEqual(lines("_Set $`a`$_ and $`h`$.\n"), [1])
        self.assertEqual(lines("See [at most $179/240$](b.md).\n"), [1])

    def test_underscores_read_as_italics_are_reported(self):
        self.assertEqual(lines("Here $M'_{1,2}=M'_{2,1}$ holds.\n"), [1])
        self.assertEqual(lines("Here $`M'_{1,2}=M'_{2,1}`$ and $(z)_k$ hold.\n"), [])
        self.assertEqual(lines("If $`a`$, *then* $`b`$, and $x$ is *odd* or $y$.\n"), [])

    def test_two_formulas_separated_by_italics_are_accepted(self):
        self.assertEqual(lines("For $(a,b)$, *note* ($\\le 1$).\n"), [])
        self.assertEqual(lines("If $f(x)$, *then* ($\\alpha$).\n"), [])

    def test_escaped_dollars_and_unclosed_code_span_are_accepted(self):
        self.assertEqual(lines("See [cost \\$5\\$](b.md) and more.\n"), [])
        self.assertEqual(lines("- Cost \\$5-\\$10\n\n  ```math\n  x=1\n  ```\n"), [])
        self.assertEqual(lines("- Use $`foo` without closing\n\n  ```math\n  x=1\n  ```\n"), [])

    def test_repeated_opening_is_reported_without_matching_headings(self):
        page = "# Title\n\nLet $`a`$ be odd.\n"
        self.assertEqual(lines(page), [])
        self.assertEqual(lines("# Title\n\nLet # Title\n\nLet a`$ be odd.\n"), [3])
        self.assertEqual(
            [ln for ln, _ in repeated_opening(
                "# Title\n\n**Scope.** Summary line.\n\n## Body\n\nFor # Title\n\n**Scope.** Summary line.\n"
            )],
            [7],
        )
        for valid in (
            "# Overview\n\n## Overview\n\nLet $`x=1`$.\n",
            "# Proof\n\n# Proof of Lemma 1\n\nBody.\n",
            "# Overview\n\nFirst paragraph.\n\n# Overview\n\nSecond paragraph.\n",
            "# Overview\n\nLet x=1.\n\n## Overview\n\nLet x=1.\n",
        ):
            with self.subTest(valid=valid):
                self.assertEqual(lines(valid), [])
                self.assertEqual(list(repeated_opening(valid)), [])

    def test_forms_that_github_renders_are_accepted(self):
        for source in ("See [the $`a`$ here](b.md).\n", "*Set $`a`$.* Then $`h`$.\n", "**Then $`a`$** holds.\n", "Let $`a`$ and $`b`$.\n",
                       "`$` and `[x]`\n"):
            with self.subTest(source=source):
                self.assertEqual(lines(source), [])

    def test_math_fence_in_a_list_with_inline_math_is_reported(self):
        fence = "  ```math\n  b\n  ```\n"
        self.assertEqual(lines("- Let $`a`$ be odd.\n\n" + fence), [3])
        self.assertEqual(lines("- Let $a$ be odd.\n\n" + fence), [3])
        self.assertEqual(lines("- Let a be odd.\n\n" + fence), [])
        self.assertEqual(lines("Let $`a`$ be odd.\n\n```math\nb\n```\n"), [])
        self.assertEqual(lines("- Let $`a`$ be odd.\n\n  ```MATH\n  b\n  ```\n"), [3])

    def test_site_formulas_that_pandoc_rejects_are_all_listed(self):
        with TemporaryDirectory() as folder:
            page = Path(folder) / "PROOF.md"
            page.write_text("Let $`\\tbinom{n}{2}`$ and $`{\\bf d}`$.\n\n```math\n\\Bigl(x\\Bigr)\\dbinom{n}{2}\n```\n")
            found = preflight.rejected_formulas(page)
            self.assertEqual(len(found), 2)
            self.assertIn("\\tbinom", found[0])
            self.assertIn("\\dbinom", found[1])
            page.write_text("Let $`\\mathbf{d}`$ and $`\\left(x\\right)`$.\n")
            self.assertEqual(preflight.rejected_formulas(page), [])


class Run(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def preflight(self, changed, status="", failing=(), rejected=(), added=None, base=None, pandoc_ver="pandoc 3.1.3"):
        added_files = list(changed) if added is None else list(added)

        def git(*arguments):
            if arguments[0] == "diff":
                names = added_files if "--diff-filter=A" in arguments else changed
                return "".join(name + "\0" for name in names)
            return {"merge-base": "abc\n", "status": status,
                    "rev-list": "2\n" if "origin/main..HEAD" in arguments else "1\n"}[arguments[0]]
        ran = []

        def run(name, *command):
            ran.append(name)
            return name not in failing
        argv = ["preflight.py"] + (["--base", base] if base else [])
        with patch.object(preflight, "git", git), patch.object(preflight, "run", run), patch("sys.argv", argv), \
                patch.object(preflight, "ROOT", self.root), patch.object(preflight.shutil, "which", return_value="found"), \
                patch.object(preflight, "pandoc_version", return_value=pandoc_ver), \
                patch.object(preflight, "rejected_formulas", return_value=rejected), redirect_stdout(StringIO()) as output:
            return preflight.main(), ran, output.getvalue()

    def test_only_the_checks_that_apply_are_run(self):
        code, ran, output = self.preflight(["research/a/NOTE.md"])
        self.assertEqual((code, ran), (0, ["markdown", "github-math"]))
        self.assertIn("against origin/research", output)
        _, ran, _ = self.preflight(["README.md"])
        self.assertEqual(ran, ["markdown", "github-math", "verification-emojis", "site tests", "site build", "site check"])

    def test_matching_checker_unit_tests_and_readme_checker_run(self):
        code, ran, _ = self.preflight(["scripts/test_check_lean_docs.py"])
        self.assertEqual(code, 0)
        self.assertIn("lean-docs tests", ran)
        self.assertNotIn("github-math tests", ran)
        _, ran, _ = self.preflight(["scripts/check_github_math.py"])
        self.assertIn("github-math tests", ran)
        self.assertIn("github-math cache tests", ran)
        self.assertIn("preflight tests", ran)
        _, ran, _ = self.preflight(["scripts/check_readme_verification.py"])
        self.assertIn("verification-emojis", ran)

    def test_one_failure_does_not_hide_the_next(self):
        code, ran, _ = self.preflight(["README.md"], failing={"markdown", "verification-emojis", "site tests"})
        self.assertEqual(code, 1)
        self.assertIn("site check", ran)

    def test_the_site_build_is_skipped_when_a_formula_would_stop_it(self):
        (self.root / "README.md").write_text("Let $`\\tbinom{n}{2}`$.\n")
        code, ran, output = self.preflight(["README.md"], rejected=["\\tbinom{n}{2}"])
        self.assertEqual((code, ran[-1]), (1, "site tests"))
        self.assertIn("README.md: the site cannot render this formula", output)

    def test_passing_github_math_never_fails_on_guessed_causes_except_repeated_opening(self):
        (self.root / "NOTE.md").write_text("# Overview\n\n## Overview\n\nFor $(a,b)$, *note* ($\\le 1$).\nSee [the $`a`$](b.md).\n")
        code, _, _ = self.preflight(["NOTE.md"])
        self.assertEqual(code, 0)
        (self.root / "NOTE.md").write_text("# Title\n\nLet # Title\n\nLet a`$ be odd.\n")
        code, _, output = self.preflight(["NOTE.md"])
        self.assertEqual(code, 1)
        self.assertIn("NOTE.md:3: the page's opening is repeated here", output)

    def test_added_receipts_logs_and_archives_are_rejected(self):
        for bad in ("run.log", "bundle.tar.gz", "docs/verification/receipt.json", "results/a/verification/out.txt"):
            with self.subTest(bad=bad):
                code, _, output = self.preflight([bad], added=[bad])
                self.assertEqual(code, 1)
                self.assertIn("Do not commit CI receipts, logs or evidence tarballs", output)
        for allowed in ("docs/verification/note.md", "results/a/verification/note.md", "docs/verification/ruzsa-uniform-20261213/input.txt"):
            with self.subTest(allowed=allowed):
                code, _, _ = self.preflight([allowed], added=[allowed])
                self.assertEqual(code, 0)

    def test_unimported_lean_modules_rejected_for_main_only(self):
        lean = self.root / "lean"
        (lean / "Conjectures").mkdir(parents=True)
        (lean / "Conjectures.lean").write_text("import Conjectures.Used\n")
        (lean / "Conjectures" / "Used.lean").write_text("-- ok\n")
        (lean / "Conjectures" / "Orphan.lean").write_text("-- orphan\n")
        code, _, output = self.preflight(["lean/Conjectures/Orphan.lean"], base="main")
        self.assertEqual(code, 1)
        self.assertIn("lean/Conjectures/Orphan.lean: No accepted module imports this file", output)
        code, _, _ = self.preflight(["lean/Conjectures/Orphan.lean"], base="research")
        self.assertEqual(code, 0)

    def test_uncommitted_and_untracked_checked_files_fail(self):
        code, _, output = self.preflight(["research/a/NOTE.md"], status=" M README.md\n")
        self.assertEqual(code, 1)
        self.assertIn("commit first", output)
        for name in ("draft.md", "lean/Conjectures/New.lean", "scripts/new.py"):
            with self.subTest(name=name):
                code, _, output = self.preflight([], status=f"?? {name}\n")
                self.assertEqual(code, 1)
                self.assertIn("untracked files", output)
                self.assertIn(name, output)
        code, _, _ = self.preflight([], status="?? scratch.txt\n")
        self.assertEqual(code, 0)

    def test_pandoc_version_must_be_3(self):
        with self.assertRaises(SystemExit) as ctx:
            self.preflight([], pandoc_ver="pandoc 2.17.1.1")
        self.assertIn("pandoc 3.x", str(ctx.exception))

    def test_help_states_verifiers_and_lean_are_not_run(self):
        with patch("sys.argv", ["preflight.py", "--help"]), redirect_stdout(StringIO()) as output:
            with self.assertRaises(SystemExit) as ctx:
                preflight.main()
        self.assertEqual(ctx.exception.code, 0)
        self.assertIn("verify.yml", output.getvalue())
        self.assertIn("Lean", output.getvalue())


if __name__ == "__main__":
    unittest.main()
