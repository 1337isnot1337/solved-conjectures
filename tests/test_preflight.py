"""Dropped formulas are explained with their line, and preflight reports every failed check."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_github_math import dropped_formulas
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

    def test_repeated_opening_is_reported(self):
        page = "# Title\n\nLet $`a`$ be odd.\n"
        self.assertEqual(lines(page), [])
        self.assertEqual(lines("# Title\n\nLet # Title\n\nLet a`$ be odd.\n"), [3])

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

    def test_site_formulas_that_pandoc_rejects_are_all_listed(self):
        with TemporaryDirectory() as folder:
            page = Path(folder) / "PROOF.md"
            page.write_text("Let $`{\\bf d}`$ and $`{\\rm Var}(x)`$.\n\n```math\n\\Bigl(x\\Bigr)\n```\n")
            found = preflight.rejected_formulas(page)
            self.assertEqual(len(found), 2)
            self.assertIn("\\bf", found[0])
            self.assertIn("\\Bigl", found[1])
            page.write_text("Let $`\\mathbf{d}`$ and $`\\left(x\\right)`$.\n")
            self.assertEqual(preflight.rejected_formulas(page), [])


class Run(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def preflight(self, changed, status="", failing=(), rejected=()):
        def git(*arguments):
            return {"merge-base": "abc\n", "diff": "".join(name + "\0" for name in changed), "status": status,
                    "rev-list": "2\n" if "origin/main..HEAD" in arguments else "1\n"}[arguments[0]]
        ran = []

        def run(name, *command):
            ran.append(name)
            return name not in failing
        with patch.object(preflight, "git", git), patch.object(preflight, "run", run), patch("sys.argv", ["preflight.py"]), \
                patch.object(preflight, "ROOT", self.root), patch.object(preflight.shutil, "which", return_value="found"), \
                patch.object(preflight, "rejected_formulas", return_value=rejected), redirect_stdout(StringIO()) as output:
            return preflight.main(), ran, output.getvalue()

    def test_only_the_checks_that_apply_are_run(self):
        code, ran, output = self.preflight(["research/a/NOTE.md"])
        self.assertEqual((code, ran), (0, ["markdown", "github-math"]))
        self.assertIn("against origin/research", output)
        _, ran, _ = self.preflight(["README.md"])
        self.assertEqual(ran, ["markdown", "github-math", "verification-emojis", "site tests", "site build", "site check"])

    def test_one_failure_does_not_hide_the_next(self):
        code, ran, _ = self.preflight(["README.md"], failing={"markdown", "verification-emojis", "site tests"})
        self.assertEqual(code, 1)
        self.assertIn("site check", ran)

    def test_the_site_build_is_skipped_when_a_formula_would_stop_it(self):
        (self.root / "README.md").write_text("Let $`{\\bf d}`$.\n")
        code, ran, output = self.preflight(["README.md"], rejected=["{\\bf d}"])
        self.assertEqual((code, ran[-1]), (1, "site tests"))
        self.assertIn("README.md: the site cannot render this formula", output)

    def test_a_formula_that_both_readers_drop_still_fails(self):
        (self.root / "NOTE.md").write_text("See [the $`a`$](b.md).\n")
        code, _, output = self.preflight(["NOTE.md"])
        self.assertEqual(code, 1)
        self.assertIn("NOTE.md:1: GitHub drops the formula a", output)

    def test_uncommitted_changes_fail(self):
        code, _, output = self.preflight(["research/a/NOTE.md"], status=" M README.md\n")
        self.assertEqual(code, 1)
        self.assertIn("commit first", output)


if __name__ == "__main__":
    unittest.main()
