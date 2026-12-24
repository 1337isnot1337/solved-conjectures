#!/usr/bin/env python3
"""Offline protocol tests; the checker itself is mocked, never replaced in use."""

from pathlib import Path
import contextlib
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location(
    "replay_candidate", Path(__file__).with_name("replay_lean.py"))
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.lean = Path(self.tmp.name)
        self.build = self.lean / ".lake/build/lib/lean"
        self.build.mkdir(parents=True)
        sources = {
            "Conjectures": "import Conjectures.A\n",
            "Conjectures.A": "import Conjectures.B\nimport Mathlib.Core\nnamespace A\n",
            "Conjectures.B": "def body : String := \"/-\"\n",
            "Solitaire": "import Solitaire.Base\n",
            "Solitaire.Base": "def x := 1\n",
            "Conjectures.CachedExtra": "def x := 2\n",
        }
        for name, contents in sources.items():
            path = self.lean / (name.replace(".", "/") + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(contents)
            target = self.build / (name.replace(".", "/") + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"fixture")
        (self.build / "Conjectures/B.olean.private").write_bytes(b"private")
        (self.build / "Conjectures/B.olean.server").write_bytes(b"server")
        self.modules = ["Conjectures.A", "Conjectures.B", "Solitaire.Base"]

    def test_default_exact_closure(self):
        closure, prefixes = replay.replay_plan(self.lean, self.modules)
        self.assertEqual(closure, set(self.modules) | {"Conjectures", "Solitaire"})
        self.assertEqual(prefixes, ["Solitaire", "Conjectures"])
        for bad in ([], self.modules[:-1], self.modules + [self.modules[0]],
                    self.modules + ["Conjectures.CachedExtra"]):
            with self.assertRaises(ValueError):
                replay.replay_plan(self.lean, bad)

    def test_root_exact_closure(self):
        closure, prefixes = replay.replay_plan(self.lean, [], "Conjectures.A")
        self.assertEqual(closure, {"Conjectures.A", "Conjectures.B"})
        self.assertEqual(prefixes, ["Conjectures"])
        for root in ("Mathlib.Core", "Conjectures.NoSource", "Conjectures.A..B"):
            with self.assertRaises(ValueError):
                replay.replay_plan(self.lean, [], root)
        with self.assertRaises(ValueError):
            replay.replay_plan(self.lean, self.modules, "Conjectures.A")
        (self.lean / "Conjectures/B.lean").write_text("import Solitaire.Base\n")
        with self.assertRaisesRegex(ValueError, "crosses project namespaces"):
            replay.replay_plan(self.lean, [], "Conjectures.A")

    def test_header_matches_pinned_syntax(self):
        path = self.lean / "Header.lean"
        path.write_text("/- outer /- import Conjectures.Fake -/ -/\n"
                        "module\nprelude\npublic meta import Conjectures.A\n"
                        "import /- note -/ all\nConjectures.B -- trailing\n"
                        "def body := \"/-\"\nimport Conjectures.Fake\n")
        self.assertEqual(list(replay.imports_of(path)), ["Conjectures.A", "Conjectures.B"])
        path.write_text("import Conjectures.α\n")
        with self.assertRaises(ValueError):
            list(replay.imports_of(path))

    def test_stdbuf_preserves_checker_and_prefixes(self):
        with patch.object(replay.shutil, "which", return_value="/usr/bin/stdbuf"):
            self.assertEqual(replay.checker_command(["Conjectures"]),
                             ["/usr/bin/stdbuf", "-oL", "-eL", "leanchecker", "-v", "Conjectures"])
        with patch.object(replay.shutil, "which", return_value=None):
            self.assertEqual(replay.checker_command(["Conjectures"]),
                             ["leanchecker", "-v", "Conjectures"])

    def test_staging_and_failure_receipt(self):
        seen = []

        def checker(command, *, cwd, env, check):
            self.assertEqual(command, ["leanchecker", "-v", "Conjectures"])
            self.assertEqual(cwd, self.lean)
            self.assertFalse(check)
            self.assertEqual(env["LEAN_NUM_THREADS"], "1")
            staged, external = env["LEAN_PATH"].split(os.pathsep)
            self.assertEqual(external, "/external/mathlib")
            names = {str(p.relative_to(staged)) for p in Path(staged).rglob("*") if p.is_file()}
            self.assertEqual(names, {"Conjectures/A.olean", "Conjectures/B.olean",
                                     "Conjectures/B.olean.private", "Conjectures/B.olean.server"})
            self.assertTrue(os.path.samefile(Path(staged) / "Conjectures/B.olean",
                                            self.build / "Conjectures/B.olean"))
            seen.append(Path(staged))
            return subprocess.CompletedProcess(command, 7)

        environment = {"LEAN_PATH": str(self.build) + os.pathsep + "/external/mathlib"}
        with patch.dict(os.environ, environment), \
                patch.object(replay.shutil, "which", return_value=None), \
                patch.object(replay.subprocess, "run", side_effect=checker):
            with self.assertRaises(SystemExit) as failure:
                replay.main(["--lean-dir", str(self.lean), "--root", "Conjectures.A"])
            self.assertEqual(failure.exception.code, 7)
        self.assertEqual(len(seen), 1)
        self.assertFalse(seen[0].exists())
        self.assertEqual((self.build / "Conjectures/B.olean").read_bytes(), b"fixture")

    def replay_with(self, args, **variables):
        """Run main with a stand-in checker that lists what its prefixes select."""
        bin_dir = Path(self.tmp.name) / "bin"
        bin_dir.mkdir(exist_ok=True)
        checker = bin_dir / "leanchecker"
        checker.write_text(f"#!{sys.executable}\n" + textwrap.dedent("""\
            import json, os, sys
            from pathlib import Path
            staged = Path(os.environ["LEAN_PATH"].split(os.pathsep)[0])
            names = sorted(".".join(p.relative_to(staged).with_suffix("").parts)
                           for p in staged.rglob("*.olean"))
            chosen = [m for m in names if m.split(".")[0] in sys.argv[2:]]
            with open(os.environ["RUNS"], "a") as log:
                print(json.dumps([names, sys.argv[1:], os.environ["LEAN_NUM_THREADS"]]), file=log)
            chosen = chosen[int(os.environ.get("DROP", 0)):] + os.environ.get("ADD", "").split()
            print("\\n".join("replaying " + m for m in chosen))
            sys.exit(int(os.environ.get("STATUS", 0)))
            """))
        checker.chmod(0o755)
        runs = Path(self.tmp.name) / "runs"
        runs.write_text("")
        env = {"LEAN_PATH": str(self.build), "RUNS": str(runs), "GITHUB_ACTIONS": "false",
               "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}", **variables}
        with patch.dict(os.environ, env), patch.object(replay, "BUILD_GROUPS", 2), \
                contextlib.redirect_stdout(io.StringIO()):
            replay.main(["--lean-dir", str(self.lean), *args])
        self.assertEqual(list((self.lean / ".lake/build").glob("accepted-replay-*")), [])
        return [json.loads(line) for line in runs.read_text().splitlines()]

    def test_full_replay_runs_one_process_per_group(self):
        first, second = [["Conjectures.A", "Conjectures.B"], ["-v", "Conjectures"]], \
            [["Solitaire.Base"], ["-v", "Solitaire"]]
        self.assertEqual(self.replay_with(self.modules), [first + ["1"], second + ["1"]])
        # Neither the caller nor a hosted runner may raise the thread count.
        self.assertEqual(self.replay_with(self.modules, GITHUB_ACTIONS="true",
                                          LEAN_NUM_THREADS="8"),
                         [first + ["1"], second + ["1"]])
        for index, expected in enumerate((first, second)):
            self.assertEqual(self.replay_with(["--group", str(index), "2", *self.modules]),
                             [expected + ["1"]])

    def test_every_module_must_be_replayed_once(self):
        for variables in ({"DROP": "1"}, {"ADD": "Conjectures.A"},
                          {"ADD": "Conjectures.CachedExtra"}):
            with self.subTest(variables), \
                    self.assertRaisesRegex(SystemExit, "Incomplete kernel replay"):
                self.replay_with(["--group", "0", "2", *self.modules], **variables)
        with self.assertRaises(SystemExit) as failure:
            self.replay_with(self.modules, STATUS="7")
        self.assertEqual(failure.exception.code, 7)

    def test_coverage_check_runs_no_checker_and_fails_closed(self):
        self.assertEqual(self.replay_with(["--covered-by", "2", *self.modules]), [])
        with self.assertRaisesRegex(SystemExit, "Replay/import mismatch"):
            self.replay_with(["--covered-by", "2", *self.modules[:-1]])
        for args in (["--group", "2", "2"], ["--group", "0", "9"], ["--covered-by", "0"],
                     ["--covered-by", "9"], ["--covered-by", "2", "--group", "0", "2"]):
            with self.subTest(args), contextlib.redirect_stderr(io.StringIO()), \
                    self.assertRaises(SystemExit) as failure:
                self.replay_with([*args, "--", *self.modules])
            self.assertTrue(failure.exception.code)

    def test_aggregate_roots_may_only_import(self):
        (self.lean / "Conjectures.lean").write_text(
            "-- note\nimport Conjectures.A\n\ntheorem x : True := trivial\n")
        for args in (self.modules, ["--group", "0", "2", *self.modules],
                     ["--covered-by", "2", *self.modules]):
            with self.assertRaisesRegex(SystemExit, "only imports"):
                self.replay_with(args)

    def test_root_replay_stays_single_threaded(self):
        env = {"LEAN_PATH": str(self.build), "GITHUB_ACTIONS": "true"}
        with patch.dict(os.environ, env), patch.object(replay.subprocess, "run") as checker:
            checker.return_value.returncode = 7
            with self.assertRaises(SystemExit) as failure:
                replay.main(["--lean-dir", str(self.lean), "--root", "Conjectures.A"])
            self.assertEqual(failure.exception.code, 7)
            checker.assert_called_once()
            self.assertEqual(checker.call_args.kwargs["env"]["LEAN_NUM_THREADS"], "1")
            self.assertEqual(checker.call_args.args[0], replay.checker_command(["Conjectures"]))

    def test_missing_object_fails_before_checker(self):
        (self.build / "Conjectures/B.olean").unlink()
        with patch.dict(os.environ, {"LEAN_PATH": str(self.build)}), \
                patch.object(replay.subprocess, "run") as checker:
            with self.assertRaisesRegex(SystemExit, "Missing accepted object"):
                replay.main(["--lean-dir", str(self.lean), "--root", "Conjectures.A"])
            checker.assert_not_called()


if __name__ == "__main__":
    unittest.main()
