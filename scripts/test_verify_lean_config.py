#!/usr/bin/env python3
"""Keep the full-audit memory override separate from frozen campaign inputs."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class VerificationConfigTests(unittest.TestCase):
    def run_setup(self, source, fail_build=True, args=(), fail_command=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "lean").mkdir()
            config = root / "lean/lakefile.toml"
            config.write_text(source)
            # Keep every real module and every argument. Forking a shell and cp
            # per fake Lake call used to dominate this test on hosted runners.
            script = root / "scripts/verify_lean.sh"
            driver = (ROOT / "scripts/verify_lean.sh").read_text()
            self.assertEqual(driver.count("command lake "), 1)
            stub = r"""
mock_lake() {
    [[ "$1" == -f && -f "$2" ]] || return 72
    if [[ ! -f captured.toml ]]; then cp "$2" captured.toml; fi
    shift 2
    printf '%s\n' "$*" >> commands.txt
    if [[ "$FAIL_BUILD" == yes ]]; then return 73; fi
    if [[ "$*" == "$FAIL_COMMAND" ]]; then return 74; fi
    return 0
}
"""
            script.write_text(stub + driver.replace("command lake ", "mock_lake "))
            result = subprocess.run(
                ["bash", str(script), *args], capture_output=True, text=True,
                env={**os.environ, "FAIL_COMMAND": fail_command or "",
                     "FAIL_BUILD": "yes" if fail_build else "no"})
            self.assertEqual(config.read_text(), source)
            self.assertEqual(list((root / "lean").glob("lakefile.verification.*.toml")), [])
            captured = root / "lean/captured.toml"
            commands = root / "lean/commands.txt"
            return (result, captured.read_text() if captured.exists() else None,
                    commands.read_text().splitlines() if commands.exists() else [])

    def test_override_preserves_default_and_cleans_up_on_failure(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        result, captured, _ = self.run_setup(source)
        self.assertEqual(result.returncode, 73, result.stderr)
        expected = source.replace('"-M4500"', '"-M12288"').replace(
            'name = "ProofAudit"\n', 'name = "ProofAudit"\n'
            'moreLeanArgs = ["-j1", "-M12288", "-DmaxRecDepth=65536"]\n')
        self.assertEqual(captured, expected)

    def test_full_gate_keeps_root_audit_and_replay(self):
        result, _, commands = self.run_setup(
            (ROOT / "lean/lakefile.toml").read_text(), fail_build=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(commands[-3], "build")
        self.assertEqual(commands[-2],
                         "env lean -j1 -M12288 -DmaxRecDepth=65536 -DwarningAsError=true ProofAudit.lean")
        self.assertTrue(commands[-1].startswith("env python3 ../scripts/replay_lean.py "))

    def test_shards_cover_all_prebuilds_in_order(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        result, _, complete = self.run_setup(source, fail_build=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        combined = []
        for index in range(4):
            result, _, commands = self.run_setup(
                source, fail_build=False, args=("--prebuild-shard", str(index), "4"))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(commands)
            combined.extend(self.built(commands))
        self.assertEqual(combined, self.registered())
        self.assertEqual(self.built(complete[:-3]), self.registered())

    def built(self, commands):
        """The modules named by prebuild commands, in order."""
        self.assertTrue(all(command.startswith("build ") for command in commands))
        return [module for command in commands for module in command.split()[1:]]

    def test_prebuild_batches_one_thread_and_stops_at_a_failed_batch(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        self.assertIn("\nexport LEAN_NUM_THREADS=1\n", (ROOT / "scripts/verify_lean.sh").read_text())
        result, _, commands = self.run_setup(source, fail_build=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        sizes = [len(command.split()) - 1 for command in commands[:-3]]
        self.assertEqual(set(sizes[:-1]), {100})
        self.assertLessEqual(sizes[-1], 100)
        result, _, failed = self.run_setup(source, fail_build=False, fail_command=commands[1])
        self.assertEqual(result.returncode, 74, result.stderr)
        self.assertEqual(failed, commands[:2])

    def test_finalize_preserves_all_final_gates(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        result, _, commands = self.run_setup(source, fail_build=False, args=("--finalize", "8"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(commands), 3)
        self.assertEqual(commands[0], "build")
        self.assertEqual(commands[1],
                         "env lean -j1 -M12288 -DmaxRecDepth=65536 -DwarningAsError=true ProofAudit.lean")
        self.assertTrue(commands[2].startswith(
            "env python3 ../scripts/replay_lean.py --covered-by 8 "))
        self.assertEqual(commands[2].split()[5:], self.registered())

    def registered(self):
        source = (ROOT / "scripts/verify_lean.sh").read_text()
        return source.split("modules=(\n", 1)[1].split("\n)\n", 1)[0].split()

    def test_group_replay_runs_only_the_checker(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        result, _, commands = self.run_setup(
            source, fail_build=False, args=("--replay-group", "3", "8"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(len(commands), 1)
        self.assertTrue(commands[0].startswith(
            "env python3 ../scripts/replay_lean.py --group 3 8 "))
        self.assertEqual(commands[0].split()[6:], self.registered())
        result, _, _ = self.run_setup(source, args=("--replay-group", "3", "8"))
        self.assertEqual(result.returncode, 73, result.stderr)

    def test_finalize_stops_on_failed_gate(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        audit = "env lean -j1 -M12288 -DmaxRecDepth=65536 -DwarningAsError=true ProofAudit.lean"
        for command, expected in (("build", ["build"]), (audit, ["build", audit])):
            with self.subTest(command=command):
                result, _, commands = self.run_setup(
                    source, fail_build=False, args=("--finalize", "8"), fail_command=command)
                self.assertEqual(result.returncode, 74, result.stderr)
                self.assertEqual(commands, expected)

    def test_invalid_modes_fail_before_build(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        for args in (("--prebuild-shard",), ("--prebuild-shard", "0", "0"),
                     ("--prebuild-shard", "4", "4"), ("--prebuild-shard", "-1", "4"),
                     ("--prebuild-shard", "x", "4"), ("--prebuild-shard", "0", "999999"),
                     ("--finalize",), ("--finalize", "extra"), ("--finalize", "0"),
                     ("--finalize", "8", "extra"), ("--replay-group", "0")):
            with self.subTest(args=args):
                result, _, commands = self.run_setup(source, fail_build=False, args=args)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(commands, [])

    def test_unexpected_default_fails_closed(self):
        source = (ROOT / "lean/lakefile.toml").read_text().replace('"-M4500"', '"-M5000"')
        result, captured, _ = self.run_setup(source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unexpected Lean memory configuration", result.stderr)
        self.assertIsNone(captured)

    def test_missing_audit_target_fails_closed(self):
        source = (ROOT / "lean/lakefile.toml").read_text().replace(
            'name = "ProofAudit"', 'name = "OtherAudit"')
        result, captured, _ = self.run_setup(source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unexpected ProofAudit configuration", result.stderr)
        self.assertIsNone(captured)


if __name__ == "__main__":
    unittest.main()
