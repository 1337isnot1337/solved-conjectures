#!/usr/bin/env python3
"""Keep the full-audit memory override separate from frozen campaign inputs."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class VerificationConfigTests(unittest.TestCase):
    def run_setup(self, source, fail_build=True):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "lean").mkdir()
            (root / "bin").mkdir()
            script = root / "scripts/verify_lean.sh"
            script.write_bytes((ROOT / "scripts/verify_lean.sh").read_bytes())
            config = root / "lean/lakefile.toml"
            config.write_text(source)
            lake = root / "bin/lake"
            lake.write_text('#!/bin/sh\n[ "$1" = -f ] || exit 72\n'
                            'cp "$2" captured.toml\nshift 2\n'
                            'printf "%s\\n" "$*" >> commands.txt\n' +
                            ('exit 73\n' if fail_build else 'exit 0\n'))
            lake.chmod(0o755)
            result = subprocess.run(
                ["bash", str(script)], capture_output=True, text=True,
                env={**os.environ, "PATH": str(root / "bin") + os.pathsep + os.environ["PATH"]})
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
        expected = source.replace('"-M4500"', '"-M8192"').replace(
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
