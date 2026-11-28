#!/usr/bin/env python3
"""Keep the full-audit memory override separate from frozen campaign inputs."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class VerificationConfigTests(unittest.TestCase):
    def run_setup(self, source):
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
                            'cp "$2" captured.toml\nexit 73\n')
            lake.chmod(0o755)
            result = subprocess.run(
                ["bash", str(script)], capture_output=True, text=True,
                env={**os.environ, "PATH": str(root / "bin") + os.pathsep + os.environ["PATH"]})
            self.assertEqual(config.read_text(), source)
            self.assertEqual(list((root / "lean").glob("lakefile.verification.*.toml")), [])
            captured = root / "lean/captured.toml"
            return result, captured.read_text() if captured.exists() else None

    def test_override_preserves_default_and_cleans_up_on_failure(self):
        source = (ROOT / "lean/lakefile.toml").read_text()
        result, captured = self.run_setup(source)
        self.assertEqual(result.returncode, 73, result.stderr)
        self.assertEqual(captured, source.replace('"-M4500"', '"-M6000"'))

    def test_unexpected_default_fails_closed(self):
        source = (ROOT / "lean/lakefile.toml").read_text().replace('"-M4500"', '"-M5000"')
        result, captured = self.run_setup(source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Unexpected Lean memory configuration", result.stderr)
        self.assertIsNone(captured)


if __name__ == "__main__":
    unittest.main()
