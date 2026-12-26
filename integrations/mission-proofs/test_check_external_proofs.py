"""Offline checks for the mission proof filenames."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_external_proofs as checker


class ProofModuleTests(unittest.TestCase):
    def test_repeated_short_name_needs_its_own_file(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(checker, "PROOFS", Path(tmp)):
            (Path(tmp) / "explicit_leading_term.lean").touch()
            first = checker.proof_module("Prove2MeLargestTerminalAvoidance.explicit_leading_term", [])
            self.assertEqual(first, "explicit_leading_term")
            other = "Prove2MeThirdLargestTerminalAvoidance.explicit_leading_term"
            with self.assertRaisesRegex(ValueError, "already used"):
                checker.proof_module(other, [first])

            qualified = "Prove2MeThirdLargestTerminalAvoidance_explicit_leading_term"
            (Path(tmp) / f"{qualified}.lean").touch()
            self.assertEqual(checker.proof_module(other, [first]), qualified)
            self.assertEqual(checker.proof_module(other, []), qualified)
            with self.assertRaisesRegex(ValueError, "already used"):
                checker.proof_module(other, [qualified])
