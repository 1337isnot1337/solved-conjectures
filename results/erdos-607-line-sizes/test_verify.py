"""The CLI must reject a wrong table even when Python optimization is enabled."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from verify import counts


class TableVerificationTest(unittest.TestCase):
    def test_table_verdict_in_both_interpreter_modes(self):
        script = Path(__file__).with_name('verify.py')
        values = counts(10000)
        with TemporaryDirectory() as tmp:
            table = Path(tmp) / 'table.txt'
            for correct in (True, False):
                rows = values[1:]
                if not correct:
                    rows[9] += 1
                table.write_text(''.join(f'{i} {v}\n' for i, v in enumerate(rows, 1)))
                for flags in ([], ['-O']):
                    with self.subTest(correct=correct, flags=flags):
                        run = subprocess.run([sys.executable, *flags, str(script), '--table',
                                              str(table)], capture_output=True, text=True)
                        if correct:
                            self.assertEqual(run.returncode, 0, run.stderr)
                            self.assertIn('10,000 index-value pairs agree', run.stdout)
                        else:
                            self.assertNotEqual(run.returncode, 0)
                            self.assertIn('disagree', run.stderr)
                            self.assertNotIn('10,000 index-value pairs agree', run.stdout)


if __name__ == '__main__':
    unittest.main()
