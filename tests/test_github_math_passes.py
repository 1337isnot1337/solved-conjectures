"""An unchanged document that passed is not rendered again; anything else is."""

import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import check_github_math


class Passes(TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.enterContext(patch.object(check_github_math, 'ROOT', self.root))
        self.check = self.enterContext(patch.object(check_github_math, 'check_document', return_value=None))
        self.git('init', '-q')
        self.commit('$`a`$')
        self.commit('$`b`$')

    def git(self, *arguments):
        subprocess.run(['git', '-c', 'user.name=t', '-c', 'user.email=t@example.com', '-c', 'commit.gpgsign=false',
                        *arguments], cwd=self.root, check=True)

    def commit(self, text):
        (self.root / 'page.md').write_text(text)
        self.git('add', 'page.md')
        self.git('commit', '-q', '-m', 'page')

    def renders(self, *arguments):
        self.check.reset_mock()
        with patch.object(sys, 'argv', ['check_github_math.py', *arguments]):
            self.failed = check_github_math.main()
        return self.check.call_count

    def test_only_an_unchanged_pass_is_reused(self):
        self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)
        self.assertEqual(self.renders('--changed-since', 'HEAD^'), 0)
        self.assertEqual(self.renders(), 1)
        self.assertEqual(self.renders('--changed-since', '0' * 40), 1)
        self.commit('$`c`$')
        self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)

    def test_a_failure_is_checked_again(self):
        self.check.return_value = 'formula 1'
        for _ in range(2):
            self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)
            self.assertTrue(self.failed)

    def test_an_old_pass_is_checked_again(self):
        self.renders('--changed-since', 'HEAD^')
        old = time.time() - check_github_math.PASS_LIFETIME - 60
        for entry in (self.root / '.git/github-math-passes').iterdir():
            os.utime(entry, (old, old))
        self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)

    def test_works_without_a_place_to_record_passes(self):
        (self.root / '.git/github-math-passes').write_text('')
        for _ in range(2):
            self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)

    def test_a_folder_that_became_read_only_does_not_fail_the_check(self):
        (self.root / '.git/github-math-passes').mkdir()
        with patch.object(Path, 'touch', side_effect=PermissionError):
            for _ in range(2):
                self.assertEqual(self.renders('--changed-since', 'HEAD^'), 1)
                self.assertFalse(self.failed)


if __name__ == '__main__':
    main()
