"""--changed-since must ignore commits that the base branch gained after HEAD left it."""

from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_lean_docs


class ChangeBase(TestCase):
    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.enterContext(patch.object(check_lean_docs, "ROOT", self.root))
        self.git("init", "-q", "-b", "main")
        self.fork = self.commit("README.md")
        self.git("switch", "-q", "-c", "topic")
        self.commit("topic.md")

    def git(self, *arguments):
        return subprocess.check_output(
            ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false",
             *arguments], cwd=self.root, text=True).strip()

    def commit(self, name):
        (self.root / name).write_text("text\n")
        self.git("add", name)
        self.git("commit", "-q", "-m", name)
        return self.git("rev-parse", "HEAD")

    def checked(self, base):
        start = check_lean_docs.change_base(self.root, base)
        status = self.git("diff", "--no-renames", "--name-status", "-z", start, "HEAD")
        return check_lean_docs.changed_markdown(status.rstrip("\0"))

    def test_newer_base_commits_are_not_part_of_the_change(self):
        self.git("switch", "-q", "main")
        self.commit("New.lean")
        self.commit("newer.md")
        self.git("switch", "-q", "topic")
        # Compared directly, New.lean looks deleted, which selects every file.
        self.assertEqual(self.checked("main"), ["topic.md"])

    def test_parent_of_a_merge_commit_is_its_own_base(self):
        # CI passes HEAD^1 of the pull request's merge commit.
        self.git("switch", "-q", "main")
        self.commit("newer.md")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "topic")
        self.assertEqual(check_lean_docs.change_base(self.root, "HEAD^1"), self.git("rev-parse", "HEAD^1"))
        self.assertEqual(self.checked("HEAD^1"), ["topic.md"])

    def test_without_a_merge_base_the_commit_itself_is_used(self):
        self.git("switch", "-q", "--orphan", "unrelated")
        self.commit("other.md")
        self.assertEqual(check_lean_docs.change_base(self.root, self.fork), self.fork)
        self.assertEqual(check_lean_docs.change_base(self.root, "no-such-commit"), "no-such-commit")


if __name__ == "__main__":
    main()
