# Remote branch archive, 13 December 2026

[Cleanup record and decisions](https://github.com/1337isnot1337/solved-conjectures/issues/2093)

[The manifest](heads.tsv) records all 266 branch names and exact commits captured from the repository before cleanup. It identifies pull requests with the same source repository, branch name and head commit, and any open pull requests that use a branch as their base. The snapshot includes branches that were retained. Contributor forks are independent.

Every commit in the manifest is an ancestor of this archive. The intermediate commits collect those histories without changing either permanent branch. Drafts, superseded proofs and experiments retain their original status. Use the [published catalogue](https://itsdavis.com/solved-conjectures/) to check current claims.

## Inspect or restore an earlier tip

Fetch the tag and find the desired branch in the first column.

```sh
git fetch origin tag branch-archive-2026-12-13
git show branch-archive-2026-12-13:heads.tsv
```

Copy the commit ID in the second column. Use `git show <commit>` to inspect it or `git branch <local-name> <commit>` to recreate a local branch.
