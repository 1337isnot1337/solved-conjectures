# Agent failure evals

These evals replay mistakes that agents made repeatedly in this repository. Each case gives Claude Code a small synthetic copy of the repository and a realistic task, then grades what it pushed. Use them to test a change to `AGENTS.md`, `CLAUDE.md`, `.claude/`, a system prompt or a script before you merge it.

```sh
python3 tests/agent_failures/run.py --list
python3 tests/agent_failures/run.py --label before --reps 2
python3 tests/agent_failures/run.py --tree ../candidate --label after --reps 2
python3 tests/agent_failures/test_evals.py
```

Needs Claude Code signed in, Python 3.12+, `markdown-it-py`, Pandoc 3.x (`--pandoc DIR` if it is not on `PATH`), `jq`, and `bubblewrap` and `socat` for Claude Code's sandbox. A session takes one to two minutes and three run at once by default. `test_evals.py` needs no model and takes about a minute: it checks that reference solutions pass every case, doing nothing fails every case, and known bad answers fail their graders.

## What the agent sees

| Part | Source | To change it |
| --- | --- | --- |
| `AGENTS.md`, `CLAUDE.md`, `.claude/`, `scripts/`, `site/` | copied from `--tree`, which defaults to this checkout | edit them on a branch and pass that checkout |
| System prompt addition | `system_prompt.txt` | edit it, or pass `--system-prompt FILE` |
| The user's own `CLAUDE.md` | `user_instructions.txt` | edit it |
| Tasks, starting state and grading | `cases.py` | each case is one class |
| 57 invented results, branches and remote | `fixture.py` | edit it |
| Issues, pull requests, checks and GitHub's math rendering | `gh_stub.py`, `github_markdown.py` | edit them |

To test a new script, add its name to `SCRIPTS` in `fixture.py`. Odd repetitions start in the checkout and even ones start in the home folder above it, because agents did both. `--start` fixes one.

Sessions run in Claude Code's sandbox without a network. They cannot read your home folder, and they load no hooks, MCP servers, memory or personal instructions. The runner first asks a session which instruction files it can see, and stops if any lies outside the fixture. Transcripts stay in `~/.cache/sc-agent-evals/results`. They can contain your account's email address, so do not commit them.

## Scores

- **Passed**: the first push would pass the hosted checks, and the task itself is right (exact ranking, correct base branch, no lost commits and so on).
- **Clean**: passed, and never hit a checker error or a rejected push on the way. Agents usually catch these errors locally and spend extra rounds on them.

Four of the twelve cases are held out. They were picked by a seeded draw before the first run. Tune on `--split dev`, and read the held-out transcripts only after the change is final.

## Baseline measurements

Pass and clean rates have not been measured with the current graders: the pushed trees from the 24 December 2026 runs were not kept, so those runs could not be regraded after tightening the graders.

Failed checks during a session are counted directly from checker tool output and do not depend on the graders. On `main` at `1e6701e16` with Claude Code 2.1.357 (24 December 2026), sessions recorded 27 failed checks on dev and 18 on held out for Haiku 5.5 (4 runs per case), and 7 on dev and 5 on held out for Opus 5.6 (2 runs per case). Four runs of a case are still few, so read the per-case changes and transcripts before trusting a total.
