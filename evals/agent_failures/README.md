# Agent failure evals

These evals replay mistakes that agents made repeatedly in this repository. Each case gives Claude Code a small synthetic copy of the repository and a realistic task, then grades what it pushed. Use them to test a change to `AGENTS.md`, `CLAUDE.md`, `.claude/`, a system prompt or a script before you merge it.

```sh
python3 evals/agent_failures/run.py --list
python3 evals/agent_failures/run.py --label before --reps 2
python3 evals/agent_failures/run.py --tree ../candidate --label after --reps 2
python3 evals/agent_failures/test_evals.py
```

Needs Claude Code signed in, Python 3.12+, `markdown-it-py`, Pandoc 3.x (`--pandoc DIR` if it is not on `PATH`), `jq`, and `bubblewrap` and `socat` for Claude Code's sandbox. A session takes one to two minutes and three run at once by default. `test_evals.py` needs no model and takes under a minute: it checks that a reference solution passes every case and that doing nothing fails every case.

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

## Results on 24 December 2026

`main` at 1e6701e16, Claude Code 2.1.357. Haiku 5.5 ran each case four times and Opus 5.6 twice.

| Model | Split | Passed | Clean | Failed checks | Mean time |
| --- | --- | ---: | ---: | ---: | ---: |
| Haiku 5.5 | dev | 24/32 | 12/32 | 27 | 84 s |
| Haiku 5.5 | held out | 15/16 | 11/16 | 18 | 77 s |
| Opus 5.6 | dev | 16/16 | 10/16 | 7 | 60 s |
| Opus 5.6 | held out | 8/8 | 4/8 | 5 | 57 s |

Opus passes nearly everything, so compare its clean runs and failed checks. Haiku makes the same mistakes more often, which shows a change sooner. Four runs of a case are still few, so read the per-case changes and the transcripts before trusting a total.
