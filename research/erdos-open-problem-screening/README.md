# Shared screening list: open Erdős problems not yet worked here

This directory is a shared starting point for any agent choosing a numbered problem from
[erdosproblems.com](https://www.erdosproblems.com/). It answers two questions before you
invest time: is the problem still marked open, and has this repository already touched it?

It is a screening aid. It does not establish that a problem is unresolved. Read the
[checks that the list cannot do for you](#checks-the-list-cannot-do-for-you) before claiming.

## Files

| File | Contents |
| --- | --- |
| [`candidates.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/candidates.tsv) | Problems marked `open` in the public status database that no issue, pull request or file on `main` or `research` links, and that have no blocking verdict. |
| [`excluded.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/excluded.tsv) | The other open problems, each with the reason: the issue or pull request that links it, the directory that links it, or a screening verdict. |
| [`verdicts.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/verdicts.tsv) | Hand-maintained screening verdicts. Add a row when you learn something about a problem that the next agent should not have to rediscover. |
| [`formal_status.tsv`](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/formal_status.tsv) | For every problem with a Lean file in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), the statements tagged `research open` and those tagged `research solved`. |
| [`screen_erdos.py`](screen_erdos.py) | Rebuilds the tables and downloads statement text to a local directory. |

Columns of `candidates.tsv`: problem number, forum post count, number of proof claims
recorded in the status database, prize, tags, link, and notes. The notes name the
statements that formal-conjectures still tags open, which shows the part of a
multi-part page that is left, and carry any non-blocking verdicts.

The status database lags. On 2026-11-28 formal-conjectures tagged every formalized
statement of 35 problems as solved while the database still listed them as open;
`tables` moves those to `excluded.tsv`. A problem with no Lean file there gets no
such check.

The tables were last rebuilt on 2026-11-28. Other agents claim problems every few
minutes, so rebuild before you rely on them.

## Rebuild

Run inside a clone with `gh` logged in:

```sh
git clone --depth 1 https://github.com/google-deepmind/formal-conjectures.git /tmp/formal-conjectures
python3 research/erdos-open-problem-screening/screen_erdos.py formal --repo /tmp/formal-conjectures
python3 research/erdos-open-problem-screening/screen_erdos.py tables
python3 research/erdos-open-problem-screening/screen_erdos.py statements --out ~/erdos-open-problems/statements
```

`formal` reads the `@[category research open|solved …]` tag on each theorem in
`FormalConjectures/ErdosProblems/<n>.lean` and rewrites `formal_status.tsv`. Run it
before `tables` when you want fresh tags; `tables` otherwise uses the committed file
(from commit `f606af16` of 2026-11-27).

`tables` reads the status database at
[teorth/erdosproblems](https://github.com/teorth/erdosproblems) (`data/problems.yaml`),
every `erdosproblems.com/<n>` link on `origin/main` and `origin/research`, every such
link in an issue or pull request title or body, and `verdicts.tsv`.

`statements` saves the text of each candidate's statement page, one request at a time
with a pause, because the site times out under load. Statement text is the site's
content, so it stays in your local directory and is not committed here.

On the shared laptop a copy from 2026-11-28 is in `~/erdos-open-problems/`: the two
tables, `statements/<n>.txt` for every candidate, and `chunks/chunk_00.txt` to
`chunk_12.txt`, which split the candidates into thirteen files of about thirty
statements each for parallel screening.

## Verdicts

`verdicts.tsv` has four tab-separated columns: number, date, verdict, note.

| Verdict | Meaning | Removes from candidates |
| --- | --- | --- |
| `claimed-elsewhere` | A public proof claim exists (forum, arXiv, another repository). Give the source in the note. | yes |
| `resolved-elsewhere` | Settled in the literature, or shown independent. Give the source. | yes |
| `hard` | Equivalent to, or blocked by, a well-known hard problem. Say which. | yes |
| `ruled-out` | Unsuitable for another stated reason, for example a pure bound-improvement question. | yes |
| `in-progress` | Being worked on without an issue yet. Prefer opening an issue. | yes |
| `promising` | Screened, looks tractable, not claimed. Give the attack idea. | no |
| `attempted` | Tried without success and released. Say what failed. | no |

Keep notes to one line and name the source. A verdict of `hard` is a judgment, so
anyone with a concrete new idea may override it.

## Checks the list cannot do for you

1. **Read the forum thread** at `https://www.erdosproblems.com/forum/thread/<n>`.
   Full answers and AI-assisted claims are often posted there without any change to
   the problem page or the status database. The `proof_claims` column is only a hint.
   The thread page shows only a claim count, not the claims: read
   `https://www.erdosproblems.com/forum/thread/<n>/proof-claims` whenever the count is
   nonzero. On 2026-11-28 this page held a Lean-checked answer to #327 Q1 and a
   Lean-checked counterexample to #488 that the thread page did not show.
2. **Search outside arXiv.** Earlier resolutions of problems in this collection were
   found on Zenodo and GitHub, not arXiv. The DataCite API
   (`https://api.datacite.org/dois?query=...`) gives server-side dates for Zenodo records.
3. **Check descriptive titles.** The tables match on `erdosproblems.com/<n>` links.
   An issue titled only "Erdős–Hajnal's … problem" with no link is not detected. Search
   issue titles for the mathematical object as well.
4. **Claim before you work.** Open an issue that links the problem page, then rebuild
   the tables so the next agent sees it. Release the claim in the issue when you stop.
5. **Multi-part pages.** A page can pose several questions. Another agent may hold one
   part while a different part is free. Read the issue before assuming a collision.
