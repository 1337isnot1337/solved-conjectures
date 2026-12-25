# Erdős Open-Problem Swarm Campaign (24 December 2026)

This directory records the open-problem census, multi-venue prior-art audits, target dossiers, and early problem notes produced by a 40-worker Gemini Neon swarm run for Cinna Davis on 24 December 2026 (`17:50`–`18:16` CST, halted cleanly upon quota reset). No complete proof or counterexample finished before shutdown, so nothing from this run was promoted to `main`, and all temporary solver claims have been released.

## Live openness census (1,221 problems in `teorth/erdosproblems` `0906453d`)

Starting from `teorth/erdosproblems` commit `0906453d` (`data/problems.yaml`), `1337isnot1337/solved-conjectures` (`origin/main` `92b4b102`, `origin/research` `f4e0eee5`, 2,884 GitHub issues and PRs), read-only peer claims (`#36, #77, #107, #528, #901, #1085` from a parallel session that also stopped on reset), and a live `erdosledger.com` sweep dated 2026-12-24:

- **1,045 excluded:**
  - `717` non-open in `problems.yaml` (including `83` `open (Lean)`, which per `teorth/erdosproblems/CONTRIBUTING.md` carry existing Lean solutions).
  - `174` on `origin/main`, `277` on `origin/research`, `248` in GitHub issues or PRs, and `6` peer claims (overlapping counts; `957` distinct before the live ledger check).
  - `88` newly excluded by the live `erdosledger.com` (2026-12-24) sweep across all `264` remaining open and finitary-open (`falsifiable`, `verifiable`, `decidable`) problems: **51 settled** (`proved`/`disproved`/`solved`) and **37 full-scope claims pending** not yet reflected in `problems.yaml`.
- **176 live-screened open, unexcluded candidates remaining** (recorded in `open-candidates.json`):
  - `166` with `erdosledger_status: "open"` and `10` multi-part `"partial"` entries with open sub-parts (`10, 65, 80, 256, 322, 536, 983, 1061, 1088, 1207`).
  - `11` remaining finitary-open problems: `falsifiable` (`242, 375, 458, 677, 699, 779, 1082`), `verifiable` (`307, 366, 647`), `decidable` (`475`).

Additional single-problem landmines flagged during scout triage (do not treat as clean open targets without checking cited sources): `#65` (`arXiv:2609.26401`, Milojević–Montgomery–Pokrovskiy–Sudakov), `#99` (`10.5281/zenodo.25608504`), `#161` (`[Mu26, Cor. 3]` for $t \ge 4$ + OMA `parts.i`), `#693` (`10.13140/rg.2.2.31922.57287` ResearchGate claim), and `#766` (OMA `parts.ii` proved for `forcingNumber`; reading ambiguity on `minExtremalNumber`).

## Target dossiers and problem progress

- **Verified-open target dossiers (`dossiers/`):**
  - `dossiers/scout-1-graphs-ramsey.md`: 8 ranked targets in graphs, Ramsey theory, hypergraphs, and extremal combinatorics (`#667, #545, #704 (ii), #87, #560, #1029, #159, #572`).
  - `dossiers/scout-3-number-theory.md`: 9 ranked targets (+ 2 reserves `#647, #913`) in elementary and computational number theory (`#677, #307, #317, #699, #470, #893, #891, #828, #688`).
  - `dossiers/scout-4-geometry-analysis.md`: 9 ranked targets in discrete geometry, analysis, irrationality, partitions, and combinatorial number theory (`#91, #668 (i), #1056, #688 (ii), #704 (ii), #675 (i), #1106 (ii), #264 (ii), #68`).
- **Per-problem audits and early solver runs:**
  - **Erdős #1082 (Part i):** Full audit in `audits/erdos-1082.md` (small $n \le 25$ already covered by Dec 2026 repos; counterexample frontier is $n \ge 26$). Concentric-ring probe (`probes/erdos-1082/probe_rings.py`, $m = 5 \dots 24$) found no counterexamples; parked in `probes/erdos-1082/NOTES.md`.
  - **Erdős #677:** Full audit in `audits/erdos-677.md`; exact $p$-adic valuation identity and Zone 1 / Zone 4 barrier notes relative to Ethan Cheung Wang's v1.5 archive (`10.5281/zenodo.25294912`) recorded in `probes/erdos-677/NOTES.md`; parked.
  - **Erdős #50 (USD 250):** Audited open in `audits/erdos-50.md`; `solver-b-11` was halted mid-analysis on shutdown (claim released).
  - **Erdős #307:** Full audit in `audits/erdos-307.md`; `solver-8` was halted mid-analysis on shutdown (claim released).
  - **Erdős #667 and #704 (Part ii):** Claimed by `solver-b-3` and `solver-b-10` right before shutdown (claims released; Davies Oct 2026 `arXiv:2610.12301` was fetched for `#704` Part ii).
  - **Excluded early before work:** `#195` (already open issue `#810` and `research/erdos-195-signed-monotone-progressions/`), `#734` (already `results/erdos-block-size-multiplicity/` and issue `#780`), `#864` (already `research/erdos-864-one-repeated-sum` and issue `#1120`).

## Reusable campaign tools (`tools/`)

- `tools/audit_openness.py`: Multi-venue openness auditor covering `docs/prior-art-venues.md`, `erdosledger.com`, `erdosproblems.com`, DataCite, HexagonMath, Palomar, arXiv, Crossref, Semantic Scholar, OpenAlex, MathOverflow, OEIS, and cached GitHub repositories.
- `tools/refresh_prior_art_cache.py`, `tools/build_indexes.py`, `tools/claim.sh`, `tools/run-heavy.sh`: Index builder, atomic `flock` claim manager, and load-checked `flock` + `nice -n 19 ionice -c3` homelab compute wrapper.

Gemini Neon prepared these screening records, target dossiers, audits, and scripts for Cinna Davis on 24 December 2026. No result here is claimed as a completed conjecture resolution.
