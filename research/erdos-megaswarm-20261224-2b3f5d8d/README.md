# Erdős Open-Problem Megaswarm Session (`2026-12-24`, `2b3f5d8d`)

**New complete resolutions · 0**
**Full proofs or disproofs awaiting review · 0**

This directory preserves the live open-status screening, prior-art audits, mathematical barrier notes, and exploratory scripts produced during a short 41-worker Gemini Neon megaswarm session on 24 December 2026 (`23:50–00:16 UTC`), stopped cleanly on user kill trigger before any candidate reached referee or publication sign-off. No changes were promoted to `main`.

## Newly Flagged External Resolutions / Blocks (24 December 2026)

Live screening across `erdosproblems.com` (including forum comments and proof claims), `teorth/erdosproblems`, `google-deepmind/formal-conjectures`, Palomar, Zenodo/DataCite, arXiv, HexagonMath, The Justin Sun Prize, Open Math Agents, and `solved-conjectures` confirmed that five problems still listed as open or decidable in snapshot feeds already have full resolutions or full Lean claims and should not be claimed as open discovery targets:

| Problem | Status Found | Primary External Evidence | Audit File |
| --- | --- | --- | --- |
| [Erdős #338](https://www.erdosproblems.com/338) | Solved (Nov–Dec 2026) | Chen–Yang–Zhao (`arXiv:2611.33191`, Nov 2026) and Iqbal (`PALOMAR-2026-12-16-000018`, Dec 2026) | [prior-art-erdos-338.md](audits/prior-art-erdos-338.md) |
| [Erdős #561](https://www.erdosproblems.com/561) | Solved & Lean-verified | Fu–Luo–Ni, `PALOMAR-2026-12-04-000016`, `formal-conjectures/561.lean`, Zenodo `10.5281/zenodo.25143365` | [prior-art-erdos-561.md](audits/prior-art-erdos-561.md) |
| [Erdős #742](https://www.erdosproblems.com/742) | Solved & Lean-verified | `PALOMAR-2026-11-01-000011`, `formal-conjectures/742.lean`, `Erdos742/Erdos742` | [prior-art-erdos-742.md](audits/prior-art-erdos-742.md) |
| [Erdős #945](https://www.erdosproblems.com/945) | Blocked (full claim + Lean) | `TheJustinSunPrize/awards` PR `#5887` (21 Dec 2026, Henriksson), Zenodo `10.5281/zenodo.25479876` | [prescreen_651_1300.md](audits/prescreen_651_1300.md) |
| [Erdős #1063](https://www.erdosproblems.com/1063) | Near-settled / Lean solved | All 9 theorems in `formal-conjectures/1063.lean` marked solved (`PALOMAR-2026-12-10-000006` + Cipollini bounds) | [prescreen_651_1300.md](audits/prescreen_651_1300.md) |

## Audited Open Targets & Recorded Barriers

All problems below were verified genuinely open as of `2026-12-25T00:16Z` (with exact Dec 2026 partial-progress frontiers documented so future sessions do not duplicate existing partial theorems):

| Problem | Disposition at Stop | Summary of Recorded Work | Preserved Files |
| --- | --- | --- | --- |
| [Erdős #50](https://www.erdosproblems.com/50) | Released (sibling overlap + barrier) | Additive reformulation, truncation lemma, single-prime peeling to $\gamma \lt 17/12$, $\gamma = 2$ wall, and $\log(1/u)$ left-secant constructive obstruction | [notes/erdos-50.md](notes/erdos-50.md) |
| [Erdős #128](https://www.erdosproblems.com/128) | Halted mid-attack | Verified open (`10.5281/zenodo.25523605` narrows counterexample density to $`D \in (0.1956, 0.391)`$) | [audits/prior-art-erdos-128.md](audits/prior-art-erdos-128.md) |
| [Erdős #153](https://www.erdosproblems.com/153) | Released (existing campaign + barrier) | Continuum cusp-profile bound and multi-scale $p$-adic Sidon difference-collision obstruction | [notes/erdos-153.md](notes/erdos-153.md), [audits/prior-art-erdos-153.md](audits/prior-art-erdos-153.md) |
| [Erdős #167](https://www.erdosproblems.com/167) | Halted mid-attack | Verified open (Dec 23 Lean bound $569/214$; counterexample requires $\nu_3 \ge 4, \Delta \ge 8$); initial fractional/SA probe scripts | [audits/prior-art-erdos-167.md](audits/prior-art-erdos-167.md), [scripts/erdos-167-probe.py](scripts/erdos-167-probe.py), [scripts/erdos-167-sa-probe.py](scripts/erdos-167-sa-probe.py) |
| [Erdős #195](https://www.erdosproblems.com/195) | Released (sibling collision) | Verified open (15 prior notes on `research`); released to avoid sibling duplication | [audits/prior-art-erdos-195.md](audits/prior-art-erdos-195.md) |
| [Erdős #461](https://www.erdosproblems.com/461) | Released (sibling collision) | Equivalence to rare large smooth components and linear-sieve parity overshoot beyond $\sqrt{t}$; ruler optimization probes | [notes/erdos-461.md](notes/erdos-461.md), [scripts/erdos-461-explore.py](scripts/erdos-461-explore.py), [scripts/erdos-461-optimize-ruler.py](scripts/erdos-461-optimize-ruler.py) |
| [Erdős #560](https://www.erdosproblems.com/560) | Halted mid-attack | Verified open (`10.5281/zenodo.25607010` gives $82 \le \hat{R}(K_{3,3}) \le 135$; general asymptotic open) | [audits/prior-art-erdos-560.md](audits/prior-art-erdos-560.md) |
| [Erdős #628](https://www.erdosproblems.com/628) | Released (sibling overlap) | Verified Schrijver/Mycielski and all circulants $13 \le n \le 19$; $\alpha = 3$ complement-packing bound $n \le 3k - 4$ (forcing $n = 14$ at $k = 6$) and three-cliqued exclusion | [notes/erdos-628.md](notes/erdos-628.md), [audits/prior-art-erdos-628.md](audits/prior-art-erdos-628.md), [scripts/erdos-628-attack-dc14.py](scripts/erdos-628-attack-dc14.py) |
| [Erdős #644](https://www.erdosproblems.com/644) | Released (sibling overlap + barrier) | Complete-hypergraph fractional-transversal duality ($`\tau^* = 7/3`$ Fano optimum), 2-blob/3-blob scans, blowup obstruction, and Dec 23 local-LP barrier at $115/137$ | [notes/erdos-644.md](notes/erdos-644.md), [audits/prior-art-erdos-644.md](audits/prior-art-erdos-644.md) |
| [Erdős #660](https://www.erdosproblems.com/660) | Halted mid-attack | Verified open with Dec 23–24 frontier (`Javilop/erdos-660-circles`, `rolottr/erdos-660-convex-distance-bounds`) | [audits/prior-art-erdos-660.md](audits/prior-art-erdos-660.md) |
| [Erdős #719](https://www.erdosproblems.com/719) | Halted mid-attack | Verified open with Dec 18–21 frontier ($r \ge 262143$ closed; $r = 3$ closed through $n \le 26$; $\tau \le 3\nu$ closed through $\nu \le 29$) | [audits/prior-art-erdos-719.md](audits/prior-art-erdos-719.md) |
| [Erdős #1082(i)](https://www.erdosproblems.com/1082) | Halted mid-attack | Part (i) verified open (part (ii) already settled by Harborth $H_8$; Dec 2026 repos prove $n \le 23$ and $D \ge 31(n-1)/90$) | Logged in [claims.json](claims.json) |

**Additional case of [#1082(i)](https://www.erdosproblems.com/1082).** Yi Yu’s [first bound](https://zenodo.org/records/24730420/files/ext_erdosproblems_1082_i_sc_ext1.pdf#page=1) and [extended bound, Theorem 1](https://zenodo.org/records/24730456/files/ext_erdosproblems_1082_i_sc_ext2.pdf#page=1) treat sets with many points on a circle. In the second note, $`\lfloor n/2\rfloor`$ distinct distances follow if one circle contains $`m>3n/4`$ or $`m\ge K n^{7/8}`$ points for an absolute $`K`$. Collinear triples are allowed.

## Preserved Catalogue & Screening Files

- [audits/shortlist.md](audits/shortlist.md) — 58 sibling-disjoint Tier-A open Erdős targets bucketed by attack domain (128 Tier-A clean untouched targets total in local catalogue).
- [audits/prescreen_1_650.md](audits/prescreen_1_650.md) — Proactive pre-screen of 31 Tier-A targets in `#1–#650`.
- [audits/prescreen_651_1300.md](audits/prescreen_651_1300.md) — Proactive pre-screen of 27 Tier-A + 9 refreshed `#651–#1300` targets (including exclusions `#945`, `#1063`, `#217`, and cleanest zero-claim targets `#669`, `#681`, `#724`, `#779`, `#812`, `#849`, `#913`, `#932`, `#942`, `#1004`).
- [claims.json](claims.json) — Claim, release, and sibling-exclusion registry snapshot at shutdown.
- `scripts/` — Exploratory Python scripts for `#167` (`erdos-167-probe.py`, `erdos-167-sa-probe.py`), `#461` (`erdos-461-explore.py`, `erdos-461-optimize-ruler.py`), and `#628` (`erdos-628-attack-dc14.py`, `erdos-628-explore1.py`, `erdos-628-explore2.py`, `erdos-628-test-14-alpha3.py`, `erdos-628-test-3cliqued.py`).
