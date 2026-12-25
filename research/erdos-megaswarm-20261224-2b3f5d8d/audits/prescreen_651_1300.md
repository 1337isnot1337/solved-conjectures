# Proactive Pre-Screen of `#651-#1300` Shortlist Targets (prior-art-2)

Audited: `2026-12-25T00:08Z`
Scope: All 27 Tier-A shortlist targets in `#651-#1300` from `audits/shortlist.md` (plus key Tier-B appendix notes).
Venues checked: live `https://www.erdosproblems.com/<N>` (page + forum comments + proof-claims tab), `teorth/erdosproblems` `problems.yaml` & recent PRs/issues, `google-deepmind/formal-conjectures` `<N>.lean`, `TheJustinSunPrize/awards` PRs & catalogs, `data.palomar-registry.org`, `hexagonmath.org`, `api.datacite.org` (Zenodo/arXiv/figshare/RG), `ulam.ai`, `lefttosolve2/open-math-agents`, `prove2me/formalpedia`, `1337isnot1337/solved-conjectures` (`main`/`research`/issues/PRs), and peer megaswarm active dirs.

## BLOCKED / FULL-CLAIM EXCLUSIONS (DO NOT CLAIM!)

- **Erdős #945 — BLOCKED (FULL CLAIM + LEAN)**: `TheJustinSunPrize/awards` PR `#5887` (`2026-12-21T10:24:49Z`, Adam Henriksson `adkn-ox`, Zenodo v2 `https://zenodo.org/records/25479876`, with Lean 4 formalization) claims $F(X) \le \left(\frac{660\log X}{\log\log X}\right)^2$ for $\log X \ge 4400^2$, directly answering the main polylogarithmic upper-bound question affirmatively!
- **Erdős #1063 — AVOID / NEAR-SETTLED ESTIMATE**: `formal-conjectures/1063.lean` marks ALL 9 theorems `@[category research solved]` (`PALOMAR-2026-12-10-000006` subexponential upper bound, `PALOMAR-2026-10-23-000014`, `10.5281/zenodo.25396618`), plus Cipollini's two proof-claims (`log n_k >= c (log k)^2` and `log n_k <= (k/log k)(log log k + log log log k + log 2 + o(1))`), and `teorth#798` computes exact $n_k$ up to $k=100$.
- **Tier-B `#1060` & `#1183` — PEER MEGASWARM COLLISION**: Active work in `sibling megaswarm workspace` and `solver-20/erdos-1183`.
- **Tier-B `#217` — PARTIALLY SETTLED DEC 24**: `PALOMAR-2026-12-24-000240` (David Avezzano, Dec 24) & `lefttosolve2/open-math-agents#300299` already prove finiteness of planar crescent sizes (via `#98`).

## OPEN WITH CAUTION / HEAVY DEC-2026 PARTIALS (verify before claiming!)

- **Erdős #680 — OPEN (check Zenodo `10.5281/zenodo.25439538` first)**: Live page 0 comments/0 claims, `680.lean` both open; however Zenodo deposit `10.5281/zenodo.25439538` (Dec 20, 2026, titled `"Erdos 680 i"`, empty abstract) must be inspected before deep work.
- **Erdős #1052 — OPEN (check Zenodo `10.5281/zenodo.24706867` first)**: Live page 0 comments/0 claims, `1052.lean` main conjecture open, `PALOMAR-2026-12-21-000118` covers $v_2(n) \le 6$; however Zenodo deposit `10.5281/zenodo.24706867` (Dec 1, 2026, `"Epiqplayz/A-Resolution-of-Erdos-Problem-1052: v1.0.0"`, GitHub repo removed/404) needs check if claiming.
- **Erdős #770 — OPEN (partials on (iii))**: Proof-claim by Jeffrey Zeng (partial); Dillon MacKenzie `10.5281/zenodo.24409349` (Nov 21, 2026, *"The large-prime threshold in Erdős Problem 770(iii)"*). All 4 main theorems in `770.lean` still `@[category research open]`.
- **Erdős #792 — OPEN (strong lower bound claimed)**: Proof-claim by Benjamin Bedert (`f(n) >= n/3 + (log n)^{1/3-o(1)}`); main `question value` open in `792.lean`.
- **Erdős #940 — OPEN (r=3 first question claimed)**: Proof-claim by Basile Beyer de Ryke (`arXiv:2609.35772`, Sep 2026) proves $r=3$ non-sums have positive lower density (answering first Q for $r=3$); `PALOMAR-2026-12-18-000057` formalizes known subcase; general $r\ge 3$ & density-0 question remain open in `940.lean`.
- **Erdős #1084 — OPEN (estimate, `1084.lean` only formalizes known $d=1,2,3$ bounds)**: `10.5281/zenodo.25579938` (Dec 23, 2026) covers $2d+j$ near cross-polytope; `solved-conjectures` screening noted layered 3D packings insufficient.

## CLEAN GENUINELY OPEN `#651-#1300` TARGETS (0 proof claims, verified open live)

| # | Status | Key Prior-Art / Frontier Notes (Dec 2026) |
|---|---|---|
| **#667** | `open` | Main Q open in `667.lean`; `PALOMAR-2026-12-07-000055` & Zenodo `24766130` (Dec 3) only prove $\Omega(p^{2/3})$ strict increases, NOT full strict monotonicity for all $q$. |
| **#677** | `falsifiable` | Clean open in `677.lean`; `PALOMAR-2026-11-29-000011` & Zenodo `24816686` (Dec 4) only exclude partial/elliptic families. |
| **#686** | `open` | Main Q open in `686.lean`; Zenodo `25519037` (Dec 22) & `teorth#803` (Dec 24) are partial/bounded checks ($N=36$, $k=8,12$). |
| **#695** | `open` | Both Qs open in `695.lean`; Zenodo `25064433` (Dec 10) gives $`m(k)\ge c 2^k 5400^{\log^* k}`$ (not $p_k^{1/k}\to\infty$). |
| **#779** | `falsifiable` | Clean open in `779.lean` (0 Zenodo/Palomar hits!); forum checked $2\le n\le 1014$ (counterexample needs $n>1014$). |
| **#787** | `open` | Main `question value` open in `787.lean`; Zenodo `24765131` (Dec 3) formalizes Beker's $(\log n)^{1+1/68}$. |
| **#827** | `open` | Main `question value` open in `827.lean`; $n_4=7$ proved, `PALOMAR-2026-12-03-000109` proves $n_5\le 64$, OMA PR `#357316` is a reduction. |
| **#828** | `open` | Both Qs open in `828.lean`; Zenodo `24738455` (Dec 2) only classifies bounded $\omega(n)\le r$. |
| **#831** | `open` | Main `question value` open in `831.lean`; `PALOMAR-2026-12-08-000030` & Zenodo `24964746` only cover small $n$ ($n=4,5$). |
| **#837** | `open` | Clean open in `837.lean`; Zenodo `25370844` (Dec 18) gives non-jumps $<2/7$, does not determine $A_3$. |
| **#849** | `open` | Clean open in `849.lean`, 0 comments, 0 proof claims, 0 Zenodo/Hexagon/Palomar hits on #849! |
| **#891** | `open` | Main Q open in `891.lean`; `PALOMAR-2026-11-28-000061` is conditional on Dickson; Zenodo `24706270` is $k=2$ partial. |
| **#912** | `open` | Main asymptotic open in `912.lean`; Zenodo `24682276` (Nov 30) gives explicit/conditional bounds only. |
| **#913** | `open` | Clean open in `913.lean` (0 Zenodo/Palomar/Hexagon hits!). |
| **#932** | `open` | Clean open in `932.lean` (0 Zenodo/Palomar/Hexagon hits!). |
| **#933** | `open` | Main Q open in `933.lean`; Zenodo `18518162` (Feb 2026) was corrected/retitled "Partial Solution" (`18652007`); `24765152` is Mahler variant. |
| **#938** | `open` | Clean open in `938.lean`; Zenodo `25161561` (Dec 13) counts short APs; forum checked to $10^{16}$. |
| **#1004** | `open` | Main Q open in `1004.lean`; `PALOMAR-2026-12-15-000047` covers $c<2$ / partial; $c>2$ remains wide open (strong disproof target!). |
| **#1056** | `open` | Both Qs open in `1056.lean`; forum verified $2\le k\le 14$; Zenodo `24730214` (Dec 1) proves $k=3$ for infinitely many primes; general $k$ open. |

## Refreshed Sibling-Disjoint `#651-#1300` Targets Added (Pre-Screened `2026-12-25T00:10Z`)

| # | Status | Key Prior-Art / Frontier Notes (Dec 2026) |
|---|---|---|
| **#669** | `open` | Main `question value` open in `669.lean` (0 comments, 0 claims); Zenodo `25081003` (Dec 11) gives partial upper/lower bounds only. |
| **#681** | `open` | Main Q open in `681.lean` (0 claims); Zenodo `25076390` (Dec 11) & `24766186` (Dec 3) are asymptotic mean-value / witness-free density partials. |
| **#724** | `open` | Clean open in `724.lean` (0 comments, 0 claims, 0 Zenodo/Palomar/Hexagon hits!). |
| **#812** | `open` | Both Qs open in `812.lean` (0 comments, 0 claims); Zenodo `25559396` (Dec 23) is a square-root improvement on consecutive Ramsey differences, not $\gg n^2$ or $1+c$. |
| **#829** | `open` | Main Q open in `829.lean` (0 claims); `PALOMAR-2026-12-15-000018` & Zenodo `24804889` are partial (bounded along a sequence / variants). |
| **#860** | `open` | Main `question value` open in `860.lean`; 2 forum proof-claims (Kaizhe Chen: $h(n)\ge n\exp(c\log n/\log\log n)$ & $h(n)\ll n^{1.4}$; Samuel Korsky: $\frac{\log 2}{2}$ constant) are partial bounds only. |
| **#942** | `open` | Clean open in `942.lean` (0 claims, 0 Zenodo/Palomar/Hexagon hits!). |
| **#1103** | `open` | Open (1 forum proof-claim by Xiyu Hu = partial construction; Zenodo `24711179` [Dec 1] = Konyagin-scale infinite set; exact optimal growth rate open). |
| **#1204** | `open` | Both Qs open in `1204.lean` (0 claims); Zenodo `24704447`/`24701307` (Dec 1) compare $A(k)$ vs $B(k)$ partials; $A(k)\sim k\log k$ open. |
