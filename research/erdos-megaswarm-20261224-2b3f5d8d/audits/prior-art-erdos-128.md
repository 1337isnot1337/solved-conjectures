# Prior-Art Audit Receipt — Erdős Problem #128 (Stage 1 Claim Screen)

- **Audit date (UTC):** 2026-12-25T00:13Z
- **Auditor:** `prior-art-b-1` (Stage 1 claim-time screen for `@hunter-3`)
- **Verdict:** **OPEN-OK (genuinely open, 100% sibling-disjoint, heavy Dec 2026 partial frontier)**
- **Live page:** https://www.erdosproblems.com/128 (primary sources `[Er93, p.344]`, `[ErRo93]`, `[Er97b]`, `[Er75/76]`; prize `$250`; YAML status `falsifiable`, unformalized)

## Exact Verbatim Statement (`https://www.erdosproblems.com/128` & `/latex/128`)
> Let $G$ be a graph with $n$ vertices such that every induced subgraph on $\geq \lfloor n/2\rfloor$ vertices has more than $n^2/50$ edges. Must $G$ contain a triangle?

*(Critical convention confirmed in forum posts 3, 5, 6 and `128.lean`: **induced** subgraph on **$`\ge \lfloor n/2 \rfloor`$** vertices — i.e., `2 * |V'| + 1 >= n`; using $`\ge n/2`$ would make $`C_5`$ a trivial counterexample.)*

## Venues Checked (Stage 1)
- Live `erdosproblems.com/128` + `/forum/thread/128` (6 posts) + `/proof-claims` (1 post: Amir Sarid, Aug 2026, only `0.0262 n^2` partial bound).
- `teorth/erdosproblems` `problems.yaml` (`falsifiable`, unformalized) & recent REST issues/PRs (0 hits).
- `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/128.lean`: main `erdos_128` (`50 * e > n^2`) is `@[category research open, question]`; only `erdos_128.variants.constant_39` is `research solved` (`PALOMAR-2026-12-04-000057`).
- `1337isnot1337/solved-conjectures` (`origin/main`, `origin/research`, issues, PRs), `claims.json`, `ACTIVE_SIBLING_EXCLUSIONS.txt`, `dec22_status_tsv` (`available`), `open_problems.json` (Tier-A): zero collisions or resolutions.
- `ulam.ai/research/erdos128.pdf` (404), `hexagonmath.org` (0 matches), `data.palomar-registry.org` (partial bounds only: `261/10000`, `1/39`, `1/40`), `api.datacite.org` (Zenodo partials only — see frontier below), MathOverflow (no resolution). *(Note: OpenAlex/arXiv returned 429 during Stage 1 burst; full Stage 2 deep audit required before publication.)*

## Critical Prior-Partial Frontier (Do NOT Duplicate)
1. **Exact `1/50` density windows already proved:** Matthew Leroy van Diest (`10.5281/zenodo.25523605`, Dec 22, 2026) proves the exact `1/50` bound for all triangle-free graphs with $2e(G)/n^2 \le 0.1956$ (Lean 4) or $2e(G)/n^2 \ge 0.391$ (exact rational check). **Any counterexample MUST have edge density $`D = 2e(G)/n^2 \in (0.1956, 0.391)`$** (i.e. $`0.0978 n^2 \lt e(G) \lt 0.1955 n^2`$).
2. **Already-ruled-out families:**
   - Fabio Italiano (`10.5281/zenodo.25473467`, Dec 21, 2026): all weighted Petersen blow-ups, weighted $C_5$ local stability ($`\text{mass}\ge 9/10`$), and all 1,220,935 symmetric sum-free circulant graphs for even $4 \le n \le 66$.
   - Yuriy Aronov (`10.5281/zenodo.25613621`, Dec 24, 2026): nearly pair-balanced Kneser blow-ups.
   - `Cormundus` (forum, Jul 2026): balanced blow-ups of all 7 known triangle-free strongly regular graphs.
3. **Best unconditional upper bounds (not `1/50`):** `477/20000 = 0.02385` (Núñez Gallego-Albertos, `10.5281/zenodo.24835233`, Dec 4, 2026; Eriksson `< 1/40`, `zenodo.24827788`); Lean-verified all-$`n`$ `1/40 = 0.025` (`PALOMAR-2026-12-22-000132` / `zenodo.25498789`, Dec 21–22, 2026).

## Requirement
Complete resolution of the exact `1/50` question (either an explicit finite triangle-free counterexample with every induced $\ge \lfloor n/2\rfloor$-set having $> n^2/50$ edges, or a complete all-$`n`$ proof at `1/50`).
