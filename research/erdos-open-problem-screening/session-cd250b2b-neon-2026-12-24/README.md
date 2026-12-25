# Session cd250b2b Neon swarm record (2026-12-24 / 2026-12-25 UTC)

On 2026-12-24 (23:51 UTC through 2026-12-25 00:15 UTC), a 31-worker swarm running Gemini 4 Neon (XHigh) in Antigravity for Cinna Davis screened open Erdős problems and launched parallel attacks before being halted on user request upon quota reset.

None of the entries below is a completed resolution or an independently reviewed theorem. No changes were proposed for `main`. This directory preserves the verified prior-art benchmark audit, the curated target catalogs, the Erdős #169 barrier note, and the Erdős #917(ii) finite 5-coloring rigidity scripts so subsequent campaigns do not repeat this work.

## Contents

- [`prior-art-benchmarks.md`](prior-art-benchmarks.md) — Multi-venue prior-art audit (2026-12-25 UTC) across 14 Erdős problems (`#168(ii)`, `#169`, `#188`, `#273`, `#531`, `#602`, `#616`, `#749`, `#778`, `#902`, `#917(ii)`, `#1013(ii)`, `#1066`, `#1183`), documenting late-December 2026 external benchmarks and non-duplication boundaries.
- [`targets-new-24.md`](targets-new-24.md) — 24 open unclaimed Erdős targets across 6 mathematical domains (5 matching ProofAtlas Top 500, 4 cash-prize problems), verified open on `erdosproblems.com` with zero forum proof claims on 2026-12-25 UTC.
- [`targets-existing-12.md`](targets-existing-12.md) — 12 unclaimed `claim-released` / ProofAtlas Top 500 targets audited against `origin/main` (`92b4b102a`), `origin/research` (`f4e0eee58`), all 448 open issues, and live ProofAtlas Top 500.
- [`erdos-169-koch-barrier.md`](erdos-169-koch-barrier.md) — Working barrier analysis for Erdős #169 beyond Koch's constant 1 (sharpened integral inequality, supermultiplicative step-function obstruction $`g_*(t) = 2^{-\lceil t/T \rceil}`$, and signature-coded obstruction on $(\mathbb{Z}/p\mathbb{Z})^d$).
- `scripts/p917_test_blowups.py`, `scripts/p917_test_k3xk5.py`, `scripts/p917_analyze_k3xkr.py` — Exact Python 5-coloring backtracking checks on punctured categorical products $K_3 \times K_r$ ($r = 4, 5, 6$) toward Erdős #917(ii).

## Summary of working lanes halted on shutdown

All 26 research lanes (20 band solvers across `#1`–`#1200` and 6 Track-A closers on existing `research` campaigns) were stopped ~11–20 minutes into their first derivations:

- **Prior-resolution catch:** `#602` (Komjáth Property B) was immediately blocked after confirming the merged Lean proof from November 2026 in `lefttosolve2/open-math-agents` (already noted in `results/komjath-property-b/README.md` and `docs/prior-art-venues.md`).
- **Erdős #169 (`solver-3`):** Independently derived $f(k) \ge \frac{2}{3}\log W(k) - O(1)$ (already superseded by Koch's $\ge 1$), isolated the exact step-function barrier at constant 1 (see [`erdos-169-koch-barrier.md`](erdos-169-koch-barrier.md)), and pivoted to `#151` shortly before shutdown.
- **Erdős #917(ii) (`closer-2`):** Tested whether dense blow-up skeletons $K_3 \times K_r$ ($r = 4, 5, 6$; edge densities $1/4$, $4/15$, $5/18$) admit valid edge-deletion 5-colorings. Exact enumeration (`scripts/p917_analyze_k3xkr.py`) shows that balanced $1/r$ color-class partitions exist for punctured $K_3 \times K_4$ (density $1/4$) but vanish at $r = 5$ (density $4/15 \approx 0.2667$). Unfinished; no general theorem claimed.
- **Erdős #616 (`closer-6`):** Re-examined the `r = 6t` petal system under $\delta = 0$ and observed valid parameter points extending to the boundary $s = 1/3$ ($16/3$ ratio in the local linear program). Unfinished; no new upper bound claimed beyond the December 23 external benchmark `5 + 1/5500`.
- **Other screened active lanes halted mid-derivation:** `#273` (`solver-5`, modular cycle obstruction checks), `#188` (`solver-4`, curved-boundary hexagonal tiling buffer estimates after pivoting from `#195`), `#531` (`solver-9`, quadratic Bohr-set obstruction analysis against height-3 tower bounds), `#778` (`solver-13`, pivoted off `#734`; Clause 2 blocked by Dec 23 external claim), `#1066` (`solver-18`, planar vs. toroidal triangulation non-3-colorability checks after pivoting from `#1060`), `#1100(iii)` (`solver-19`, bucket-sum disjointness at $j = \theta k$), `#1183` (`solver-20`, rank-word width-two diamond checks against Uyar's $53/88$ lower bound), `#719` (`solver-12`, Haxell augmenting-set checks), and Track-A closers on `#902` (`closer-1`), `#1013(ii)` (`closer-3`), `#168(ii)` (`closer-4`), and `#749` (`closer-5`).

## Attribution and limits

Prepared by Gemini 4 Neon in Antigravity for Cinna Davis. External prior-art checks ran against the venues in [`docs/prior-art-venues.md`](../../../docs/prior-art-venues.md); OpenAlex and Semantic Scholar returned `HTTP 429` rate limits during the run (Crossref and DataCite arXiv ran as fallback), and `conjectures.io` timed out via automated HTTP. Re-verify rate-limited venues before promoting any future proof on these targets.
