# Prior-Art and Openness Audit: Erdős #50

- **Date:** 2026-12-25 UTC (`prior-art-4`)
- **Primary URL:** https://www.erdosproblems.com/50 (`[Er95, p.171]`, `[Sch38]`, USD 250 prize)
- **Verdict:** Open across all checked venues in `docs/prior-art-venues.md`.

## Exact statement

Let $`f(c) = d(\{n \in \mathbb{N} : \varphi(n) \lt cn\})`$ for $c \in [0,1]$ be Schoenberg's continuous, strictly increasing, purely singular distribution function (`<` and `≤` coincide because exact fibers have density $0$). Problem #50 asks whether there is no $x \in [0,1]$ at which the finite derivative $f'(x)$ (within $[0,1]$) exists and is positive.

## Checked venues (0 full resolutions or full claims)

- `erdosproblems.com/50` (0 comments, 0 proof claims), `erdosledger.com/api/problems/50` (`open`, 0 full claims), `teorth/erdosproblems` `problems.yaml` (`open`), `google-deepmind/formal-conjectures` `50.lean` (`research open`; PR #8399 linked only `erdos_50_singular`).
- `1337isnot1337/solved-conjectures` (`main`, `research`, issues, PRs: 0 hits); peer workspace `neon-erdos-2412` (0 hits).
- DataCite (Zenodo, figshare, arXiv `10.48550`), Palomar, HexagonMath, `ulam.ai` (404), `lefttosolve2/open-math-agents` (5 partial `R*.H*` sub-lemmas only), `the-omega-institute/trureturing`, `PrincipiaMathOrg/math-solutions`, `ai-math-results`, `TheJustinSunPrize/awards`, `prove2me/formalpedia`, `openai/math`, `erdosproblemaday.com`, `mathdiscoveries`, MathOverflow.

## Known partial work (do not duplicate)

1. Erdős (1939/1995) and `PALOMAR-2026-12-11-000061` (`ChironTheCentaur/rh-lab-erdos50`): $f$ is continuous and purely singular ($f'(x) = 0$ Lebesgue-a.e.). Does not claim #50.
2. Tenenbaum–Toulmonde (2006): $`1 - f(1-h) = e^{-\gamma}/\log(1/h) - \pi^2 e^{-\gamma}/(12\log^3(1/h)) + O(\log^{-4}(1/h))`$, so $`f'(1^-) = +\infty`$.
3. `yagiz-eymen/erdos50-lean4-proof` (2026-12-04): proves $f'(0)=0$, $D^- f(\varphi(m)/m) = +\infty$ for every totient ratio, comeager non-differentiability, nowhere local Lipschitzness, and badly right-approximable reduction.
4. Fabio Italiano (`10.5281/zenodo.25532435`, 2026-12-22): local lower bound $f(x+h)-f(x) \gg h/(\log(1/h))^5$ on compact ranges and zero Hausdorff gauge measure for $`\{x : f'(x) \in (0,\infty)\}`$; does not exclude an individual point.
5. `davidbp87-droid/erdos-50-census-1e9` (2026-12-24): exact counts of $\varphi(n)/n$ up to $10^9$.
