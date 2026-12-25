# Open Erdős Problem Target Catalog (Neon Megaswarm)

Generated: `2026-12-25T00:03:00Z` by `scout-erdos`  
Target repository: `https://github.com/1337isnot1337/solved-conjectures/`

## Verification & Zero-Collision Audit Summary

All **24 targets** (4 per domain across 6 mathematical domains) were verified against:

1. **Fresh Erdős Problems database**: `https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml` plus live HTML and forum-thread inspection at `https://www.erdosproblems.com/<id>` and `https://www.erdosproblems.com/forum/thread/<id>` on `2026-12-25 UTC`. Every target has `status: open`, `formal_status: unformalized`, and `0` forum proof claims.
2. **ProofAtlas Top 500** (`https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json`, edition `2026-12-23`, published `2026-12-24T08:33:43Z`): **5 targets** directly match ProofAtlas Top 500 entries (**#714** → PA #176, **#572** → PA #247, **#1157** → PA #262 core, **#500** → PA #276, **#5** → PA #387). Four targets also carry Erdős cash prizes (**#500** $500, **#159** $100, **#241** $100, **#470** $10).
3. **Zero collisions with `1337isnot1337/solved-conjectures`**: Verified absent from `main` (`README.md`, `CONTENTS.md`, `HISTORY.md`, `results/`), `research` (`research/`, `results/`, `research/erdos-open-problem-screening/2026-12-24.md`, `resolutions-2026-12-24.md` active teams 1–15), all 451 open issues (`open.tsv`), and all 3 open PRs (`#1235`, `#1236`, `#1237`).
4. **Zero collisions with local active/prior campaigns & swarm peers**: Verified `available` in local workspace audit, zero overlap with local workspace audit (covering concurrent local campaigns and Track-A closers), zero overlap with local workspace audit, excluded all 35 IDs in local workspace audit, and excluded all Wave-1 solver claims (`#84, #169, #195, #273, #461, #531, #600, #602, #734, #1060, #1183`).

---

## Compact Summary Table

| # | Erdős ID | URL | Domain | ProofAtlas Rank | Prize | 1-Line Target Summary |
|---:|---:|---|---|---:|---:|---|
| 1 | 170 | https://www.erdosproblems.com/170 | Additive Number Theory | — | — | Sparse ruler limit $\lim_{N\to\infty} F(N)/N^{1/2}$ for $`\{0,\dots,N\} \subset A-A`$ |
| 2 | 33 | https://www.erdosproblems.com/33 | Additive Number Theory | — | — | Additive complements of squares: smallest $\limsup \lvert A\cap [1,N]\rvert/N^{1/2}$ |
| 3 | 241 | https://www.erdosproblems.com/241 | Additive Number Theory | — | $100 | Bose–Chowla $B_3$ Sidon sets: is maximum size $f(N) \sim N^{1/3}$? |
| 4 | 787 | https://www.erdosproblems.com/787 | Additive Number Theory | — | — | Erdős–Moser sum-free subset size $`g(n)`$ in arbitrary $`n`$-element sets |
| 5 | 5 | https://www.erdosproblems.com/5 | Multiplicative / Prime Number Theory | #387 | — | Is every $C \ge 0$ a limit point of normalized prime gaps $`(p_{n+1}-p_n)/\log n`$? |
| 6 | 282 | https://www.erdosproblems.com/282 | Multiplicative / Prime Number Theory | — | — | Stein's odd greedy Egyptian fraction algorithm: always terminates for odd denominators? |
| 7 | 377 | https://www.erdosproblems.com/377 | Multiplicative / Prime Number Theory | — | — | Is $`\sum_{p \le n,\, p \nmid \binom{2n}{n}} 1/p \le C`$ uniformly bounded for all $n$? |
| 8 | 470 | https://www.erdosproblems.com/470 | Multiplicative / Prime Number Theory | — | $10 | Benkoski–Erdős weird numbers: any odd weirds? Infinitely many primitive weirds? |
| 9 | 500 | https://www.erdosproblems.com/500 | Extremal / Turán / Structural Graph Theory | #276 | $500 | Turán's hypergraph conjecture: determine $\mathrm{ex}_3(n, K_4^{(3)})$ |
| 10 | 572 | https://www.erdosproblems.com/572 | Extremal / Turán / Structural Graph Theory | #247 | — | Even-cycle Turán lower bound $\mathrm{ex}(n; C_{2k}) \gg n^{1+1/k}$ for $k \ge 3$ |
| 11 | 576 | https://www.erdosproblems.com/576 | Extremal / Turán / Structural Graph Theory | — | — | Determine hypercube Turán number $`\mathrm{ex}(n; Q_k)`$ (open starting at $`Q_3`$) |
| 12 | 714 | https://www.erdosproblems.com/714 | Extremal / Turán / Structural Graph Theory | #176 | — | Zarankiewicz lower bound $\mathrm{ex}(n; K_{r,r}) \gg n^{2-1/r}$ (open for $`r \ge 4`$) |
| 13 | 159 | https://www.erdosproblems.com/159 | Ramsey / Graph Coloring / Hypergraphs | — | $100 | Off-diagonal Ramsey bound: $\exists c > 0$ with $`R(C_4, K_n) \ll n^{2-c}`$? |
| 14 | 560 | https://www.erdosproblems.com/560 | Ramsey / Graph Coloring / Hypergraphs | — | — | Determine size Ramsey number $`\hat{R}(K_{n,n})`$ (gap: $n^2 2^n$ vs $`n^3 2^n`$) |
| 15 | 629 | https://www.erdosproblems.com/629 | Ramsey / Graph Coloring / Hypergraphs | — | — | Minimal order $`n(k)`$ of a bipartite graph with list chromatic number $\chi_L(G) > k$ |
| 16 | 1157 | https://www.erdosproblems.com/1157 | Ramsey / Graph Coloring / Hypergraphs | #262 | — | Brown–Erdős–Sós hypergraph extremal numbers $`\mathrm{ex}_r(n, \mathcal{F}(k,s))`$ |
| 17 | 91 | https://www.erdosproblems.com/91 | Discrete Geometry / Distances / Packing | — | — | Non-uniqueness of planar distinct-distance minimizers for all sufficiently large $n$ |
| 18 | 589 | https://www.erdosproblems.com/589 | Discrete Geometry / Distances / Packing | — | — | Max no-3-collinear subset $`g(n)`$ in $n$ planar points with no 4 collinear |
| 19 | 669 | https://www.erdosproblems.com/669 | Discrete Geometry / Distances / Packing | — | — | Generalized Orchard problem: determine $\lim F_k(n)/n^2$ and $\lim f_k(n)/n^2$ ($`k \ge 4`$) |
| 20 | 1084 | https://www.erdosproblems.com/1084 | Discrete Geometry / Distances / Packing | — | — | Contact number $`f_d(n)`$ for unit-separated sphere packings in $\mathbb{R}^d$ ($`d \ge 3`$) |
| 21 | 68 | https://www.erdosproblems.com/68 | Combinatorics / Set Systems / Polynomials / Analysis | — | — | Is $\sum_{n\ge 2} \frac{1}{n!-1}$ irrational? |
| 22 | 563 | https://www.erdosproblems.com/563 | Combinatorics / Set Systems / Polynomials / Analysis | — | — | Edge-discrepancy Ramsey threshold: $F(n,\alpha) \sim c_\alpha \log n$ for $0 \le \alpha < 1/2$ |
| 23 | 724 | https://www.erdosproblems.com/724 | Combinatorics / Set Systems / Polynomials / Analysis | — | — | Mutually orthogonal Latin squares: is $f(n) \gg n^{1/2}$? (current best $`n^{1/14.8}`$) |
| 24 | 975 | https://www.erdosproblems.com/975 | Combinatorics / Set Systems / Polynomials / Analysis | — | — | Divisor sum $\sum_{n \le X} \tau(f(n)) \sim c(f) X \log X$ for irreducible $f \in \mathbb{Z}[x]$ ($`\deg f \ge 3`$) |

---

## Detailed Target Dossiers by Domain

### Domain 1: Additive Number Theory

#### Erdős #170 — Sparse Ruler / Difference Basis Limit
- **URL**: https://www.erdosproblems.com/170
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `additive combinatorics` · OEIS: `A046693` · Primary sources: Rédei (1948), Erdős–Gál `[ErGa48]`, Leech `[Le56]`, Wichmann `[Wi63]`, Bernshteyn–Tait (2019), Pegg `[Pe20]`.
- **Exact Statement**:
  > Let $`F(N)`$ be the smallest possible size of $`A\subset \{0,1,\ldots,N\}`$ such that $`\{0,1,\ldots,N\}\subset A-A`$. Find the value of
  > ```math
  > \lim_{N\to \infty}\frac{F(N)}{N^{1/2}}.
  > ```
- **Known Bounds & Obstacle**: Erdős–Gál (1948) proved existence of the limit $c$. Known: $1.5602\ldots \le c \le \sqrt{3} \approx 1.73205$ (lower bound Leech 1956, slightly improved by $\sim 10^{-3}$ in the unrestricted version by Bernshteyn–Tait 2019; upper bound Wichmann 1963; Pegg 2020 gives computational evidence for $`\sqrt{3}`$). Standard $`L^2`$/autocorrelation bounds stall near $1.56\text{--}1.60$ because they ignore $0\text{-}1$ integrality and boundary concentration.
- **Promising Attack Angle**: Higher-order autocorrelation / SDP relaxations with $`3`$-difference and modular-residue constraints to push the lower bound toward $\sqrt{3}$, paired with homelab search over structured multi-block / almost-periodic ruler constructions to test whether Wichmann's $\sqrt{3}$ can be beaten.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; absent from `solved-conjectures` `main`/`research`/open issues/PRs — only cited as 1D background in `results/eriksson-high-dimensional-rulers`; absent from concurrent local campaigns, concurrent local campaigns, concurrent local campaigns, Wave-1 claims).

#### Erdős #33 — Additive Complements of the Squares
- **URL**: https://www.erdosproblems.com/33
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `additive basis` · OEIS: `N/A` · Primary sources: Erdős (1956), Moser `[Mo65]`, Cilleruelo `[Ci93]`, Habsieger `[Ha95]`, Balasubramanian–Ramana `[BaRa01]`.
- **Exact Statement**:
  > Let $A\subset\mathbb{N}$ be such that every large integer can be written as $n^2+a$ for some $a\in A$ and $n\geq 0$. What is the smallest possible value of
  > ```math
  > \limsup \frac{\lvert A\cap\{1,\ldots,N\}\rvert}{N^{1/2}}?
  > ```
  > Is
  > ```math
  > \liminf \frac{\lvert A\cap\{1,\ldots,N\}\rvert}{N^{1/2}}>1?
  > ```
- **Known Bounds & Obstacle**: The second question was proved affirmatively: $\liminf |A\cap[1,N]|/N^{1/2} \ge 4/\pi \approx 1.2732$ (Cilleruelo 1993, Habsieger 1995, Balasubramanian–Ramana 2001). The main open question is the minimal possible $\limsup$: van Doorn gave $\le 2\varphi^{5/2} \approx 6.66$, refined in a Sep 2026 forum construction to $\le 13\sqrt{2}/4 \approx 4.596$.
- **Promising Attack Angle**: Optimize multiscale geometric-ratio and modular-residue (mod 4 / mod 8) square-covering constructions on homelab to push the upper bound well below $4.596$, paired with $`L^2`$/Bessel/modular Fourier bounds to lift the lower bound on $\limsup$ strictly above $4/\pi$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures`, `ACTIVE_SIBLING_EXCLUSIONS.txt`, `targets_existing.json`, or Wave-1 claims).

#### Erdős #241 — Bose–Chowla $B_3$ Sidon Set Conjecture
- **URL**: https://www.erdosproblems.com/241
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: **$100** · Tags: `additive combinatorics`, `sidon sets` · OEIS: `A387704` · Primary sources: Bose–Chowla `[BoCh62]`, Erdős `[Er61, Er69, Er70b, Er70c, Er73, Er77c]`, Erdős–Graham `[ErGr80]`, Green `[Gr01]`, Guy `[Gu04, C11]`.
- **Exact Statement**:
  > Let $`f(N)`$ be the maximum size of $`A\subseteq \{1,\ldots,N\}`$ such that the sums $a+b+c$ with $a,b,c\in A$ are all distinct (aside from the trivial coincidences). Is it true that
  > ```math
  > f(N)\sim N^{1/3}?
  > ```
- **Known Bounds & Obstacle**: Bose–Chowla (1962) proved $f(N) \ge (1+o(1))N^{1/3}$. Green (2001) proved $f(N) \le ((7/2)^{1/3}+o(1))N^{1/3} \approx 1.5183 N^{1/3}$ via Fourier analysis. Pure $L^2$ Fourier bounds on $`1_A * 1_A * 1_{-A}`$ leave the $(7/2)^{1/3}$ gap.
- **Promising Attack Angle**: Optimize Beurling–Selberg / Fejér-type trigonometric kernels combined with localized interval-slicing second-moment inequalities on $A+A$ (Lindström/Cilleruelo-style) and higher-energy/$`L^p`$ inequalities to break Green's $(7/2)^{1/3}$ constant toward $1$; concurrently test modular non-Bose-Chowla constructions for disproof.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; distinct from infinite $B_3$ problem #41; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #787 — Erdős–Moser Sum-Free Subsets of Arbitrary Sets
- **URL**: https://www.erdosproblems.com/787
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `additive combinatorics` · OEIS: `A403678` · Primary sources: Erdős–Moser, Choi `[Ch71]`, Ruzsa `[Ru05]`, Sanders `[Sa21]`, Beker `[Be25]`.
- **Exact Statement**:
  > Let $`g(n)`$ be maximal such that given any set $A\subset \mathbb{R}$ with $\lvert A\rvert=n$ there exists some $B\subseteq A$ of size $`\lvert B\rvert\geq g(n)`$ such that $`b_1+b_2\not\in A`$ for all $`b_1\neq b_2\in B`$. Estimate $`g(n)`$.
- **Known Bounds & Obstacle**: WLOG $A \subset \mathbb{Z}$ (Choi). Current best bounds: $`(\log n)^{1 + 1/68 + o(1)} \ll g(n) \ll \exp(\sqrt{\log n})`$ (Beker 2025 improving Sanders 2021; upper bound Ruzsa 2005). The polylog vs quasi-polynomial chasm arises from weak inverse structure theorems for sets with high internal sum-count but constrained additive structure.
- **Promising Attack Angle**: Combine Kelley–Meka (2023) spectral sifting with Balog–Szemerédi–Gowers + dependent random choice on the internal sum-graph $G_A$ to push the lower bound dramatically past $(\log n)^{1+1/68}$ (potentially to $`\exp((\log n)^c)`$), or refine Ruzsa's Behrend-shell construction to lower the upper bound.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).

---

### Domain 2: Multiplicative / Prime Number Theory

#### Erdős #5 — Limit Points of Normalized Prime Gaps
- **URL**: https://www.erdosproblems.com/5
- **ProofAtlas Rank**: **#387** (`Erdős problem 5: limit points of normalized prime gaps`)
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `primes` · OEIS: `A001223` · Primary sources: Erdős `[Er55c, Er57, Er61, Er65b, Er85c]`, Westzynthius `[We31]`, Goldston–Pintz–Yıldırım `[GPY09]`, Banks–Freiberg–Maynard `[BFM16]`, Merikoski `[Me20]`.
- **Exact Statement**:
  > Let $C\geq 0$. Is there an infinite sequence of $n_i$ such that
  > ```math
  > \lim_{i\to \infty}\frac{p_{n_i+1}-p_{n_i}}{\log n_i}=C?
  > ```
- **Known Bounds & Obstacle**: $0$ and $\infty$ are limit points (GPY 2009, Westzynthius 1931); Banks–Freiberg–Maynard (2016) showed $\ge 1/8$ of $`[0,\infty)`$ lies in the limit-point set $L$; Pintz (2016) found an interval $[0,c] \subseteq L$; Merikoski (2020) pushed the lower density of $L$ to $\ge 1/3$ (4-element difference property). Maynard–Tao sieves produce $m$ primes in an admissible $`k`$-tuple without excluding interior primes in a prescribed sub-gap.
- **Promising Attack Angle**: Combine Maynard–Tao weights with Erdős–Rankin-style covering sieves on intermediate residues to reduce Merikoski's 4-tuple obstruction to 3 (forcing density $\ge 1/2$ in $`[0,\infty)`$) or expand the explicit continuous interval $[0, c_0] \subseteq L$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; ProofAtlas Top 500 #387; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #282 — Stein's Odd Greedy Egyptian Fraction Algorithm
- **URL**: https://www.erdosproblems.com/282
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `unit fractions` · OEIS: `N/A` · Primary sources: Fibonacci (1202), Stein (1960s), Graham `[Gr64b, Gr64c]`, Erdős–Graham `[ErGr80]`.
- **Exact Statement**:
  > Let $A\subseteq \mathbb{N}$ be an infinite set and consider the following greedy algorithm for a rational $`x\in (0,1)`$: choose the minimal $n\in A$ such that $n\geq 1/x$ and repeat with $x$ replaced by $x-\frac{1}{n}$. If this terminates after finitely many steps then this produces a representation of $x$ as the sum of distinct unit fractions with denominators from $A$. Does this process always terminate if $x$ has odd denominator and $A$ is the set of odd numbers? More generally, for which pairs $x$ and $A$ does this process terminate?
- **Known Bounds & Obstacle**: Fibonacci (1202) proved termination for $A = \mathbb{N}$. For $A = 2\mathbb{N}+1$, choosing the next odd denominator $\lceil b/a \rceil + 1$ when $\lceil b/a \rceil$ is even allows numerators to remain constant or increase. Graham (1964) characterized existence of representations for progressions and squares, but greedy termination for odd denominators (already open at general $`5/b`$) and for squares ($`A=\{n^2\}`$) remains open.
- **Promising Attack Angle**: Search for explicit divergent / non-terminating orbits (especially for $`A = \{n^2\}`$, where Erdős–Graham conjectured almost-all non-termination, and small odd numerators $5/b, 7/b$), and analyze the 2-adic/modular greedy map to prove termination for new infinite numerator families or construct a rigorous modular non-terminating trap.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures`, `ACTIVE_SIBLING_EXCLUSIONS.txt`, `targets_existing.json`, or Wave-1 claims).

#### Erdős #377 — Reciprocal Sum of Primes Not Dividing $\binom{2n}{n}$
- **URL**: https://www.erdosproblems.com/377
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `binomial coefficients` · OEIS: `N/A` · Primary sources: Erdős–Graham–Ruzsa–Straus `[EGRS75]`, Erdős `[Er79]`, Erdős–Graham `[ErGr80]`, Guy `[Gu04, B33]`.
- **Exact Statement**:
  > Is there some absolute constant $C>0$ such that
  > ```math
  > \sum_{p\leq n}1_{p\nmid \binom{2n}{n}}\frac{1}{p}\leq C
  > ```
  > for all $n$ (where the summation is restricted to primes $`p\leq n`$)?
- **Known Bounds & Obstacle**: By Kummer's theorem, $p \nmid \binom{2n}{n} \iff$ every base-$`p`$ digit of $n$ is $< p/2$. EGRS (1975) showed $`f(n) = \gamma_0 + o(1)`$ for almost all $n$ ($`\gamma_0 = \sum_{k \ge 2} (\log k)/2^k`$) and proved $f(n) \le c \log\log n$ for some $c < 1$ uniformly. Controlling simultaneous base-$`p`$ digit bounds across medium primes $p \in [(\log n)^A, n]$ is the obstacle.
- **Promising Attack Angle**: Dual attack via Kummer's digit criterion: (1) Test disproof by explicit CRT/greedy-digit constructions of $n$ forcing all base-$`p`$ digits $< p/2$ for dense prime sets; (2) Apply large sieve / Fourier analysis of $`\prod_j 1_{[0,1/2)}(\{n/p^j\})`$ to prove $`f(n) = o(\log\log n)`$ (settling EGRS's secondary conjecture) or $f(n) \le C$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #470 — Benkoski–Erdős Weird Numbers (Odd & Primitive)
- **URL**: https://www.erdosproblems.com/470
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: **$10** · Tags: `number theory`, `divisors` · OEIS: `A006037`, `A002975` · Primary sources: Benkoski–Erdős `[BeEr74]`, Melfi `[Me15]`, Liddy–Riedl `[LiRi18]`, Fang `[Fa22]`, Guy `[Gu04, B2]`.
- **Exact Statement**:
  > Call $n$ weird if $\sigma(n)\geq 2n$ and $n$ is not pseudoperfect, that is, it is not the sum of any set of its divisors. Are there any odd weird numbers? Are there infinitely many primitive weird numbers, i.e. those such that no proper divisor of $n$ is weird?
- **Known Bounds & Obstacle**: Benkoski–Erdős (1974) proved weird numbers have positive density. No odd weird exists below $10^{21}$ (Fang 2022) and any odd weird has $\ge 6$ distinct prime factors (Liddy–Riedl 2018). Melfi (2015) proved infinitely many primitive weird numbers of form $2^k p q$ conditionally on $`p_{n+1}-p_n < \frac{1}{10} p_n^{1/2}`$, which misses Baker–Harman–Pintz ($`p_n^{0.525}`$) by just $0.025$ in the exponent!
- **Promising Attack Angle**: High-leverage unconditional proof of Part (ii): generalize Melfi's $2^k p q$ template to $`2^k p_1 p_2 \cdots p_r`$ (with $r \ge 3$ primes or structured semiprime factors) so the required prime-gap exponent relaxes past $0.525$ (where Baker–Harman–Pintz 2001 holds unconditionally!). For Part (i), pursue targeted homelab searches above $10^{21}$ for odd weird numbers with $\ge 6$ prime factors or prove structural abundancy obstructions.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).

---

### Domain 3: Extremal / Turán / Structural Graph Theory

#### Erdős #500 — Turán's Conjecture for $K_4^{(3)}$ Hypergraphs
- **URL**: https://www.erdosproblems.com/500
- **ProofAtlas Rank**: **#276** (`Turan Conjecture on the Turan Density of K_4^{(3)}`)
- **Prizes / Tags / OEIS**: Prize: **$500** · Tags: `graph theory`, `hypergraphs`, `turan number` · OEIS: `A140462` · Primary sources: Turán (1941), Erdős `[Er61, Er81]`, Razborov `[Ra10]`.
- **Exact Statement**:
  > What is $`\mathrm{ex}_3(n,K_4^3)`$? That is, the largest number of $`3`$-edges which can placed on $n$ vertices so that there exists no $K_4^3$, a set of 4 vertices which is covered by all 4 possible $`3`$-edges.
- **Known Bounds & Obstacle**: Turán's 3-partite construction gives $\pi(K_4^{(3)}) \ge 5/9 \approx 0.55556$ (with exponentially many non-isomorphic extremal graphs achieving $`5/9`$). Best upper bound: Razborov (2010) flag-algebra SDP $\pi(K_4^{(3)}) \le 0.561666$ (slightly refined in Aug 2026 forum report to $`0.561465`$). Absence of stability defeats standard stability-flag-algebra closures.
- **Promising Attack Angle**: Prove $\pi(K_4^{(3)}) = 5/9$ for broad structural families via link-graph invariants shared by all Brown–Kostochka $5/9$ constructions, sharpen flag-algebra SDP certificates on homelab below $0.5614$, or test blow-up constructions for a $> 5/9$ counterexample.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; ProofAtlas Top 500 #276; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #572 — Even-Cycle Turán Lower Bound ($`\mathrm{ex}(n; C_{2k})`$)
- **URL**: https://www.erdosproblems.com/572
- **ProofAtlas Rank**: **#247** (`Asymptotic Turan Numbers of Even Cycles`)
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `turan number`, `cycles` · OEIS: `A402872` · Primary sources: Erdős `[Er38, Er64c]`, Benson `[Be66]`, Bondy–Simonovits `[BoSi74]`, Lazebnik–Ustimenko–Woldar `[LUW95, LUW99]`.
- **Exact Statement**:
  > Show that for $k\geq 3$
  > ```math
  > \mathrm{ex}(n;C_{2k})\gg n^{1+\frac{1}{k}}.
  > ```
- **Known Bounds & Obstacle**: Bondy–Simonovits (1974) proved $\mathrm{ex}(n; C_{2k}) \ll k n^{1+1/k}$. Matching lower bounds exist ONLY for $`k \in \{2, 3, 5\}`$ (generalized polygons, Benson 1966). Best general lower bound is Lazebnik–Ustimenko–Woldar (1995), $n^{1+2/(3k-3+\nu)}$ (giving $n^{6/5}$ vs conjectured $n^{5/4}$ at the first open case $k=4$, $`C_8`$).
- **Promising Attack Angle**: Target $k=4$ ($`C_8`$) and $k=7$ ($`C_{14}`$) by explicitly exploiting that $`C_8`$-free graphs MAY contain $C_4$ and $C_6$ (unlike LUW high-girth graphs!): Bukh-style random algebraic graphs over $\mathbb{F}_q$ or non-abelian Cayley/Sidon-product constructions avoiding $C_8$ while allowing shorter cycles.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; ProofAtlas Top 500 #247; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #576 — Hypercube Turán Number $`\mathrm{ex}(n; Q_k)`$
- **URL**: https://www.erdosproblems.com/576
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `turan number` · OEIS: `A402951` · Primary sources: Erdős `[Er64c, Er74c, Er75, Er81, Er93]`, Erdős–Simonovits `[ErSi70]`, Sudakov–Tomon `[SuTo22]`, Janzer–Sudakov `[JaSu22]`.
- **Exact Statement**:
  > Let $Q_k$ be the $`k`$-dimensional hypercube graph (so that $Q_k$ has $2^k$ vertices and $k2^{k-1}$ edges). Determine the behaviour of $`\mathrm{ex}(n;Q_k)`$.
- **Known Bounds & Obstacle**: For $Q_3$: $(\frac{1}{2}+o(1))n^{3/2} \le \mathrm{ex}(n; Q_3) \ll n^{8/5}$ (Erdős–Simonovits 1970, who noted deleting 1 edge from $Q_3$ drops the answer to $`\Theta(n^{3/2})`$). For general $Q_k$: Janzer–Sudakov (2022) proved $\mathrm{ex}(n; Q_k) \ll_k n^{2 - 1/(k-1) + 1/((k-1)2^{k-1})}$. Neither $n^{3/2}$ nor $n^{8/5}$ has been breached for $Q_3$ in 56 years.
- **Promising Attack Angle**: Break the $Q_3$ bottleneck from either side: (1) homomorphism-density / entropy / path-counting on $`C_4`$-chains to improve $n^{8/5}$ downward; or (2) Bukh-style random-algebraic / norm-variety constructions over $\mathbb{F}_q$ containing $`C_4`$s without closing into $Q_3$ to push the lower bound strictly above $n^{3/2}$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; distinct from #86 / issue #1203 and #1035; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #714 — Zarankiewicz / Complete Bipartite Turán Lower Bound ($`K_{r,r}`$)
- **URL**: https://www.erdosproblems.com/714
- **ProofAtlas Rank**: **#176** (`Zarankiewicz Problem for K_{t,t}-Free Bipartite Graphs`)
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `turan number` · OEIS: `A400308` · Primary sources: Kővári–Sós–Turán `[KST54]`, Erdős `[Er64c, Er67b, Er69, Er75, Er81]`, Brown `[Br66]`, Erdős–Rényi–Sós `[ERS66]`.
- **Exact Statement**:
  > Is it true that
  > ```math
  > \mathrm{ex}(n; K_{r,r}) \gg n^{2-1/r}?
  > ```
- **Known Bounds & Obstacle**: Kővári–Sós–Turán (1954) gives $\mathrm{ex}(n; K_{r,r}) \ll n^{2-1/r}$. Matching lower bounds exist ONLY for $r=2$ and $r=3$ (Brown 1966 / ERS 1966). Norm graphs only settle $K_{r, s}$ for $s > (r-1)!$; at $r=4$ ($`K_{4,4}`$), the best lower bound is $n^{5/3}$ (from $`K_{3,3}`$-free graphs!) vs conjectured $n^{7/4}$.
- **Promising Attack Angle**: Focus on $r=4$ ($`K_{4,4}`$) via algebraic incidence varieties over $\mathbb{F}_q^4$ (Hermitian/Schubert/norm hypersurfaces or low-degree Bukh random algebraic equations with controlled intersection multiplicity) to break $n^{5/3}$ toward $n^{7/4}$ or push $`s(4)`$ down from $7$ toward $4$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; ProofAtlas Top 500 #176; zero overlap with `solved-conjectures` or local campaigns).

---

### Domain 4: Ramsey / Graph Coloring / Hypergraphs

#### Erdős #159 — Off-Diagonal $C_4$ vs Clique Ramsey Bound
- **URL**: https://www.erdosproblems.com/159
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: **$100** · Tags: `graph theory`, `ramsey theory` · OEIS: `A403258` · Primary sources: Spencer `[Sp77]`, Erdős `[Er78, Er81, Er84d]`, Erdős–Faudree–Rousseau–Schelp `[EFRS78]`.
- **Exact Statement**:
  > There exists some constant $c>0$ such that
  > ```math
  > R(C_4,K_n) \ll n^{2-c}.
  > ```
- **Known Bounds & Obstacle**: $`\frac{n^{3/2}}{(\log n)^{3/2}} \ll R(C_4, K_n) \ll \frac{n^2}{(\log n)^2}`$ (Spencer 1977; Szemerédi in EFRS 1978). Equivalently, must every $`N`$-vertex $`C_4`$-free graph have independence number $\alpha(G) \gg N^{1/2+\epsilon}$? Standard triangle-free independence methods use only that neighborhoods are matchings, ignoring global $`C_4`$-freeness.
- **Promising Attack Angle**: Adapt the hard-core model / Shearer entropy / nibble method specifically to $`C_4`$-free graphs (using the strict codegree $\le 1$ property of second neighborhoods) to break $\alpha(G) \gg \sqrt{N}\log N$; or test algebraic/polarity $`C_4`$-free graphs (with random vertex thinning) for a disproof approaching $n^{2-o(1)}$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #560 — Size Ramsey Number of Complete Bipartite Graphs $K_{n,n}$
- **URL**: https://www.erdosproblems.com/560
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `ramsey theory` · OEIS: `possible` · Primary sources: Erdős–Faudree–Rousseau–Schelp `[EFRS78b, EFRS82]`, Nešetřil–Rödl `[NeRo78]`, Erdős–Rousseau `[ErRo93]`, Conlon–Fox–Wigderson `[CFW23]`.
- **Exact Statement**:
  > Let $`\hat{R}(G)`$ denote the size Ramsey number, the minimal number of edges $m$ such that there is a graph $H$ with $m$ edges such that in any $`2`$-colouring of the edges of $H$ there is a monochromatic copy of $G$. Determine $`\hat{R}(K_{n,n})`$, where $K_{n,n}$ is the complete bipartite graph with $n$ vertices in each component.
- **Known Bounds & Obstacle**: Narrow single-factor-$`n`$ gap: $\frac{1}{60} n^2 2^n < \hat{R}(K_{n,n}) < \frac{3}{2} n^3 2^n$ (Erdős–Rousseau 1993; EFRS 1978b / Nešetřil–Rödl 1978). Conlon–Fox–Wigderson (2023) proved $\hat{R}(K_{s,t}) \asymp s^2 t 2^s$ whenever $t \gg s \log s$ and conjectured $\hat{R}(K_{n,n}) \asymp n^3 2^n$. The obstacle at $s = t = n$ is balancing high-degree and low-degree sides simultaneously in a 2-coloring of an arbitrary $`m`$-edge host graph $H$.
- **Promising Attack Angle**: Close the factor-$`n`$ gap! Extend CFW (2023) dyadic degree-layer decomposition with correlated/nibble/container-guided 2-colorings to push the lower bound past $n^2 2^n$ toward $`\Omega(n^3 2^n)`$, OR test sparse pseudorandom/product host graphs $H$ to beat $\frac{3}{2} n^3 2^n$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #629 — Minimum Order of a Non-$`k`$-Choosable Bipartite Graph
- **URL**: https://www.erdosproblems.com/629
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `chromatic number` · OEIS: `possible` · Primary sources: Erdős–Rubin–Taylor `[ERT80]`, Hanson–MacGillivray–Toft `[HMT96]`, Radhakrishnan–Srinivasan `[RaSr00]`.
- **Exact Statement**:
  > The list chromatic number $`\chi_L(G)`$ is defined to be the minimal $k$ such that for any assignment of a list of $k$ colours to each vertex of $G$ (perhaps different lists for different vertices) a colouring of each vertex by a colour on its list can be chosen such that adjacent vertices receive distinct colours. Determine the minimal number of vertices $`n(k)`$ of a bipartite graph $G$ such that $\chi_L(G)>k$.
- **Known Bounds & Obstacle**: ERT (1980) proved $`m(k) \le n(k) \le m(k+1)`$, yielding $2^k (k/\log k)^{1/2} \ll n(k) < k^2 2^{k+2}$ (via Radhakrishnan–Srinivasan 2000). Exact values known only for $n(2)=6$ and $n(3)=14$ (HMT 1996, who also proved $`n(k) \le k n(k-2)+2^k`$); even $`n(4)`$ is open. Almost all asymptotic bounds simply import Property B ($`m(k)`$) bounds without exploiting the bipartite two-part list-coloring asymmetry.
- **Promising Attack Angle**: Direct bipartite list-coloring bounds (distinct from #901): apply asymmetric Cherkashin–Kozik random-order coloring tailored to $A \cup B$ to improve asymptotic bounds directly, tighten explicit upper-bound bipartite list constructions below $k^2 2^{k+2}$, and determine exact $`n(4)`$ via structural reduction + homelab SAT/ILP verification to feed into recursive upper bounds.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; distinct from Property B #901; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #1157 — Brown–Erdős–Sós Extremal Hypergraph Numbers
- **URL**: https://www.erdosproblems.com/1157
- **ProofAtlas Rank**: **#262** (`Brown-Erdos-Sos Conjecture on Sparse Triple Systems`, exact $r=3, t=2$ core)
- **Prizes / Tags / OEIS**: Prize: none · Tags: `hypergraphs`, `turan number` · OEIS: `possible` · Primary sources: Brown–Erdős–Sós `[BES73]`.
- **Exact Statement**:
  > Let $t,k,r\geq 2$. Let $\mathcal{F}$ be the family of all $`r`$-uniform hypergraphs with $k$ vertices and $s$ edges. Determine $`\mathrm{ex}_r(n,\mathcal{F})`$.
- **Known Bounds & Obstacle**: BES (1973) proved $`\mathrm{ex}_r(n, \mathcal{F}) \gg_{k,s} n^{(rs-k)/(s-1)}`$ and conjectured $`\mathrm{ex}_r(n, \mathcal{F}_r((r-t)s+t+1, s)) = o(n^t)`$ for all $r > t \ge 2$ and $s \ge 3$. While $`(6,3)`$ is the Ruzsa–Szemerédi theorem, the very next case $`f_3(n; 7, 4) = o(n^2)`$ (ProofAtlas #262) and higher $`(r,k,s)`$ remain wide open.
- **Promising Attack Angle**: Attack $`f_3(n; 7, 4) = o(n^2)`$ via colored link-graph decompositions and hypergraph regularity/absorption, OR search additive/non-abelian Behrend-type $`3`$-graph constructions to sharpen lower bounds or test for counterexamples in higher $`(r,t,s)`$ parameter regimes.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; ProofAtlas Top 500 #262 core; distinct from #1158 and #1178; zero overlap with `solved-conjectures` or local campaigns).

---

### Domain 5: Discrete Geometry / Distances / Packing

#### Erdős #91 — Non-Uniqueness of Planar Distinct-Distance Minimizers
- **URL**: https://www.erdosproblems.com/91
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `geometry`, `distances` · OEIS: `A186704` · Primary sources: Erdős `[Er87b, Er90, Er97e]`, Kovács `[Ko24c]`.
- **Exact Statement**:
  > Let $n$ be a sufficiently large integer. Suppose $A\subset \mathbb{R}^2$ has $\lvert A\rvert=n$ and minimises the number of distinct distances between points in $A$. Prove that there are at least two (and probably many) such $A$ which are non-similar.
- **Known Bounds & Obstacle**: Unique for $n=3, 5$ (Kovács 2024); non-unique for $n=4$ and $6 \le n \le 9$. A Dec 2025 forum argument proves non-uniqueness for density-1 of $n$, failing ONLY at the 3 right endpoints $`n \in \{M(k)-2, M(k)-1, M(k)\}`$ of each plateau $`M(k) = \max\{|X|: D(X) \le k\}`$.
- **Promising Attack Angle**: Reduce directly to plateau right endpoints $`n = M(k)`$ (and $`M(k)-1, M(k)-2`$): combine Guth–Katz structural properties of optimal distance sets with symmetry-vs-perturbation surgeries (if a unique minimizer has low symmetry, local reflection/boundary-point replacement produces a second non-similar set; if it has high symmetry, rigid lattice/circular classification exposes an explicit alternative configuration with $\le k$ distances).
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or active campaigns).

#### Erdős #589 — General-Position Subsets in No-4-Collinear Point Sets
- **URL**: https://www.erdosproblems.com/589
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `geometry` · OEIS: `possible` · Primary sources: Erdős `[Er84]`, Füredi `[Fu91b]`, Furstenberg–Katznelson `[FuKa91]`, Balogh–Solymosi `[BaSo18]`.
- **Exact Statement**:
  > Let $`g(n)`$ be maximal such that in any set of $n$ points in $\mathbb{R}^2$ with no four points on a line there exists a subset on $`g(n)`$ points with no three points on a line. Estimate $`g(n)`$.
- **Known Bounds & Obstacle**: $n^{1/2}\log n \ll g(n) \ll n^{5/6+o(1)}$ (Füredi 1991 via linear 3-graph independence; Balogh–Solymosi 2018 via hypergraph containers on projected 3D grids). Füredi's lower bound does not use geometric realizability in $\mathbb{R}^2$.
- **Promising Attack Angle**: (1) Lower bound past $n^{1/2}\log n$: exploit planar realizability / Green–Tao orchard / Szemerédi–Trotter bounds on 3-rich line configurations to boost hypergraph independence; (2) Upper bound below $n^{5/6}$: project higher-dimensional grids $[m]^d$ or elliptic-curve group configurations (rich in 3-point lines, no 4-point lines!) combined with asymmetric hypergraph containers.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or active campaigns).

#### Erdős #669 — Generalized Orchard Problem ($`k`$-Rich Lines for $`k \ge 4`$)
- **URL**: https://www.erdosproblems.com/669
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `geometry` · OEIS: `A003035`, `A006065`, `A008997` · Primary sources: Burr–Grünbaum–Sloane `[BGS74]`, Erdős `[Er97f]`, Green–Tao (2013).
- **Exact Statement**:
  > Let $`F_k(n)`$ be minimal such that for any $n$ points in $\mathbb{R}^2$ there exist at most $`F_k(n)`$ many distinct lines passing through at least $k$ of the points, and $`f_k(n)`$ similarly but with lines passing through exactly $k$ points. Estimate $`f_k(n)`$ and $`F_k(n)`$ - in particular, determine $\lim F_k(n)/n^2$ and $\lim f_k(n)/n^2$.
- **Known Bounds & Obstacle**: For $k=3$, $`f_3(n) = F_3(n) = n^2/6 - O(n)`$ (BGS 1974; exact for large $n$ by Green–Tao 2013). For $k \ge 4$, trivially $\lim F_k(n)/n^2 \le \frac{1}{k(k-1)}$ while grid/lattice constructions give strictly positive $`\Omega(n^2/k^3)`$ lines. Exact limiting constants for $k \ge 4$ remain open.
- **Promising Attack Angle**: Target $k=4$ first: combine dual line-arrangement Euler/Melchior/Hirzebruch inequalities ($`t_2 + \frac{3}{4}t_3 \ge n + \sum_{r\ge 5}(2r-9)t_r`$) with discharging to prove sharp constant upper bounds strictly below $1/12$, and optimize projective/lattice/algebraic-curve constructions on homelab to maximize $f_4(n)/n^2$ and $F_4(n)/n^2$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; distinct from #101; zero overlap with `solved-conjectures` or active campaigns).

#### Erdős #1084 — Contact Number Problem for Sphere Packings in $\mathbb{R}^d$
- **URL**: https://www.erdosproblems.com/1084
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `geometry`, `distances` · OEIS: `A045945`, `A047932` · Primary sources: Erdős `[Er46b, Er75f]`, Harborth `[Ha74b]`, Bezdek–Reid `[BeRe13]`, Bezdek–Khan `[BeKh18]`.
- **Exact Statement**:
  > Let $`f_d(n)`$ be minimal such that in any collection of $n$ points in $\mathbb{R}^d$, all of distance at least $1$ apart, there are at most $`f_d(n)`$ many pairs of points which are distance $1$ apart. Estimate $`f_d(n)`$.
- **Known Bounds & Obstacle**: Exact for $d=1$ ($`n-1`$) and $d=2$ ($`\lfloor 3n - \sqrt{12n-3}\rfloor`$, Harborth 1974). For $d=3$, FCC gives $6n - c_1 n^{2/3}$ ($`c_1 \approx 3.665`$) while Bezdek–Reid (2013) proved $f_3(n) < 6n - 0.926 n^{2/3}$. For $d \ge 4$, only $(d-o(1))n \le f_d(n) \le 2^{O(d)}n$ is stated in general.
- **Promising Attack Angle**: (1) In $d=3$, combine Kepler-packing Voronoi cell inequalities with boundary-sphere contact-deficiency charging to push $c_2$ substantially above $0.926$ toward the FCC constant; (2) In dimensions $d=4, 8, 24$ (where exact kissing numbers $\tau_d$ and sphere-packing densities are known via Musin / Viazovska / Cohn–Kumar), establish sharp $`f_d(n) = \frac{\tau_d}{2} n - \Theta(n^{1-1/d})`$ theorems with explicit boundary-defect constants.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or active campaigns).

---

### Domain 6: Combinatorics / Set Systems / Polynomials / Analysis

#### Erdős #68 — Irrationality of the Shifted-Factorial Reciprocal Series
- **URL**: https://www.erdosproblems.com/68
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `irrationality` · OEIS: `A331373` · Primary sources: Erdős `[Er88c]`.
- **Exact Statement**:
  > Is
  > ```math
  > \sum_{n\geq 2}\frac{1}{n!-1}
  > ```
  > irrational?
- **Known Bounds & Obstacle**: Equivalent to $`\sum_{k\ge 1}\sum_{n\ge 2} (n!)^{-k}`$. Naive common-denominator irrationality criteria fail because $`L_N = \mathrm{lcm}_{2\le n\le N}(n!-1)`$ satisfies $\log L_N \gtrsim \frac{2\sqrt{2}}{3} N^{3/2}\log N$, far exceeding $(N+1)!-1$.
- **Promising Attack Angle**: Construct sharper rational / Hermite–Padé approximations to $`\sum_{k\ge 1}\sum_{n\ge 2} (n!)^{-k}`$ via Siegel's lemma, or exploit $`p`$-adic congruence rigidity ($`n!-1 \equiv -1 \pmod p`$ for all $`n \ge p`$) to derive a contradiction from rationality $a/b$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures`, `ACTIVE_SIBLING_EXCLUSIONS.txt`, `targets_existing.json`, or Wave-1 claims).

#### Erdős #563 — Erdős Edge-Discrepancy Ramsey Constant $`F(n, \alpha)`$
- **URL**: https://www.erdosproblems.com/563
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `graph theory`, `ramsey theory`, `hypergraphs` (Set Systems / Discrepancy) · OEIS: `possible` · Primary sources: Erdős–Spencer, Erdős `[Er90b]`.
- **Exact Statement**:
  > Let $`F(n,\alpha)`$ denote the smallest $m$ such that there exists a $`2`$-colouring of the edges of $K_n$ so that every $X\subseteq [n]$ with $\lvert X\rvert\geq m$ contains more than $\alpha \binom{\lvert X\rvert}{2}$ many edges of each colour. Prove that, for every $0\leq \alpha< 1/2$,
  > ```math
  > F(n,\alpha)\sim c_\alpha\log n
  > ```
  > for some constant $c_\alpha$ depending only on $\alpha$.
- **Known Bounds & Obstacle**: Probabilistic method gives $`c_1(\alpha)\log n < F(n,\alpha) < c_2(\alpha)\log n`$ for every $0 \le \alpha < 1/2$. At $\alpha=0$ this recovers the diagonal Ramsey constant (#77), but for strictly positive $`\alpha \in (0, 1/2)`$ (especially near $`1/2`$), discrepancy large-deviations and blow-up subadditivity offer distinct leverage.
- **Promising Attack Angle**: Target $`\alpha \in (0, 1/2)`$ via lex-product / blow-up subadditivity (testing Fekete-type convergence for $`\alpha > 0`$) and entropy / container / Janson-inequality sharpenings of the ratio $`c_2(\alpha)/c_1(\alpha)`$ (including exact leading asymptotics as $`\alpha \to 1/2^-`$).
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; clean corrected wording of #162; zero overlap with `solved-conjectures`, `ACTIVE_SIBLING_EXCLUSIONS.txt`, `targets_existing.json`, or Wave-1 claims).

#### Erdős #724 — Mutually Orthogonal Latin Squares (MOLS) Growth Bound
- **URL**: https://www.erdosproblems.com/724
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `combinatorics` (Designs / Set Systems) · OEIS: `A001438` · Primary sources: Bose–Parker–Shrikhande `[BPS60]`, Chowla–Erdős–Straus `[CES60]`, Wilson `[Wi74]`, Erdős `[Er81]`, Beth `[Be83c]`.
- **Exact Statement**:
  > Let $`f(n)`$ be the maximum number of mutually orthogonal Latin squares of order $n$. Is it true that
  > ```math
  > f(n) \gg n^{1/2}?
  > ```
- **Known Bounds & Obstacle**: $f(n) \ge 2$ for $n \ge 7$ (BPS 1960); $f(n) \gg n^{1/91}$ (CES 1960), $n^{1/17}$ (Wilson 1974), and $n^{1/14.8}$ (Beth 1983). The 43-year-old $1/14.8$ record relies on 1983 rough-number sieve bounds coupled with classical Wilson transversal-design truncation.
- **Promising Attack Angle**: Plug modern Harman-sieve / Baker–Harman–Pintz rough-number gap bounds into multi-truncated transversal design / group-divisible-design recursions (Colbourn–Dinitz / Wojtas) to break the 1983 exponent $1/14.8$ significantly (toward $1/10$ or better), and explore whether Keevash/absorption randomized design existence yields a direct power-law leap toward $n^{1/2}$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; distinct from Ryser's transversal conjecture issue #357; zero overlap with `solved-conjectures` or local campaigns).

#### Erdős #975 — Divisor Sums Along Irreducible Integer Polynomials
- **URL**: https://www.erdosproblems.com/975
- **ProofAtlas Rank**: None
- **Prizes / Tags / OEIS**: Prize: none · Tags: `number theory`, `divisors`, `polynomials` · OEIS: `A147807` · Primary sources: van der Corput `[Va39]`, Erdős `[Er52b, Er65b]`, Hooley `[Ho63]`, McKee `[Mc95, Mc97, Mc99]`, Lapkova `[La18]`.
- **Exact Statement**:
  > Let $f\in \mathbb{Z}[x]$ be an irreducible non-constant polynomial such that $f(n)\geq 1$ for all large $n\in\mathbb{N}$. Does there exist a constant $c=c(f)>0$ such that
  > ```math
  > \sum_{n\leq X} \tau(f(n))\sim cX\log X,
  > ```
  > where $\tau$ is the divisor function?
- **Known Bounds & Obstacle**: $`X \log X \ll_f \sum_{n \le X} \tau(f(n)) \ll_f X \log X`$ (van der Corput 1939; Erdős 1952). Exact asymptotic proved for ALL irreducible quadratics ($`\deg f = 2`$) by Hooley (1963), where $\sqrt{f(n)} \ll X$ fits within level of distribution $X$. For $\deg f = d \ge 3$, divisors up to $X^{d/2}$ exceed the naive level of distribution $X$; even $f(n) = n^3 + 2$ is open.
- **Promising Attack Angle**: Attack $\deg f = 3$ (specifically pure/cyclic cubics $f(n) = n^3 + k$ or abelian cubic norm forms $`N_{K/\mathbb{Q}}(n-\alpha)`$) using hyperbola splitting at $X$ plus automorphic/bilinear/Duke–Friedlander–Iwaniec estimates in the narrow excess range $d \in [X, X^{3/2}]$, and establish sharp unconditional explicit lower/upper constant ratios narrowing the middle-divisor band $d \in [X, X^{d-1}]$ for general $d \ge 3$.
- **Collision Check**: Clean (`status: open`, `unformalized`, `0` proof claims; `status.tsv: available`; zero overlap with `solved-conjectures` or local campaigns).
