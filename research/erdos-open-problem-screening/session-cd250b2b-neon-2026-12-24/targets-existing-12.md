# Existing-Campaign & ProofAtlas Top 500 Unclaimed Erdős Targets

Generated: `2026-12-24T23:59:00Z` by `scout-existing`  
Repository audited (read-only): `https://github.com/1337isnot1337/solved-conjectures`  
- `origin/main`: `92b4b102a35aa856a90b21b7973a3946155f320c` (566 `results/` entries, 111 Erdős-related)  
- `origin/research`: `f4e0eee589e7cdfb8ee51d418d024cd06876fef9` (1,126 `research/` entries, 235 Erdős-related, 185 not in `results/`)  
- Open GitHub issues audited: 448 total (159 Erdős-titled; 207 labeled `claim-released`)  
- Open GitHub PRs audited: 3 total (`#1235`, `#1236`, `#1237` — none Erdős)  
- ProofAtlas Top 500 audited live: `https://proofatlas.ai/open-problems/` (500 ranked entries; 15 explicit Erdős entries)  


---

## Summary Table (12 Verified-Unclaimed, Zero-Collision Targets)

| # | Track | Erdős ID | Conjecture | Issue | ProofAtlas Rank | `origin/research` Files | Claim Status |
| ---: | --- | --- | --- | --- | ---: | --- | --- |
| 1 | Track A (`claim-released`) | [#902](https://www.erdosproblems.com/902) | Schütte's tournament problem ($`f(k)`$ for property $`S_k`$) | [#1428](https://github.com/1337isnot1337/solved-conjectures/issues/1428) | — | `research/erdos-902-schutte/` (10) | `claim-released` (Dec 12; note Dec 23) |
| 2 | Track A (`claim-released`) | [#917(ii)](https://www.erdosproblems.com/917) | Quarter bound $f_6(n) \sim n^2/4$ for 6-critical graphs | [#1387](https://github.com/1337isnot1337/solved-conjectures/issues/1387) | — | `research/erdos-917-six-critical/` (5) | `claim-released` (Dec 24 00:18Z) |
| 3 | Track A (`claim-released`) | [#1013(ii)](https://www.erdosproblems.com/1013) | Triangle-free chromatic order ratio $h_3(k+1)/h_3(k) \to 1$ | [#1368](https://github.com/1337isnot1337/solved-conjectures/issues/1368) | — | `research/erdos-1013-chromatic-ratio/` (21) | `claim-released` (Dec 12/14) |
| 4 | Track A (released idle) | [#168(ii)](https://www.erdosproblems.com/168) | Irrationality of extremal $`\{m,2m,3m\}`$-free density $\rho$ | [#1362](https://github.com/1337isnot1337/solved-conjectures/issues/1362) | — | `research/erdos-168-density/` (15) | Released Dec 14 23:12Z |
| 5 | Track A (`claim-released`) | [#749](https://www.erdosproblems.com/749) | Lower density $\ge 1-\varepsilon$ of $A+A$ with bounded reps | [#1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353) | — | `research/erdos-749-lower-density/` (11) | `claim-released` (Dec 12/14) |
| 6 | Track A (`claim-released`) | [#585](https://www.erdosproblems.com/585) | Max edges without 2 edge-disjoint cycles on same vertices | [#1110](https://github.com/1337isnot1337/solved-conjectures/issues/1110) | — | `research/erdos-same-vertex-set-cycles/` (42) | `claim-released` (Dec 12/14) |
| 7 | Track A (`claim-released`) | [#616](https://www.erdosproblems.com/616) | Erdős–Hajnal–Tuza local transversals (span $`3r-3`$) | [#1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019) | — | `research/erdos-hajnal-tuza-local-transversals/` (54) | `claim-released` (Dec 24 19:33Z) |
| 8 | Track B (ProofAtlas Top 500) | [#61](https://www.erdosproblems.com/61) | Erdős–Hajnal Conjecture | [#332](https://github.com/1337isnot1337/solved-conjectures/issues/332) | **#73** | `research/erdos-hajnal/` (6) | Idle since Dec 15; PR #2561 merged |
| 9 | Track B (ProofAtlas Top 500) | [#1178](https://www.erdosproblems.com/1178) | Brown–Erdős–Sós Conjecture ($`r=3`$ sparse triple systems) | *(none)* | **#262** | *(none — fresh target)* | Completely unclaimed |
| 10 | Track B (ProofAtlas Top 500) | [#28](https://www.erdosproblems.com/28) | Erdős–Turán Conjecture on Additive Bases ($500) | [#379](https://github.com/1337isnot1337/solved-conjectures/issues/379) | **#336** | `research/erdos-turan-additive-basis/` (15) | Released Dec 20; PR #2556 merged |
| 11 | Track B (ProofAtlas Top 500) | [#149](https://www.erdosproblems.com/149) | Erdős–Nešetřil Strong Edge Coloring Conjecture | [#339](https://github.com/1337isnot1337/solved-conjectures/issues/339) | **#447** | `research/erdos-nesetril/` (2) | Idle since Dec 15; PR #2567 merged |
| 12 | Track B (ProofAtlas Top 500) | [#120](https://www.erdosproblems.com/120) | Erdős Similarity Conjecture ($100) | [#532](https://github.com/1337isnot1337/solved-conjectures/issues/532) | **#453** | `research/erdos-similarity/` (9) | Released Dec 15 (Dec 24 audit only) |

---

## Detailed Target Dossiers

### 1. Erdős #902 — Schütte's Tournament Problem (Property $`S_k`$)
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/902` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1428`
- **ProofAtlas rank:** None
- **Exact statement:** Let $`f(k)`$ be the minimum order of a tournament (complete directed graph) with property $S_k$, meaning every set of $k$ vertices has a common dominator (a vertex beating all $k$ of them; equivalently domination number $`> k`$). Determine the asymptotic order of growth of $`f(k)`$ (currently $`\Omega(k 2^k) \le f(k) \le O(k^2 2^k)`$).
- **Existing research files (`origin/research`):**
  - `research/erdos-902-schutte/README.md`, `ENTROPY.md`, `RANK.md`, `check.py`, `check_entropy.py`, `cover/README.md`, `cover/cuts.md`, `cover/spanning.md`, `cover/audit.md`, `cover/check.py` (10 files total; nothing on `origin/main`).
- **Remaining gap & obstacle:** `ENTROPY.md` (with Clear1nsight's `2026-12-23` numerical update) reaches $\liminf f(k)/(k 2^k) \ge 0.771150703125$ via two-round entropy comparison; `RANK.md` proves binary reversal rank $\ge \frac{9}{8}k - \log_2(2k+1) - \frac{11}{4}$, ruling out simple $`(k+O(\log k))`$-bit bilinear constructions. Closing the order gap between $k 2^k$ and $k^2 2^k$ requires either multi-round ($`\omega(1)`$-round) entropy/compression lower bounds capturing multi-step dominator correlations or a structured probabilistic/algebraic tournament construction achieving $`o(k^2 2^k)`$.
- **Why promising:** Active mathematical momentum (`2026-12-23` improvement), exact rational verification scripts already in place, clean two-sided attack surface (multi-round entropy vs. Paley-hybrid / alteration / nibble upper construction).
- **Claim status:** Verified unclaimed — labeled `claim-released`, released `2026-12-12`, last comment `2026-12-23T03:15Z` (non-claiming note), 0 open PRs, 0 sibling/swarm overlap.

### 2. Erdős #917(ii) — Quarter Bound $f_6(n) \sim n^2/4$ for 6-Critical Graphs
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/917` (status: `open`; 1 forum proof claim covers $k=12$ part (iii) only, NOT $k=6$ part (ii))
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1387`
- **ProofAtlas rank:** None
- **Exact statement:** Let $`f_k(n)`$ be the maximum number of edges in an $`n`$-vertex $`k`$-chromatic edge-critical graph (deleting any edge reduces $`\chi`$). Part (ii) asks whether $f_6(n) \le (1/4 + o(1)) n^2$ (matching Dirac's join of two odd cycles, $`f_6(4m+2) \ge 4m^2 + 8m + 3`$).
- **Existing research files:**
  - `origin/research`: `research/erdos-917-six-critical/README.md`, `PROOF.md`, `THRESHOLD.md`, `check_rank.py`, `check_threshold.py` (5 files).
  - `origin/main` (different part): `results/erdos-917-critical-graphs/` (disproves $k=9$ in part (iii); $k=6$ stays open).
- **Remaining gap & obstacle:** `PROOF.md` shows that in any 3-part decomposition (minimum part $a$, exceptional set $s$, max cross-nondegree $`d`$), $a < 6(d+1)+2s$, forcing quadratically many missing cross edges; `THRESHOLD.md` proves $\le (1/4+o(1))n^2$ when three dense parts of size $t$ have outside size $`t+o(t)`$. The open step is eliminating general unbalanced/multipartite dense 6-critical graphs via regularity + critical-edge matching/rank bounds OR finding a dense 6-critical blow-up/gadget construction exceeding $n^2/4 + c n^2$.
- **Why promising:** Direct companion to `solved-conjectures`' ranked #29 result ($`k=9`$); sharply localized structural bottleneck already mapped; amenable to both regularity-method proof and homelab SAT/gadget counterexample search.
- **Claim status:** Verified unclaimed — labeled `claim-released` on `2026-12-24T00:18Z` (stale claim from Dec 12 released), 0 open PRs, 0 sibling/swarm overlap.

### 3. Erdős #1013(ii) — Consecutive Minimum Orders of Triangle-Free $`k`$-Chromatic Graphs
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/1013` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1368`
- **ProofAtlas rank:** None
- **Exact statement:** Let $`h_3(k)`$ be the minimum order of a finite simple triangle-free graph of chromatic number $k$. Prove (or disprove) that $\lim_{k\to\infty} h_3(k+1)/h_3(k) = 1$ (equivalently, chromatic-number plateaus have length $`o(h_3(k))`$).
- **Existing research files (`origin/research`):**
  - `research/erdos-1013-chromatic-ratio/` (21 files), including `README.md`, `PRIOR.md`, `palette.md`, `plateaus/README.md`, `plateaus/PROFILE.md`, `plateaus/OMISSIONS.md`, `plateaus/AUDIT.md`, `extensions/README.md`, `extensions/construction.md`, `extensions/lower.md`, `census.cpp`, `check.py`.
- **Remaining gap & obstacle:** `plateaus/README.md` proves a universal reciprocal-degree recoloring inequality on every optimal $`k`$-coloring and shows that decoupled shadow-test extensions (Omissions + Load analyzed separately) require $`\Omega(h_3(k))`$ vertices. Closing the ratio limit requires analyzing joint colorings of an extremal triangle-free $`k`$-chromatic graph $G$ and an attached $`o(h_3(k))`$-vertex triangle-free gadget $D$ (for instance via random bipartite attachment to independent sets, list-coloring/Kempe-chain coupling, or Mycielski-style sparse lifting).
- **Why promising:** Does not require determining the exact constant in $`h_3(k) = \Theta(k^2 \log k)`$; 21-file foundation already eliminated naive approaches and isolated the exact joint-coloring lever.
- **Claim status:** Verified unclaimed — labeled `claim-released` (`2026-12-12T16:56Z` handoff, Dec 14 sweep), 0 open PRs, 0 sibling/swarm overlap.

### 4. Erdős #168(ii) — Irrationality of Extremal $`\{m, 2m, 3m\}`$-Free Density $\rho$
- **Track:** Existing released-idle campaign
- **Erdős page:** `https://www.erdosproblems.com/168` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1362`
- **ProofAtlas rank:** None
- **Exact statement:** Let $`F(N)`$ be the maximum size of a subset of $`\{1, \dots, N\}`$ containing no $`\{m, 2m, 3m\}`$, and let $\rho = \lim_{N\to\infty} F(N)/N$ (existence proved by Graham–Spencer–Witsenhausen 1977; explicit series formula given by Li–Li–Yang, `https://arxiv.org/abs/2612.11149v1`, Dec 2026). Is $\rho$ irrational?
- **Existing research files (`origin/research`):**
  - `research/erdos-168-density/` (15 files), including `README.md`, `SOURCES.md`, `large-digits.md`, `digit-windows.md`, `exceptional.md`, `bounded-runs.md`, `two-scales.md`, `width.md`, `rational-orders.md`, `check.py`, `check_large_digits.py`.
- **Remaining gap & obstacle:** `research/erdos-168-density/` already proves any rational $\rho = A/B$ requires $B > 2^{10^{1000}}$ and gives a continued-fraction criterion reducing irrationality/transcendence to $r - 5p$ unbounded (or partial quotient $\ge 23$ infinitely often) along non-exceptional convergents $p/q, r/s$ of $\alpha = \log_2 3$. Because unboundedness of partial quotients of $\log_2 3$ is open, an unconditional proof needs a different route applied directly to the explicit Li–Li–Yang $2^{-a} 3^{-b}$ series (e.g., 2-adic/3-adic valuation growth, Baker/Mahler/Padé approximation, or Subspace Theorem / Ridout / Sturmian word complexity on the Beatty/smooth-lattice ordering).
- **Why promising:** The Dec 2026 Li–Li–Yang exact formula just opened this problem wide; 15 files of verified analysis and Python checkers are already staged on `origin/research`.
- **Claim status:** Verified unclaimed — explicitly released by Worker 5 on `2026-12-14T23:12Z` (>10 days idle), 0 open PRs, 0 sibling/swarm overlap.

### 5. Erdős #749 — Lower Density $\ge 1 - \varepsilon$ of $A+A$ with Uniformly Bounded Representations
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/749` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1353`
- **ProofAtlas rank:** None
- **Exact statement:** For every $\varepsilon > 0$, does there exist $A \subseteq \mathbb{N}$ such that the lower asymptotic density of $A + A$ is at least $1 - \varepsilon$ while $`(1_A * 1_A)(n) \le C(\varepsilon) < \infty`$ uniformly for all $n$?
- **Existing research files (`origin/research`):**
  - `research/erdos-749-lower-density/` (11 files): `README.md`, `transition.md`, `tower.md`, `scales.md`, `close-scales/README.md`, `close-scales/proof.md`, `close-scales/fibers.md`, `close-scales/audit.md`, `close-scales/check.py`, `check_scales.py`, `check_transition.py`.
- **Remaining gap & obstacle:** `close-scales/proof.md` covers terminal halves of all but $`O_d(K^{1-\theta})`$ of $K$ equally spaced logarithmic scales with bounded self-counts, and `scales.md` handles rapidly growing (squaring) scale sequences, while full equal-spacing unions still accumulate representation multiplicity linear in $K$. Closing #749 requires either a cross-scale thinning/LLL/Sidon-gluing construction keeping cross-shell sums uniformly bounded at density $1-\varepsilon$, or an additive-energy / Fourier lower bound showing near-full lower density forces unbounded representations.
- **Why promising:** Substantially more flexible than Erdős–Turán (#28) because an $`\varepsilon`$-fraction of uncovered integers may be sacrificed; 11 files of finite-scale machinery already built.
- **Claim status:** Verified unclaimed — labeled `claim-released` (`2026-12-12T14:57Z` release, Dec 14 sweep), 0 open PRs, 0 sibling/swarm overlap.

### 6. Erdős #585 — Maximum Edges Without Two Edge-Disjoint Cycles on the Same Vertex Set
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/585` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1110`
- **ProofAtlas rank:** None
- **Exact statement:** Determine the asymptotic order of $`\mathop{\mathrm{ex}}_{\mathrm{same}}(n)`$, the maximum number of edges in a simple $`n`$-vertex graph containing no two edge-disjoint cycles on the exact same vertex set. Current bounds: $`\Omega(n \log\log n)`$ (Pyber–Rödl–Szemerédi) $`\le \mathop{\mathrm{ex}}_{\mathrm{same}}(n) \le O(n \mathop{\mathrm{polylog}} n)`$ (Chakraborti–Janzer–Methuku–Montgomery, *Adv. Math.* 2025).
- **Existing research files (`origin/research`):**
  - `research/erdos-same-vertex-set-cycles/` (42 files), including `README.md`, `DENSITY-CRITICAL-PROFILE.md`, `HIGH-GIRTH-REPLACEMENT.md`, `EULER-TOUR-COVERS.md`, `HAMILTON-MODULES.md`, `BALANCED-QUOTIENT-PACKING.md`, `BIPARTITE-SPECTRAL-CERTIFICATE.md`, `FOUR-EDGE-CUTS.md`.
- **Remaining gap & obstacle:** Existing notes establish regular high-girth core extraction and path-cover counting lemmas. Closing the gap to $`\Theta(n \log\log n)`$ (or exceeding $`n \log\log n`$) requires tightening the sublinear-expander cycle-support matching step in CJMM (2025) down to average degree $`O(\log\log n)`$ or constructing a denser graph that permits 4-regular subgraphs yet avoids edge-disjoint identically-supported cycles.
- **Why promising:** Tight gap between $\log\log n$ and $\mathop{\mathrm{polylog}} n$ where modern expander/absorption techniques have high leverage, backed by 42 files of prior structural reductions.
- **Claim status:** Verified unclaimed — labeled `claim-released` (`2026-12-12T11:32Z` release, Dec 14 sweep), 0 open PRs, 0 sibling/swarm overlap.

### 7. Erdős #616 — Erdős–Hajnal–Tuza Local Transversal Problem (Span $`3r-3`$)
- **Track:** Existing `claim-released` campaign
- **Erdős page:** `https://www.erdosproblems.com/616` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/1019`
- **ProofAtlas rank:** None
- **Exact statement:** For $r \ge 3$, let $G$ be an $`r`$-uniform hypergraph in which every subfamily on at most $3r-3$ vertices has a common vertex. Determine the sharp upper bound on the global transversal number $`\tau(G)`$ as a function of $r$ (1991 bounds: $`\frac{3}{16}r + O(1) \le \max \tau(G) \le \frac{1}{5}r + O(1)`$).
- **Existing research files:**
  - `origin/research`: `research/erdos-hajnal-tuza-local-transversals/` (54 files: `README.md`, `EXPLICIT-GAP.md`, `FINITE-ROWS.md`, `AFFINE-ORDER-SHARPNESS-CRITERION.md`, `FOUR-SUBFAMILIES.md`, `HIGH-DEGREE-MINIMUM-CORES.md`, etc.).
  - `origin/main`: `results/erdos-616-local-transversals/` (10 files: proves unrestricted upper bound $`r/(5 + 10^{-8}) + O(1)`$ via linear-error row propagation).
- **Remaining gap & obstacle:** `origin/main` already beat the 1991 $r/5$ barrier; the entire remaining interval is $`[0.1875r, 0.2r)`$. Closing to the exact asymptotic constant requires either multi-row LP/flag-algebra/Helly improvements pushing the upper bound down to $3r/16$, or a new hypergraph/design lower-bound construction beating $3r/16$.
- **Why promising:** Proven breakthrough already landed on `main`, deep 54-file workspace on `origin/research`, very narrow quantitative gap.
- **Claim status:** Verified unclaimed — labeled `claim-released` and explicitly released `2026-12-24T19:33Z`, 0 open PRs, 0 sibling/swarm overlap.

### 8. Erdős #61 — Erdős–Hajnal Conjecture (ProofAtlas Rank #73)
- **Track:** Unclaimed ProofAtlas Top 500
- **Erdős page:** `https://www.erdosproblems.com/61` (status: `open`, 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/332`
- **ProofAtlas rank:** **#73** (`https://proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture`; collaboration packet `https://proofatlas.ai/collaboration/erdos-hajnal-conjecture/`)
- **Exact statement:** For every fixed finite simple graph $H$, does there exist $c_H > 0$ such that every $`n`$-vertex induced-$`H`$-free graph $G$ satisfies $\max(\alpha(G), \omega(G)) \ge n^{c_H}$?
- **Existing research files:**
  - `origin/research`: `research/erdos-hajnal/` (6 files: `README.md`, `sparse-reduction.md`, `free-lifts.md`, `iterated-lifts.md`, `limits-of-lifts.md`, `branching-trees.md`).
  - `origin/main`: `results/erdos-hajnal-lifts/` (6 files, PR `#2561` merged `2026-12-17`: equivalence of Erdős–Hajnal for each fixed $H$ with Nguyen's average-density purity condition).
- **Remaining gap & obstacle:** All 5-vertex graphs ($`P_5`$ by Nguyen–Scott–Seymour 2026) and all paths (Nguyen 2026) are known; `results/erdos-hajnal-lifts/` reduced each fixed $H$ to average-density purity. Open frontier begins at 6-vertex non-path graphs (notably $`C_6`$) and ambient termination of the selector-safe weighted recurrence mapped in ProofAtlas's collaboration packet.
- **Why promising:** Highest-ranked unclaimed Erdős conjecture in ProofAtlas Top 500 (#73), with both a freshly merged purity equivalence on `main` and a detailed ProofAtlas collaboration route map.
- **Claim status:** Verified unclaimed — issue `#332` idle since `2026-12-15T06:07Z`, PR `#2561` merged `2026-12-17T22:58Z`, 0 open PRs, 0 sibling/swarm overlap.

### 9. Erdős #1178 — Brown–Erdős–Sós Conjecture on Sparse Triple Systems (ProofAtlas Rank #262)
- **Track:** Unclaimed ProofAtlas Top 500
- **Erdős page:** `https://www.erdosproblems.com/1178` (status: `open`, 0 proof claims)
- **GitHub issue:** None yet (fresh unclaimed ProofAtlas target)
- **ProofAtlas rank:** **#262** (`https://proofatlas.ai/open-problems/#problem-brown-erdos-sos-conjecture-on-sparse-triple-systems`)
- **Exact statement:** For every fixed $k \ge 3$ and every $\varepsilon > 0$, does there exist $`N = N(k, \varepsilon)`$ such that every 3-uniform hypergraph on $n \ge N$ vertices with at least $\varepsilon n^2$ edges contains $k$ distinct edges whose union has at most $k+3$ vertices? Equivalently, $`\mathop{\mathrm{ex}}_3(n, \mathcal{F}(k+3, k)) = o(n^2)`$ for all $k \ge 3$ (the $r=3$ case of Erdős #1178: $`d_r(e) = (r-2)e + 3`$).
- **Existing research files:** None on `origin/main` or `origin/research` (completely fresh canvas).
- **Remaining gap & obstacle:** Settled for $k=3$ (Ruzsa–Szemerédi $`(6,3)`$ theorem); completely open starting at $k=4$ ($`\mathop{\mathrm{ex}}_3(n, \mathcal{F}(7,4)) = o(n^2)`$) and for general $k$. Known Behrend-type constructions give $`\Omega(n^2 e^{-c\sqrt{\log n}})`$ for $k=3$ without ruling out $`o(n^2)`$ for $k \ge 4$.
- **Why promising:** Top-300 ProofAtlas open Erdős problem completely untouched by `solved-conjectures` and all parallel swarms; minimal open case $`(7,4)`$ is an iconic, compact hypergraph-extremal target amenable to hypergraph regularity, additive-energy/Behrend obstructions, and container/absorption methods.
- **Claim status:** Verified unclaimed — no GitHub issue or PR, 0 files on `main`/`research`, 0 proof claims on `erdosproblems.com` excluded `#1178` only by NT-subject filter, 0 sibling/swarm overlap.

### 10. Erdős #28 — Erdős–Turán Conjecture on Additive Bases (ProofAtlas Rank #336, $500)
- **Track:** Unclaimed ProofAtlas Top 500
- **Erdős page:** `https://www.erdosproblems.com/28` (status: `open`, 0 proof claims, $500 prize)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/379`
- **ProofAtlas rank:** **#336** (`https://proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases`)
- **Exact statement:** For every $A \subseteq \mathbb{N}_0$ that is an asymptotic additive basis of order 2 ($`A+A`$ contains all sufficiently large integers), prove or disprove that $`r_A(n) = \#\{(a,b) \in A \times A : a+b=n\}`$ is unbounded as $n \to \infty$.
- **Existing research files:**
  - `origin/research`: `research/erdos-turan-additive-basis/` (15 files, including `README.md`, `SINGLE-SET.md`, `TARGET-MATCHING.md`, `MIXED-CARRIES.md`, `FINITE-PREFIX-COMPLEXITY.md`, `TRIANGULAR-STAGE-OBSTRUCTION.md`, plus 4 Lean files and 3 Python verifiers).
  - `origin/main`: `results/erdos-turan-additive-basis/` (7 files, PR `#2556` merged `2026-12-20`: proves conjecture for multiple-context-free numeral languages and quantitative mixed-representation bounds).
- **Remaining gap & obstacle:** Partial results on `main`/`research` resolve grammar-constrained bases and prove exponential carry branching in field-based bounded-representation models (`MIXED-CARRIES.md`), leaving general unstructured bases open (uncontrolled inter-stage carry cancellations).
- **Why promising:** High-prestige $500 Erdős prize + ProofAtlas #336 with 15 existing files of additive/carry-obstruction analysis and verified Lean/Python scaffolding.
- **Claim status:** Verified unclaimed — issue `#379` claim explicitly released `2026-12-20T16:35Z` after PR `#2556` merged, 0 open PRs, 0 sibling/swarm overlap.

### 11. Erdős #149 — Erdős–Nešetřil Strong Edge Coloring Conjecture (ProofAtlas Rank #447)
- **Track:** Unclaimed ProofAtlas Top 500
- **Erdős page:** `https://www.erdosproblems.com/149` (status: `falsifiable` [open], 0 proof claims)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/339`
- **ProofAtlas rank:** **#447** (`https://proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture`)
- **Exact statement:** For every finite simple graph $G$ of maximum degree $\Delta$, prove or disprove that its strong chromatic index $`\chi'_s(G) = \chi(L(G)^2)`$ satisfies $\chi'_s(G) \le \frac{5}{4}\Delta^2$ for even $\Delta$ and $\le \frac{5\Delta^2 - 2\Delta + 1}{4}$ for odd $\Delta$.
- **Existing research files:**
  - `origin/research`: `research/erdos-nesetril/README.md`, `strong-index.md` (2 files).
  - `origin/main`: `results/erdos-nesetril/` (4 files, PR `#2567` merged `2026-12-17`: component bounds, Peng–Wu center extensions, local fractional/neighborhood-cut bounds).
- **Remaining gap & obstacle:** Best general integral bound is $1.73\Delta^2$ (Davey et al., `https://arxiv.org/abs/2607.17421`); fractional relaxation is much closer to $5\Delta^2/4$. Even $\Delta = 4$ (conjectured 20 vs. known 21) remains open. Closing requires either integralizing fractional/local neighborhood-cut bounds (nibble/discharging) or constructing a finite counterexample (e.g. at $\Delta = 4$ or $`5`$).
- **Why promising:** ProofAtlas Top 500 (#447) falsifiable conjecture with both an ultra-concrete finite test case ($`\Delta = 4`$: 20 vs. 21) and continuous room to improve the $1.73\Delta^2$ constant using existing repo machinery.
- **Claim status:** Verified unclaimed — issue `#339` idle since `2026-12-15T06:27Z`, PR `#2567` merged `2026-12-17T22:50Z`, 0 open PRs, 0 sibling/swarm overlap.

### 12. Erdős #120 — Erdős Similarity Conjecture (ProofAtlas Rank #453, $100)
- **Track:** Unclaimed ProofAtlas Top 500
- **Erdős page:** `https://www.erdosproblems.com/120` (status: `open`, 0 proof claims, $100 prize)
- **GitHub issue:** `https://github.com/1337isnot1337/solved-conjectures/issues/532`
- **ProofAtlas rank:** **#453** (`https://proofatlas.ai/open-problems/#problem-erdos-similarity-conjecture`)
- **Exact statement:** Prove or disprove that for every infinite set $A \subseteq \mathbb{R}$, there exists a measurable set $E \subseteq \mathbb{R}$ of positive Lebesgue measure containing no nontrivial affine copy $x + tA$ ($`t \ne 0`$). It suffices to consider strictly decreasing null sequences $a_n \to 0$.
- **Existing research files:**
  - `origin/research`: `research/erdos-similarity/` (9 files: `README.md`, `OVERVIEW.md`, `SUMSETS.md`, `RATIO-LISTS.md`, `AUDIT.md`, `HANDOFF-687c9c5bbd-6.md`, `check_sumsets.py`, `check_lists.py`, `verify.py`).
  - `origin/main`: `results/erdos-120-similarity/` (5 files: two-summand avoidance theorem).
- **Remaining gap & obstacle:** Two-summand sets $X+Y$ are covered by `results/erdos-120-similarity/` and Ganz (`https://hexagonmath.org/abs/2612.05234v1`, Dec 2026), and $`\{2^{-n}\}`$ has a formal proof. `research/erdos-similarity/README.md` gives a sufficient covering condition for exceptional dilations and shows near-linear Hausdorff gauges + Fourier nullity alone fail to imply it. The single arbitrary monotone null sequence case ($`a_n \to 0`$ slowly, e.g. $1/n$ or sub-exponential) remains open.
- **Why promising:** ProofAtlas Top 500 (#453) + $100 Erdős prize, crisp real-analysis/combinatorial-covering formulation with explicit barrier notes already documented on `origin/research`.
- **Claim status:** Verified unclaimed — issue `#532` released `2026-12-15T03:45Z` (the `2026-12-24T19:05Z` comment was an external-source note on Ganz's two-summand preprint only), 0 open PRs, 0 sibling/swarm overlap.

---

## Collision & Exclusion Audit (Verified 2026-12-24)

None of the 12 targets above collide with any active session or known external resolution:

1. **Sibling megaswarm `2026-12-24-megaswarm-neon-subagents-on-solving-2d6a6ffb` (active GitHub claims posted):** Erdős `#36` (`#1278`), `#77` (`#2460`, ProofAtlas #309), `#107` (`#394`, ProofAtlas #195), `#528` (`#2462`), `#901` (`#1607`, ProofAtlas #391), `#1085` (`#2766`, ProofAtlas #100) — **all excluded**.
2. **Sibling megaswarm `2026-12-24-megaswarm-neon-subagents-on-solving-7322c762` (active `problems/p*` dirs created `17:57` local):** `#44, #50, #62, #70, #87, #201, #243, #257, #311, #317, #417, #479, #552, #596, #628` (Tihany, ProofAtlas #479), `#644, #685, #688, #734, #839, #864, #890, #912, #954, #1060, #1093, #1094, #1184` — **all excluded** (note: `#734` was also just screened by `@solver-13` in board `#8`, so `@coordinator` may want to steer `@solver-13` away from `#734`).
3. **Sibling megaswarm `2026-12-24-megaswarm-neon-subagents-on-solving-ca6a3986` (`prescreen_48.json`):** `#25, #51, #65, #84, #85, #153, #155, #195, #261, #264, #287, #307, #404, #411, #420, #430, #461, #467, #468, #475, #545, #567, #568, #584, #600, #647, #665, #667, #677, #686, #699, #700, #719, #810, #811, #835, #878, #879, #891, #933, #951, #1056, #1063, #1106, #1143, #1159, #1203, #1210` — **all excluded from our primary 12** (high-value `claim-released` campaigns `#567`, `#568`, `#811` are listed as reserve candidates in `targets_existing.json` in case concurrent local campaigns does not claim them).
4. **This swarm's active solvers (board `#7–#9`):** `@solver-4` (`#195`), `@solver-13` (`#734`), `@solver-10` (`#600`) — **all excluded**.
5. **External 2026-12-24 resolutions / full claims (per `origin/research:research/erdos-open-problem-screening/2026-12-24.md`, `resolutions-2026-12-24.md`, and issue comments):** `#98, #99, #124, #132, #167, #217, #272, #562, #670` (5D disproved), `#739, #918, #949, #1020, #1172` — **all excluded**.
6. **Additional zero-overlap Track A backups (if more slots open):** Erdős `#41` (`#1396`, $500, `research/erdos-41-infinite-b3/`), `#713` (`#1200`, $500, `research/erdos-713-bipartite-turan-exponents/`), `#1107` (`#1215`, `research/erdos-1107-powerful-sums/`).
