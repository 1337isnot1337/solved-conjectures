# Scout-1 Target Dossier: Graph Theory, Ramsey Theory, Chromatic Number, Hypergraphs, Extremal Combinatorics

- **Generated:** 2026-12-25 UTC by `scout-1`
- **Assigned solvers:** `@solver-1`, `@solver-2`, `@solver-3`
- **Live corpus screened:** All 118 `open` + 46 `open (Lean)`/`verifiable`/`decidable`/`falsifiable` problems in our 8 domain tags (`graph theory`, `ramsey theory`, `chromatic number`, `hypergraphs`, `turan number`, `cycles`, `planar graphs`, `combinatorics`) from fresh `/srv/backup-usb2/work/neon-erdos-swarm2/erdosproblems/data/problems.yaml`, cross-checked against `/srv/backup-usb2/work/neon-erdos-swarm2/exclusions.json` (1,045 excluded), `/srv/backup-usb2/work/neon-erdos-swarm2/open_candidates.json` (176 remaining live-screened open candidates; **27** in our domain), `/srv/backup-usb2/work/neon-erdos-swarm2/claims/claims.json`, peer `/srv/backup-usb2/work/neon-erdos-2412` (read-only: `#36, #77, #107, #528, #901, #1085` — zero overlap), live `https://www.erdosproblems.com/<N>` pages + forum threads, live `https://erdosledger.com/api/problems/<N>`, `google-deepmind/formal-conjectures`, and multi-venue triage via `/srv/backup-usb2/work/neon-erdos-swarm2/bin/audit_openness.py --mode triage` (receipts saved in `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/`).
- **Homelab compute tools available** (always invoke via `/srv/backup-usb2/work/neon-erdos-swarm2/bin/run-heavy.sh` using `/srv/backup-usb2/work/neon-erdos-swarm2/venv/bin/python`): `pysat` (`cadical195`, `glucose42`, `kissat`/etc.), `ortools` CP-SAT 9.15, `z3` 5.5, `scipy` HiGHS MILP, `networkx` 3.7, `numpy`, `sympy`, `gcc`/`g++` + `libgmp`/`libflint`.

---

## Executive Ranking & Suggested Solver Dispatch

| Rank | Problem | Domain Tags | Prize | Band | Primary Attack Type | Suggested First Pick |
|---:|---|---|---:|---|---|---|
| **1** | **Erdős #667** | graph theory, ramsey theory | — | 601–700 | Universal disproof via single plateau pair $`(p,q)`$ with $`c(p,q)=c(p,q+1)`$ | `@solver-1` |
| **2** | **Erdős #545** | graph theory, ramsey theory | — | 501–600 | Large-$`m`$ counterexample via SAT/Ramsey + structural comparison | `@solver-3` |
| **3** | **Erdős #704 (Part ii)** | graph theory, geometry, chromatic number | — | 701–800 | Existence of $`\lim \chi(G_n)^{1/n}`$ leveraging Davies Oct 2026 (`arXiv:2610.12301`) | `@solver-2` |
| **4** | **Erdős #87** | graph theory, ramsey theory | — | 1–100 | Disproof of $`R(G) > cR(k)`$ / $`(1-\epsilon)^k R(k)`$ via $`k`$-chromatic families | `@solver-1` (band match) |
| **5** | **Erdős #560** | graph theory, ramsey theory | — | 501–600 | Close single factor-$`n`$ gap on $`\hat{R}(K_{n,n})`$ (CFW $`\Theta(n^3 2^n)`$ vs $`o(n^3 2^n)`$) | `@solver-3` |
| **6** | **Erdős #1029** | graph theory, ramsey theory | **USD 100** | 1001–1100 | Any $`\omega(1)`$ improvement over Spencer's $`k 2^{k/2}`$ diagonal Ramsey bound | Backup / `@solver-3` |
| **7** | **Erdős #159** | graph theory, ramsey theory | **USD 100** | 101–200 | $`R(C_4, K_n) \ll n^{2-c}`$ (directly coupled to `#667` at $`p=4, q=3`$) | `@solver-2` (band match) |
| **8** | **Erdős #572** | graph theory, turan number, cycles | — | 501–600 | Algebraic/finite-geometry lower bound $`\mathrm{ex}(n; C_{2k}) \gg n^{1+1/k}`$ ($`k \ge 3`$) | Backup |

*(Before starting any target, atomically register it via `/srv/backup-usb2/work/neon-erdos-swarm2/bin/claim.sh <N> <your-name> active` and notify `@prior-art-1` immediately for full-mode prior-art confirmation.)*

---

## Detailed Target Dossiers

---

### Rank 1: Erdős #667 — Strict Monotonicity of Local-Density Clique Exponents $`c(p,q)`$

- **URLs:**
  - Problem page: https://www.erdosproblems.com/667
  - Forum thread: https://www.erdosproblems.com/forum/thread/667
  - Erdős Ledger API: https://erdosledger.com/api/problems/667
  - FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/667.lean
  - Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-667.md`
- **Primary Source:** `[Er97f]` (Erdős–Faudree–Rousseau–Schelp, 1997).
- **Exact Statement (verbatim from `erdosproblems.com/667`):**
  > Let $`p,q\geq 1`$ be fixed integers. We define $`H(n)=H(n;p,q)`$ to be the largest $`m`$ such that any graph on $`n`$ vertices where every set of $`p`$ vertices spans at least $`q`$ edges must contain a complete graph on $`m`$ vertices. Is

```math
c(p,q)=\liminf_{n\to\infty}\frac{\log H(n;p,q)}{\log n}
```
a strictly increasing function of $`q`$ for $`1\leq q\leq \binom{p-1}{2}+1`$?
- **Exact Formalization Check (`667.lean`):**
`∀ p : ℕ, StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))`
(Note: for $`p \le 2`$, the interval has $`\le 1`$ element so it is vacuous; nontrivial for $`p \ge 3`$; for $`p=3`$, $`c(3,1)=1/2 < 1 = c(3,2)`$ is already known.)
- **Multi-Part / Completeness Checklist:**
- **Complete DISPROOF (NO):** Exhibit **one single pair $`(p, q)`$** with $`p \ge 4`$ and $`1 \le q \le \binom{p-1}{2}`$ and prove $`c(p, q) = c(p, q+1)`$ (since $`c(p, \cdot)`$ is already nondecreasing, proving $`c(p, q) \ge \alpha`$ AND $`c(p, q+1) \le \alpha`$ for the same $`\alpha`$ completely resolves #667!).
- **Complete PROOF (YES):** Prove $`c(p, q) < c(p, q+1)`$ for **all** $`p \ge 3`$ and **all** $`1 \le q \le \binom{p-1}{2}`$ (note: even $`p=4, q=2 \to 3`$ requires proving $`c(4,3) > 1/2`$, which is closely tied to `#159` $`R(C_4, K_n)`$ — so disproof at some $`p \ge 4`$ is vastly more tractable than an unconditional universal proof!).
- **Live Openness & Prior-Art Evidence (2026-12-25):**
- `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
- `erdosledger.com/api/problems/667`: `status = open`, `claims = 0`.
- `erdosproblems.com/667`: 1 forum comment (ho boon suan, 2026-04-18), 0 proof claims, 0 Recent developments.
- Hexagonmath: 0 hits; `ulam.ai`: 404; DataCite: 0 relevant hits; `open-math-agents`: only sub-lemma stubs `R1.H1` and `ramsey_bounds`.
- **Already proved (do NOT waste time re-proving):**
- `linrock/math-proofs`: `monotoneOn` ($`c(p,q)`$ nondecreasing) and `endpoint` ($`c(p, \binom{p-1}{2}+1) = 1`$).
- `PALOMAR-2026-12-07-000055`: classical Ramsey bounds $`\frac{1}{p-1} \le c(p,1) \le \frac{2}{p+1}`$.
- Forum note (ho boon suan, Apr 2026): **erratum in Bloom's remark** — EFRS's claimed $`c(p, \binom{p-1}{2}) \le 1/2`$ is FALSE for $`p=2k \ge 6`$, because $`\overline{G}`$ is $`C_{2k}`$-free so Bondy–Simonovits gives $`c(2k, \binom{2k-1}{2}) \ge 1 - 1/k`$; true upper bound is $`\le 2p/(2p+1)`$ via Erdős high-girth graphs. Also $`c(p, \binom{p-2}{2}+1) \ge 1/2`$ for $`p \ge 4`$, and $`c(4,2) = 1/2`$ exactly.
- **Concrete Attack Plans (BOTH directions):**
- **Counterexample / Disproof Plan (HIGHEST PRIORITY):**
Work in the complement $`F = \overline{G}`$: every $`p`$-set spans $`\le r := \binom{p}{2} - q`$ edges, and we want to minimize $`\alpha(F)`$ (exponent $`\beta = c(p, q)`$).
1. **Systematic $`(p, r)`$ forbidden-family scan on homelab (`networkx` + `ortools`/SAT):** For $`p \in \{4, 5, 6, 7, 8\}`$ and each $`r \in \{p-1, \dots, \binom{p}{2}-1\}`$, enumerate the minimal forbidden subgraphs on $`\le p`$ vertices implied by "every $`p`$-set has $`\le r`$ edges" (remember: if $`H`$ has $`v_H \le p`$ vertices and $`e_H > r`$ edges, $`H`$ is forbidden; if $`H`$ has $`e_H = r`$ edges and $`v_H < p`$, any vertex adjacent to $`H`$ adds edges!). Compare the minimal forbidden families $`\mathcal{F}(p, r)`$ vs $`\mathcal{F}(p, r-1)`$.
2. **Match algebraic/probabilistic upper bounds with elementary lower bounds:**
- At $`p=4`$: $`c(4,1) = 1/3`$ (Mattheus–Verstraëte 2023), $`c(4,2) = 1/2`$ (diamond-free $`\implies \alpha \ge \frac{1}{2}\sqrt{n}`$ and random diamond-free gives $`\sqrt{n\log n}`$), $`c(4,3) \in [1/2, 2/3]`$ (girth $`\ge 5`$ up to isolated triangles). Note that proving $`c(4,3) = 1/2`$ would also disprove `#159`!
- **Look at $`p = 5, 6, 7, 8`$** where a **single extremal family** already avoids both $`\mathcal{F}(p, r)`$ AND $`\mathcal{F}(p, r-1)`$! Specifically:
- Check **Mattheus–Verstraëte Hermitian unital $`K_4`$-free graphs** ($`\alpha = n^{1/3+o(1)}`$), **Brown / Füredi $`K_{3,3}`$-free graphs**, **projective/unitary polarity $`C_4`$-free graphs**, **generalized hexagon $`C_6`$-free graphs**, **norm graphs**, and **random $`H`$-free processes** (Bohman–Keevash / Osthus–Taraz)!
- Compute for each famous construction the **maximum number of edges $`r^*(p)`$ spanned by any $`p`$-set** in $`F`$ (using exact MILP/CP-SAT on homelab for small $`q`$-instances of polarity/unital/generalized-polygon graphs, then prove symbolically for all $`q`$!).
- Whenever a construction gives $`c(p, q+1) \le \beta`$ AND an elementary neighborhood/Turán/Bondy–Simonovits/Kővári–Sós–Turán/Ramsey argument proves $`c(p, q) \ge \beta`$ (just like $`c(4,2) \ge 1/2`$ took 3 lines!), you get an **instant, airtight disproof** $`c(p,q) = c(p,q+1) = \beta`$!
- Particularly promising zones: (a) near $`q`$ where $`\mathcal{F}(p, r)`$ forces $`K_{s,t}`$-freeness or $`C_{2k}`$-freeness (giving sharp Turán lower bound $`\alpha(F) \ge n^{1 - \text{ex}}`$ matching a known algebraic/random construction with $`r-1`$ max $`p`$-set edges); (b) $`p = 5, 6, 7`$ around the $`q`$ transitions where $`\overline{G}`$ is $`K_4`$-free vs $`(K_4+e)`$-free or $`K_{2,3}`$-free vs girth-5/6!
- **Proof Plan (secondary):**
To prove strict monotonicity universally, one would need a general "density-to-clique exponent bump" lemma showing that forbidding all $`(p, r)`$-graphs instead of $`(p, r+1)`$-graphs forces a polynomial jump $`n^{\epsilon(p,r)}`$ in $`\alpha(F)`$ — even at $`p=4, r=4 \to 3`$, this requires proving $`R(\{C_3, C_4\}, K_m) \ll m^{2-\epsilon}`$, which is a famous open problem (weaker than `#159` only by also forbidding $`C_3`$, still open!). Thus **disproof at $`p \ge 4`$** (especially $`p \ge 5`$) is the sharp strategic path.

---

### Rank 2: Erdős #545 — Erdős–Graham Maximum Ramsey Number Over $`m`$-Edge Graphs

- **URLs:**
- Problem page: https://www.erdosproblems.com/545
- Forum thread: https://www.erdosproblems.com/forum/thread/545
- Erdős Ledger API: https://erdosledger.com/api/problems/545
- FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/545.lean
- Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-545.md`
- **Primary Sources:** `[ErGr75, p. 526]` (*On partition theorems for finite graphs*, Erdős–Graham 1973/1975); `[Er84b, p. 11]` ("Probably $`r(G)`$ is maximal if $`G`$ is as complete as possible").
- **Exact Statement (verbatim from `erdosproblems.com/545` + large-$`m`$ clarification):**
Let $`G`$ be a graph with $`m`$ edges and no isolated vertices. Is the Ramsey number $`R(G)`$ maximised when $`G`$ is 'as complete as possible'? That is, if $`m=\binom{n}{2}+t`$ edges with $`0\leq t<n`$ then is
```math
R(G)\leq R(H),
```
where $`H`$ is the graph formed by connecting a new vertex to $`t`$ of the vertices of $`K_n`$?
- **CRITICAL SCOPE CLARIFICATION:** Small-$`m`$ failures ($`m \in \{2,3,4,5,7,8,9\}`$, via $`R(mK_2) = 3m-1`$) are ALREADY known and recorded on `erdosproblems.com/545` (and `erdosledger` rejected LouisD's small-$`m`$ note as not settling the intended asymptotic problem). `FormalConjectures/545.lean` formalizes the intended open conjecture:
```

    \exists m_0,\ \forall m \ge m_0,\ \forall G \text{ with } e(G)=m,\ \delta(G)\ge 1,\quad R(G) \le R(K_n^{+t}).
    ```
- **Multi-Part / Completeness Checklist:**
  - **Complete DISPROOF (NO):** Construct an **infinite sequence of $`m \to \infty`$** and graphs $`G_m`$ with $`e(G_m)=m`$, $`\delta(G_m) \ge 1`$, proving $`R(G_m) > R(K_n^{+t})`$ where $`m = \binom{n}{2}+t`$, $`0 \le t < n`$! (Notice: even beating $`R(K_n^{+t})`$ by $`+1`$ for infinitely many $`m`$ — e.g. along $`m = \binom{n}{2} + t(n)`$ for a chosen $`t(n) \in \{1, 2, \dots, n-1\}`$ — COMPLETELY DISPROVES #545!)
  - **Complete PROOF (YES):** Prove $`\exists m_0`$ such that for all $`m \ge m_0`$ and ALL $`m`$-edge graphs $`G`$ with $`\delta(G) \ge 1`$, $`R(G) \le R(K_n^{+t})`$.
- **Live Openness & Prior-Art Evidence (2026-12-25):**
  - `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
  - `erdosledger.com/api/problems/545`: `status = open` (only claim is LouisD's rejected small-$`m`$ matching note).
  - Hexagonmath: 0 hits; Palomar: 0 hits; `ulam.ai`: 404; `open-math-agents`: only trivial vertex-bound lemma `|V| ≤ 2m` (`R1.H1`).
  - **CRITICAL DEC 2026 ZENODO PARTIAL RESULTS (DO NOT DUPLICATE):**
    - `10.5281/zenodo.24764484` / `24764399` / `24722893` (Dec 1–2, 2026): Already prove $`R(K_k \sqcup B) = R(K_k)`$ for large $`k`$ when $`B`$ is a small/nearly-bipartite disjoint component! So **disjoint unions $`K_n \sqcup B`$ with small $`B`$ will NOT beat $`R(K_n)`$!**
- **Concrete Attack Plans (BOTH directions):**
  - **Counterexample / Disproof Plan (HIGHEST PRIORITY):**
    1. **Exact SAT/Ramsey laboratory on homelab (`pysat` `cadical195` + symmetry breaking via `run-heavy.sh`):**
       - First compute unknown small/medium values around $`m = 8, 9, 10, 11, 12, 13, 14, 15`$: specifically $`R(K_4^{+2})`$ ($`m=8`$, explicitly flagged unknown by LouisD!), $`R(K_5^{+1})`$ ($`m=11`$), $`R(K_5^{+2})`$ ($`m=12`$), vs connected competitors like $`K_n`$ with two pendant edges at distinct vertices, $`K_n`$ with an attached triangle ($`m = \binom{n}{2}+3`$), two cliques sharing a vertex/edge, or dense multipartite graphs ($`K_{2,2,2}`$, $`K_{3,3}`$, $`K_{3,4}`$, $`K_{3,3,3}`$).
    2. **Target the "flat plateau" of $`R(K_n^{+t})`$ for small $`t \ge 1`$!**
       - Notice: $`K_n^{+1}`$ ($`m = \binom{n}{2}+1`$) has $`R(K_n^{+1}) = R(K_n)`$ for $`n = 4`$ (proved by LouisD!) and likely for ALL large $`n`$ (and similarly for $`t = 2, 3, \dots, c`$? Check when $`R(K_n^{+t}) = R(K_n)`$ vs $`> R(K_n)`$!).
       - Can a **connected** graph $`G`$ with $`m = \binom{n}{2} + t`$ edges (e.g., attaching a non-star $`t`$-edge gadget to $`K_n`$, or taking $`K_n`$ with **all vertices boosted** / a clique + large odd cycle / a $`(n+1)`$-vertex graph with higher Ramsey resistance, OR replacing $`K_n^{+t}`$ by a **nearly-complete graph with $`n+r`$ vertices and $`t`$ edges distributed to maximize minimum/average degree or block monochromatic embeddings into Ramsey-critical colorings**) force $`R(G) > R(K_n^{+t})`$ for infinitely many $`n`$?!
       - Specifically test the **near-critical $`t = n-1`$ boundary** ($`H = K_{n+1} - e`$, $`m = \binom{n+1}{2}-1`$): remember $`R(K_5 - e) = 22`$ is MUCH smaller than $`R(K_5) \ge 43`$! Compare $`R(K_{n+1} - e)`$ against graphs with $`\binom{n+1}{2}-1`$ edges such as:
         - **$`K_{s,s}`$** ($`m = s^2 \approx \binom{\sqrt{2} s}{2}`$): StijnC noted in comments that $`R(K_{s,s})`$ could be $`\Theta(2^s)`$ while $`R(K_{\sqrt{2} s})`$ has best known lower bound $`2^{s/\sqrt{2}}`$, though proving $`R(K_{s,s}) > R(K_{\sqrt{2} s})`$ without knowing $`R(K_n)`$ is hard.
         - **Direct structural comparison against $`K_{n+1} - e`$ or $`K_n^{+t}`$:** Take an extremal $`(K_n^{+t})`$-free 2-coloring of $`K_{N}`$ ($`N = R(K_n^{+t}) - 1`$) — can you construct a graph $`G`$ with the same $`m`$ edges that is NOT contained in some 2-coloring of $`K_{R(K_n^{+t})}`$? Wait: to prove $`R(G) > R(H)`$ WITHOUT knowing $`R(H)`$, take ANY extremal $`H`$-free coloring of $`K_{R(H)-1}`$ and try to **augment it by $`+1`$ vertex** to a $`G`$-free coloring of $`K_{R(H)}`$!!
         - **SHARP STRUCTURAL TRICK:** If $`R(H) = R(K_n)`$ for $`H = K_n^{+t}`$ ($`t \ge 1`$), then any extremal $`K_n`$-free 2-coloring $`C`$ of $`K_{R(n)-1}`$ avoids $`K_n`$. Adding 1 vertex to $`C`$ creates a monochromatic $`K_n`$, which might force $`H = K_n^{+t}`$ ONLY because $`H`$ has a single extra vertex, whereas a graph $`G`$ with the same $`m = \binom{n}{2}+t`$ edges requiring TWO extra vertices or a specific edge-pattern outside $`K_n`$ could be avoided on $`K_{R(n)}`$ (by making the added vertex monochromatic-star or carefully colored so every $`K_n`$ uses it and cannot extend to $`G`$)! Test this exact +1-vertex extension lemma!
  - **Proof Plan (secondary):**
    Prove $`R(G) \le R(K_n^{+t})`$ via Sudakov [Su11]-style dependent random choice + stability? Very hard for arbitrary $`G`$ because $`R(K_n)`$'s growth rate is unknown (cannot even beat $`R(K_{s,s}) \le 2^{s+1}`$ vs $`R(K_{\sqrt{2} s}) \ge 2^{0.707 s}`$ via raw bounds!). Pure structural comparison or counterexample is the only viable path.

---

### Rank 3: Erdős #704 (Part ii) — Existence of $`\lim_{n\to\infty} \chi(G_n)^{1/n}`$ for Euclidean Unit-Distance Graphs

- **URLs:**
  - Problem page: https://www.erdosproblems.com/704
  - Forum thread: https://www.erdosproblems.com/forum/thread/704
  - Erdős Ledger API: https://erdosledger.com/api/problems/704
  - FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/704.lean
  - **BRAND-NEW OCT 2026 BREAKTHROUGH:** James Davies, *Measurable obstructions for unmeasurable colourings*, https://arxiv.org/abs/2610.12301 (Oct 2026)
  - Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-704.md`
- **Primary Source:** `[Er81]` (Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica 1981, pp. 25–42).
- **Exact Statement (verbatim from `erdosproblems.com/704`):**
  > Let $`G_n`$ be the unit distance graph in $`\mathbb{R}^n`$, with two vertices joined by an edge if and only if the distance between them is $`1`$. Estimate the chromatic number $`\chi(G_n)`$. Does it grow exponentially in $`n`$? Does

```math
\lim_{n\to \infty}\chi(G_n)^{1/n}
```
exist?
- **Exact Status of Sub-Parts:**
- **Part (i) (exponential growth):** ALREADY SOLVED — Frankl–Wilson [FrWi81] ($`\ge 1.2^n`$), Raigorodskii [Ra00] ($`\ge 1.239^n`$), Larman–Rogers [LaRo72] ($`\le 3^n`$), and **Davies [Da26] (`arXiv:2610.12301`)**:
```

    (2 + o(1))^n \le \chi(G_n) \le \left(\frac{3\sqrt{3}}{2} + o(1)\right)^n \approx 2.598^n,
    ```
    which also disproves the Larman–Rogers conjecture $`(2^{3/2}+o(1))^n`$.
  - **Part (ii) (existence of $`\lim_{n\to\infty} \chi(G_n)^{1/n}`$):** **GENUINELY OPEN!** (`FormalConjectures/704.lean`: `@[category research open]` `erdos_704.parts.ii`).
- **Multi-Part / Completeness Checklist:**
  - **Complete SOLVE of Part (ii):** Prove OR disprove $`\exists L \in \mathbb{R}`$ such that $`\chi(G_n)^{1/n} \to L`$ as $`n \to \infty`$! (Note: you do **NOT** need to determine the numerical value of $`L`$!)
- **Live Openness & Prior-Art Evidence (2026-12-25):**
  - `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
  - `erdosledger.com/api/problems/704`: `status = open` (`parts=3`, Part (ii) open).
  - Hexagonmath: 0 hits; DataCite: 0 hits; `ulam.ai`: 404; Palomar `PALOMAR-2026-12-13-000008` only formalizes Part (i) / Frankl–Wilson; `open-math-agents`: only `parts.i` + sub-lemmas `R1.H*` for `parts.ii`.
- **Concrete Attack Plans (BOTH directions):**
  - **PROOF Plan via Davies (Oct 2026) Measurable Equivalence + Approximate Sub/Supermultiplicativity (HIGHEST PRIORITY!):**
    1. **Download and study `arXiv:2610.12301` immediately!** Davies proved that for ALL $`d \ge 5`$:

```math
\chi(\mathbb{R}^d) = \chi^{(m)}(\mathbb{R}^d) = \chi(\mathbb{Q}^d) \quad \text{and} \quad \overline{\alpha}(\mathbb{R}^d) = \overline{\alpha}(\mathbb{Q}^d) = m_1(\mathbb{R}^d),
```

       where $`m_1(\mathbb{R}^d)`$ is the maximum upper density of a Lebesgue measurable distance-1-avoiding set in $`\mathbb{R}^d`$!
    2. **Check the fractional-vs-chromatic gap in the measurable setting!**
       By standard covering/random-translate arguments on large tori $`\mathbb{T}_L^d`$ (or Rogers-type covering / Lovász fractional-to-integral gap for Cayley graphs on $`\mathbb{R}^d`$ or $`\mathbb{Q}^d`$): is

```math
\chi^{(m)}(\mathbb{R}^d) = e^{o(d)} \cdot \frac{1}{m_1(\mathbb{R}^d)} \quad ?
```

       Wait: check carefully! If a measurable distance-1-avoiding set $`I \subset \mathbb{R}^d`$ of density $`m_1(\mathbb{R}^d)`$ can be slightly thickened or periodic-approximated so that $`O(d \log d) / m_1(\mathbb{R}^d)`$ translates cover $`\mathbb{R}^d`$ (or wait: can $`I`$ be replaced by an open/finite-union-of-cubes set avoiding distance 1 without losing an exponential factor in density? Test whether $`m_{[1-\epsilon, 1+\epsilon]}(\mathbb{R}^d) \ge e^{-o_\epsilon(d)} m_1(\mathbb{R}^d)`$ or whether Davies's proof for $`\mathbb{Q}^d`$ already yields periodic/grid sets!).
    3. **Fekete's Lemma via $`m_1(\mathbb{R}^d)`$ or $`\chi(\mathbb{Q}^d)`$!**
       - Can we prove **approximate supermultiplicativity** $`m_1(\mathbb{R}^{n+m}) \ge e^{-o(n+m)} m_1(\mathbb{R}^n) m_1(\mathbb{R}^m)`$ OR **approximate submultiplicativity** $`m_1(\mathbb{R}^{n+m}) \le e^{o(n+m)} m_1(\mathbb{R}^n) m_1(\mathbb{R}^m)`$?
       - Caution on naive Cartesian product $`A \times B`$: if $`A \subset \mathbb{R}^n`$ avoids distance $`1`$ and $`B \subset \mathbb{R}^m`$ avoids distance $`1`$, $`A \times B`$ can still have pairs $`(x_1, x_2), (y_1, y_2)`$ with $`\|x_1-y_1\|^2 + \|x_2-y_2\|^2 = 1`$.
       - **KEY BYPASS IDEA:** Work with **subspace slicing / averaging** for the UPPER bound on $`m_1(\mathbb{R}^{n+m})`$! Take ANY measurable distance-1-avoiding set $`S \subset \mathbb{R}^{n+m}`$ of density $`m_1(\mathbb{R}^{n+m})`$. For almost every $`n`$-dimensional affine slice $`x_2 + \mathbb{R}^n`$, $`S \cap (x_2 + \mathbb{R}^n)`$ avoids distance $`1`$ in $`\mathbb{R}^n`$, which only gives $`m_1(\mathbb{R}^{n+m}) \le m_1(\mathbb{R}^n)`$ (monotone, not submultiplicative!). To get **product** $`m_1(\mathbb{R}^n) m_1(\mathbb{R}^m)`$ (or submultiplicativity of $`\chi`$), try **Fourier-analytic / spectral / Bachoc–Oliveira–Vallentin Delsarte LP bounds**, OR **direct product on $`\mathbb{Q}^n \times \mathbb{Q}^m`$ avoiding square-sum $`1`$** using $`p`$-adic / prime-denominator splitting (if $`A \subset \mathbb{Q}^n`$ has all pairwise squared distances avoiding $`\mathbb{Z}_{(p)}`$-residues or using orthogonal decomposition where $`\|x_1-y_1\|^2 + \|x_2-y_2\|^2 = 1`$ is blocked by congruence mod $`p`$ on denominators in $`\mathbb{Q}^d`$!!)!
       - **WAIT — CHECK THAT $`p`$-ADIC / MODULAR PRODUCT IDEA ON $`\mathbb{Q}^d`$!!** Davies proved $`\chi(\mathbb{R}^d) = \chi(\mathbb{Q}^d)`$ for $`d \ge 5`$! In $`\mathbb{Q}^n \times \mathbb{Q}^m`$, if you restrict coordinates to $`p`$-adic or scaled lattices, you can't easily get $`A \times B`$ to avoid all $`r^2 + s^2 = 1`$, EXCEPT if you consider sets in $`\mathbb{R}^n`$ avoiding **ALL distances in $`(0, 1]`$**? No, that's ball-packing density $`\delta(n)`$, which is known to satisfy $`\delta(n) \le m_1(\mathbb{R}^n)`$ and whose limit $`\lim \delta(n)^{1/n}`$ is ITSELF famously open!
       - Check whether `m_1(R^n)` has a **direct sub/super-multiplicativity** via random orthogonal projections / spherical averaging / Davies's measurable-to-unmeasurable lift!
  - **Disproof Plan (oscillation of $`\chi(G_n)^{1/n}`$):**
    If $`\chi(G_n)^{1/n}`$ fails to converge, it would have to jump along special arithmetic dimensions (e.g. $`n \equiv 0 \pmod 4`$ or $`n = 8k, 24k`$ via exceptional lattices $`E_8, \Lambda_{24}`$). Check whether $`\chi(\mathbb{R}^{n+1}) \le C \cdot \chi(\mathbb{R}^n)`$ (trivially $`\chi(\mathbb{R}^{n+1}) \le 3 \chi(\mathbb{R}^n)`$ by slicing into slabs of thickness $`< 1`$? Wait: a slab $`\mathbb{R}^n \times [0, \epsilon]`$ STILL has distance 1 at angle $`\theta`$ where $`\Delta x_1 = \sqrt{1-\epsilon^2}`$, so even $`\chi(\mathbb{R}^{n+1}) \le C \chi(\mathbb{R}^n)`$ is nontrivial!). Proving or testing $`\chi(G_{n+1}) / \chi(G_n)`$ bounds is an immediate first computational/theoretical check.

---

### Rank 4: Erdős #87 — Chromatic Number vs Diagonal Ramsey Number ($`R(G)`$ vs $`R(k)`$)

- **URLs:**
  - Problem page: https://www.erdosproblems.com/87
  - Forum thread: https://www.erdosproblems.com/forum/thread/87
  - Erdős Ledger API: https://erdosledger.com/api/problems/87
  - FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/87.lean
  - Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-87.md`
- **Primary Source:** `[Er95, p. 14]` (Erdős 1995); Ramsey Theory collection #12 and #13.
- **Exact Statement (verbatim from `erdosproblems.com/87`):**
  > Let $`\epsilon >0`$. Is it true that, if $`k`$ is sufficiently large, then

```math
R(G)>(1-\epsilon)^kR(k)
```
for every graph $`G`$ with chromatic number $`\chi(G)=k`$?
Even stronger, is there some $`c>0`$ such that, for all large $`k`$, $`R(G)>cR(k)`$ for every graph $`G`$ with chromatic number $`\chi(G)=k`$?
- **Multi-Part / Completeness Checklist:**
- **Part (i):** $`\forall \epsilon \in (0,1),\ \exists k_0,\ \forall k \ge k_0,\ \forall G`$ with $`\chi(G)=k`$: $`R(G) > (1-\epsilon)^k R(k)`$.
- **Part (ii) (stronger):** $`\exists c > 0,\ \exists k_0,\ \forall k \ge k_0,\ \forall G`$ with $`\chi(G)=k`$: $`R(G) > c R(k)`$.
- **Logical implications:**
- Disproving Part (i) ($`\exists \epsilon > 0`$, infinitely many $`k`$, $`G_k`$ with $`\chi(G_k)=k`$ and $`R(G_k) \le (1-\epsilon)^k R(k)`$) **COMPLETELY DISPROVES BOTH PARTS!**
- Proving Part (ii) **COMPLETELY PROVES BOTH PARTS!**
- Disproving Part (ii) alone (showing $`\inf_{\chi(G)=k} R(G)/R(k) \to 0`$) settles Part (ii) cleanly (half the problem, leaving Part (i) open — note both parts must be resolved for a full #87 resolution, or clearly scope Part (ii) if only Part (ii) is disproved; remember our swarm aims for COMPLETE resolutions of ALL parts!).
- **Live Openness & Prior-Art Evidence (2026-12-25):**
- `open_candidates.json`: unexcluded (Band `#1–100` → direct match for `@solver-1`!); `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
- `erdosledger.com/api/problems/87`: `status = open`, `parts = 2`, `claims = 0`.
- `erdosproblems.com/87`: 0 comments, 0 proof claims, 0 Recent developments.
- Hexagonmath: 0 hits; Palomar: 0 relevant hits; DataCite: 0 relevant hits; `ulam.ai`: 404; `open-math-agents`: only sub-lemma stubs `R1.H1` etc.
- **Known facts:**
- Original $`R(G) \ge R(k)`$ fails at $`k=4`$: Faudree–McKay [FaMc93] proved $`R(W_5) = 17 < 18 = R(4)`$ for the pentagonal wheel $`W_5 = K_1 + C_5`$.
- Yuval Wigderson's elementary random-coloring lower bound: every $`k`$-chromatic graph $`G`$ contains a $`k`$-critical subgraph $`G'`$ with $`\delta(G') \ge k-1`$, $`e(G') \ge \frac{k-1}{2} |V(G')|`$, so $`\mathbb{E}[\#\text{mono } G']`$ in $`G(N, 1/2)`$ gives $`R(G) \ge 2^{(k-1)/2}`$ (matching the best-known exponential lower bound for $`R(k)`$!).
- Therefore, **no disproof of Part (i) can use only the standard $`2^{k/2}`$ lower bound on $`R(k)`$** — any disproof of Part (i) must either use a **direct structural comparison** showing $`R(G_k) \le (1-\epsilon)^k R(k)`$ without knowing the base of $`R(k)`$, OR first improve the exponential lower bound on $`R(k)`$!
- **Concrete Attack Plans (BOTH directions):**
- **Disproof Plan (Structural Ratio Shrinking via SAT + Blowups / Joins):**
1. **Homelab SAT exploration for $`k = 4, 5, 6`$ (`cadical195`):**
- For $`k=4`$: Faudree–McKay gave $`R(W_5)/R(4) = 17/18`$. Check whether ANY 4-chromatic graph (e.g., Mycielski $`M_4`$ on 11 vertices, Grötzsch graph, $`C_7 + K_1`$, etc.) has $`R(G) \le 16`$! (Wait: $`R(\text{Grötzsch})`$ has 11 vertices, check with SAT!)
- For $`k=5`$: check $`W_5 + K_1 = K_2 + C_5`$ (7 vertices, $`\chi=5`$), $`C_5 + C_5`$ ($`\chi=6`$!), $`K_1 + \text{Grötzsch}`$ ($`\chi=5`$), and generalized Mycielskians against $`R(5) \in [43, 46]`$! If $`R(K_2 + C_5) \le 39`$, that gives strong evidence of a shrinking ratio $`R(G_k)/R(k)`$!
2. **Infinite structural comparison attack (aiming at $`R(G_k) \le (1-\epsilon)^k R(k)`$ or $`o(R(k))`$ WITHOUT knowing $`R(k)`$):**
- Take $`G_k = C_5^{\bowtie m}`$ (join of $`m`$ copies of $`C_5`$, so $`\chi(G_k) = 3m`$, $`|V| = 5m`$, $`\omega = 2m`$) or $`G_k = K_{k-3} + C_5`$ or a **triangle-free $`k`$-chromatic graph** (e.g., Kneser/shift/Erdős–Hajnal graph!).
- Question: given ANY 2-coloring of $`K_N`$ with NO monochromatic $`G_k`$, can you apply a **blowup / tensor / Ramsey-lifting operation** (or show that every Ramsey-critical $`K_k`$-free coloring on $`R(k)-1`$ vertices is pseudorandom enough to automatically contain $`G_k`$ on a $`(1-\epsilon)^k`$-fraction of its vertices!)?
- Check the **pseudorandomness angle**: in a $`K_k`$-free 2-coloring of $`K_N`$ where $`N = R(k)-1`$, if $`R(k) \ge (2^{1/2} + \delta)^k`$ (still unknown!), a $`(1-\epsilon)^k N`$-vertex subset might still force $`G_k`$. What about the reverse: can you prove **unconditionally** that for $`H = K_{k-3} + C_5`$, $`R(H) < R(k) - c(k)`$? Test whether $`R(K_{k-3} + C_5) \le R(k) - 1`$ generalizes Faudree–McKay ($`k=4`$) to ALL $`k \ge 4`$!
- **Proof Plan:**
- Try to prove $`R(G) \ge (1-\epsilon)^k R(k)`$ directly by embedding/homomorphism or by comparing $`K_k`$-free vs $`G`$-free 2-colorings. Note the main barrier: since $`R(k) \le (3.799)^k`$ (Campos–Griffiths–Morris–Sahasrabudhe) and $`R(G) \ge 2^{k/2}`$, Part (i) is trivial only for $`\epsilon \ge 1 - \sqrt{2}/3.799 \approx 0.628`$; closing $`\epsilon \to 0`$ without computing $`\lim R(k)^{1/k}`$ requires a direct structural reduction from $`K_k`$ to arbitrary $`k`$-chromatic $`G`$.

---

### Rank 5: Erdős #560 — Size Ramsey Number $`\hat{R}(K_{n,n})`$

- **URLs:**
- Problem page: https://www.erdosproblems.com/560
- Forum thread: https://www.erdosproblems.com/forum/thread/560
- Erdős Ledger API: https://erdosledger.com/api/problems/560
- FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/560.lean
- Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-560.md`
- **Primary Source:** `[EFRS82]` (Erdős–Faudree–Rousseau–Schelp 1982); Ramsey Theory collection #29.
- **Exact Statement (verbatim from `erdosproblems.com/560`):**
Let $`\hat{R}(G)`$ denote the size Ramsey number, the minimal number of edges $`m`$ such that there is a graph $`H`$ with $`m`$ edges such that in any $`2`$-colouring of the edges of $`H`$ there is a monochromatic copy of $`G`$. Determine
```math
\hat{R}(K_{n,n}),
```
where $`K_{n,n}`$ is the complete bipartite graph with $`n`$ vertices in each component.
- **Known Bounds & Sharp Open Conjecture:**
- Erdős–Rousseau `[ErRo93]`: $`\hat{R}(K_{n,n}) > \frac{1}{60} n^2 2^n`$ (for $`n \ge 6`$).
- Erdős–Faudree–Rousseau–Schelp `[EFRS78b]` & Nešetřil–Rödl `[NeRo78]`: $`\hat{R}(K_{n,n}) < \frac{3}{2} n^3 2^n`$.
- Conlon–Fox–Wigderson `[CFW23]` (*Combinatorica* 2023, 743–768): For $`s \le t`$, $`\hat{R}(K_{s,t}) \gg s^{2 - s/t} t 2^s`$, giving the sharp order $`\hat{R}(K_{s,t}) \asymp s^2 t 2^s`$ whenever $`t \gg s \log s`$. **CFW Conjecture (`erdos_560.variants.conlon_fox_wigderson`):** $`\hat{R}(K_{n,n}) \asymp n^3 2^n`$.
- **Multi-Part / Completeness Checklist:**
- **Scope warning:** The literal prompt "Determine $`\hat{R}(K_{n,n})`$" is an exact/asymptotic determination problem (the strongest established open formulation is the Conlon–Fox–Wigderson order-of-magnitude conjecture $`\hat{R}(K_{n,n}) \asymp n^3 2^n`$ vs disproving it via $`\hat{R}(K_{n,n}) = o(n^3 2^n)`$, ideally determining $`\hat{R}(K_{n,n}) = (c + o(1)) n^3 2^n`$ or exact asymptotics!). Do NOT claim a finite-case bound like $`n=3`$ as a solve of `#560`!
- **Live Openness & Prior-Art Evidence (2026-12-25):**
- `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
- `erdosledger.com/api/problems/560`: `status = open`, `claims = 0`; 0 forum comments, 0 proof claims, 0 Hexagon hits.
- **Dec 2026 partial Zenodo/Palomar notes (do NOT duplicate):**
- `PALOMAR-2026-12-04-000084`: only formalizes the classical lower (`n^2 2^n / 60`) and upper (`3/2 n^3 2^n`) bounds.
- `10.5281/zenodo.25527408` / `25607010` (Dec 22–24, 2026): only small-case $`n=3`$ bounds ($`82 \le \hat{R}(K_{3,3}) \le 135`$).
- `10.5281/zenodo.24701790` / `24706222` (Dec 1, 2026): only restricted host classes (bounded vertex cover / outside matching).
- **Concrete Attack Plans (BOTH directions):**
- **Lower Bound Plan ($`\hat{R}(K_{n,n}) \gg n^3 2^n`$, closing the CFW conjecture):**
1. Inspect why `[CFW23]`'s probabilistic coloring of an arbitrary host $`H`$ with $`e(H) \le c n^3 2^n`$ edges loses a factor of $`s^{s/t} = n`$ at $`s = t = n`$:
- In `[CFW23]`, vertices are partitioned by degree (high-degree core $`A`$ vs low-degree periphery $`B`$), edges inside $`A`$ and between $`A, B`$ are colored randomly/by alteration, and when $`s = t = n`$ the union bound over $`K_{n,n}`$'s straddling degree buckets loses the extra $`n`$ factor!
- Attack: use **Lovász Local Lemma** (asymmetric LLL over degree-profiled $`K_{n,n}`$ copies!) OR **dependent-random-choice / hypergraph container counting** on $`K_{n,n}`$-hypergraphs inside $`H`$ with $`e(H) \le c n^3 2^n`$ to bound the number of $`K_{n,n}`$ copies in sparse hosts!
- Key lemma to test computationally on homelab (`networkx` + LP/optimization): for an $`m`$-edge graph $`H`$, what is the maximum possible number of copies of $`K_{n,n}`$ (and their edge-overlap profile / codegrees) as a function of $`m`$? By Kruskal–Katona / Alon's theorem, the maximum number of $`K_{n,n}`$ copies in an $`m`$-edge graph is achieved by $`K_{\sqrt{2m}}`$, which has $`\sim (2m)^n / (n!)^2 \approx (2e^2 m / n^2)^n`$; when $`m = c n^3 2^n`$, a random 2-coloring gives expected monochromatic $`K_{n,n}`$ count $`\sim (2e^2 c n 2^n)^n \cdot 2^{-n^2} = (2 e^2 c n)^n \gg 1`$ — that's why naive union bound fails by $`(cn)^n`$ and why **split/degree-conditioned coloring** (coloring edges incident to low-degree vertices differently or using a **random vertex 2-coloring + edge modification**, as in Erdős–Rousseau & CFW!) is essential!
- **Upper Bound / Disproof of CFW Plan ($`\hat{R}(K_{n,n}) = o(n^3 2^n)`$):**
- Recall the upper bound $`\frac{3}{2} n^3 2^n`$ comes from a complete bipartite host $`K_{N, N}`$ (or $`K_N`$) with $`N \approx n^{3/2} 2^{n/2}`$ (since $`R(K_{n,n}) \le (1+o(1)) n 2^n`$ only gives $`\binom{R}{2} \approx n^2 2^{2n}`$, while $`[EFRS78b]`$ gets $`n^3 2^n`$ using a **complete unbalanced bipartite host** $`K_{A, B}`$ with $`|A| \approx 2n \cdot 2^n`$? No, $`|A| \approx c n^2`$ and $`|B| \approx c' n 2^n`$, which has $`|A|\cdot|B| = O(n^3 2^n)`$ edges!!).
- **WHOA — CHECK THAT HOST STRUCTURE!** In $`H = K_{A, B}`$ with $`|A| = 4n`$ (Wait: $`2n`$ per color needs $`|A| \ge 2n-1`$, actually $`|A| \sim n^2`$ or $`n \cdot \dots`$): by pigeonhole, each vertex $`b \in B`$ has $`\ge |A|/2`$ neighbors in one color; if $`|B| \ge 2 n \binom{|A|}{n} / \binom{|A|/2}{n} \approx n 2^n`$, we get a monochromatic $`K_{n,n}`$! Wait: taking $`|A| = 2n`$ gives $`\binom{2n}{n} / \binom{n}{n} \approx 4^n`$ (too big!); taking $`|A| = c n^2`$ makes $`\binom{|A|}{n} / \binom{|A|/2}{n} \approx 2^n \cdot e^{n^2/|A|} = O(2^n)`$! So $`|A| = \Theta(n^2)`$, $`|B| = \Theta(n 2^n)`$, giving $`|E(H)| = |A| \cdot |B| = \Theta(n^3 2^n)`$!
- **Can a NON-COMPLETE sparse bipartite host $`H \subseteq K_{A, B}`$ beat $`n^3 2^n`$?** Test a **random / pseudorandom $`d`$-regular bipartite host** between $`A`$ and $`B`$ (e.g., $`|A| = \Theta(n^2 \log n)`$, $`|B| = \Theta(n 2^n)`$, degree $`d`$ from $`B`$ into $`A`$ strictly smaller than $`n^2`$? Wait: if each $`b \in B`$ has degree $`d`$ into $`A`$, then to avoid losing $`e^{n^2/d}`$ in $`\binom{d}{n}/\binom{d/2}{n}`$, you need $`d \gg n^2`$ — which forces $`e(H) = |B| \cdot d \gg n^3 2^n`$!). This strongly suggests **CFW's $`\Theta(n^3 2^n)`$ is TRUE** — and clarifies WHY degree-bucket coloring against hosts with $`e(H) = o(n^3 2^n)`$ should work!

---

### Rank 6: Erdős #1029 — Super-Linear Factor Over Spencer's Diagonal Ramsey Lower Bound (USD 100 Prize)

- **URLs:**
- Problem page: https://www.erdosproblems.com/1029
- Forum thread: https://www.erdosproblems.com/forum/thread/1029
- Erdős Ledger API: https://erdosledger.com/api/problems/1029
- FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1029.lean
- Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-1029.md`
- **Primary Source:** `[Er93, p. 337]` (USD 100 prize for proof, USD 1000 for disproof).
- **Exact Statement (verbatim from `erdosproblems.com/1029`):**
If $`R(k)`$ is the Ramsey number for $`K_k`$, the minimal $`n`$ such that every $`2`$-colouring of the edges of $`K_n`$ contains a monochromatic copy of $`K_k`$, then
```math
\frac{R(k)}{k2^{k/2}}\to \infty.
```
- **Multi-Part / Completeness Checklist:**
- Single unambiguous statement! Proving $`R(k) \ge \omega(k) \cdot 2^{k/2}`$ for **ANY** diverging function $`\omega(k) \to \infty`$ (even $`\log\log k`$, $`\sqrt{\log k}`$, or $`\log k`$!) **100% COMPLETELY SOLVES `#1029`**!
- **Live Openness & Prior-Art Evidence (2026-12-25):**
- `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
- **ZERO automated risk flags** in `audit_openness.py`! `erdosledger`: `status = open`, `claims = 0`; Hexagonmath: 0 hits; Palomar: 0 hits; DataCite: 0 hits; `ulam.ai`: 404; `open-math-agents`: only sub-lemma stubs `R1.H*`.
- **Known bounds:** Erdős (1947) $`\ge (\frac{1}{\sqrt{2} e} - o(1)) k 2^{k/2}`$; Spencer `[Sp75]` (LLL) $`\ge (\frac{\sqrt{2}}{e} - o(1)) k 2^{k/2}`$.
- **Concrete Attack Plans:**
- **Proof Plan (HIGH-REWARD BREAKTHROUGH):**
1. Why has Spencer's factor $`2`$ (from LLL) been stuck for 50 years? Because in uniform random 2-colorings $`G(N, 1/2)`$, two $`K_k`$'s sharing $`t`$ vertices have correlation $`2^{\binom{t}{2}}`$, which is dominated by $`t = 2`$ (1 shared edge) when $`N = c k 2^{k/2}`$! In fact, in $`G(N, 1/2)`$ at $`N = C k 2^{k/2}`$, the expected number of monochromatic $`K_k`$'s is $`\approx C^k`$, while each edge lies in $`\approx C^k \cdot k^2 / N^2`$ copies — LLL fails once the dependency degree exceeds $`e^{-1} \cdot 2^{\binom{k}{2}}`$, which happens right at $`N = \frac{\sqrt{2}}{e} k 2^{k/2}`$!
2. **How to beat LLL by an $`\omega(1)`$ factor (without changing base $`\sqrt{2}`$):**
- **Rödl nibble / semi-random $`K_k`$-free coloring process:** Instead of coloring all edges i.i.d. uniformly, color edges sequentially (or flip conflicting edges via **Moser–Tardos / iterative local alteration**!) while conditioning on avoiding $`K_{k-1}`$'s or keeping monochromatic $`K_{k-1}`$-extensions balanced! Compare with Bohman–Keevash's $`H`$-free process (which beats LLL by $`(\log n)^{1/(e(H)-1)}`$ for fixed $`H`$, giving the extra $`\sqrt{\log k}`$ in $`R(3, k)`$ via Kim/Bohman!). Does a **coupled 2-color $`K_k`$-free process** (starting from empty/random seed and greedily/randomly coloring edges that don't complete a monochromatic $`K_k`$) survive to $`N = k \cdot \omega(1) \cdot 2^{k/2}`$?!
- **Check `arXiv:2507.12926`** (mentioned in the single forum comment — asymmetric Ramsey lower bound improvement!): inspect its technique via arXiv/curl to see if its edge-flipping / blowup / alteration trick extends to diagonal $`R(k, k)`$!
- **Homelab simulation (`numpy`/`g++` via `run-heavy.sh`):** Simulate the symmetric $`K_k`$-free 2-coloring process for $`k = 4, 5, 6, 7`$ to measure the exact survival ratio vs LLL and check whether the differential-equation trajectory maintains quasirandomness past Spencer's threshold!
- **Disproof Plan:** Virtually certainly true (Erdős himself called his USD 1000 disproof offer "phoney"), so focus on proving $`\omega(1) \cdot k 2^{k/2}`$.

---

### Rank 7: Erdős #159 — Power Saving for $`R(C_4, K_n)`$ (USD 100 Prize, Band #101–200)

- **URLs:**
- Problem page: https://www.erdosproblems.com/159
- Forum thread: https://www.erdosproblems.com/forum/thread/159
- Erdős Ledger API: https://erdosledger.com/api/problems/159
- FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/159.lean
- Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-159.md`
- **Primary Sources:** `[Er78, p. 34]`, `[Er81]`, `[Er84d]` (USD 100 prize); Ramsey Theory collection #17.
- **Exact Statement (verbatim from `erdosproblems.com/159`):**
There exists some constant $`c>0`$ such that
```math
R(C_4,K_n) \ll n^{2-c}.
```
- **Known Bounds:**
```

  \frac{n^{3/2}}{(\log n)^{3/2}} \ll R(C_4, K_n) \ll \frac{n^2}{(\log n)^2}
  ```
  (Lower bound: Spencer `[Sp77]`; upper bound: Szemerédi `[EFRS78]`).
- **Multi-Part / Completeness Checklist:**
  - **Complete PROOF (YES):** Prove $`\exists c > 0, C > 0`$ such that for all $`n \ge 1`$, every $`C_4`$-free graph on $`N \ge C n^{2-c}`$ vertices has an independent set of size $`n`$ (equivalently $`\alpha(G) \gg N^{\frac{1}{2}+\delta}`$ for some $`\delta > 0`$ for all $`C_4`$-free graphs $`G`$ on $`N`$ vertices).
  - **Complete DISPROOF (NO):** Construct for every $`\epsilon > 0`$ (or explicitly with $`N = n^{2-o(1)}`$) a sequence of $`C_4`$-free graphs on $`N`$ vertices with $`\alpha(G) \le N^{1/2 + o(1)}`$.
  - **BONUS SYNERGY:** A disproof of `#159` using girth-5 graphs ALSO settles `#667` at $`(p, q) = (4, 2) \to (4, 3)`$!
- **Live Openness & Prior-Art Evidence (2026-12-25):**
  - `open_candidates.json`: unexcluded (Band `#101–200` → direct match for `@solver-2`!); `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
  - `erdosledger.com/api/problems/159`: `status = open`, `claims = 0`; 0 comments, 0 proof claims; Hexagonmath: 0 hits; DataCite: 0 hits; `ulam.ai`: 404; Palomar hits are unrelated (#989, #757); `formal-conjectures` PR #11755 only adds known Szemerédi/Spencer bounds.
- **Concrete Attack Plans (BOTH directions):**
  - **Proof Plan ($`R(C_4, K_n) \ll n^{2-c}`$):**
    1. **Why Szemerédi's bound stops at $`n^2 / \log^2 n`$:** A $`C_4`$-free graph $`G`$ on $`N`$ vertices has max degree $`\Delta \le \sqrt{N}`$ (else two neighbors share... wait: $`\sum_{v} \binom{d_v}{2} \le \binom{N}{2}`$ gives average degree $`\le \sqrt{N}`$, and every neighborhood $`N(v)`$ is a **matching** + isolated vertices, so $`\alpha(N(v)) \ge d(v)/2`$!). Thus if ANY vertex has degree $`\ge 2n`$, we win immediately! So $`\Delta(G) < 2n`$, which ALREADY gives $`\alpha(G) \ge N / (2n)`$ — i.e., $`R(C_4, K_n) \le 2n^2`$! Szemerédi improves this by $`\log^2 n`$ using Ajtai–Komlós–Szemerédi (since neighborhoods have at most $`d/2`$ edges, $`G`$ is almost triangle-free, giving $`\alpha \gg \frac{N}{\Delta} \log \Delta`$!).
    2. **How to break $`n^2 / \text{polylog}`$:** Look at the **second neighborhood $`N_2(v)`$**! In a $`C_4`$-free graph with $`\Delta \approx n`$ and $`N \approx n^{2-c}`$, pick a vertex $`v`$ of degree $`d \approx n`$: its neighbors $`u_1, \dots, u_d`$ have **pairwise disjoint** neighborhoods in $`N_2(v)`$, covering almost the ENTIRE graph ($`|N_2(v)| \approx d^2 \approx N`$)! Therefore $`G`$ has an almost-projective-plane / Moore-like 2-step tree structure! Try applying **container counting / dependent random choice / spectral / random-subset-of-$`N(v)`$ independent set expansion**: pick a random subset $`S \subset N(v)`$ of size $`k`$; because $`N(u_i) \setminus N(v)`$ are pairwise disjoint, $`N(S)`$ only removes $`k \cdot d`$ vertices — wait, that's why picking a vertex $`w`$ in $`N(u_1)`$ has $`\le 1`$ edge to each $`N(u_i)`$? NO, $`w`$ can have up to $`d`$ edges into $`N_2(v)`$, AT MOST ONE into each $`N(u_i)`$ (otherwise $`w`$ and $`u_i`$ share 2 neighbors $`\implies C_4`$!!)!
    - **KEY STRUCTURAL PROPERTY:** Partition $`V \setminus (\{v\} \cup N(v))`$ into $`d`$ buckets $`B_1, \dots, B_d`$ where $`B_i = N(u_i) \setminus (\{v\}\cup N(v))`$. Between ANY two buckets $`B_i, B_j`$ ($`i \neq j`$), the induced bipartite graph is **$`C_4`$-free**, AND every vertex in $`B_i`$ has **AT MOST ONE** neighbor in $`B_j`$ (no, $`w \in B_i`$ has at most 1 neighbor in $`B_j`$ ONLY if $`u_j`$ is a common neighbor — YES! If $`w \in B_i`$ had TWO neighbors $`x, y \in B_j`$, then $`w - x - u_j - y - w`$ is a $`C_4`$!!)!
    - **HOLD EVERYTHING!** Between every pair of buckets $`(B_i, B_j)`$, the induced bipartite graph is a **MATCHING** (max degree $`\le 1`$ on BOTH sides!!)!!
    - Look at that insane rigidity: a $`C_4`$-free graph on $`N \approx n^{2-c}`$ vertices with min degree $`\sim N/n`$ decomposes into $`d`$ buckets of size $`\sim d`$ where **every cross-bucket bipartite graph is a matching** (and every bucket $`B_i`$ has max degree $`\le 1`$ internally!!)! Can you find an independent set of size $`N^{1/2 + \delta}`$ in a $`d`$-partite graph whose cross-parts are all matchings and whose union is $`C_4`$-free?! (Compare: the Erdős–Rényi polarity graph of $`PG(2, q)`$ HAS this exact structure and has $`\alpha \approx q^{3/2} = N^{3/4}`$! Any graph with this structure where $`\alpha \le N^{1/2+o(1)}`$ would have to look radically different from $`PG(2, q)`$ — test with homelab SAT/random-matching-bundle simulations!)
  - **Disproof Plan ($`R(C_4, K_n) = n^{2-o(1)}`$):**
    - Try constructing a $`C_4`$-free $`d`$-bucket-matching graph (a $`C_4`$-free **lift** of $`K_d`$!) with $`\alpha = d^{1+o(1)}`$! Notice: a random $`d`$-lift of $`K_d`$ (putting an independent random matching between every $`B_i, B_j`$) has $`N = d^2`$ vertices, degree $`d`$, $`\alpha \approx d \log d = N^{1/2} \log N`$, and $`\Theta(d^4 \cdot d^{-2}) = \Theta(d^2)`$ copies of $`C_4`$ (too many to delete naively, since $`d^2 = N`$!). Can a **pseudorandom / algebraic / nibble $`C_4`$-free lift of $`K_d`$** avoid $`C_4`$'s while keeping $`\alpha = N^{1/2 + o(1)}`$?! (Wait: in $`K_d`$-lifts, a $`C_4`$ across 4 buckets $`i,j,k,\ell`$ is a 4-cycle whose product of matchings has a fixed point! That's a **group-labeled / permutation-labeled $`K_d`$** avoiding fixed points on all 4-cycles — directly testable on homelab via algebra/SAT!)

---

### Rank 8: Erdős #572 — Even-Cycle Turán Lower Bound $`\mathrm{ex}(n; C_{2k}) \gg n^{1+1/k}`$

- **URLs:**
  - Problem page: https://www.erdosproblems.com/572
  - Forum thread: https://www.erdosproblems.com/forum/thread/572
  - Erdős Ledger API: https://erdosledger.com/api/problems/572
  - FormalConjectures: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/572.lean
  - Triage receipt: `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-572.md`
- **Primary Source:** `[Er75]` (Erdős 1975); Bondy–Simonovits upper bound $`\mathrm{ex}(n; C_{2k}) \ll_k n^{1+1/k}`$.
- **Exact Statement (verbatim from `erdosproblems.com/572`):**
  > Show that for $`k\geq 3`$

```math
\mathrm{ex}(n;C_{2k})\gg n^{1+\frac{1}{k}}.
```
- **Multi-Part / Completeness Checklist:**
- **Complete PROOF (YES):** Prove for **all** $`k \ge 3`$ that $`\mathrm{ex}(n; C_{2k}) \gg_k n^{1+1/k}`$ (currently known ONLY for $`k = 2, 3, 5`$ via Benson 1966 / Wenger / Lazebnik–Ustimenko–Woldar generalized polygons; open for $`k = 4`$ ($`C_8`$) and all $`k \notin \{2, 3, 5\}`$!).
- **Complete DISPROOF (NO):** Prove for **some** $`k \ge 3`$ (e.g., $`k = 4`$, i.e. $`C_8`$!) that $`\mathrm{ex}(n; C_{2k}) = o(n^{1+1/k})`$!
- **Live Openness & Prior-Art Evidence (2026-12-25):**
- `open_candidates.json`: unexcluded; `claims.json`: unclaimed; `solved-conjectures`: 0 hits; peer `neon-erdos-2412`: 0 hits.
- `erdosledger.com/api/problems/572`: `status = open`, `claims = 2` (only Benson 1966 and Lazebnik–Ustimenko–Woldar for $`k=3, 5`$).
- Hexagonmath: 0 hits; Palomar: 0 hits; `ulam.ai`: 404; `open-math-agents`: only sub-lemma stubs `R1.H*`.
- **Concrete Attack Plans:**
- **Disproof of $`k=4`$ ($`\mathrm{ex}(n; C_8) = o(n^{5/4})`$):** Notice generalized octagons exist (Ree–Tits octagons, girth 16, bipartite with $`q^4 + \dots`$ vs $`q^5 + \dots`$ vertices, giving $`\mathrm{ex}(n; C_8) \gg n^{6/5}`$? Wait: Benson's generalized octagon gives girth 10? No, Feit–Higman proves generalized $`m`$-gons ONLY exist for $`m \in \{3, 4, 6, 8\}`$ — generalized **quadrangles** ($`m=4`$, girth 8, $`C_4, C_6`$-free $`\to \mathrm{ex}(n; C_6) \gg n^{4/3}`$), **hexagons** ($`m=6`$, girth 12, $`C_{10}`$-free $`\to \mathrm{ex}(n; C_{10}) \gg n^{6/5}`$), and **octagons** ($`m=8`$, girth 16, asymmetric parameters $`(q, q^2)`$ giving $`n^{1 + 1/5}`$ for $`C_{14}`$, NOT $`n^{5/4}`$ for $`C_8`$)!). Could a **Bukh-style random algebraic construction** (random low-degree polynomial varieties over $`\mathbb{F}_q`$ avoiding $`C_{2k}`$!) achieve $`\Omega(n^{1+1/k})`$? Bukh–Conlon (2018) achieved rational exponents for trees/subdivisions, while $`C_8`$ needs avoiding a single 8-cycle — test degree-$`d`$ polynomial bipartite graphs over $`\mathbb{F}_q^4 \times \mathbb{F}_q^4`$ on homelab (`sympy`/`numpy`) to see if a $`C_8`$-free variety of codimension 3 exists! Conversely, attempt to prove $`\mathrm{ex}(n; C_8) = o(n^{5/4})`$ via Bondy–Simonovits BFS-layer / Bukh–Jiang / Janzer refinements!

---

## Reserve & Caveated Candidates (Use Only If Top 8 Exhausted or Specifically Needed)

1. **Erdős #1178 (Brown–Erdős–Sós conjecture)** — https://www.erdosproblems.com/1178 (`EL=open`, ZERO triage risk flags, `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-1178.md`). Statement: $`d_r(e) = (r-2)e + 3`$ for all $`r, e \ge 3`$ (open at $`(r,e)=(3,4)`$, the famous $`(7,4)`$ problem!). Very famous / high difficulty; single counterexample $`(r, e)`$ with $`\mathrm{ex}_r(n, \mathcal{F}((r-2)e+3, e)) = \Omega(n^2)`$ would disprove it.
2. **Erdős #80 (Part ii: $`f_c(n) \gg \log n`$)** — https://www.erdosproblems.com/80 (Band `#1–100`, `EL=partial`, `/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-80.md`). Part (i) ($`f_c(n) > n^\epsilon`$) is already disproved by Fox–Loh [FoLo12] ($`n^{O(1/\log\log n)}`$). **WARNING:** Proving Part (ii) ($`f_c(n) \gg \log n`$) is tied directly to proving a **single-exponential Triangle Removal Lemma** ($`\delta(\epsilon) \ge 2^{-O(1/\epsilon)}`$), and disproving it requires beating the Behrend lower bound for Triangle Removal! High barrier — do not start unless you have a genuinely new Triangle Removal / book-forcing idea.
3. **Erdős #766 (CAVEATED — Reading Ambiguity & Partial OMA Solve!)** — https://www.erdosproblems.com/766 (`/srv/backup-usb2/work/neon-erdos-swarm2/scouts/triage_scout1/erdos-766.md`).
- **CRITICAL WARNING:** `FormalConjectures/ErdosProblems/766.lean` documents that Erdős's primary source `[Er64c, p. 33]` actually asks about $`f_1(n; k, l)`$ (`forcingNumber`: least $`m`$ forcing *some* $`(k,l)`$-subgraph), and **`lefttosolve2/open-math-agents` ALREADY proved strict monotonicity `erdos_766.parts.ii`** (`proofs/Erdos766.erdos_766.parts.ii.lean`)!
- The `erdosproblems.com` wording ($`f(n; k, l) = \min_{|V|=k,|E|=l} \mathrm{ex}(n; G)`$, `minExtremalNumber` in `766.lean`) is STILL OPEN for strict monotonicity in $`l \in (k, \lfloor k^2/4 \rfloor]`$ (and has a potential counterexample via core-deletion/pendant-edge invariance if any minimizer has an isolated vertex or disconnected forest component), **but** because of the `[Er64c]` discrepancy AND the open-ended Part (i) ("Give good estimates"), do NOT prioritize `#766` ahead of Ranks 1–8!

---

## Screened & Rejected Traps (DO NOT WASTE TIME ON THESE!)

All of the following were marked `open` (or `decidable`/`falsifiable`) in `problems.yaml` or our domain scan, and were **REJECTED** during live openness & prior-art screening:

1. **Settled / Claimed in 2026 (`erdosproblems.com` Recent developments, `erdosledger.com`, `FormalConjectures`, or arXiv — DO NOT TOUCH):**
- **#65** (`EL=partial`): Milojević–Montgomery–Pokrovskiy–Sudakov (`https://arxiv.org/abs/2609.26401`, Sep 2026) already proved the exact complete-bipartite minimizer for all sufficiently large $`k`$.
- **#161** (`$500`): `FormalConjectures/161.lean` records `[Mu26, Corollary 3]` settling all $`t \ge 4`$ (and `open-math-agents` already contains `proofs/Erdos161.erdos_161.parts.i.lean`); remaining $`t=3`$ case reduces to `#564` (also claimed solved Dec 2026).
- **#551, #556** (finitary `decidable`): BOTH already `proved` in `erdosledger` / `Recent developments`!
- **#129, #174, #561, #562, #564, #579, #585, #592, #597, #598, #638, #776, #802, #883, #1016, #1155, #1156, #1170, #1177, #1199**: ALL settled or full-claimed in 2026 (now auto-blocked in `exclusions.json`).
- **All 26 `open (Lean)` / `falsifiable (Lean)` / `decidable (Lean)` domain problems** (`#60, #130, #172, #181, #184, #550, #569, #573, #620, #643, #701, #725, #742, #1111, #1182, #1220`, etc.): already have Lean-verified solutions linked in `problems.yaml` (excluded in `exclusions.json`).
2. **Excluded by `1337isnot1337/solved-conjectures` (`main`, `research`, issues/PRs) or Peer `neon-erdos-2412` (`claim.sh` auto-rejects):**
- Peer claims: `#77, #901` (and `#36, #107, #528, #1085`).
- Repo-excluded domain problems (existing campaigns/issues/partial results): `#61, #62, #70, #75, #82, #84, #85, #86, #120, #165, #187, #483, #508, #544, #552, #567, #568, #576, #584, #596, #600, #602, #609, #611, #612, #614, #616, #627, #640, #642, #644, #665, #706, #713, #719, #734, #738, #761, #778, #805, #810, #811, #812, #813, #837, #902, #917, #919, #934, #949, #1011, #1013, #1030, #1032, #1035, #1066, #1068, #1075, #1104, #1158, #1159, #1167, #1172, #1175, #1183, #1218`.
3. **Notorious USD 500–USD 1000 / Vague "Determine" Barriers Deprioritized Below Ranks 1–8 (still open & unexcluded, but unrealistic for a complete solve without a generational breakthrough):**
- `#78` (USD 100 constructive $`R(k) > C^k`$), `#112` (determine directed Ramsey $`k(n,m) \ge R(n,m)`$), `#162`/`#563` (discrepancy Ramsey $`F(n,\alpha) \sim c_\alpha \log n`$; contains $`\lim R(k)^{1/k}`$ at $`\alpha=0`$), `#500` (USD 500 Turán $`(3,4)`$ conjecture), `#531` (estimate Folkman $`F(k)`$), `#555` (determine $`R_k(C_{2n})`$), `#558` (determine $`R_k(K_{s,t})`$), `#626` (high-girth chromatic limits), `#629` (determine list-chromatic $`n(k)`$, sandwiched by peer's `#901` Property B $`m(k)`$), `#712` (USD 500 hypergraph Turán densities), `#714` ($`\mathrm{ex}(n; K_{r,r}) \gg n^{2-1/r}`$), `#724` (MOLS $`f(n) \gg n^{1/2}`$), `#1157` (general Brown–Erdős–Sós for all $`(r,k,s)`$).
