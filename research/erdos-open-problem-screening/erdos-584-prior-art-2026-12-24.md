# Prior-Art Verification Record: Erdős Problem #584

- **Target**: Erdős Problem #584 (`https://www.erdosproblems.com/584`)
- **Date checked**: 2026-12-25
- **Verdict**: `STATUS: PRIOR_ART_FOUND | Erdős #584` — **Every part and every reading of Erdős #584 is already completely resolved**, including Lean-verified resolutions already merged on `main`.

## Problem Statement (`https://www.erdosproblems.com/584`)

Let $G$ be a graph with $n$ vertices and $`\delta n^2`$ edges. Are there subgraphs $`H_1, H_2 \subseteq G`$ such that:
1. $`H_1`$ has $`\gg \delta^3 n^2`$ edges, every two edges in $`H_1`$ lie on a cycle of length $`\le 6`$ (in $`H_1`$), and any two edges sharing a vertex lie on a $`C_4`$ (in $`H_1`$); and
2. $`H_2`$ has $`\gg \delta^2 n^2`$ edges and every two edges in $`H_2`$ lie on a cycle of length $`\le 8`$ (in $`H_2`$)?

Page commentary explicitly adds: Duke and Erdős [DuEr82] proved the first when $n$ is sufficiently large depending on $`\delta`$; "The real challenge is to prove this when $`\delta = n^{-c}`$ for some $c > 0$"; Duke, Erdős, and Rödl [DER84] proved $`H_1`$ with $`\delta^5`$ in place of $`\delta^3`$; Fox and Sudakov [FoSu08b] proved $`H_2`$ for $`\delta > n^{-1/5}`$.

## Complete Resolution Map (All Parts & All Interpretations)

### 1. Part 1 ($`H_1`$: strongly $`C_6`$-connected subgraph with $`\gg \delta^3 n^2`$ edges)
- **Fixed polynomial density $`\delta = n^{-\beta}`$, $`0 \lt \beta \lt 1/2`$ (the Duke–Erdős–Rödl 1984 §3 question)**:
  - **DISPROVED AND LEAN-VERIFIED** on `main` (commit `e753adaf09f1ba341e437f9deb855f64810d1b4e`, 2026-12-20):
    - [results/erdos-584-strong-c6/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-584-strong-c6/README.md)
    - [results/erdos-584-strong-c6/proof.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-584-strong-c6/proof.md)
    - Lean proof: `lean/Conjectures/StrongSixAsymptotic.lean` (`StrongSixShift.polynomial_gap`)
    - **Theorem**: For every fixed $`0 \lt \beta \lt 1/2`$, there exists $`\eta(\beta) > 0`$ such that for all sufficiently large $n$, there is a bipartite $n$-vertex graph with $`\lceil n^{2-\beta}\rceil`$ edges in which every internally strongly $`C_6`$-connected subgraph has $`O_\beta(n^{2-3\beta-\eta(\beta)})`$ edges.
  - Prior partial disproof for $`\beta \in [1/3, 1/2)`$ with a $`(\log n)^2`$ loss: Eric Li, *On the Duke–Erdős–Rödl Problem at the One-Third Threshold*, `https://arxiv.org/abs/2606.06522` (submitted 2026-06-02), Theorem 1.4.
- **Density $`\beta \ge 1/2`$ ($`\delta = O(n^{-1/2})`$)**:
  - Trivially **DISPROVED** by $`C_4`$-free graphs with $`\Theta(n^{3/2})`$ edges (incidence graphs of finite projective/affine planes), noted in `https://arxiv.org/abs/2606.06522` (p. 1), `https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-584.lean`, and `https://github.com/AItoBit/erdos584-palomar`.
- **Constant density $`\delta > 0`$, $`n \ge n_0(\delta)`$**:
  - **PROVED** by R. A. Duke and P. Erdős, *Subgraphs in which each pair of edges lies in a short common cycle*, Congressus Numerantium 35 (1982), 253–260 (confirmed on p. 295 of `https://users.renyi.hu/~p_erdos/1984-09.pdf`).
- **Weak/ordinary $`C_6`$-connected variant (omitting adjacent-edge $`C_4`$)**:
  - **COMPLETELY SOLVED** for all $`0 \le \beta \le 1`$: $`\Theta_\beta(n^{2-3\beta})`$ for $`0 \lt \beta \le 2/3`$ and $1$ for $`\beta > 2/3`$, by Duke–Erdős–Rödl (`https://users.renyi.hu/~p_erdos/1984-09.pdf`, 1984, Theorem 1, for $`0 \lt \beta \lt 1/2`$) and Guorong Gao & Run Zhao, *Sharp bounds for Duke–Erdős–Rödl problems on cycle-connected subgraphs*, `https://arxiv.org/abs/2610.34307` (submitted 2026-10-25), Theorem 1.2.
- **Ambient strong $`C_6`$-connected variant (witness cycles allowed outside $`H_1`$)**:
  - **COMPLETELY SOLVED**: true for all $`k = o(n^{1/2})`$ ($`\delta \gg n^{-1/2}`$) by Eric Li (`https://arxiv.org/abs/2606.06522`, Theorem 1.3), false at $`\delta \asymp n^{-1/2}`$ by $`C_4`$-free graphs.

### 2. Part 2 ($`H_2`$: $`C_8`$-connected subgraph with $`\gg \delta^2 n^2`$ edges)
- **Small fixed exponent $`\delta = n^{-\beta}`$ ("for some $c > 0$")**:
  - **ALREADY PROVED** (even strongly $`C_8`$-connected, with adjacent edges on $`C_{\le 6}`$) for $`0 \lt \beta \lt 1/5`$ by J. Fox and B. Sudakov, *On a problem of Duke–Erdős–Rödl on cycle-connected subgraphs*, J. Combin. Theory Ser. B 98 (2008), 1056–1062, `https://doi.org/10.1016/j.jctb.2007.12.003` (`https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf`), Theorem 1.2.
  - Extended to $`0 \lt \beta \le 1/3`$ (ordinary $`C_8`$-connected) by Eric Li (`https://arxiv.org/abs/2606.06522`, Theorem 1.2).
- **Exact threshold for $`f_4(n, \lceil n^{2-\beta}\rceil) = \Theta(n^{2-2\beta})`$ (Fox–Sudakov p. 1061 open question)**:
  - **COMPLETELY SOLVED AND LEAN-VERIFIED** on `main` (commit `2f4e8a18b47bfa43100af35a7f7c44243f7b6978`, 2026-12-21):
    - [results/fox-sudakov-eight-cycles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/README.md)
    - Lean proof: `lean/Conjectures/EightCycleThreshold.lean` (`EightCycle.ordinary_threshold`, `EightCycle.incident_threshold`) and `lean/Conjectures/EightCycleConverse.lean`
    - **Theorem**: The threshold is **exactly $`\beta = 1/3`$** (with equality on the positive side, for both ordinary and strongly $`C_8`$-connected subgraphs), and for every fixed $`1/3 \lt \beta \lt 1`$ there is a power loss $`O_\beta(n^{2-2\beta-\eta(\beta)})`$.
- **Literal unrestricted $`\delta`$ reading (all $n$ and all $`\delta`$)**:
  - **ALREADY DISPROVED** by high-girth graphs of superlinear size (e.g., Lazebnik–Ustimenko–Woldar 1995 $`CD(5,q)`$ with girth $`\ge 10`$ and $`\Omega(n^{6/5})`$ edges), recorded in Fox–Sudakov (2008, p. 1061), Ulam note (`https://www.ulam.ai/research/erdos584.pdf`, 2026-04-21), and Erdős Problem a Day (`https://www.erdosproblemaday.com/report/584`, 2026-07-28).
- **Companion $`C_{10}`$-connected threshold**:
  - Also already solved and Lean-verified on `main` (commit `4b53b556cd7eced08e5c0d03fe119db73c3b20cc`, 2026-12-20) in [results/duke-erdos-rodl-ten-cycles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/duke-erdos-rodl-ten-cycles/README.md) (exact threshold $`\beta = 1/2`$).

## Remaining Open Follow-Up Questions (Beyond #584 Itself)

For reference (not part of the literal #584 yes/no statement, which is fully settled):
1. Determining the optimal exponent (between $`2 - 5\beta`$ and $`2 - 3\beta - \eta(\beta)`$) for internally strongly $`C_6`$-connected subgraphs at fixed $`0 \lt \beta \lt 1/2`$.
2. Determining the sharp order of $`f_4(n, \lceil n^{2-\beta}\rceil)`$ in the intermediate range $`1/3 \lt \beta \lt 2/3`$.

## Live Checks Executed (2026-12-25)

- `https://www.erdosproblems.com/584` (HTTP 200; still displays Open, last edited 2026-12-20, Proof claims 0).
- `https://www.erdosproblems.com/forum/thread/584` (HTTP 200; 4 comments, incl. Eric Li's 2026-06-10 summary of `arXiv:2606.06522` and Przemek Chojecki / Nat Sothanaphan 2026-04-21 discussion of the unrestricted high-girth counterexample).
- `https://arxiv.org/abs/2606.06522` (v1, 2026-06-02) & `https://arxiv.org/abs/2610.34307` (v1, 2026-10-25).
- `https://users.renyi.hu/~p_erdos/1984-09.pdf` (DER84) & `https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf` (FoSu08).
- `https://www.ulam.ai/research/erdos584.pdf` & `https://www.erdosproblemaday.com/report/584`.
- `https://api.datacite.org/dois?query=Erdos+584&page[size]=10` and `https://api.datacite.org/dois?query=Duke+Rodl+cycle&page[size]=10`.
- Git inspection of `origin/main` and `origin/research`.
