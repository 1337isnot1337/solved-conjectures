# Erdős Problem #811 — Prior-Art Audit & Structural Barrier Analysis

- **Problem URL:** https://www.erdosproblems.com/811
- **Discussion thread:** https://www.erdosproblems.com/forum/discuss/811
- **Proof claims page:** https://www.erdosproblems.com/forum/thread/811/proof-claims
- **Formal Conjectures file:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/811.lean
- **Date of audit:** 2026-12-25
- **Verdict:** `STATUS: PIVOT_REQUESTED | Erdős #811`

---

## 1. Exact Problem Statement

From https://www.erdosproblems.com/811 (citing `[Er91]`, `[Er93, p.346]`, `[ErTu93]`, `[Er96]`):

> Suppose $`n \equiv 1 \pmod m`$. We say that an edge-colouring of $`K_n`$ using $m$ colours is *balanced* if every vertex sees exactly $`\lfloor n/m \rfloor`$ many edges of each colour.
> **For which graphs $G$ is it true that, if $`m = e(G)`$, for all large $`n \equiv 1 \pmod m`$, every balanced edge-colouring of $`K_n`$ with $m$ colours contains a rainbow copy of $G$?** (That is, a subgraph isomorphic to $G$ where each edge receives a different colour.)

Let $`\mathcal{P}`$ denote the class of finite simple graphs $G$ with this balanced rainbow property (`HasRainbowProperty G` in https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/811.lean).

Note that Erdős posed **both**:
1. The **general classification problem**: determine $`\mathcal{P}`$ completely (the main open statement of #811).
2. Specific sub-challenges (whether every graph $G$ belongs to $`\mathcal{P}`$; whether $`K_4 \in \mathcal{P}`$ and $`C_6 \in \mathcal{P}`$ at $`m = 6`$; Axenovich–Clemen's conjecture that $`K_q \notin \mathcal{P}`$ for all $`q \ge 4`$; and the quantitative threshold $`d_G(n)`$).

---

## 2. Live Prior-Art Audit (Verified 2026-12-25)

All specific historical sub-challenges on https://www.erdosproblems.com/811 have already been resolved (published or Lean-verified in 2023–2026), while the **main classification problem** ($`\mathcal{P}`$ for all finite graphs $`G`$) remains genuinely open across all existing work:

1. **General negative answer & $`K_4`$ ($`m = 6`$):**
   - M. Axenovich and F. C. Clemen, *Rainbow subgraphs in edge-colored complete graphs: answering two questions by Erdős and Tuza*, J. Graph Theory 106 (2024), 770–783, https://arxiv.org/abs/2209.13867 (infinitely many counterexamples, including $`K_q`$ for $`q \ge 10`$, $`q \equiv 2,3 \pmod 4`$).
   - F. C. Clemen and A. Z. Wagner, *Balanced edge-colorings avoiding rainbow cliques of size four*, Electron. J. Combin. 30 (2023), P3.17, https://arxiv.org/abs/2303.15476 ($`K_4 \notin \mathcal{P}`$, via balanced $6$-coloring of $`K_{13^k}`$).
2. **All cliques $`K_q`$ ($`q \ge 4`$) — Axenovich–Clemen Conjecture:**
   - K. Kitamura, https://github.com/KitaKen1/erdos-811-lean (posted 2026-09-15 on https://www.erdosproblems.com/forum/discuss/811): pure-kernel Lean 4.27.0 proof that $`K_q \notin \mathcal{P}`$ for all $`q \ge 4`$.
3. **Rainbow $`C_6`$ ($m = 6$, all large $`n`$):**
   - S. Fraser, https://github.com/samsonmaximus/c6-proof, Zenodo DOI https://doi.org/10.5281/zenodo.24987537 (Dec 8, 2026; linked in "Recent developments" on https://www.erdosproblems.com/811): Lean 4 proof (using `native_decide` across 14,101,731 LP+SAT certificates) that $`C_6 \in \mathcal{P}`$.
   - `OurGoldbachProofs`, https://github.com/OurGoldbachProofs/erdos-811-rainbow-cycle (Dec 14, 2026): independent pure-kernel Lean 4.36.0 proof that $`C_6 \in \mathcal{P}`$.
   - C. Wang, Zenodo DOIs https://doi.org/10.5281/zenodo.24464889 and https://doi.org/10.5281/zenodo.24464890 (Nov 2026): DRAT-checked SAT proof at $`K_{13}`$ and vertex-transitive balanced $6$-colorings.
   - F. Moreno Ruiz, https://github.com/f3rnandomoreno/erdos-811-rainbow-six-cycles (Dec 21, 2026): quantitative rainbow $`C_6`$ density bounds.
4. **Rainbow $`2K_3`$ ($m = 6$, all large $`n`$):**
   - C. Davis & OpenAI Codex, [results/erdos-tuza-rainbow-triangles/README.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-tuza-rainbow-triangles/README.md) (Dec 12, 2026): computer-assisted proof that $`2K_3 \in \mathcal{P}`$ for all $`d \ge 104`$ ($`n \ge 625`$).
5. **Massive partial classification & structural theory ($`e \le 7`$, cycles, bicliques, books, packings, Dirac, degeneracy):**
   - `6l5uar/erdos-811`, https://github.com/6l5uar/erdos-811, Zenodo DOIs https://doi.org/10.5281/zenodo.24894620 and https://doi.org/10.5281/zenodo.25585806 (v2.0.0, Dec 2026, 540 pure-kernel Lean 4.33.1 files / 102,614 lines): settles all 45/45 graphs with $`e(G) \le 5`$ (all positive), 65/68 graphs at $`e(G)=6`$ (including $`K_{2,3} \in \mathcal{P}`$; combined with $`C_6`$ and $`2K_3`$ leaves only $`\mathop{\mathrm{Bowtie}}`$ open at $`e=6`$), 169/177 graphs at $`e(G)=7`$, $`C_8(8)`$, $`C_k`$ for $`m \ge 2k-6`$, $`K_{2,6} \notin \mathcal{P}`$ ($`\mathbb{F}_5^2`$ determinant fibers), $`K_{3,5} \notin \mathcal{P}`$, $`K_{4,10} \notin \mathcal{P}`$, $`K_{5,b} \notin \mathcal{P}`$ ($`b \ge 67`$ odd), $`K_{6,b} \notin \mathcal{P}`$ ($`b \ge 80`$), all Dirac graphs ($`\delta \ge v/2, v \ge 106`$), $`\mathbb{F}_2^d`$ double projective holes, and matching laws $`m_0(K_k) = \Theta(k^3/\ln k)`$, $`m_0(K_{a,a}) = \Theta(a^3/\ln a)`$.
   - `QingCaiA/balanced-rainbow-books`, https://github.com/QingCaiA/balanced-rainbow-books (Dec 12, 2026, Lean 4.19.0): exact classification of $`K_{2,r}`$ + forest and book $`B_r`$ + forest along $m = 3s+1$, $`s = (3^k-1)/2`$ ($`r \le s+1`$ vs $`r \le s`$).
   - J. Lopez, https://github.com/Javilop/erdos-811-bicliques and https://github.com/Javilop/erdos-811-rainbow-packings (Dec 24, 2026): disproves $`K_{2,5}, K_{3,3}, K_{4,4}, K_{2,9}, K_{4,5}, K_{2,2,2}`$ and all bicliques except $`K_{2,4}`$ and $`K_{3,4}`$ (still open); settles $`m_0(rK_3) = 3r + O(1)`$ and $`m_0(rK_{2,q}) = 2qr + O(q)`$.

---

## 3. Exact Mathematical Barriers to Completely Resolving Erdős #811

We analyzed three distinct mathematical angles toward characterizing $`\mathcal{P}`$ — (1) structural/graph-parameter/2-core classification, (2) graphon/flag-algebra limit characterization, and (3) lexicographic-power/quotient obstruction characterization — together with direct local verification of the small finite-geometry witnesses ($`K_8`$ Fano coloring, $`K_9`$ $`\mathop{\mathrm{AG}}(2,3)`$ coloring, $`K_{13}`$ cyclic coloring). Every angle hits an independent, provable structural barrier:

### Barrier 1: Non-monotonicity, failure of 2-core invariance, and finite-geometry arithmetic holes
Membership in $`\mathcal{P}`$ is **neither monotone under adding/deleting isolated edges or leaves nor determined by the 2-core**:
- For the 2-core $`2K_3`$:
  - $`2K_3`$ ($`m = 6`$) **$`\in \mathcal{P}`$** (Davis & Codex, Dec 2026).
  - $`2K_3 \sqcup K_2`$ and $`2K_3 + \text{leaf}`$ ($`m = 7`$) **$`\notin \mathcal{P}`$**: in the $`\mathbb{F}_2^3`$ coloring $`c(x,y) = x \oplus y`$ on $`K_8`$ (verified directly: 56 rainbow triangles forming the 7 pairwise-intersecting lines of $`\mathop{\mathrm{PG}}(2,2)`$), every rainbow triangle in every lexicographic power $`K_{8^k}`$ has color-set equal to a Fano line, so no two triangles can be color-disjoint.
  - $`2K_3 \sqcup 2K_2`$ ($`m = 8`$) **$`\in \mathcal{P}`$** (`6l5uar`, `TwoK3Bowtie.lean`).
- More generally, $`\mathbb{F}_2^d`$ double projective holes create arithmetic negative pockets at every $`m = 2^d - 1`$, and ternary geometries create exact cutoffs at $`m = (3^{k+1}-1)/2`$ (`QingCaiA`). Thus membership in $`\mathcal{P}`$ depends sensitively on the **existence of finite-geometric / combinatorial-design balanced colorings at the specific integer $`m = e(G)`$**.

### Barrier 2: Collapse of degeneracy / treewidth / planarity / bipartiteness structure at $d = 2$
Every degeneracy-$`1`$ graph (forest) lies in $`\mathcal{P}`$ by trivial greedy leaf-peeling ($`t \ge v(G)-1`$). Already at **degeneracy $2$, treewidth $2$, planar, series-parallel, bipartite graphs**:
- $`K_{2,2}, K_{2,3} \in \mathcal{P}`$,
- $`K_{2,5}, K_{2,6}, K_{2,b} \notin \mathcal{P}`$ for all $`b \ge 5`$ (via $`\mathbb{F}_5^2`$ determinant fibers, Latin squares, etc.),
- $`K_{2,5} + 3\text{ leaves} \in \mathcal{P}`$ ($`m=13`$), while $`B_5 + 2\text{ leaves} \notin \mathcal{P}`$ ($`m=13`$),
- $`K_{2,4}`$ ($`m=8`$) and $`K_{3,4}`$ ($`m=12`$) remain open even after specialized campaigns.

### Barrier 3: Graphon / Flag-Algebra Insufficiency (Exact Discrete Integrality Sensitivity)
Membership in $`\mathcal{P}`$ is **provably not equivalent** to positive rainbow density in every balanced $m$-colored graphon:
- For $`C_6`$ ($`m = 6`$), the balanced $6$-colored step graphon $`W_{\mathrm{cut}}`$ (two equal parts $A, B$, 3 colors uniform inside $A, B$ and 3 colors uniform across $`A \times B`$) satisfies $`\deg_c \equiv 1/6`$ for all $c$ and has **zero** rainbow $`C_6`$ density (any $6$-cycle crosses $`A \leftrightarrow B`$ an even number of times, never $3$ times). Relaxing balance from $d$ to $d-1$ produces arbitrarily large finite counterexamples; yet $`C_6 \in \mathcal{P}`$ because exact balance on $`K_{6d+1}`$ misses the two-part split by **one single vertex** ($`2(3d+1) = 6d+2 \ne 6d+1`$), requiring 14,101,731 LP+SAT stability cases (`samsonmaximus/c6-proof`).
- For $`2K_3`$ ($`m = 6`$), `6l5uar`'s Class A Convex-Mixture No-Go Meta-Theorem shows that **every finite-order Flag Algebra SDP fails**; resolving $`2K_3 \in \mathcal{P}`$ required exploiting a positive-probability finite-vertex monochromatic event that vanishes in the $`n \to \infty`$ graphon limit.

### Barrier 4: Failure of Lexicographic-Power Characterization
No lexicographic power $`\chi^{\otimes r}`$ of any balanced $m$-coloring can avoid any cycle $`C_k`$ ($`k \ge 3`$): every balanced $m$-coloring ($`m \ge 3`$) contains a rainbow triangle of blocks $A, B, C$, and inside block $A$ (once $r$ is large enough that internal degree $`\ge k-3`$) greedy traversal constructs a rainbow path $`P_{k-2}`$ in the remaining $k-3$ colors, completing a rainbow $`C_k`$. Similarly, no balanced $6$-coloring amplifies lexicographically to avoid $`K_{2,3}`$ (even though $`\mathop{\mathrm{AG}}(2,5)`$ on $`K_{25}`$ avoids $`K_{2,3}`$). Yet $`C_6(6)`$ needed 14M LP+SAT cases, $`K_{2,3}(6)`$ needed 161 Lean files of Putinar degree-3 SOS + Tutte–Berge, and $`C_7(7)`$ remains completely open (with commuting-diagonal spectral barrier $`81/32 > 1`$). Conversely, non-lexicographic constructions (Latin squares with repaired diagonal blocks, e.g. `Javilop`'s $`K_{4,5}`$ and $`K_{2,2,2}`$ constructions) are required on the negative side.

### Barrier 5: Unsolved Boundary Frontier Already at $`e(G) = 6, 7, 8`$
Even after 100,000+ lines of Lean 4 and massive computer-assisted efforts across 7+ dedicated projects in 2026, the full classification of $`\mathcal{P}`$ cannot be completed without simultaneously resolving:
- $`\mathop{\mathrm{Bowtie}}`$ ($`m=6`$), the sole remaining $6$-edge graph;
- 8 remaining $7$-edge graphs (`K_4 + pendant`, `K_4 \sqcup K_2`, $`K_5 - (P_3 \sqcup K_2)`$, $`K_2 + \overline{K_3}`$, `Core6_222224`, Domino, $`\Theta(2,2,3)`$, $`C_7`$);
- $`K_{2,4}`$ ($`m=8`$) and $`K_{3,4}`$ ($`m=12`$);
- Infinitely many arithmetic/finite-geometry threshold instances across all $m$, as well as exact discrete-integrality stability problems analogous to $`C_6`$ vs $`W_{\mathrm{cut}}`$ whenever a graphon minimum density hits $0$.

---

## 4. Conclusion

- All historical single-graph/clique challenges of Erdős #811 ($`K_4`$, $`C_6`$ for large $n$, all cliques $`K_q`$ for $`q \ge 4`$, $`2K_3`$ for large $n$, etc.) already have published or Lean-verified resolutions.
- Completely resolving the remaining open main question of Erdős #811 (classifying all finite graphs $`G \in \mathcal{P}`$) has no known clean structural characterization and runs directly into Barriers 1–5 above; solving any isolated open case (such as $`\mathop{\mathrm{Bowtie}}`$ at $m=6$ or $`K_{2,4}`$ at $`m=8`$) would only be a partial special case and would not resolve Erdős #811.
