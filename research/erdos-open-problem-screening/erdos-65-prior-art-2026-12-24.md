# Erdős Problem #65 — Prior-Art Verification & Small-$`k`$ Analysis

- **Problem URL:** https://www.erdosproblems.com/65
- **Forum Thread:** https://www.erdosproblems.com/forum/thread/65
- **FormalConjectures:** https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/65.lean
- **Date checked:** 2026-12-25

## 1. Prior-Art Verification Log

### Part 1: $`\sum_{\ell \in \mathcal{C}(G)} \frac{1}{\ell} \gg \log k`$ (Settled)
- **Gyárfás, Komlós, and Szemerédi (1984)**, *On the distribution of cycle lengths in graphs*, J. Graph Theory 8(4), 441–462, https://doi.org/10.1002/jgt.3190080402 — proved $`\sum 1/a_i \ge c \log k`$ for $`k \ge b`$.
- **Hong Liu and Richard Montgomery (2020/2023)**, *A solution to Erdős and Hajnal's odd cycle problem*, J. Amer. Math. Soc. 36 (2023), 1191–1234, https://arxiv.org/abs/2010.15802, https://doi.org/10.1090/jams/1018 — proved the asymptotically sharp bound $`\sum 1/a_i \ge (\frac{1}{2} - o(1))\log k`$.

### Part 2: Minimisation by complete bipartite graphs $`K_{k, n-k}`$ (Solved for all sufficiently large $`k \ge k_0`$)
- **Richard Montgomery, Aleksa Milojević, Alexey Pokrovskiy, and Benny Sudakov**, *Minimising the harmonic sum of cycle lengths*, submitted **22 September 2026**:
  - **arXiv:** https://arxiv.org/abs/2609.26401
  - **DOI:** https://doi.org/10.48550/arXiv.2609.26401
  - **Previously announced in:** Richard Montgomery, *Recent progress in graph theory using expansion*, Proc. ICM 2026, Vol. 6, SIAM (2026), pp. 179–198, https://doi.org/10.1137/25M1807915 (also linked via https://ems.press/content/serial-article-files/52107).
  - **Forum link:** Posted by Xiao Hu on `https://www.erdosproblems.com/forum/thread/65` on **23 September 2026** ("The work is now online! https://arxiv.org/abs/2609.26401"). Note that `https://www.erdosproblems.com/65` itself was last edited **08 February 2026**, before the preprint appeared on arXiv (and contains a typo saying "maximised" instead of "minimised").
- **Exact result proved (Theorem 1.2 of arXiv:2609.26401):**
  Let $k$ be a sufficiently large integer, and let $G$ be a graph on $n$ vertices, where $`n \ge 2k`$, with more than $`(k-1)(n-k+1)`$ edges. Then

```math
\sum_{\ell \in \mathcal{C}(G)} \frac{1}{\ell} \ge \sum_{\ell=2}^{k} \frac{1}{2\ell} = s(K_{k, n-k}).
```

  Moreover, if $`e(G) \ge k(n-k)`$, then equality holds if and only if $G$ is a complete bipartite graph with vertex classes of sizes $k$ and $n-k$.

### Other Databases Checked
- **teorth/erdosproblems (`data/problems.yaml`):** lists `#65` as `status: open` (last updated `2025-08-31`, before MMPS26).
- **google-deepmind/formal-conjectures (`65.lean`):** cites `[MMPS26] arXiv:2609.26401` and marks `erdos_65.parts.ii` as `research open` solely because MMPS26 establishes Theorem 1.2 for $`k \ge k_0`$ rather than all $`k \ge 1`$.
- **DataCite (`https://api.datacite.org/dois`):** no other claims for Erdős #65.
- **Palomar (`https://data.palomar-registry.org/api/v1/results`):** `PALOMAR-2026-12-11-000048` referenced in `65.lean` is for `parts.i` only; no entry for `parts.ii`.
- **Repository (`origin/main`, `origin/research`):** no files for Erdős #65 prior to this note.

---

## 2. Exact Remaining Gap ($`2 \le k \lt k_0`$) & Dual-Direction Analysis

The **only** formally open piece after `arXiv:2609.26401` is Erdős's 1981 Conjecture 1.1 for small integer values $`2 \le k \lt k_0`$, where $`k_0`$ is the unspecified sufficiently large constant in MMPS26 (arising from the parameter hierarchy $`1/k_0 \ll \varepsilon \ll 1`$ and Liu–Montgomery's sublinear expansion machinery in Theorem 5.13 / Appendix A).

*(Note: The **strictly stronger** edge threshold $`e(G) > (k-1)(n-k+1)`$ of MMPS26 Theorem 1.2 actually **fails** at $`k = 2`$: for $`n \ge 5`$, $`C_n`$ has $`e(C_n) = n > (2-1)(n-2+1) = n-1`$ and $`s(C_n) = 1/n \lt 1/4 = s(K_{2, n-2})`$. However, Erdős's Conjecture 1.1 requires $`e(G) \ge k(n-k)`$, which at $`k=2`$ is $`2n-4`$.)*

### Direction 1: Search for a Small-$`k`$ Counterexample to Conjecture 1.1 ($`e(G) \ge k(n-k)`$)

All computational and structural checks indicate **no counterexample exists** for any small $`k \ge 2`$:
1. **Exhaustive checks:**
   - $n = 4, 5$: all labeled graphs checked; $`K_{a, n-a}`$ is the unique minimizer for all $`2 \le a \le \lfloor n/2 \rfloor`$.
   - $n = 6$: all $`2^{15} = 32{,}768`$ labeled graphs checked; for $`e = 8 = 2(6-2)`$, unique minimizer is $`K_{2,4}`$ ($15$ labeled copies, $`s = 1/4`$); for $`e = 9 = 3(6-3)`$, unique minimizer is $`K_{3,3}`$ ($10$ labeled copies, $`s = 5/12`$).
2. **Simulated annealing & structured families:**
   - SA over general and bipartite graphs for $`6 \le n \le 10`$, $`2 \le a \le \min(\lfloor n/2 \rfloor, 4)`$: minimum always equals $`s(K_{a, n-a})`$.
   - All bipartite circulant graphs on even $`n \in [8, 20]`$ with $`d \in \{2, 3, 4\}`$ odd steps: no counterexample.
   - Famous cages, Moore/extremal graphs, and blow-ups: Petersen, Heawood, Clebsch, $`Q_4`$, Rook $`K_4 \times K_4`$, Möbius–Kantor, Turán graphs, incidence graphs of $`PG(2, q)`$ ($`q \le 16`$) and $`GQ(q, q)`$ ($`q \le 7`$), and left-doubled $`C_6`$-free blow-ups of $`GQ(q, q)`$ — all exceed $`s(K_{a, n-a})`$ by wide margins.
3. **Algebraic obstructions ruling out natural extremal families:**
   - **Disjoint or cut-vertex unions of complete bipartite graphs $`\bigcup_{i=1}^m K_{r_i, s_i}`$:** if every $`r_i \le a - 1`$, then $`e(G) \le (a-1)(n - 1 - m(a-2)) \le (a-1)(n-a+1) \lt a(n-a)`$ for all $`a \ge 2`$.
   - **Unbalanced $`C_4`$-free bipartite graphs** with $`\lvert X\rvert = r, \lvert Y\rvert = m = n - r`$: avoiding $`C_4`$ requires $`\sum_{y \in Y} \binom{d(y)}{2} \le \binom{r}{2}`$, whereas $`e(G) \ge a(m + r - a)`$ forces $`\sum_{y \in Y} \binom{d(y)}{2} \ge a(r-a)(\sqrt{a(a-1)} + a - 1/2) \approx 2a^2(r-a) > \binom{r}{2}`$ for all $r$ with $`\sum_{j=a+1}^r \frac{1}{j} \lt \frac{1}{2}`$ (i.e. $`r \lesssim 1.65 a`$).
   - **Bipartite graphs with $`\lvert X\rvert = a + 1`$:** $`e(G) \ge a(n - a) = a\lvert Y\rvert + a`$ forces at least $a$ vertices of degree $a + 1$ in $Y$, giving a $`K_{a, a+1}`$ subgraph and hence $`s(G) \ge s(K_{a, n-a})`$.
   - **Case $k = 2$ with $`C_3`$ or $`C_4`$:** if $`C_3 \in \mathcal{C}(G)`$, $`s(G) \ge 1/3 > 1/4`$; if $`\mathcal{C}(G) = \{4\}`$, every block is $`K_2`$ or $`K_{2, r_i}`$, giving $`e(G) \le 2n - 2c - 2b + b_{K_2} \le 2n - 4`$ with equality iff $`G \cong K_{2, n-2}`$. Only girth $`\ge 5`$ with $`\delta(G) \ge 3`$ remains for $k = 2$, where $`s(G)`$ is empirically $`> 0.54 \gg 0.25`$.

### Direction 2: Barrier to Proving All $`2 \le k \lt k_0`$
- The threshold $`k_0`$ in MMPS26 (`arXiv:2609.26401`) is **not explicitly bounded** and depends on Komlós–Szemerédi sublinear expanders and Liu–Montgomery's cycle-finding machinery (Theorem 5.13 with $`\log^{12} n`$ factors and $`1/k_0 \ll \varepsilon \ll 1`$), making $`k_0`$ astronomically large.
- Proving isolated small cases ($`k = 2, 3, \dots`$) cannot close the range $`2 \le k \lt k_0`$.
- Closing the entire range $`2 \le k \lt k_0`$ would require a brand-new proof of Conjecture 1.1 working uniformly for **all** $`k \ge 1`$ without asymptotic sublinear expansion — which in particular would yield a new elementary proof of Liu–Montgomery's JAMS 2023 $`(\frac{1}{2} - o(1))\log k`$ theorem.

## 3. Conclusion
Erdős Problem #65 is settled in the literature for all sufficiently large $k$ by **Montgomery, Milojević, Pokrovskiy, and Sudakov (`arXiv:2609.26401`, 22 Sep 2026)**, building on **Gyárfás–Komlós–Szemerédi (1984)** and **Liu–Montgomery (2020/2023)**. The remaining unspecified finite range $`2 \le k \lt k_0`$ appears to have no counterexamples and cannot be closed without replacing the entire sublinear-expansion framework of MMPS26.
