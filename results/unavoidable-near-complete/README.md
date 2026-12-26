# Unavoidable hypergraphs near complete density

**Written proof, 12 December 2026.** This answers [Bucić, Draganić, Sudakov and Tran, Question 6.5](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=29), the near-complete range of the Chung–Erdős problem. [Proof](proof.md) · [Sources and checks](sources.md) · [Issue 1848](https://github.com/1337isnot1337/solved-conjectures/issues/1848)

## Order of the largest unavoidable pattern

Fix an integer $`r\ge3`$. Let $`N=\binom nr`$, and write $`m=N-e`$ for the number of missing edges. Let $`\mathrm{un}_r(n,e)`$ be the largest size in edges of **one** simple r-uniform hypergraph that occurs in **every** n-vertex host with e edges. Copies need not be induced.

For every fixed $`0\lt\delta\lt1`$, uniformly for $`e\ge\delta N`$,
```math
 \boxed{\displaystyle
 \mathrm{un}_r(n,e)\asymp_{r,\delta}
 \min\left\{n^r,\frac{n^{r+1}\log n}{m}\right\}.}
```
Interpret the fraction as infinity at zero. In particular this covers every sequence $`m=o(N)`$, as asked in Question 6.5. The transition is at order $`n\log n`$ missing edges, independent of the uniformity.

## When the answer is close to all edges

For $`1\le m\le n\log n`$ we also obtain
```math
 N-\mathrm{un}_r(n,N-m)\asymp_r
 \left(\frac{m}{\log(2m)}\right)^r .
```
This difference is the minimum size of a universal r-graph on exactly n vertices for all n-vertex m-edge r-graphs. At m zero it vanishes.

## Method and scope

For few deletions we use the [graph theorem of Bucić, Draganić and Sudakov](https://arxiv.org/pdf/1912.04889#page=2) on the pairs covered by the missing edges. With more deletions we pack many copies of the same complete r-partite hypergraph. The estimate tracks the fraction of missing edges through each choice of a vertex class. This gives the logarithmic factor even as the edge density tends to one. A random host gives the matching upper bound.

The results are up to constant factors. They leave the exact constants and the other densities of Question 6.1 separate. The [dense power range](https://github.com/1337isnot1337/solved-conjectures/pull/1745) in Conjecture 6.2 has vanishing density. The uniform two-sided estimate is [proved in Lean](FORMALIZATION.md) for all sufficiently large n, by a partly different argument. The complementary estimate is not formalized. No independent mathematical review.

## Prove2Me submissions

- [Unavoidable hypergraphs at near-complete density](../../integrations/prove2me/missions/unavoidable-near-complete/goal.lean) · [@vincentmele](https://prove2.me/submissions/340d9141-c577-494e-848e-5e44ebd00f06) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/unavoidable-near-complete.lean)

  For fixed r ≥ 3 and 0 < δ < 1, the largest pattern unavoidable in all n-vertex r-graphs of a given density at least δ has order min(n^r, n^(r+1) log(n)/m) for m > 0 missing edges and order n^r for m = 0. OpenAI Codex and Cinna Davis answered Question 6.5 of Bucić, Draganić, Sudakov and Tran. @vincentmele ported @FarzanAhmedHossain’s Lean proof with Claude Sonnet 5.6 and the repository’s earlier counting and estimate lemmas. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/70455817c7763f958c12a23a0c6b809403cbb71b/lean/Conjectures/UnavoidableNearComplete.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
