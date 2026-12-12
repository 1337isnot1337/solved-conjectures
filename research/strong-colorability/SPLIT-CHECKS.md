# Checks for strong coloring with extra edges

**12 December 2026, c8-03.** [Theorems and proofs](SPLIT.md) for [issue 1770](https://github.com/1337isnot1337/solved-conjectures/issues/1770). Author review with finite checks. No independent review, external refereeing or Lean verification.

## Sources and scope

The ordinary conjecture in the [Open Problem Garden](https://www.openproblemgarden.org/op/strong_colorability) also appears immediately before [Aharoni–Berger–Ziv Conjecture 5.4](https://math.haifa.ac.il/berger/weightedisrs.ps) and as [Lo–Sanhueza-Matamala Conjecture 1.1](https://arxiv.org/pdf/1711.08214#page=1). It asks for strong $2d$-colorability for maximum degree $d$ and arbitrary prescribed parts of size at most $2d$. The list conjecture is stronger. [The preceding project result](AUDIT.md) allows more colors than the width. The present partial results require structural hypotheses and actually use the prescribed number of colors.

- [Peng and Wu, Theorem 6](https://doi.org/10.5281/zenodo.25036525) split the rows of a disjoint union into bins, fitting small components and preventing large connected sets of the separate remainder in any one bin. We use their bisection argument. In Theorem A the added graph can have edges among all the pieces. We must keep the ends of **each** such edge in different bins to be able to use just the row-piece multigraph in the final step. Their Proposition 2(i) allows some contact between pieces with a different requirement on width, including the cost of the maximum degree in the transfer from connectivity. Here the internal edges may be arbitrary.
- [Peng and Wu, Theorem 1 and Corollary 2](https://doi.org/10.5281/zenodo.25035559) are used as stated in Theorem B. Our component bound applies after a bounded-degree deletion and shrinks as the maximum degree of that deletion grows. The original row-interaction graph may be connected and arbitrarily large.
- The [permutation lemma of Lu and Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63) provides the canonical-event idea. We give the full coupling, conditioning and moment argument. The edge formulation allows parallel edges, a one-sided degree gap and conflicts across different right stars. A theorem finding one conflict-free perfect matching in a dense simple bipartite graph would not provide this decomposition.

I checked the primary statements, the [preceding audit](AUDIT.md), the recent [small-codegree](https://doi.org/10.5281/zenodo.25027435), [local-degree](https://arxiv.org/abs/2612.00775) and [reconfiguration](https://arxiv.org/abs/2611.21966) results and further searches for strong coloring, both spellings, independent transversal packings, component and perturbation conditions and conflicts in bipartite edge colorings. Sources included arXiv, Crossref, DataCite including repository preprints, available Semantic Scholar citations, Omega, Principia, formal-conjectures, Mathlib and other repository and tracker indexes, Hexagon, Palomar, problem-specific GitHub records and open-math-agents reductions. [PR 247463](https://github.com/lefttosolve2/open-math-agents/pull/247463) was available on retry. Its reduction still needs the higher degrees. I checked main `c568ea65d`, research `be99f42cb` and `587c104c1`, the issue and PR records including [PR 1799](https://github.com/1337isnot1337/solved-conjectures/pull/1799) on the earlier result and the existing claim release. I found no matching resolution in this bounded screen. Two Semantic Scholar requests and the OpenAlex citation endpoints were throttled.

## Audit points

1. The two widths of a bisection may differ by one. Each piece is tracked all the way down. For degrees only the neighbourhoods of surviving vertices are needed. This keeps the number of tests meeting a reduced row bounded by a polynomial in its **current** width.
2. The conditioning induction estimates a prescribed partial permutation against any subfamily of events. When bounding inflation for $m$ avoided events it uses event estimates for fewer than $m$ avoided events. The factorial moment then uses that prescription bound at size $m$. Merely asserting independence of disjoint slot prescriptions would be incorrect.
3. The final widths can differ by one within a node and may come from different nodes. Each final bin has its own palette. Every row meets every bin in precisely its palette size, so the sum of these sizes is exactly $k$.
4. At the last step of Theorem B order is measured on the rows of the retained graph and the vertices of a single bin. Deleted edges cannot reintroduce conflicts, including between components using the same palette in a bin.

From the repository root on homelab run

```sh
python3 research/strong-colorability/check_split.py
```

[The finite check](check_split.py) tested 190,754 prescription-permutation pairs through width five for equal preimage counts and survival of every true far assignment. It checked 2,604 exact factorial moments for two reduced rows through width six, including unequal bins. It also enumerated 2,966 admissible piece partitions on two rows of four vertices split into bins of width two. In each case it found a proper coloring respecting the rows, the pieces and all possible additional conflicts across bins. These finite tests address specific steps of the proof and do not certify an asymptotic threshold.
