# Audit of the separator extension

**12 December 2026, c8-03.** [Written argument](SEPARATORS.md) for a subclass of [Sudakov's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610). Author checks only. No independent review, external refereeing or Lean verification. The extension neither proves nor disproves the unrestricted conjecture.

## Sources and limited prior-resolution check

The question is the exponential dependence on degeneracy posed by [Sudakov, `4, pp. 607–608](https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf#page=7), stated as [Chen–Lin, v1, Conjecture 1.3](https://arxiv.org/pdf/2612.04043v1#page=3). [Lee](https://arxiv.org/abs/1505.04773) solved [Erdős 163](https://www.erdosproblems.com/163), which asks for some linear coefficient for each fixed degeneracy. [Draganić–Sudakov](https://arxiv.org/abs/2612.02430) obtained the exponential bound in the maximum degree. Chen–Lin use an additional chromatic factor in the exponent. We use all three methods through the [batch theorem](BATCHES.md) by the earlier project contributors.

I compared the [earlier search](REVIEW.md), [batch audit](BATCH-CHECKS.md), the cited papers and recent records for Ramsey numbers, degeneracy, Burr–Erdős and the arXiv identifiers, adding searches for clique sums, treewidth, torsos, tree decompositions and chordal graphs. The search included the author page, arXiv, DataCite records including repository preprints, available Semantic Scholar citations, Palomar, Hexagon, Omega and Principia text inventories, formal-conjectures records and PRs, Mathlib and other proof repository indexes, Lee Marshall's tracker, GitHub project searches, both repository branches and open and closed issue and PR records. I compared main `c568ea65d` and research `f6c32bd8c`, then research `c914dc85b` for the extra terms. [PR 1634](https://github.com/1337isnot1337/solved-conjectures/pull/1634) concerns the earlier general estimate. The related [Erdős 568 work](../erdos-568-ramsey-size-linear/nested.md) is about asymmetric size linearity for a fixed graph.

The returned treewidth papers included [induced size Ramsey numbers](https://arxiv.org/abs/2406.0035), with a different host question. I found no matching general separator extension or resolution of the coefficient conjecture. This was a bounded search. OpenAlex citation requests and several Semantic Scholar requests were throttled. A negative search does not establish priority.

## Points checked in the proof

- The pruning charge counts all orders and choices of positions for a small face. The lower bound applies to **every** surviving face up to size $4M$, even one selected after seeing the earlier random choices.
- A candidate must extend each clique of the earlier neighbours with the positions still common to **that clique**. Intersecting the retained positions of all earlier neighbours just once would not maintain the invariant for smaller cliques.
- Within a join step the old clique and the common global positions are fixed before the first local choice. The list used in (10) then has no entries from before the link was fixed. For ordinary steps the global link is deterministic. Thus adaptive scheduling does not change the independent uniform tuple under neutralization.
- A vertex placed in a separate piece might take a future candidate. The estimate for (11) counts all hits, including across pieces, with a union bound over all links. Conditioning on (11) before considering the hits would not justify a probability estimate.
- The obstruction permits arbitrary added edges. The chosen pair at a level must be nonadjacent in the **completion**. Two parents with this property cannot both occur in the old clique of a later join. The selection of a pair within one type is what gives a single position system on at least half the remaining levels.

## Reproduction

From the repository root on homelab run

```sh
python3 research/sudakov-degenerate-ramsey/check_separators.py
python3 research/sudakov-degenerate-ramsey/check_batches.py
```

The new [finite checks](check_separators.py) compared sequential and parallel pruning on all 1,024 triple families on five vertices. Of these 972 changed and 296 had nonempty final families. The smallest complexes containing the required old faces passed 3,584 witness patterns and 729 join tests. The backwards count passed 1,728 cases, 1,128 with a positive witness count. These use toy thresholds to test the combinatorial steps. The [previous checks](check_batches.py) reproduced 1,183 ordinary witness tests, 16 occupancy identities and 44,173 likelihood comparisons. These finite checks do not prove the asymptotic estimate.
