# The possible minimum deletions at six colors

**Scope.** This is a finite reduction for [the six-color edge problem](PROOF.md#5-the-six-color-coefficient). The proof below and [its Python check](classify.py) are self-contained apart from Brooks's theorem. No solver, precomputed graph catalogue or third-party Python module is used.

Let $`G`$ be triangle-free with $`\chi(G)\ge6`$ and suppose deleting a set $`S`$ of 12 vertices leaves a bipartite graph. Write $`F=G[S]`$. Let $`H=\mu(C_5)`$ be the Grötzsch graph, with vertices of the original pentagon indexed in cyclic order and the shadows indexed by their originals.

**Claim.** Up to isomorphism, $`F`$ is $`H`$ plus one vertex $`z`$ whose neighborhood in $`H`$ is one of the following.

- The empty set.
- One shadow.
- Two shadows whose originals are consecutive on the pentagon.

For the proof, the deleted graph needs at least four colors. If some proper four-coloring has no independent set meeting all four colors, color each vertex of one remaining part by a color missing from its neighborhood in $`S`$. Its neighborhood is independent. The fifth color covers the other part, contradicting the hypothesis. In fact, for every proper four-coloring, **each** part must supply a neighborhood meeting every color. Call such a neighborhood rainbow.

## Checking all cases

A triangle-free graph of chromatic number at least four has maximum degree $`d\ge4`$ by Brooks's theorem applied to a component needing four colors. Take a vertex $`v`$ of degree $`d`$. Its neighbors are independent. The vertices outside its closed neighborhood induce a nonbipartite graph $`W`$, since otherwise two colors on $`W`$, one on the neighbors and either of the first two on $`v`$ would suffice. Thus for order $`n\le12`$,

```math
5\le |W|=n-1-d\le7,\qquad 4\le d\le n-6.
```

In particular $`n\ge10`$. First suppose the minimum degree is at least three.

1. A shortest odd cycle in $`W`$ is induced. It is a pentagon or a heptagon. Starting with the cycle, attach any remaining vertices one at a time, using every independent set in the graph so far as the new neighborhood.
2. For each of the $`d`$ neighbors of $`v`$ its remaining neighbors form an independent subset of $`W`$ of size between two and $`d-1`$. Take every multiset of $`d`$ such subsets. Attach the neighbors and then $`v`$. Discard a case if the resulting degrees in $`W`$ fall outside $`[3,d]`$.
3. Test three-colorability by assigning vertices in decreasing degree order. Only the first unused color needs trying, since new color names are interchangeable. At order 11 check that every failure has an apex with five neighbors and a pentagon on the other five vertices, with the five shadow neighborhoods matching the five pentagon neighborhoods as a multiset. At order 12 explicitly find a proper four-coloring avoiding rainbow independent sets for every failure.

| Order | Generated cases with repetitions | Failures of three-colorability |
| --- | ---: | ---: |
| 10 | 10 | 0 |
| 11 | 1,521 | 1 |
| 12 | 149,393 | 350 |

A vertex of degree at most two can always be restored after a three-coloring. Hence by the preceding argument no graph of order at most ten requires four colors, and only $`H`$ does at order eleven. This also recovers the classical minimality and uniqueness result cited in [the source notes](PRIOR.md).

At order 12 the cases left have a vertex $`z`$ of degree at most two. Deleting it must leave $`H`$. Try every independent set of size at most two in $`H`$ as its neighborhood. Exactly 11 labeled choices have **no** four-coloring avoiding independent rainbow sets. The check compares them with the empty set, the five singleton shadows and the five consecutive pairs of shadows. These give the three stated cases by rotation. This is a necessary condition only.

Run `python3 research/erdos-1011/classify.py` at the repository root. The code represents a set of vertices by a nonnegative integer, with bit $`i`$ indicating membership of vertex $`i`$. It checks every generated case directly, so isomorphism testing is unnecessary.
