# Full orientation spectra with no triangles or five-cycles

**Theorem.** Let $`G`$ be a finite simple graph of order at least two with a Hamilton path. If $`G`$ has no triangle and no five-cycle, then its spectrum of general position numbers over orientations is the entire integer interval $`[2,c(G)]`$, where $`c(G)`$ is the largest order of an induced subgraph admitting a transitive orientation.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). Four-cycles and six-cycles are allowed. In a simple graph the cycle restriction is equivalent to excluding closed walks of lengths three and five. A repeated vertex before the end of an odd closed walk splits it into shorter closed walks, one odd, and there are no loops. The argument uses the [comparability suffix theorem](COMPARABILITY.md) and the [ordering argument for a missing score](BRIDGE.md#using-a-missing-score).

## Reduction to a suffix

Every pair of vertices is in general position. Every general position set induces a transitive orientation since two consecutive arcs without a forward shortcut form a directed geodesic. Thus the spectrum is contained in the stated interval. In a triangle-free graph transitive orientability is equivalent to bipartiteness. A transitive orientation must make every nonisolated vertex a source or a sink, and conversely all edges of a bipartite graph can be directed from one part to the other.

Fix $`2\le t\le c(G)`$ and take the shortest suffix of a fixed Hamilton path whose induced graph $`H`$ has $`c(H)=t`$. Such a suffix exists since adding one vertex changes $`c`$ by zero or one. Write $`0,\ldots,h-1`$ for its vertices in path order. If $`H`$ is bipartite it has order $`t`$, and the comparability suffix theorem gives the score. Henceforth $`H`$ is nonbipartite. By minimality

```math
c(H-0)=c(H)-1\le h-2,
```

so $`H-0`$ is also nonbipartite and $`h\ge8`$.

For a linear order $`L`$ of $`H`$, let $`f(L)`$ denote the maximum size of a subset inducing a transitive orientation when edges point forward in $`L`$. It suffices to find an order with

```math
f(L)\le c(H)-2.
```

Indeed orient the preceding part of the Hamilton path forward, its chords backward and all edges across the cut into $`H`$. Attain $`c(H)`$ in $`H`$ by orienting a maximum induced bipartite subgraph transitively with all its boundary edges pointing outward. If $`t`$ were absent, the score would be at least $`t+1`$. The ordering argument then gives an orientation of this cut with a maximum set of size at least $`t+1`$ whose selected edges inside $`H`$ all point forward in $`L`$. The preceding path is geodesic, so at least $`t-1`$ vertices lie in $`H`$, contradicting the bound.

## Adjacent vertices of degree at least three

Suppose $`a,b`$ are adjacent and each has degree at least three in $`H`$. Choose two neighbours $`a_1,a_2`$ of $`a`$ other than $`b`$ and two neighbours $`b_1,b_2`$ of $`b`$ other than $`a`$. These give six distinct vertices by triangle-freeness. Put

```math
X=N(b),\qquad Y=N(a),\qquad F=X\cup Y.
```

Both $`X`$ and $`Y`$ are independent and they are disjoint by triangle-freeness. Let $`U=N(X)\setminus F`$ and $`W=N(Y)\setminus F`$ be their respective sets of neighbours outside $`F`$.

The sets $`U,W`$ are disjoint. A vertex in both would have neighbours in $`X,Y`$ joined inside $`F`$ by a path of length one or three, giving a triangle or five-cycle. Also $`U`$ is independent. If two of its vertices are adjacent, their neighbours in $`X`$ either coincide or are joined by a path of length two through $`b`$, again giving a triangle or five-cycle. Likewise $`W`$ is independent.

Take an order $`L`$ starting with $`U`$ and ending with $`W`$, and place the six chosen vertices between them in the relative order

```math
a_1,a,a_2,b_1,b,b_2.
```

Other vertices may go anywhere between $`U`$ and $`W`$. Every transitive subset $`S`$ in this order omits at least two vertices of $`F`$, since it must omit a vertex of each of the two disjoint directed three-vertex paths displayed in the order.

We can now orient the larger set $`S\cup F`$ transitively. Keep all arcs within $`S\setminus F`$. The selected vertices of $`U`$ are sources there and those of $`W`$ are sinks by independence and the order. Make every vertex of $`X`$ a sink and every vertex of $`Y`$ a source. This is consistent since $`X,Y`$ are independent. The new edges from outside $`F`$ all go from $`U`$ to $`X`$ or from $`Y`$ to $`W`$, so no directed two-edge path arises. Thus $`c(H)\ge |S\cup F|\ge |S|+2`$, as required.

## All other suffixes

Suppose no adjacent vertices of $`H`$ both have degree at least three. Every chord touches vertex $`0`$ or $`h-1`$, since two internal endpoints would both have degree at least three. Deleting both ends therefore leaves a bipartite path. It follows that $`c(H-0)\ge h-2`$, so $`c(H)\ge h-1`$ by minimality.

Use Hamilton order for $`L`$. If $`h\ge9`$, the first nine positions give three disjoint directed three-vertex paths. A transitive subset has to omit at least one vertex of each, giving $`f(L)\le h-3\le c(H)-2`$.

Finally suppose $`h=8`$. The path on vertices $`1,\ldots,7`$ together with its chords to the last vertex is nonbipartite. Some chord must therefore have even difference between its endpoint labels, since otherwise the label parities give a bipartition. This difference is at least six by the exclusion of triangles and five-cycles. Hence $`1`$ and $`7`$ are adjacent.

A subset of six positions in $`0,\ldots,7`$ that avoids three consecutive positions must omit positions $`2,5`$. Indeed its two omissions split the six selected positions into at most three runs, each of length at most two. But then $`0\to1\to7`$ lies in the subset, another contradiction. Thus $`f(L)\le5\le c(H)-2`$, completing the proof.

## Lean verification

[GPShortChords.lean](GPShortChords.lean) proves the minimal suffix, chord and Hamilton-order lemmas. [GPDoubleStar.lean](GPDoubleStar.lean) handles adjacent vertices of degree at least three. [GPNoOdd.lean](GPNoOdd.lean) combines them to prove the spectrum and interval statements with the closed-walk hypotheses above. Run the [combined verification](INTERVAL.md#lean-verification).

## Finite check

From this directory run `python3 -I -B check_odd_girth.py` with Python 3.10 or later. The [checker](check_odd_girth.py) enumerates all 4,765 graphs on two through nine vertices in fixed Hamilton order without triangles or five-cycles. For each of the 4,709 graphs with adjacent vertices of degree at least three it constructs one such order and checks the extension for every transitive subset, totalling 1,116,500 extensions. Of the remaining graphs, six stay nonbipartite after deleting the first vertex, three each on eight and nine vertices. It verifies the Hamilton-order bound for all six. This is a regression of the written proof.
