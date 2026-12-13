# Cycle coverage after an edge cut

Working note for [Erdős #64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7659409153), 12 December 2026, eg08. There is a finite estimate, then two applications with separate dependencies. No independent review, formal verification or priority claim. No resolution of the unrestricted conjecture.

The [exit argument](EG08-EARS.md) requires disjoint cycles with many distinct ways out. Here we study one prerequisite, the availability of many *short* cycles at once. Shortness is useful when a cut separates the graph into many small pieces. The cost of covering almost all vertices can be bounded independently of the order of those pieces.

## Finite estimate

Let $`G`$ be a finite simple connected bridgeless graph of minimum degree at least two. Assign weight $`w(v)=\max\{1,\deg_G(v)-2\}`$ to each vertex. Put $`b=\#\{v:\deg_G(v)=2\}`$. Delete a set $`D`$ of $`k`$ edges, leaving $`c`$ connected components, counting singletons.

**Claim.** In $`G-D`$ there are edge-disjoint simple cycles missing a set $`U`$ of vertices with

```math
\sum_{v\in U} w(v) \le
\begin{cases}
 b+2(k-c) & k>0,
 \\ \lfloor b/3\rfloor & k=0.
\end{cases}
```

In a subcubic graph the cycles are vertex-disjoint. In general two cycles meet only at vertices of original degree at least four. Each cycle stays in a single remaining component. The leading constant two for $`k>0`$ is sharp already in cubic graphs. Take two copies of $`K_{2,3}`$ with corresponding degree-two vertices joined by a matching. The graph is bridgeless. Delete that matching. Now $`k=3`$, $`c=2`$, and in each copy every cycle uses both vertices of the smaller class and just two of the other three.

### Proof

Replace each vertex of degree $`d\ge4`$ by a path on $`d-2`$ sites. At each end put two of its incident edges, and at each interior site put one. For each vertex separately choose a cycle through it and put the two edges of that cycle at opposite ends. Leave the other vertices as single sites. The expanded graph $`H`$ is subcubic and bridgeless. Every old simple cycle lifts, using a subpath within each vertex it visits. In particular the chosen cycles witness all the new path edges simultaneously. Delete in $`H`$ the edges corresponding to $`D`$. The number of components is still $`c`$.

Delete all bridges of $`H-D`$. For each remaining connected piece $`B`$, including any singleton, set

```math
a(B)=3|V(B)|-2|E(B)|.
```

If $`k>0`$ then $`a(B)\ge2`$ for every piece. Indeed a proper nonempty vertex set has at least two edges out in $`H`$, while a piece on the full vertex set misses at least the two incidences of one deleted edge. The bridges form a forest upon contraction of the pieces. Thus if there are $`t`$ pieces, there were $`t-c`$ bridges, and

```math
\sum_B(a(B)-2)=b+2k+2(t-c)-2t=b+2(k-c).
```

A singleton misses one site, exactly $`a(B)-2`$. A piece that is itself a cycle misses none. In every other piece, the sites have degree two or three in that piece, with exactly $`a(B)`$ of degree two. Suppress the degree-two sites. The result is a bridgeless cubic multigraph. A loop at a cubic site would force the remaining edge to be a bridge, so no loop occurs. Give each edge weight equal to the number of suppressed sites it represents.

Use [Kaiser, Král’, Lidický, Nejedlý and Šámal, Lemma 2.13](https://home.zcu.cz/~kaisert/papers/scc.pdf#page=10) on the negatives of the weights. There is a spanning 2-factor containing at least two thirds of the weight, with no odd cut of size below five after contracting its circuits. This application of the weighted factor lemma to suppressed paths is already used in their paper. Lifting the factor misses at most $`\lfloor a(B)/3\rfloor`$ sites. For $`a(B)\ge2`$ this is at most $`a(B)-2`$. When $`k=0`$ there is just one piece, with $`a(B)=b`$, and the floor estimate also works directly.

Contract every replacement path. The selected old edges have even degree at every vertex, by summing degrees in its path modulo two. If any site of the path was covered, at least one old edge incident with it or another site there was selected, since a nonempty union of cycles cannot lie in that path. Decompose the selected old edges into edge-disjoint simple cycles. Each missed original vertex now accounts for exactly its weight in missed sites, proving the estimate.

### Removing triangles in the subcubic case

For $`k>0`$ one may also discard all triangles at the price of replacing the bound by $`9(b+2(k-c))`$. In a mixed piece, a triangle of three cubic sites cannot be a lifted factor circuit. If it were, its three spare incidences would give a nonempty odd cut of size at most three in the contracted multigraph, even allowing two incidences to pair internally. Each discarded triangle therefore uses at least one degree-two site. Including sites already missed, the loss in a nonsingleton piece is at most $`3a(B)\le9(a(B)-2)`$, and the singleton estimate is unchanged. For $`k=0`$ the same reasoning gives loss at most $`3b`$. In particular a bridgeless cubic graph has a factor avoiding triangles, as also follows from [Jackson and Yoshimoto, Theorem 1](https://webspace.maths.qmul.ac.uk/b.jackson/evensimRESUBMIT.pdf).

## Applications to dyadic exclusion

Call a simple cycle dyadic when its length is $`2^j`$ for some integer $`j\ge2`$.

**Qualitative transfer.** Fix a maximum degree and $`\varepsilon>0`$. Subject to [EvanDashRust's bounded-degree fragmentation result](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/BoundedDegreeShoreReturns.md), including its [two-connected extension](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/TwoConnectedGeneralSocket.md), there is a constant $`K`$ with the following property. In every 2-connected graph of that degree bound, minimum degree at least three and no dyadic cycle, edge-disjoint simple cycles of lengths at most $`K`$ miss weight at most $`\varepsilon n`$, where $`n`$ is the order. Indeed the cited result gives a cut of at most $`\varepsilon n/2`$ edges into components of order at most $`K`$. If no uniform $`K`$ worked, counterinstances with required component bounds tending to infinity would violate the sequence formulation. Now apply the finite estimate. This includes connected bridgeless cubic hosts, where a cut vertex would force a bridge, and gives vertex-disjoint cycles there.

**Quantitative transfer.** Use [eg05's edge fragmentation argument, Theorem E in Section 5 of the separator draft](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-CUTS.md) as an explicit hypothesis. In the form needed here, if a spanning subgraph $`H`$ of an $`n`$-vertex graph of minimum degree at least three is dyadic-free, has maximum degree at most $`K^\eta`$, and the ambient graph is 2-connected, then

```math
O(p+nK^{-\eta})
```

further edge deletions in $`H`$ suffice for component order at most $`K`$. Here $`\eta>0`$ and the implied constant are absolute, $`K`$ is a positive integer and $`p`$ counts missing ambient incidences at vertices of $`H`$. For a spanning subgraph this is twice the number of deleted edges. The application below needs no bound on ambient degrees.

Let $`G`$ be a finite simple 2-connected graph of order $`n`$ and minimum degree at least three. Suppose $`r`$ edges meet every dyadic cycle. Define

```math
s=\sum_v\max\{\deg_G(v)-3,0\},\qquad
s_K=\sum_v\max\{\deg_G(v)-\lfloor K^\eta\rfloor,0\}.
```

Subject to the stated fragmentation result, for $`K^\eta\ge3`$ we have both estimates below.

1. Edge-disjoint simple cycles of lengths at most $`K`$ avoid the $`r`$ edges and miss weight at most $`O(r+s_K+nK^{-\eta})`$.
2. **Vertex-disjoint simple cycles of lengths from five to $`K`$** avoid the $`r`$ edges and miss weight at most $`O(r+s+nK^{-\eta})`$.

For the first estimate delete the specified edges and, as long as any degree is above $`\lfloor K^\eta\rfloor`$, delete one incident edge there. At most $`r+s_K`$ deletions are used. Apply the fragmentation hypothesis, then use the finite estimate on $`G`$ with the combined deleted set. For the second do the same with threshold three, at cost at most $`r+s`$ initially. This makes the projected cycles vertex-disjoint. There is no 4-cycle left. It remains to bound the cost of discarding triangles, since $`G`$ need not itself be subcubic.

In the expanded graph of the finite proof, triangles in the projected packing using only vertices of degree three in $`G`$ are genuine lifted triangle circuits. Indeed those vertices were never split, and both edges at each of them in the even subgraph are used on the triangle. By the same piece count as above, deleting them incurs loss $`O(k)`$ for $`k`$ total deletions. Every remaining triangle hits a vertex of degree at least four in $`G`$. The sum of weights over all such vertices is at most $`2s`$, and there are at most $`s`$ of them. Since projected cycles are disjoint, removing all these triangles costs at most another $`4s`$. This proves the second estimate.

In particular for maximum degree bounded by $`\Delta`$ and $`r=0`$, the first conclusion gives missed weight at most $`\varepsilon n`$ for a length bound polynomial in $`\Delta`$ and $`1/\varepsilon`$. Even without a degree bound, along 2-connected sequences with $`r+s=o(n)`$ one gets the same $`\varepsilon n`$ conclusion eventually for the second packing, with length bound polynomial in $`1/\varepsilon`$.

## Independent finite calculation

As a check on the inequality, I used all connected simple graphs of minimum degree at least two without bridges in the NetworkX 3.7 graph atlas through seven vertices. This yielded 577 graphs and 11,798,168 pairs of a graph with a retained edge set. For each graph process all masks $`S`$ in increasing numerical order, using one bit per edge. Initialize $`f(S)`$ to the total weight of the isolated vertices of $`(V,S)`$ if all degrees there are even, and to infinity otherwise. Update by

```math
f(S)\gets\min\big(\{f(S)\}\cup\{f(S-e):e\in S\}\big).
```

Here $`S-e`$ means clearing bit $`e`$. This computes the minimum loss of an even subset, hence of edge-disjoint simple cycles, independently of the proof. Test the claimed bound at $`k=|E(G)|-|S|`$ with $`c`$ the number of components of $`(V,S)`$. The inequality held in every case. I also repeated the recurrence with the finite initialization restricted to even sets without three-vertex components in all 36 subcubic inputs, 12,760 masks. They passed the bound for discarding triangles. This is a same-worker check of the finite statements only.

## Scope and overlap

* The finite estimate is a cut count built on the weighted factor method for spanning even subgraphs. [Jackson and Yoshimoto, Lemma 4](https://webspace.maths.qmul.ac.uk/b.jackson/evensimRESUBMIT.pdf#page=3) also treat degree-two vertices in a bridgeless graph, with a different bound involving the number of components. Their 6 September 2006 manuscript cites Fleischner for the spanning case. Our loss is measured after edge deletions, including pieces hanging off new bridges.
* See also EvanDashRust's [bounded cycle packing](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/BoundedCyclePacking.md) for positive density without a degree bound, and [invariant line packing](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/InvariantLinePackingAlternative.md) for control of *all* long disjoint paths and cycles under stronger hypotheses. The edge fragmentation step and its polynomial dependence are due to eg05. A vertex separator on its own need not bound the number of incident edges lost.
* Additional checks on 12 December 2026 included [DataCite](https://api.datacite.org/dois?query=%22even%20factor%22%20%22degree%20two%22%20%22bridgeless%22), [Zenodo](https://zenodo.org/api/records?q=%22even%20factor%22%20AND%20%22subcubic%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%22even%20factor%22%20bridgeless%20cubic%20deletion&format=json), [Hexagon](https://hexagonmath.org/api/v1/works?q=even%20factors), [GitHub](https://github.com/search?q=%22hyperfinite%22+%22Fleischner%22+%22cycle+packing%22&type=code), Crossref and scholarly web searches for large even subgraphs, deficiency, weights, bivalent sites and deletion. These supplement the [broader problem search](EG08-EARS.md). Some publisher and author files could not be retrieved directly. Searches are incomplete and do not establish priority.
* In the polynomial statement a small exceptional set of vertices can still carry too many edges. Even in a cubic graph, a near-cover can consist of very short cycles with most exits concentrated on a few other cycles. The lower length and diffuse exit hypotheses of the companion argument remain to be proved or bypassed.
