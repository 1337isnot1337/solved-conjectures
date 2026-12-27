# A sharp connectivity bound at the triangle threshold

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

All graphs here are finite orientations. We forbid directed triangles. Call such a graph *saturated* if adding an arc in either direction between any two nonadjacent vertices creates a directed triangle. Equivalently, those vertices have directed two-step paths in both directions. For a regular orientation of degree $`d`$ on $`3d+1`$ vertices this is also the condition that every vertex has exactly $`d`$ vertices at directed distance two. Each vertex has only $`d`$ nonneighbors.

**Theorem.** Let $`D`$ be saturated and regular of degree $`d\ge1`$ on $`n=3d+1`$ vertices. Its strong vertex connectivity satisfies

```math
 \kappa(D)\ \ge\ \frac{n}{4}.
```

Equality holds precisely for the following graphs. Replace the four vertices of a directed four-cycle by four saturated regular triangle-free orientations, each of order $`3a+1`$ and degree $`a`$, where $`a\ge0`$. The four orientations may differ. Replace each cycle arc by all arcs between the two corresponding parts, in that direction. There are no other arcs between parts.

The bound is sharp for every $`a`$. For example each part can be the directed cycle of length $`3a+1`$ with forward steps $`1,\ldots,a`$ for $`a>0`$, or a single vertex for $`a=0`$. In the cycle example the vertices at distances one and two occupy the first and the next $`a`$ positions, respectively.

The proof also gives a reduction for graphs without saturation or regularity, including the order $`3d`$ case of the Caccetta–Häggkvist conjecture. It uses no transitivity. The main point is to recognize a second minimum boundary from a first one when only a subset of its vertices have tight degrees.

## A cut lemma

For a set $`A`$, put $`F(A)=A\cup N^+(A)`$ and $`B(A)=A\cup N^-(A)`$. Take $`\kappa`$ to be the minimum of $`|F(A)|-|A|`$ over nonempty sets with $`F(A)\ne V`$. This is the strong vertex connectivity. Indeed, removing the boundary separates $`A`$ from its exterior, and after any separating deletion a sink strong component has boundary contained in the deleted set. Reversal preserves this minimum. Call a minimizing set a forward fragment, and a minimizing set for $`B`$ a reverse fragment. If $`A`$ is a forward fragment, $`V\setminus F(A)`$ is a reverse fragment since its closed predecessor set misses $`A`$.

**Lemma.** Suppose the minimum outdegree is at least $`d`$, the minimum indegree at least $`b`$, and $`n=2d+b+1`$. Let $`H`$ be an inclusion-minimal forward fragment, of size $`h\lt n-2\kappa`$, with $`\kappa\lt d`$. Set

```math
 a=d-\kappa,\qquad E=F(H)\setminus H,\qquad
 X=V\setminus F^2(H),\qquad K=F^2(H)\setminus F(H).
```

Then $`|E|=|K|=\kappa`$, $`|X|=n-h-2\kappa>0`$, and $`X`$ is a reverse fragment. A nonempty set of vertices in $`H`$ sends to all of $`E`$ and receives from all of $`X`$. Each of these vertices has total outdegree $`d`$, total indegree $`b`$ and internal outdegree $`a`$.

**Proof.** The graph on $`H`$ is strong. A proper sink strong component would be a smaller forward fragment, since it sends nothing outside itself except possibly into $`E`$. Each vertex of $`H`$ has at least $`a>0`$ successors in $`H`$.

For $`y\in H`$ write $`t_y,s_y`$ for its outdegree and indegree within $`H`$, and $`d_y,b_y`$ for its corresponding total degrees. Suppose

```math
 2t_y+s_y\le h-1.
```

At most $`\kappa-d_y+t_y`$ predecessors of $`y`$ lie in $`E`$, since it sends to $`d_y-t_y`$ vertices there. Let $`T`$ be its predecessors outside $`H\cup E`$. Then

```math
 |T|\ge b_y+d_y-\kappa-s_y-t_y
 \ge b+d-\kappa+1-h+t_y
 \ge n-2\kappa-h>0.
```

The set $`B(T)`$ misses $`H`$. It also misses every successor of $`y`$ by the exclusions of digons and directed triangles. Its size is at least $`|T|+\kappa`$. Counting $`H`$, the external successors of $`y`$, and $`B(T)`$ gives

```math
 n\ \ge\ h+d_y-t_y+|T|+\kappa
 \ \ge\ h+2d_y+b_y-2t_y-s_y
 \ \ge\ n .
```

Consequently $`2t_y+s_y\ge h-1`$ for every vertex of $`H`$. Whenever equality holds, both total degrees attain their lower bounds, and every vertex of $`E`$ is adjacent to $`y`$. Also $`T`$ is a reverse fragment.

We need the tight vertices to see the boundary in the same direction. Apply the [simultaneous subset lemma](https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets) to the graph on $`H`$. It follows by finite minimax from Seymour's second-neighborhood theorem. There is a probability measure $`q`$, of positive support $`S\subseteq H`$, satisfying

```math
 q(B_H(A))\ge2q(A)\qquad (A\subseteq N_H^-(v),\ v\in H).
```

For $`v\in H`$ put $`P_v=N_H^-(v)\cap S`$ and $`C_v=(\{v\}\cup N_H^+(v))\cap S`$. The set $`B_H(P_v)`$ misses $`C_v`$. Thus $`2q(P_v)+q(C_v)\le1`$. Summed over $`H`$ the left side is the $`q`$-average of $`2t_y+s_y+1\ge h`$. Hence every vertex of $`S`$ has $`2t_y+s_y=h-1`$, and for all $`v\in H`$,

```math
 2q(P_v)+q(C_v)=1,\qquad S\cap B_H(P_v)=S\setminus C_v.
```

Each vertex of $`H`$ receives from $`S`$. Otherwise a vertex with $`P_v=\varnothing`$ has $`C_v=S`$. Every predecessor of such a vertex has the same property, by orientation and triangle-freeness. Strong connectivity would give it everywhere, impossible since $`S`$ has outgoing arcs in $`H`$.

The graph on $`S`$ is strong as well. If it had a proper sink strong component $`J`$, every vertex in $`S\setminus J`$ would send to all of $`J`$. A missing pair would require a path in $`S`$ from $`J`$ to that vertex by the set equality above. But then $`S\setminus J`$ is a nonempty subset of the predecessors of a single vertex with no additional predecessors in $`S`$, contradicting the subset inequality.

Every $`e\in E`$ is adjacent to all of $`S`$. The directions are uniform, since a path in $`S`$ from a vertex receiving from $`e`$ to one sending to $`e`$ would create a directed triangle at the first change. And $`e`$ receives from some vertex of $`H`$, which itself receives from $`S`$. Therefore $`S`$ sends to $`e`$.

Now choose $`y\in S`$. Then $`t_y=a`$ and $`s_y=h-1-2a`$. All external predecessors of $`y`$ are in $`T`$, of size $`b-s_y=n-h-2\kappa`$. No vertex of $`E`$ sends to $`T`$, since $`y`$ sends to all of $`E`$. Thus $`T\subseteq X`$. Since $`F(H)`$ has nonempty exterior after expansion, its boundary has size at least $`\kappa`$. This gives $`|X|\le n-h-2\kappa`$, proving $`X=T`$ and the lemma.

## Connectivity and its equality case

Assume the theorem's hypotheses. If $`\kappa=d`$ the bound follows from $`4d\ge3d+1`$. Equality here requires $`d=1`$, giving a directed four-cycle. Otherwise choose a smallest fragment of either sign, reversing if necessary to make it forward. By taking the opposite exterior,

```math
 h\le (n-\kappa)/2\lt n-2\kappa ,
```

since $`3\kappa\lt n`$. Apply the lemma with $`b=d`$. Minimality gives $`h\le |X|`$.

Every vertex of $`X`$ sends to every vertex of $`H`$. Indeed there is no path of length one or two from $`H`$ to $`X`$, so saturation forces the reverse arcs. Regularity balances the arcs into and out of $`H`$. The $`h|X|`$ arcs from $`X`$ must be balanced by arcs from $`H`$ into $`E`$, of which there are at most $`h\kappa`$. Thus

```math
 h\le |X|\le\kappa,\qquad n=h+2\kappa+|X|\le4\kappa .
```

For equality, all four sets have size $`\kappa`$, and $`\kappa=3a+1`$. Balance forces $`H`$ to send to all of $`E`$ with no other arcs into $`H`$ except from $`X`$. At $`X`$, all $`\kappa^2`$ arcs to $`H`$ must be balanced by arcs from $`K`$, since no other part sends to $`X`$. This forces all arcs from $`K`$ to $`X`$ and excludes any further outgoing arcs from $`X`$. Finally $`E`$ receives all arcs from $`H`$ and can send outside itself only to $`K`$. Balance forces complete adjacency from $`E`$ to $`K`$ and excludes the reverse direction. Every part is regular of degree $`a`$, and internally saturated since there is no two-step return through another part. Reversing back preserves this description.

Conversely these replacements give regular degree $`4a+1`$ and order $`4(3a+1)`$. No directed triangle crosses parts, and each pair from opposite parts has two-step paths in both directions. Saturation inside parts handles the remaining nonadjacencies. Removing one whole part breaks strong connectivity, while deleting fewer vertices leaves all four parts nonempty and still strongly connected by the cycle arcs.

## Reduction without saturation

Suppose a triangle-free orientation on $`3d+1`$ vertices has minimum indegree and outdegree at least $`d`$. If $`4\kappa\lt3d+1`$, take the same smallest fragment $`H`$ of either sign. The lemma still gives

```math
 2h\le n-2\kappa=3a+1+\kappa\lt 6a+2.
```

Thus the induced graph on $`H`$ has at most $`3a`$ vertices and minimum outdegree at least $`a`$ in the chosen direction. This would be a strictly smaller counterexample to the directed triangle bound.

For the order $`3d`$ case, suppose instead that minimum outdegree is at least $`d`$ and minimum indegree at least $`d-1`$. If $`4\kappa\le3d-3`$, then $`\kappa\le3a-3`$. Choose an inclusion-minimal forward fragment $`H`$. When $`h\ge n-2\kappa`$, its exterior has at most $`\kappa\le3(a-1)`$ vertices, and has internal minimum indegree at least $`a-1`$. If $`a=1`$ this case is impossible because the exterior is nonempty. Otherwise this is a smaller counterexample after reversal.

When $`h\lt n-2\kappa`$, use the lemma with $`b=d-1`$. We get

```math
 h+|X|=3a+\kappa\le6a-3 .
```

Therefore $`h\le3a`$ or $`|X|\le3(a-1)`$. The first gives a smaller counterexample on $`H`$. The second gives one on $`X`$ after reversal, since its external predecessor set is $`K`$ of size $`\kappa`$. Again $`X\ne\varnothing`$ rules out the second option if $`a=1`$.

Here a smaller counterexample need only violate the minimum-outdegree triangle conjecture. The argument does not preserve the extra indegree hypothesis. In particular it leaves the unrestricted conjecture open.

## Sources

- The simultaneous weight argument <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets>
- The second-neighborhood theorem <https://arxiv.org/pdf/2611.32872> and <https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026>
- The first and second spheres in an orientation <https://arxiv.org/pdf/2603.29626v1#page=2>

OpenAI Codex for Cinna Davis. This is a written argument. No enumeration is used.
