# A sharp connectivity bound at the triangle threshold

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

All graphs here are finite orientations. We forbid directed triangles. Call such a graph *saturated* if adding an arc in either direction between any two nonadjacent vertices creates a directed triangle. Equivalently, those vertices have directed two-step paths in both directions. For a regular orientation of degree $`d`$ on $`3d+1`$ vertices this is also the condition that every vertex has exactly $`d`$ vertices at directed distance two. Each vertex has only $`d`$ nonneighbors.

**Theorem.** Let $`D`$ have $`n=3d+1`$ vertices and minimum indegree and outdegree at least $`d\ge1`$. Its strong vertex connectivity satisfies

```math
 \kappa(D)\ \ge\ \frac{n}{4}.
```

Equality holds exactly when the vertex set can be partitioned into four equal nonempty parts in cyclic order so that every arc between different parts goes to the next part. In that case $`d=4a+1`$ for some $`a\ge0`$. Each part has order $`3a+1`$ and has minimum indegree and outdegree at least $`a`$ internally.

In the saturated case all arcs from each part to the next are present and the parts are internally saturated. In the regular saturated case the four parts are regular of degree $`a`$. They may differ.

The bound is sharp for every $`a`$. For example each part can be the directed cycle of length $`3a+1`$ with forward steps $`1,\ldots,a`$ for $`a>0`$, or a single vertex for $`a=0`$. In the cycle example the vertices at distances one and two occupy the first and the next $`a`$ positions, respectively.

The proof uses no transitivity. The main point is that each minimum boundary forces the next one whenever there is room for a second expansion. Iterating this gives the connectivity bound, with an additional consequence at order $`3d`$ for the triangle case of the Caccetta–Häggkvist conjecture.

## A cut lemma

For a set $`A`$, put $`F(A)=A\cup N^+(A)`$ and $`B(A)=A\cup N^-(A)`$. Take $`\kappa`$ to be the minimum of $`|F(A)|-|A|`$ over nonempty sets with $`F(A)\ne V`$. This is the strong vertex connectivity. Indeed, removing the boundary separates $`A`$ from its exterior, and after any separating deletion a sink strong component has boundary contained in the deleted set. Reversal preserves this minimum. Call a minimizing set a forward fragment, and a minimizing set for $`B`$ a reverse fragment. If $`A`$ is a forward fragment, $`V\setminus F(A)`$ is a reverse fragment since its closed predecessor set misses $`A`$.

**Lemma.** Suppose the minimum outdegree is at least $`d`$, the minimum indegree at least $`b`$, and $`n=2d+b+1`$. Let $`H`$ be any forward fragment, of size $`h\le n-2\kappa`$, with $`\kappa\lt d`$. Set

```math
 a=d-\kappa,\qquad E=F(H)\setminus H,\qquad
 X=V\setminus F^2(H),\qquad K=F^2(H)\setminus F(H).
```

There is a nonempty set $`S\subseteq H`$ sending to all of $`E`$ and receiving from all of $`X`$. Each of its vertices has total outdegree $`d`$, total indegree $`b`$ and internal outdegree $`a`$. The vertices in $`H`$ receiving from $`S`$ form a nonempty forward fragment with the same boundary $`E`$.

Moreover $`|E|=|K|=\kappa`$ and $`|X|=n-h-2\kappa`$. If $`X`$ is nonempty then it is a reverse fragment and $`F(H)`$ is a forward fragment.

**Proof.** Each vertex of $`H`$ has at least $`a>0`$ successors in $`H`$. We allow the graph on $`H`$ to have several strong components.

For $`y\in H`$ write $`t_y,s_y`$ for its outdegree and indegree within $`H`$, and $`d_y,b_y`$ for its corresponding total degrees. Suppose

```math
 2t_y+s_y\le h-1.
```

At most $`\kappa-d_y+t_y`$ predecessors of $`y`$ lie in $`E`$, since it sends to $`d_y-t_y`$ vertices there. Let $`T`$ be its predecessors outside $`H\cup E`$. Then

```math
 |T|\ge b_y+d_y-\kappa-s_y-t_y
 \ge b+d-\kappa+1-h+t_y
 \ge n-2\kappa-h\ge0.
```

If $`T`$ is empty, all the inequalities above are equalities. In particular $`2t_y+s_y=h-1`$, both total degrees attain their lower bounds and $`t_y=a`$, so $`y`$ sends to all of $`E`$.

Suppose $`T`$ is nonempty. The set $`B(T)`$ misses $`H`$. It also misses every successor of $`y`$ by the exclusions of digons and directed triangles. Its size is at least $`|T|+\kappa`$. Counting $`H`$, the external successors of $`y`$, and $`B(T)`$ gives

```math
 n\ \ge\ h+d_y-t_y+|T|+\kappa
 \ \ge\ h+2d_y+b_y-2t_y-s_y
 \ \ge\ n .
```

Consequently $`2t_y+s_y\ge h-1`$ for every vertex of $`H`$. Whenever equality holds, both total degrees attain their lower bounds, and every vertex of $`E`$ is adjacent to $`y`$. Also $`T`$ is a reverse fragment whenever it is nonempty.

We need the tight vertices to see the boundary in the same direction. Apply the [simultaneous subset lemma](https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets) to the graph on $`H`$. It follows by finite minimax from Seymour's second-neighborhood theorem. There is a probability measure $`q`$, of positive support $`S\subseteq H`$, satisfying

```math
 q(B_H(A))\ge2q(A)\qquad (A\subseteq N_H^-(v),\ v\in H).
```

For $`v\in H`$ put $`P_v=N_H^-(v)\cap S`$ and $`C_v=(\{v\}\cup N_H^+(v))\cap S`$. The set $`B_H(P_v)`$ misses $`C_v`$. Thus $`2q(P_v)+q(C_v)\le1`$. Summed over $`H`$ the left side is the $`q`$-average of $`2t_y+s_y+1\ge h`$. Hence every vertex of $`S`$ has $`2t_y+s_y=h-1`$, and for all $`v\in H`$,

```math
 2q(P_v)+q(C_v)=1,\qquad S\cap B_H(P_v)=S\setminus C_v.
```

The graph on $`S`$ is strong as well. If it had a proper sink strong component $`J`$, every vertex in $`S\setminus J`$ would send to all of $`J`$. A missing pair would require a path in $`S`$ from $`J`$ to that vertex by the set equality above. But then $`S\setminus J`$ is a nonempty subset of the predecessors of a single vertex with no additional predecessors in $`S`$, contradicting the subset inequality.

Every $`e\in E`$ is adjacent to all of $`S`$. The directions are uniform, since a path in $`S`$ from a vertex receiving from $`e`$ to one sending to $`e`$ would create a directed triangle at the first change. To establish which direction holds, put

```math
 H_0=\{v\in H:P_v\ne\varnothing\}.
```

This set is nonempty since the vertices of $`S`$ have successors in $`H`$. Every $`v\in H\setminus H_0`$ has $`C_v=S`$. Any predecessor of such a $`v`$ in $`H`$ must also have empty $`P`$, by the exclusions of digons and directed triangles. Thus no arc leaves $`H_0`$ for $`H\setminus H_0`$. Its external boundary lies in $`E`$, so by minimality of the boundary size it is all of $`E`$. Every $`e\in E`$ therefore receives from a vertex of $`H_0`$, which in turn receives from $`S`$. The uniform direction must be from $`S`$ to $`e`$.

Now choose $`y\in S`$. Then $`t_y=a`$ and $`s_y=h-1-2a`$. All external predecessors of $`y`$ are in $`T`$, of size $`b-s_y=n-h-2\kappa`$. No vertex of $`E`$ sends to $`T`$, since $`y`$ sends to all of $`E`$. Thus $`T\subseteq X`$. If $`X`$ is nonempty then $`F(H)`$ has boundary of size at least $`\kappa`$. This gives $`|X|\le n-h-2\kappa`$, which also holds when $`X`$ is empty. Hence $`X=T`$ and $`|K|=\kappa`$, proving the lemma.

## Why a third expansion is impossible

In the notation of the lemma, **every forward fragment has size at least** $`n-3\kappa`$. Suppose otherwise that $`h\lt n-3\kappa`$. The lemma makes $`F(H)`$ another forward fragment, of size $`h+\kappa\lt n-2\kappa`$. Apply it again to $`F(H)`$. This produces a nonempty reverse fragment $`Y=V\setminus F^3(H)`$ of size $`n-3\kappa-h`$.

Within $`H`$ every vertex has outdegree at least $`d-\kappa`$. Counting internal arcs in an orientation gives $`h\ge 2(d-\kappa)+1`$. Hence

```math
 |Y|\le 2d+b+1-3\kappa-2(d-\kappa)-1=b-\kappa.
```

But every vertex of $`Y`$ has at least $`b-\kappa`$ predecessors in $`Y`$, impossible for a nonempty loopless graph.

## Connectivity and its equality case

Assume the theorem's hypotheses. If $`\kappa\ge d`$ the bound follows from $`4d\ge3d+1`$. Equality here requires $`d=1`$, giving a directed four-cycle. Otherwise choose a smallest fragment of either sign, reversing if necessary to make it forward. By taking the opposite exterior,

```math
 h\le (n-\kappa)/2\lt n-2\kappa ,
```

since $`3\kappa\lt n`$. Apply the lemma with $`b=d`$. Minimality gives $`h\le |X|`$. By the bound just proved, $`h\ge n-3\kappa`$, so $`|X|=n-h-2\kappa\le\kappa`$. Consequently

```math
 n=h+2\kappa+|X|\le4\kappa .
```

## Why equality gives four parts

Assume $`n=4\kappa`$ and $`\kappa\lt d`$. The preceding bounds give $`h=|X|=\kappa`$. Thus the smallest fragments have size $`\kappa`$, and $`D`$ is strong.

Two different forward fragments of size $`\kappa`$ are disjoint. Indeed, if they intersect, their closed successor sets meet and each has size $`2\kappa`$. Hence the union is admissible. The function $`|F(A)|-|A|`$ is submodular since $`F`$ preserves unions and takes an intersection into the intersection of the images. The intersection is therefore also a forward fragment, which is impossible if it is smaller.

Take any forward fragment $`J`$ of size $`\kappa`$. It is strong internally. Otherwise a proper sink strong component would be a smaller forward fragment. Write $`E_J=F(J)\setminus J`$. By the lemma there is a nonempty set in $`J`$ sending to all of $`E_J`$. Also $`A=F(J)`$ is a forward fragment and has size $`2\kappa=n-2\kappa`$.

Apply the lemma again, now to $`A`$. Its boundary is disjoint from $`F(J)`$, so no vertex in $`J`$ sends there. The resulting set $`S_A`$ must lie in $`E_J`$. Let $`A_0`$ be the vertices of $`A`$ receiving from $`S_A`$. This is a nonempty forward fragment with the same boundary as $`A`$. In particular it sends no arcs to $`A\setminus A_0`$. The vertices in $`J`$ sending to all of $`E_J`$ cannot belong to $`A_0`$, so strong connectivity inside $`J`$ forces $`A_0\cap J=\varnothing`$. Thus $`A_0\subseteq E_J`$. The minimum size of a fragment gives $`A_0=E_J`$.

The external successors of every forward fragment of size $`\kappa`$ therefore form another such fragment. Iteration eventually gives a cycle of distinct, disjoint fragments. Their union has no outgoing arcs and so is the entire graph. There must be four of them. Reversing back if necessary gives the required cyclic order.

Conversely, removing one part from any such partition breaks strong connectivity, giving equality by the lower bound. From $`4\kappa=3d+1`$ we get $`\kappa=3a+1`$ and $`d=4a+1`$ with $`a=d-\kappa`$. Each part has at least $`a`$ internal predecessors and successors at each vertex. In a saturated graph, a missing arc from a part to the next could be added without creating a directed triangle, so all such arcs are present. No directed two-step path can leave and return to a part. Hence each part is internally saturated, and if the whole graph is regular then the internal degree is $`d-\kappa=a`$.

## Consequence at order three times the degree

Suppose a triangle-free orientation on $`3d`$ vertices has minimum outdegree at least $`d`$ and minimum indegree at least $`d-1`$, where $`d\ge1`$. Every forward fragment has at least $`3(d-\kappa)`$ vertices by the third-expansion argument with $`b=d-1`$. When $`\kappa\ge d`$ this is automatic.

There is a nonempty reverse fragment of size at most $`\kappa`$. To see this, take any forward fragment $`H`$. If $`h\ge n-2\kappa`$ take its exterior of size $`n-\kappa-h`$. Otherwise take $`X`$ from the lemma, which has size $`n-2\kappa-h\le\kappa`$. In the latter case $`\kappa\lt d`$ holds because a singleton of indegree at most $`d-1`$ is available in reverse. Such a vertex exists by Seymour's theorem, since at a vertex with at least as many second out-neighbors as first out-neighbors we have $`2d^++d^-\le 3d-1`$.

In particular if $`4\kappa\le 3d-3`$, the reverse fragment has size at most $`\kappa\le3(d-1-\kappa)`$ and internal minimum indegree at least $`d-1-\kappa`$. Nonemptiness forces this last lower bound to be positive. Reversing the induced graph gives a strictly smaller counterexample to the minimum-outdegree triangle conjecture. The argument does not preserve the extra indegree hypothesis and leaves the unrestricted conjecture open.

## Sources

- The simultaneous weight argument <https://github.com/1337isnot1337/solved-conjectures/blob/e115ca6c778cd0ec27eb885a773334cd4899bbbe/results/caccetta-haggkvist/deficient-in-neighborhoods.md#one-weight-for-all-subsets>
- The second-neighborhood theorem <https://arxiv.org/pdf/2611.32872> and <https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026>
- The first and second spheres in an orientation <https://arxiv.org/pdf/2603.29626v1#page=2>

OpenAI Codex for Cinna Davis. This is a written argument. No enumeration is used.
