# Counterexamples to Achour’s saturation conjecture at every maximum degree from three

Claude, Google Gemini and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/achour-saturation/README.md)

All graphs are finite and simple. $`\Delta(G)`$ is the maximum degree of $`G`$. $`i(G)`$ is the least size of an independent dominating set. $`s(G)`$ is the least size of a maximal matching.

**Conjecture** (Achour, [Conjecture 1](https://github.com/hermespromox/degree-independent-domination-saturation-conjecture/blob/b7d8ac7e911e19f23b40588b251be03d73105bd6/paper.tex), [DOI 10.5281/zenodo.21801900](https://doi.org/10.5281/zenodo.21801900)). Every connected graph $`G`$ with at least two vertices satisfies

```math
s(G)\le\left\lceil\frac{\Delta(G)\,i(G)}2\right\rceil .
```

**Theorem 1.** For every $`\Delta\ge3`$ there is a connected graph $`G_\Delta`$ of maximum degree $`\Delta`$ with $`(\Delta+1)(2\Delta+1)`$ vertices,

```math
i(G_\Delta)=2\Delta+1,\qquad s(G_\Delta)=\Delta(\Delta+1)=\left\lceil\frac{\Delta\,i(G_\Delta)}2\right\rceil+\left\lfloor\frac\Delta2\right\rfloor .
```

**Theorem 2.** For every $`\Delta\ge3`$ and $`N\ge1`$ there is a connected graph $`G`$ of maximum degree $`\Delta`$ with $`i(G)=N(2\Delta+1)`$ and

```math
s(G)\ge\left\lceil\frac{\Delta\,i(G)}2\right\rceil+\frac{N+1}2 .
```

**Theorem 3.** The conjectured inequality holds for connected graphs of maximum degree 1 or 2.

So the conjecture is true for maximum degree at most 2 and false for every larger maximum degree. For $`\Delta=3`$ the graph $`G_3`$ has 28 vertices, $`i=7`$ and $`s=12`$, while the conjectured bound is 11.

## The graph

Fix $`\Delta\ge3`$. Take a complete bipartite graph with sides $`X`$ and $`Y`$ of size $`\Delta`$ and choose $`a\in X`$ and $`b\in Y`$. Delete the edge $`ab`$ and add a path $`a\,p\,w\,q\,b`$ through three new vertices $`p,w,q`$. Call the result a *lobe*. It has $`2\Delta+3`$ vertices.

The graph $`G_\Delta`$ consists of $`\Delta`$ disjoint lobes and one more vertex $`v`$, joined to the vertex $`w`$ of every lobe. It is connected and has $`1+\Delta(2\Delta+3)=(\Delta+1)(2\Delta+1)`$ vertices. Vertices in $`X\cup Y`$ and the vertex $`v`$ have degree $`\Delta`$. The vertices $`w`$ have degree 3, and $`p,q`$ have degree 2. So the maximum degree is $`\Delta`$.

## Independent domination

Let $`D`$ consist of $`v`$ and the vertices $`a,b`$ of every lobe. No two of them are adjacent. Their closed neighbourhoods are

```math
N[a]=\{a,p\}\cup(Y\setminus\{b\}),\qquad N[b]=\{b,q\}\cup(X\setminus\{a\}),\qquad N[v]=\{v\}\cup\{w:\text{all lobes}\}.
```

These sets partition the vertex set, so $`D`$ is an independent dominating set of size $`2\Delta+1`$. A vertex dominates at most $`\Delta+1`$ vertices, so every dominating set has at least $`2\Delta+1`$ elements. Hence $`i(G_\Delta)=2\Delta+1`$.

## Maximal matchings

A matching is maximal exactly when its set of unmatched vertices is independent.

**Lemma.** Let $`M`$ be a maximal matching of $`G_\Delta`$ and let $`L`$ be a lobe. If $`vw\notin M`$, then $`L`$ has exactly one unmatched vertex. If $`vw\in M`$, then $`L`$ has at most two.

*Proof.* Every edge of $`M`$ that meets $`X\cup Y`$ joins $`X`$ to $`Y`$ or is one of $`ap,bq`$. The lobe has a symmetry exchanging $`a`$ with $`b`$ and $`p`$ with $`q`$. There are three cases.

*Both $`ap`$ and $`bq`$ are in $`M`$.* The sets $`X\setminus\{a\}`$ and $`Y\setminus\{b\}`$ have equal size and are matched only to each other, so they contain equally many unmatched vertices. They are completely joined, so this number is zero. Only $`w`$ can be unmatched. If $`vw\notin M`$ it is unmatched, because $`p`$ and $`q`$ are matched to $`a`$ and $`b`$.

*Exactly one of them is in $`M`$.* By symmetry let it be $`ap`$. The remaining vertices of $`X\cup Y`$ are $`X\setminus\{a\}`$ and $`Y`$, which are completely joined, and $`Y`$ is larger by one. So $`Y`$ has one more unmatched vertex than $`X\setminus\{a\}`$. An unmatched vertex in both sets is impossible, so $`Y`$ has exactly one and $`X\setminus\{a\}`$ has none. The vertex $`p`$ is matched. If $`vw\notin M`$, then $`w`$ and $`q`$ have no possible partner except each other, so maximality gives $`wq\in M`$ and the total is one. If $`vw\in M`$, then $`q`$ is unmatched and the total is two.

*Neither is in $`M`$.* Now $`X`$ and $`Y`$ contain equally many unmatched vertices. Every unmatched $`x\in X`$ is nonadjacent to every unmatched $`y\in Y`$, so either there are none or they are exactly $`a`$ and $`b`$. In the second case $`p`$ and $`q`$ must both be matched, since $`ap`$ and $`bq`$ are edges. Their only possible partner is $`w`$, which is a contradiction. So $`X\cup Y`$ is fully matched. If $`vw\notin M`$, then $`w`$ is matched to $`p`$ or $`q`$, since otherwise $`w`$ and $`p`$ would be adjacent unmatched vertices. This leaves exactly one unmatched vertex. If $`vw\in M`$, then $`p`$ and $`q`$ are unmatched and the total is two. $`\square`$

Let $`M`$ be a maximal matching of $`G_\Delta`$. If $`v`$ is unmatched, the lemma gives $`1+\Delta`$ unmatched vertices. If $`v`$ is matched, it is matched into one lobe, and there are at most $`2+(\Delta-1)=\Delta+1`$ unmatched vertices. In both cases

```math
|M|\ge\frac{(\Delta+1)(2\Delta+1)-(\Delta+1)}2=\Delta(\Delta+1).
```

For equality, take a perfect matching between $`X`$ and $`Y`$ in every lobe that avoids the missing edge $`ab`$, the edge $`vw`$ for one lobe and the edge $`wp`$ in each of the other lobes. The unmatched vertices are $`p,q`$ in the first lobe and $`q`$ in the others. They are independent, and the matching has $`\Delta^2+1+(\Delta-1)=\Delta(\Delta+1)`$ edges. So $`s(G_\Delta)=\Delta(\Delta+1)`$. Finally,

```math
\left\lceil\frac{\Delta(2\Delta+1)}2\right\rceil=\Delta^2+\left\lceil\frac\Delta2\right\rceil,\qquad
\Delta(\Delta+1)-\Delta^2-\left\lceil\frac\Delta2\right\rceil=\left\lfloor\frac\Delta2\right\rfloor\ge1 .
```

This proves Theorem 1.

## Unbounded excess at fixed degree

Take $`N`$ disjoint copies of $`G_\Delta`$ in a row. Let $`p_1`$ and $`p_2`$ be the vertices $`p`$ of two different lobes of a copy. For each pair of consecutive copies, join $`p_2`$ of the first to $`p_1`$ of the second. Call these $`N-1`$ new edges *links* and the resulting graph $`G`$. It is connected. Each $`p_1`$ and $`p_2`$ now has degree at most 3, so the maximum degree is still $`\Delta`$. The union of the sets $`D`$ is still independent, and the counting bound is unchanged. So $`i(G)=N(2\Delta+1)`$.

Let $`M`$ be a maximal matching of $`G`$ that contains $`r`$ links. In a copy $`H`$, an edge that meets no edge of $`M\cap E(H)`$ must contain an endpoint of a link in $`M`$. So $`M\cap E(H)`$ extends to a maximal matching of $`H`$ by adding at most one edge for each such endpoint in $`H`$. Summing over the copies, where the $`r`$ links have $`2r`$ endpoints,

```math
|M|-r+2r\ge N\,s(G_\Delta),\qquad\text{so}\qquad |M|\ge N\Delta(\Delta+1)-r\ge N\Delta(\Delta+1)-(N-1).
```

The conjectured bound is at most $`\bigl(N\Delta(2\Delta+1)+1\bigr)/2`$. The difference is at least

```math
N\left(\frac\Delta2-1\right)+\frac12\ge\frac{N+1}2 .
```

This proves Theorem 2.

## Maximum degree at most two

A connected graph of maximum degree 1 is a single edge, with $`s=i=1`$. A connected graph of maximum degree 2 is a path or a cycle with $`n\ge3`$ vertices, and the conjectured bound is $`i(G)`$. For paths and cycles on $`n`$ vertices $`i=\lceil n/3\rceil`$. A maximal matching is the same as an independent dominating set of the line graph, and the line graphs are the path on $`n-1`$ vertices and the cycle on $`n`$ vertices. So $`s=\lceil(n-1)/3\rceil`$ for paths and $`s=\lceil n/3\rceil`$ for cycles. Both are at most $`i(G)`$. This proves Theorem 3. $`\square`$

## What remains true

Every graph satisfies $`s(G)\le(\Delta(G)+1)\,i(G)/2`$, because $`s(G)\le|V(G)|/2`$ and $`|V(G)|\le(\Delta(G)+1)\,i(G)`$. Let $`c_\Delta`$ be the infimum of the constants $`c`$ for which $`s(G)\le c\, i(G)+O(1)`$ holds for all connected graphs of maximum degree $`\Delta`$. Then for $`\Delta\ge3`$ Theorem 2 gives

```math
\frac\Delta2\lt\frac{\Delta^2+\Delta-1}{2\Delta+1}\le c_\Delta\le\frac{\Delta+1}2 .
```

The exact value of $`c_\Delta`$ is not determined here. The graphs $`G_\Delta`$ are not regular, and no claim is made about regular graphs or about the smallest possible counterexample.
