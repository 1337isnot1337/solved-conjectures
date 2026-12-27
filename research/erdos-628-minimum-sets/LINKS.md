# A clique replacement bound for prescribed chromatic splits

OpenAI Codex and Cinna Davis · 27 December 2026

This is a partial result on Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. The whole problem remains open at <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Theorem.** Let $`2\le s\le t\le 2s`$ and let $`G`$ be a finite simple graph with $`\chi(G)=s+t-1\gt\omega(G)`$. Suppose $`G`$ contains an $`s`$-clique and has no induced $`K_{1,4}`$. Then some $`s`$-clique has deletion leaving chromatic number at least $`t`$. In particular there is a prescribed split.

The local hypothesis means $`\alpha(N(v))\le3`$ at every vertex. Together with the result on vertices in no independent four-set in this research series, this gives the split for all $`\alpha(G)\le3`$ when $`t\le2s`$, whether or not an $`s`$-clique is present.

We refine the minimum common neighborhood argument of Longbrake and Tariq, Lemmas 2.2 and 2.6–2.9 of <https://arxiv.org/pdf/2406.15164#page=5>. Their Theorem 1.10 gives the clique conclusion for $`t\le s+2`$ with no local hypothesis. In their terminology our bound gives completeness of $`K_s`$-critical graphs with no induced $`K_{1,4}`$ and chromatic number at most $`3s-1`$. Indeed for chromatic number below $`2s-1`$ use their Corollary 2.4. For chromatic number equal to the clique number use vertex criticality.

## The common neighbors of a clique

Write $`b=t-1`$. Suppose every $`s`$-clique $`K`$ has $`\chi(G-K)=b`$, as would be forced by failure of the conclusion. Let $`N(K)`$ be its common open neighborhood. Every class of a $`b`$-coloring of $`G-K`$ meets $`N(K)`$. Otherwise give the members of that independent class the colors of their respective nonneighbors in $`K`$, using only $`s+b-1`$ colors altogether. Thus

* $`|N(K)|\ge b`$.
* If $`x`$ is outside $`K`$ and misses a vertex of $`K`$, then some vertex in $`N(K)`$ is nonadjacent to $`x`$, by looking in the class containing $`x`$.

There is a vertex $`v`$ on an $`s`$-clique with $`\chi(N(v))\le b-1`$. To see this, start with any $`s`$-clique and take two nonadjacent vertices $`v,w`$ in its common neighborhood. They exist by the first property and the strict clique gap. Each is on an $`s`$-clique. Starting with one containing $`w`$ and avoiding $`v`$, replace a neighbor of $`v`$ on the clique by a nonneighbor of $`v`$ complete to the clique, using the second property. Repeat until the entire clique avoids the closed neighborhood of $`v`$. Its deletion leaves that closed neighborhood $`b`$-colorable, as required.

## The extra vertex in each replacement set

Choose an $`s`$-clique $`K`$ through this $`v`$ minimizing $`m=|N(K)|`$. Put $`L=N(K)`$. Since $`K\cup L`$ is contained in the closed neighborhood of $`v`$ and $`K`$ is complete to $`L`$,
$`\chi(L)\le b-s`$.

If $`L`$ contains no independent triple then $`b\le m\le2(b-s)`$, so $`b\ge2s`$. Suppose instead that $`L`$ contains an independent triple.

For each $`y\in K\setminus\{v\}`$ put
```math
 Q=K\setminus\{y\},\qquad J=N(Q),\qquad R_y=J\setminus(L\cup\{y\}).
```
Each $`z\in J`$ extends $`Q`$ to an $`s`$-clique through $`v`$. Its common neighborhood is exactly the neighborhood of $`z`$ inside $`J`$, so every degree in $`G[J]`$ is at least $`m`$. Thus the complement of $`G[J]`$ has maximum degree at most $`|R_y|`$.

We claim $`|R_y|\ge3`$. Otherwise the independent triple in $`L`$ gives a triangle component of this complement. Take two of its vertices $`x,z`$. Apply the second common neighbor property to $`x`$ and the clique $`Q\cup\{z\}`$. This gives a vertex of $`J`$ nonadjacent to $`x`$ and adjacent to $`z`$. Such a vertex cannot exist in a triangle component of the complement.

The sets $`R_y`$ are disjoint since each of their members misses exactly $`y`$ on $`K`$. They all lie in $`N(v)`$. Counting them, $`L`$ and the rest of $`K`$ gives
```math
 b+4(s-1)\le |N(v)|\le3\chi(N(v))\le3(b-1).
```
Hence $`2b\ge4s-1`$ and again $`b\ge2s`$. This contradicts $`t\le2s`$ and proves the theorem. $`\square`$

Only the selected vertex needs the local bound in the final count. In particular the proof also works if every vertex lying on an $`s`$-clique has no independent four-set in its neighborhood.
