# From an edge to every available clique size

OpenAI Codex and Cinna Davis · 26 December 2026

Let $`G`$ be a finite simple graph with $`k=\chi(G)>\omega(G)=\omega`$. A clique $`L`$ is **Tihany** if $`\chi(G-L)\ge k-|L|+1`$. Deletion removes the vertices of $`L`$. A Tihany edge exists exactly when $`G`$ admits a partition into two induced subgraphs needing at least $`2`$ and $`k-1`$ colours respectively. Take the edge itself as one part, or choose any edge in the part needing at least two colours.

## Extending cliques under a failure assumption

Peng and Wu use the extension from smaller cliques under a failure hypothesis and the independent-triple bound for the case $`s>\omega`$ in their [proof of the claw-free reduction](https://doi.org/10.5281/zenodo.25025160). We give the argument for every prescribed clique order and include the disconnected case.

**Lemma.** If $`G`$ is connected and claw-free and has a Tihany edge, then for each integer $`2\le r\le\omega`$ it has a Tihany clique of order exactly $`r`$.

Fix $`r`$ and suppose no such clique exists. Then every $`r`$-clique $`L`$ satisfies $`\chi(G-L)=k-r`$, since we can restore its vertices with new colours. In a colouring attaining this value every class meets the set $`C(L)`$ of vertices outside $`L`$ complete to it. Otherwise give the vertices of $`L`$ distinct new colours and move each member of a deficient class to the colour of a nonneighbour in $`L`$. That class is stable, so this gives a $`(k-1)`$-colouring of $`G`$. If $`C(L)`$ were a clique, one representative per colour together with $`L`$ would form a $`k`$-clique. Thus $`C(L)`$ contains two nonadjacent vertices. This is Stiebitz's colour-class observation and the dense-clique consequence in Chudnovsky, Fradkin and Plumettaz, 3.1–3.2, <https://arxiv.org/pdf/1309.1020#page=5>.

Suppose a nonempty clique $`P`$ with $`|P|<r`$ lies in an $`r`$-clique, and $`x\notin P`$ is complete to $`P`$. We claim that **some $`r`$-clique contains $`P\cup\{x\}`$**. Among $`r`$-cliques containing $`P`$, choose $`L`$ maximizing the number of neighbours of $`x`$ in $`L`$. If $`x\in L`$, we are done. If $`x`$ sees all of $`L`$, replace any member of $`L\setminus P`$ by $`x`$. Otherwise $`x`$ misses some $`y\in L\setminus P`$. Take two nonadjacent $`u,v\in C(L)`$. Neither is $`x`$, which misses $`y`$. At least one sees $`x`$, since otherwise any vertex of $`P`$ centres a claw on $`x,u,v`$. Replacing $`y`$ by that neighbour gives an $`r`$-clique containing $`P`$ with more neighbours of $`x`$, a contradiction.

Since $`r\le\omega`$, we can start at an $`r`$-clique. Applying the claim with singletons along paths puts every vertex in an $`r`$-clique. Apply it again with one end of a Tihany edge $`ab`$ as the singleton and the other as $`x`$. We get an $`r`$-clique $`L`$ containing both ends. Restoring the other $`r-2`$ vertices to a $`(k-r)`$-colouring of $`G-L`$ gives $`\chi(G-\{a,b\})\le k-2`$, a contradiction. $`\square`$

## Exact orders and prescribed splits

**Theorem.** For every finite simple claw-free graph $`G`$ with $`k=\chi(G)>\omega(G)=\omega`$ the following hold.

1. For each $`2\le r\le\omega`$ there is a clique $`L`$ of order $`r`$ with $`\chi(G-L)\ge k-r+1`$.
2. For every pair of integers $`2\le s\le t`$ with $`s+t=k+1`$ there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.

**Proof.** Take a component $`H`$ with $`\chi(H)=k`$. Then $`\omega(H)<k`$. By *Tihany edges in claw-free graphs*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/CLAW-FREE.md>, $`H`$ has a Tihany edge. If $`r\le\omega(H)`$, use the lemma in $`H`$. The same clique works in $`G`$. Otherwise an $`r`$-clique exists in a different component and leaves $`H`$ intact.

When $`s\le\omega`$, take $`S`$ to be a Tihany $`s`$-clique. Its complement needs at least $`k-s+1=t`$ colours.

Suppose $`s>\omega`$. If $`H`$ contains a stable triple then Chudnovsky and Seymour, *Claw-free graphs VI. Colouring*, Theorem 1.1, <https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3>, give
```math
 2s-1\le k=\chi(H)\le 2\omega(H)\le 2s-2.
```
So $`H`$ has no stable triple. It is noncomplete, hence $`\alpha(H)=2`$. Also $`k>\max\{\omega(H),s\}`$ since $`t\ge2`$. Balogh, Kostochka, Prince and Stiebitz, Theorem 1.3, <https://doi.org/10.1016/j.disc.2008.11.016> and <https://citeseerx.ist.psu.edu/document?doi=2fe18c26e1e2f128a22a843d148b1381e78b4d9f&repid=rep1&type=pdf#page=3>, give the prescribed split on $`H`$. Distribute all remaining vertices arbitrarily. $`\square`$

The argument uses only the connected edge theorem and the two cited results for the case $`s>\omega`$. Conversely, taking $`r=2`$ in the first conclusion or $`(s,t)=(2,k-1)`$ in the second gives the edge theorem.

**Why the edge may change.** Replace each vertex of a 5-cycle by a triangle and join consecutive triangles completely. Add a vertex $`x`$ adjacent to all vertices of two consecutive triangles and to a new leaf $`y`$, with no other new edges. Each neighbourhood is covered by two cliques, so the graph is claw-free. The clique number is seven. The original 15 vertices have independence number two and need at least eight colours. Any optimal colouring of them extends to $`x`$ and then $`y`$, since $`x`$ has only six neighbours among them. Thus $`xy`$ is Tihany but lies in no triangle. The extension step in the lemma used the assumption that *every* $`r`$-clique failed.
