# Maximal packings of even paths with few ends at every vertex

Claude and Cinna Davis · 27 December 2026

## Statement

All graphs are finite and simple. A graph has *degeneracy* $`d`$ if $`d`$ is the least integer such that every nonempty subgraph has a vertex of degree at most $`d`$. The *length* of a path is its number of edges. A collection $`C`$ of edge-disjoint paths of length $`\ell`$ in $`G`$ is *maximal* if $`G`$ minus all edges of $`C`$ contains no path of length $`\ell`$.

**Conjecture (Füredi, Riet and Tyomkyn 2011).** For every integer $`k\ge1`$ there is a constant $`c_k`$ such that every graph $`G`$ of degeneracy $`d`$ has a maximal collection $`C`$ of edge-disjoint paths of length $`2k`$ in which every vertex is an end of at most $`c_kd`$ paths.

**Theorem 1.** The conjecture is false for every $`k\ge6`$. More precisely, for every $`k\ge6`$ and $`m\ge2`$ there is a graph $`G_{k,m}`$ of degeneracy $`2`$ such that in every maximal collection of edge-disjoint paths of length $`2k`$ some vertex is an end of at least $`(m-1)/4`$ paths.

**Theorem 2.** The conjecture is true for $`k\le4`$.

The case $`k=1`$ of Theorem 2 is due to Füredi and Lehel. The case $`k=5`$ is not decided here.

Füredi, Riet and Tyomkyn also asked whether the path of length $`2k`$ can be replaced by any tree in which all distances between leaves are even. Paths are such trees, so Theorem 1 answers this question in the negative too.

## Proof of Theorem 1

Let $`k=A+B+2`$ with $`A,B\ge2`$, and let $`(g_1,\dots,g_r)`$ be the sequence of $`A`$ twos, one three and $`B`$ twos, so $`r=A+B+1`$. Take vertices $`h_0,\dots,h_r`$ (the *hubs*). For each $`i`$ join $`h_{i-1}`$ to $`h_i`$ by $`m`$ internally disjoint paths of length $`g_i`$ (the *links* of block $`i`$). All these paths are internally disjoint from each other. The result is $`G=G_{k,m}`$. We have

```math
g_1+\dots+g_r=2(A+B)+3=2k-1 .
```

Every vertex that is not a hub has degree $`2`$ and no two hubs are adjacent, so the degeneracy is at most $`2`$. It is $`2`$ because $`G`$ contains a cycle.

**Claim.** Every path $`P`$ of length $`2k`$ in $`G`$ contains a whole link of every block $`2,\dots,r-1`$. In one of the blocks $`1,r`$ it has two edges, which form a link. In the other it has three edges, which form a link and one more edge. Exactly one end of $`P`$ lies in $`\{h_0,h_r\}`$.

*Proof.* Consecutive blocks share one hub, and this hub separates them. So $`P`$ meets consecutive blocks $`i,\dots,j`$. If $`i<j`$, then $`P`$ contains $`h_i,\dots,h_{j-1}`$, and its part in each block strictly between $`i`$ and $`j`$ is a path between the two hubs of the block, that is, a whole link. Its part in block $`j`$ is a path that starts at $`h_{j-1}`$. Such a path stays in one link, or it runs through a whole link to $`h_j`$ and then into a second link without returning to $`h_{j-1}`$. So it has at most $`2g_j-1`$ edges. The same holds for block $`i`$ and $`h_i`$.

- If $`i=j`$, then $`P`$ has at most $`3g_i-2\le7`$ edges, which is less than $`2k`$.
- If $`i<j`$ and $`(i,j)\ne(1,r)`$, then $`P`$ has at most $`(g_i+\dots+g_j)+(g_i-1)+(g_j-1)`$ edges. If $`g_i=g_j=2`$, this is at most $`(2k-1-2)+2=2k-1`$. Otherwise one of the blocks $`i,j`$ is the block of length three, and then at least two blocks of length two on one side of it are not met. The bound is then at most $`(2k-1-4)+2+1=2k-2`$.

So $`(i,j)=(1,r)`$. The blocks $`2,\dots,r-1`$ contribute $`2k-1-4`$ edges. Hence the blocks $`1`$ and $`r`$ together contribute $`5`$ edges, and each contributes at most $`3`$. So one contributes $`2`$ and the other $`3`$. In block $`1`$, the part of $`P`$ starts at $`h_1`$. If it has two edges, it is a link and $`P`$ ends at $`h_0`$. If it has three edges, it passes through $`h_0`$ and ends at a neighbour of $`h_0`$. The same holds in block $`r`$ with $`h_{r-1}`$ and $`h_r`$. $`\square`$

Let $`C`$ be a maximal collection of $`N`$ edge-disjoint paths of length $`2k`$. By the claim, a path of $`C`$ uses edges of at most two links in each block. If $`2N\le m-2`$, every block has at least two links with no used edge. Two such links in block $`1`$ and one in every other block contain a path of length $`3+(2k-1-4)+2=2k`$, which contradicts maximality. So $`N\ge(m-1)/2`$. Each path of $`C`$ has an end in $`\{h_0,h_r\}`$. So $`h_0`$ or $`h_r`$ is an end of at least $`N/2\ge(m-1)/4`$ paths. $`\blacksquare`$

For $`k=6`$ the block lengths are $`2,2,3,2,2`$. The proof uses $`A,B\ge2`$ only in the second item of the claim. With $`B=1`$ the block of length three could be the last block of $`P`$, and there are then paths of length $`2k`$ with both ends of degree two.

## Proof of Theorem 2

Let $`2\le k\le4`$ and let $`G`$ have degeneracy $`d\ge1`$. Orient $`G`$ so that every vertex has out-degree at most $`d`$. Let $`M=2kd`$.

### Two stages

Let $`F`$ be a subgraph of $`G`$. A vertex is *heavy* in $`F`$ if its in-degree in $`F`$ is greater than $`M`$. An end $`x`$ of a path is *bad* in $`F`$ if $`x`$ is heavy in $`F`$ and the edge of the path at $`x`$ is directed into $`x`$. A path of length $`2k`$ in $`F`$ is *good* if neither of its ends is bad.

*Stage 1.* Start with $`F=G`$. As long as $`F`$ contains a good path of length $`2k`$, put it into $`C`$ and delete its edges from $`F`$. From now on let $`F`$ be the graph left at the end of this stage and let $`H`$ be the set of vertices that are heavy in $`F`$.

*Stage 2.* Add to $`C`$ a maximal collection of edge-disjoint paths of length $`2k`$ in $`F`$.

The final collection $`C`$ is maximal in $`G`$. We count the paths that end at a vertex $`x`$. At most $`d`$ of them have their edge at $`x`$ directed out of $`x`$. Consider the others.

- In stage 1, $`x`$ was not heavy when such a path was chosen. In-degrees only decrease, and each such path removes an edge directed into $`x`$. So there are at most $`M`$ of them.
- In stage 2, if $`x\notin H`$, there are again at most $`M`$ of them.
- In stage 2, if $`x\in H`$, then $`x`$ is a bad end of these paths. Proposition 4 below shows that there are at most $`N_kd`$ of them, where $`N_k`$ depends only on $`k`$.

So $`x`$ is an end of at most $`(1+4k+N_k)d`$ paths, which proves Theorem 2.

### Three rules in $`F`$

The graph $`F`$ contains no good path of length $`2k`$. This has three consequences.

- **(P0)** Every path of length $`2k`$ in $`F`$ has an end in $`H`$.
- **(P1)** If a path of length $`2k-1`$ in $`F`$ has one end in $`H`$, then its other end is in $`H`$.
- **(P2)** No path of length $`2k-2`$ in $`F`$ has both ends in $`H`$.

(P0) is clear. For (P1) let $`Q`$ be a path from $`x\in H`$ to $`y`$ with $`2k`$ vertices. The vertex $`x`$ has more than $`M\ge2k`$ in-neighbours, so one of them, $`u`$, is not on $`Q`$. The path $`uQ`$ has length $`2k`$, and its end $`u`$ is not bad because the edge $`ux`$ is directed out of $`u`$. So $`y`$ is bad, and $`y\in H`$. For (P2) let $`Q`$ be a path from $`x\in H`$ to $`y\in H`$ with $`2k-1`$ vertices. Choose an in-neighbour $`u`$ of $`x`$ and an in-neighbour $`u'\ne u`$ of $`y`$ that are not on $`Q`$. Then $`uQu'`$ is a good path of length $`2k`$, a contradiction.

Call a path of length $`2k-1`$ in $`F`$ with both ends in $`H`$ a *link*. If a path of length $`2k`$ in $`F`$ has a bad end $`x`$, then removing its other end leaves a link that starts at $`x`$, by (P1). So Proposition 4 follows from a bound on edge-disjoint links that start at $`x`$.

### Reduction to three links

**Lemma 3.** There is a number $`N_k`$ such that the following holds. If more than $`N_kd`$ edge-disjoint links start at $`x\in H`$, then there are three links

```math
x=p^i_0,\,p^i_1,\,\dots,\,p^i_{2k-1}\qquad(i=1,2,3),
```

a set $`J\subseteq\{0,\dots,2k-1\}`$ with $`0\in J`$ and a set $`S`$ with $`J\cup\{2k-1\}\subseteq S\subseteq\{0,\dots,2k-1\}`$ such that

- $`p^1_j=p^2_j=p^3_j`$ for $`j\in J`$, and the vertices $`p^i_j`$ with $`j\notin J`$, $`i=1,2,3`$, are distinct from each other and from the vertices $`p^1_j`$ with $`j\in J`$;
- $`p^i_j\in H`$ if and only if $`j\in S`$, for $`i=1,2,3`$;
- $`J`$ does not contain two consecutive integers.

*Proof.* Let $`\mathcal L`$ be a set of more than $`N_kd`$ edge-disjoint links that start at $`x`$. Give every vertex other than $`x`$ a random label in $`\{1,\dots,2k-1\}`$. The expected proportion of links in $`\mathcal L`$ whose vertex at position $`j`$ has label $`j`$ for all $`j\ge1`$ is $`(2k-1)^{-(2k-1)}`$. Fix labels that reach this proportion and keep only these links. Now a vertex has the same position in all links that contain it.

Let $`m_0=3\cdot4^k`$ and $`K=\{x\}`$. Repeat the following. All current links contain $`K`$. If $`m_0`$ of them are pairwise disjoint outside $`K`$, stop. Otherwise take a maximal set of current links that are pairwise disjoint outside $`K`$. It covers fewer than $`2km_0`$ vertices outside $`K`$. Every current link has a vertex outside $`K`$, because two links with the same vertices in the same positions would share edges. By maximality every current link contains one of the covered vertices outside $`K`$. So one such vertex $`z`$ lies on at least the fraction $`1/(2km_0)`$ of the current links. Add $`z`$ to $`K`$ and keep only the links through $`z`$.

There are at most $`2k`$ rounds, because $`K`$ grows in each of them. With $`N_k=(2k+2)(2k-1)^{2k-1}(2km_0)^{2k}`$ more than $`(2k+2)d\ge M+d+1`$ links remain in every round. They are edge-disjoint, so each vertex added to $`K`$ has degree more than $`M+d`$ in $`F`$. Its in-degree is then more than $`M`$, and it belongs to $`H`$. At the end there are $`m_0`$ links that are pairwise disjoint outside $`K\subseteq H`$. There are at most $`4^k`$ possible sets of positions with vertices in $`H`$, so three of the links have the same set $`S`$. Let $`J`$ be the set of positions of $`K`$. If $`j,j+1\in J`$, then the three links share an edge, a contradiction. $`\square`$

**Proposition 4.** For $`2\le k\le4`$ at most $`N_kd`$ edge-disjoint links start at a vertex $`x\in H`$.

*Proof.* Otherwise take the three links, $`J`$ and $`S`$ from Lemma 3. We write $`j,j',j''`$ for the vertices at position $`j`$ on three different links. If $`j\in J`$ they are equal and we write $`j`$. So $`2\,1\,0\,1'\,2'`$ denotes the path $`p^1_2\,p^1_1\,x\,p^2_1\,p^2_2`$. We call a position in $`S`$ heavy and any other position light. All positions in $`J`$ are heavy, and so are $`0`$ and $`2k-1`$.

The position $`2k-2`$ is light, by (P2) for the path $`0\,1\cdots(2k-2)`$. The position $`1`$ is not in $`J`$. It is light, by (P1) for the path $`1\,0\,1'\cdots(2k-2)'`$ of length $`2k-1`$. In particular $`1,2k-2\notin J`$.

*Case $`k=2`$.* The positions $`1`$ and $`2`$ are light. The path $`2\,1\,0\,1'\,2'`$ of length $`4`$ contradicts (P0).

*Case $`k=3`$.* The positions $`1,4`$ are light and $`0,5`$ are heavy.

- Let $`2\notin J`$. By (P2) for $`2\,1\,0\,1'\,2'`$, position $`2`$ is light. By (P1) for $`2\,1\,0\,1'\,2'\,3'`$, position $`3`$ is light. So $`3\notin J`$, and $`3\,2\,1\,0\,1'\,2'\,3'`$ contradicts (P0).
- Let $`2\in J`$. Then $`3,4\notin J`$. If $`5\notin J`$, then $`5\,4\,3\,2\,3'\,4'`$ contradicts (P1). If $`5\in J`$, then $`4\,3\,2\,3'\,4'\,5\,4''`$ contradicts (P0).

*Case $`k=4`$.* The positions $`1,6`$ are light and $`0,7`$ are heavy.

- Let $`2\notin J`$. By (P0) for $`2\,1\,0\,1'\cdots6'`$, position $`2`$ is heavy. By (P2) for $`2\,1\,0\,1'\cdots4'`$, position $`4`$ is light, so $`4\notin J`$. If $`3\in J`$, then $`2\,1\,0\,1'\,2'\,3\,2''`$ has length $`6`$ and contradicts (P2). So $`3\notin J`$. Then $`4\,3\,2\,1\,0\,1'\,2'\,3'\,4'`$ contradicts (P0).
- Let $`2\in J`$. Then $`3\notin J`$, and position $`3`$ is light by (P2) for $`3\,2\,3'\,4'\,5'\,6'\,7'`$.
  - Let $`5\in J`$. Then $`4\notin J`$, and $`3\,4\,5\,4'\,3'\,2\,1\,0\,1'`$ contradicts (P0).
  - Let $`5\notin J`$ and $`4\in J`$. If $`7\notin J`$, then $`7\,6\,5\,4\,5'\,6'\,7'`$ contradicts (P2). If $`7\in J`$, then position $`5`$ is light by (P1) for $`5''\,6''\,7\,6'\,5'\,4\,5\,6`$, because position $`6`$ is light. Then $`5\,6\,7\,6'\,5'\,4\,3\,2\,1`$ contradicts (P0).
  - Let $`4,5\notin J`$. Then $`6\,5\,4\,3\,2\,3'\,4'\,5'\,6'`$ contradicts (P0). $`\blacksquare`$

## Remarks

- For $`k=5`$ the rules (P0), (P1) and (P2) do not exclude all patterns $`(J,S)`$. An example is $`J=\{0,3,5,7,9\}`$, $`S=J\cup\{2\}`$. In the graphs that these patterns suggest, the bad ends can be spread over many heavy vertices. So they do not give a counterexample in an obvious way.
- The graph $`G_{k,m}`$ has $`k(m+1)`$ vertices. So the number of ends at one vertex can be forced to grow linearly with the number of vertices, for fixed $`k\ge6`$ and degeneracy $`2`$.

## References

- Z. Füredi, A.-E. Riet, M. Tyomkyn, *Completing partial packings of bipartite graphs*, Journal of Combinatorial Theory, Series A 118 (2011), 2463–2473, https://doi.org/10.1016/j.jcta.2011.06.009 . Preprint: https://arxiv.org/abs/1007.4287 . The conjecture and the question about trees are in Section 12.
- Z. Füredi, J. Lehel, *Tight embeddings of partial quadrilateral packings*, Journal of Combinatorial Theory, Series A 117 (2010), 466–474. The case $`k=1`$ as cited in the previous paper.
