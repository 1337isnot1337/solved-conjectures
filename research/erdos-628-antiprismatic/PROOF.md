# Prescribed Tihany splits in ordinary antiprismatic graphs

OpenAI Codex and Cinna Davis

A finite simple graph $`H`$ is **prismatic** if every vertex outside any triangle has exactly one neighbour on it. Its complement $`G`$ is **antiprismatic**. A triad in $`G`$ is an independent set of three vertices, equivalently a triangle of $`H`$. An $`(s,t)`$-split is a partition of $`V(G)`$ into sets inducing subgraphs of chromatic number at least $`s`$ and $`t`$, respectively.

**Theorem 1.** Let $`G`$ be antiprismatic. For every pair of integers $`s,t\ge2`$ with
```math
\chi(G)=s+t-1>\omega(G),
```
the graph $`G`$ has an $`(s,t)`$-split.

The case $`s=2`$ asks for an edge whose endpoints can be deleted at a cost of at most one colour. We first show why failure at **any** prescribed pair forces every edge to cost two. Then we use those edges to count disjoint triangles in $`H`$ and, finally, the vertices between consecutive triangles in a structural decomposition.

## 1. From a prescribed split to double criticality

Suppose the theorem fails, put $`k=s+t-1`$ and take $`s\le t`$. Pass to an induced subgraph of chromatic number $`k`$ minimal by inclusion. Keep the names $`G,H`$ for this graph and its complement. A split would extend by assigning the omitted vertices arbitrarily. We still have $`\omega(G)\lt k`$ and the one-neighbour rule passes to induced subgraphs. We classify the orientation of the restricted complement only when we need it.

Now $`G`$ is vertex-critical, so it is connected and $`\delta(G)\ge k-1`$. The one-neighbour rule excludes $`K_4`$ in $`H`$ and a claw in $`G`$. Thus every colour class in $`G`$ has at most three vertices. If $`H`$ has no triangle then $`\alpha(G)=2`$, since $`G`$ is noncomplete. The theorem in this case is due to Balogh, Kostochka, Prince and Stiebitz, <https://doi.org/10.1016/j.disc.2008.11.016>. So $`H`$ contains a triangle. It dominates $`H`$, making $`H`$ connected. Gallai's order theorem for vertex-critical graphs with connected complement gives $`n=|V(G)|\ge2k-1`$. See Stehlík, Corollary 2, <https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/papers/Ste03.pdf#page=1>.

For any $`S`$ with $`\chi(G[S])=s`$ we have
```math
\chi(G-S)=k-s.
```
Indeed, failure gives the upper bound $`t-1=k-s`$, and subadditivity gives the lower bound. We claim that $`G`$ is **double-critical**, meaning
```math
\chi(G-\{x,y\})=k-2\qquad\text{for every }xy\in E(G).
```
For $`s=2`$ take $`S=\{x,y\}`$. Suppose $`s\ge3`$.

Chudnovsky and Seymour, *Claw-free graphs VI*, 1.1, <https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3>, give $`k\le2\omega(G)`$ for a connected claw-free graph containing a triad. Since $`k\ge2s-1`$, there is an $`s`$-clique. Every such clique costs $`s`$ colours, so we have all three hypotheses in Longbrake and Tariq's Definition 1.8 of $`K_s`$-criticality, including vertex criticality. Lemma 2.3 and Theorem 1.11 of <https://arxiv.org/pdf/2406.15164#page=3> now give
```math
\omega(G)\le k-s,\qquad k\ge5s-3
```
because $`G`$ is noncomplete.

If $`v`$ belongs to a triangle $`vab`$ of $`H`$, partition its $`G`$-neighbours by which of $`a,b`$ they see in $`H`$. In $`H`$ each part induces a matching and isolated vertices. Indeed, an edge at $`a`$ or $`b`$ cannot belong to two triangles. In the larger part we can therefore find an independent set in $`H`$ of size at least $`(k-1)/4\ge s-1`$. Thus $`v`$ lies in an $`s`$-clique $`Q`$ of $`G`$.

Colour $`G-Q`$ with $`k-s`$ colours. A class of size three has exactly one $`H`$-neighbour of $`v`$. A class of size two containing two such neighbours could absorb $`v`$, leaving only $`s-1`$ vertices of $`Q`$ to receive new colours. Thus every class contains at most one neighbour of $`v`$ in $`H`$, and all these neighbours are outside $`Q`$. If $`v`$ lies on no triangle in $`H`$, its $`H`$-neighbours form a clique in $`G`$. In either case $`d_H(v)\le k-s`$.

For each $`G`$-edge $`xy`$ put $`D(x,y)=N_G(x)\cap N_G(y)`$. We have
```math
|D(x,y)|\ge n-2-d_H(x)-d_H(y)\ge2s-3.
```
There is no triad inside $`D(x,y)`$, since it would form a claw with $`x`$. This set therefore needs at least $`s-1`$ colours. Delete vertices one at a time to find a subset $`A`$ of chromatic number exactly $`s-2`$. The join of $`xy`$ with $`A`$ has chromatic number $`s`$. Hence
```math
\chi(G-\{x,y\})\le\chi(G-(A\cup\{x,y\}))+\chi(G[A])
=k-s+s-2=k-2.
```
Subadditivity gives equality, proving the claim. The set $`A`$ need not be a clique.

## 2. Six edges between two triangles

Every class of a $`(k-2)`$-colouring of $`G-\{x,y\}`$ meets $`D(x,y)`$. Otherwise give $`x,y`$ distinct new colours and redistribute the vertices of the missed class, assigning each to the colour of a nonneighbour in $`\{x,y\}`$. This saves one colour. This is the recolouring argument of Chudnovsky, Fradkin and Plumettaz (CFP), 3.1, <https://arxiv.org/pdf/1309.1020#page=5>.

We use three consequences.

1. $`|D(x,y)|\ge k-2`$.
2. $`D(x,y)`$ is not independent in $`H`$, since otherwise it and $`x,y`$ give a $`k`$-clique in $`G`$.
3. A vertex other than $`x,y`$ seeing $`x`$ or $`y`$ in $`H`$ needs an $`H`$-neighbour in $`D(x,y)`$ in its own colour class. Two such vertices nonadjacent in $`H`$ require distinct neighbours there.

The graph $`H`$ contains two disjoint triangles. Otherwise all triangles share some vertex $`z`$. To see this, two distinct intersecting triangles share exactly one vertex and there are no edges between the remaining pairs. Every triangle meeting both must therefore contain that vertex. With just one triangle any point of it works. Deleting $`z`$ and a $`G`$-neighbour leaves only classes of size at most two, giving $`n-2\le2(k-2)`$ contrary to Gallai.

Between disjoint triangles of $`H`$ the cross edges form a perfect matching. Sum $`|D(x,y)|`$ over the six cross edges of $`G`$. No vertex of either triangle contributes. Each outside vertex sees two points of each triangle in $`G`$, and at least one of the four pairs between these points belongs to the matching in $`H`$. Consequently
```math
6(k-2)\le3(n-6),\qquad n\ge2k+2.
```
In any $`(k-2)`$-colouring after deleting an edge's endpoints, the number of three-vertex classes is at least
```math
(n-2)-2(k-2)=n-2k+2\ge4.
```
In particular, **no set of at most five vertices meets every triangle** in $`H`$. From a proposed transversal of size four or five we can delete two points joined in $`G`$, since $`H`$ is $`K_4`$-free. For a smaller transversal delete any edge's endpoints. At most three transversal points remain, too few for four disjoint triangles.

For any $`v`$ choose an incident $`G`$-edge. The degree argument of Section 1 with this edge in place of $`Q`$ gives $`d_H(v)\le k-2`$, including when $`s=2`$. The sum of the three degrees on a triangle of $`H`$ is $`6+(n-3)=n+3`$. Thus
```math
2k+5\le n+3\le3(k-2),\qquad k\ge11.
```

## 3. The structure of the complement

An orientation of $`H`$ assigns a cyclic order to each triangle so that the perfect matching between any two disjoint triangles preserves the orders. If no orientation exists, Preissmann, Robin and Trotignon, Theorem 4.1, <https://arxiv.org/pdf/1910.11001#page=22>, give a triangle transversal of size at most five unless $`H`$ is an induced subgraph of their 27-vertex Schläfli template. In each of its three arrays, entries in different rows and different columns are adjacent. The three permutation diagonals $`j=i+r`$ modulo three partition an array into triangles. Restricting these nine cliques to $`H`$ gives $`k\le9`$, also impossible.

For orientable $`H`$ we use Chudnovsky and Seymour, *Claw-free graphs I*, 11.1 and 11.2, <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=25>. The attachment rules are on PDF page 24.

If $`H`$ is not three-colourable, the possibilities are a transversal of size at most two, a cycle of triangles, a ring of five or a mantled $`L(K_{3,3})`$.

* In a ring of five the five $`a_i`$ meet all triangles. The $`b_i`$ form an independent set. Each attachment class sees either all the $`b_i`$ alone or the independent set $`\{a_{i-1},b_i,a_{i+1}\}`$, with indices modulo five. Adjacent attachment classes have disjoint traces and the attachments induce a triangle-free graph.
* In the mantled graph the nine grid vertices use different-row-and-column adjacency. A single attachment sees only a row or a column, which is independent. Adjacent attachments have disjoint traces and the attachments induce a triangle-free graph. Every grid triangle meets the first row.

Thus only cycles of triangles remain in this branch.

If $`H`$ is three-colourable, it has a **worn chain** decomposition into ordered three-coloured terms. Each term is triangle-free, a rook graph $`L(K_{3,3})`$, or a canonically coloured path of triangles. Number the global colours cyclically modulo three. Between terms only an earlier colour $`a`$ and a later colour $`a+1`$ can be joined. Every such edge is present if either endpoint is on a triangle. It follows that every triangle lies in one term. Within a term, vertices of the same colour lying on triangles have identical external neighbourhoods.

## 4. Paths and cycles of triangles

Work in $`H`$. We use (P1)–(P7) and (C1)–(C6) on PDF pages 5–7 of <https://web.math.princeton.edu/~pds/papers/claws1/claws1.pdf#page=5>. The cells $`X_i`$ are independent sets. Even cells have nonempty distinguished sets $`\widehat X_i`$. Odd cells split into $`L_i,M_i,R_i`$. A path has $`2p+1`$ cells, with the three residue classes of cell indices giving its colours in some order. A cycle has $`2p`$ cells, with $`p\ge5`$ and $`p\equiv2\pmod3`$, and indices are read modulo $`2p`$. We treat all cycles and paths with $`p\ge2`$ here.

We recall the distance rule used below. For nonconsecutive cells at forward distance $`d`$, edges are forbidden unless $`d\equiv2\pmod3`$. At such a distance all pairs are joined except for possible exceptions between odd cells two apart, or between even cells when both vertices are undistinguished. In a cycle the odd-cell exception applies in either direction.

**A matched end.** Suppose $`R_1`$ is nonempty. For a cycle with any nonempty $`R_j`$, rotate indices to start there. The distinguished set in $`X_2`$ is a singleton by (P1) or (C6). Choose $`w\in R_1`$, its mate $`v\in L_3`$ and $`u\in\widehat X_4`$. The vertices $`u,v`$ are nonadjacent in $`H`$ by (P5) or (C4). We claim
```math
N_H(w)\subseteq N_H(u)\cup\{v\}.
```
All neighbours of $`w`$ in $`X_2`$ see $`u`$ by the even-cell rule. In $`X_3`$ the matching rule allows only $`v`$ and members of $`R_3`$. The latter see $`u`$ if $`\widehat X_4`$ is a singleton, and otherwise $`R_3`$ is empty. In a cycle the preceding even cell misses $`R_1`$. All further possible neighbour cells have indices $`6,9,12,\ldots`$ up to the end of the list. They see $`u`$ by the distance rule, including $`X_6`$ since $`u`$ is distinguished.

In a path, $`w`$ lies in a triangle with $`v`$ and the distinguished member of $`X_2`$. The vertex $`u`$ lies in one with that distinguished member and the mate of $`u`$ in $`M_3`$ supplied by (P6)(4), even at $`p=2`$. The equal colours of $`u,w`$ give identical external neighbourhoods. This proves the inclusion. It leaves $`w`$ with no neighbour in $`D(u,v)`$, contradicting consequence 3.

**No matched end.** If $`R_1`$ is empty in a path, (P4) and (P1) give $`p\ge3`$, $`|\widehat X_4|>1`$ and singleton distinguished sets in $`X_2,X_6`$. In a cycle all right sets are now empty and the matching and emptiness rules give the same for all left sets. Rotate to put a nonsingleton distinguished set in position four if one exists. Then $`\widehat X_2`$ and $`\widehat X_6`$ are singletons.

Their members $`x,y`$ are nonadjacent in $`H`$ by distance four. Within the path or cycle, $`D(x,y)`$ is contained in
```math
X_2\ \cup\!\!\bigcup_{j\ge6,\,3\mid j}X_j.
```
Indeed $`X_1`$ is empty on the path and seen from $`y`$ on the cycle, where the forward distance is $`2p-5\equiv2\pmod3`$ and at least five. Since $`R_3`$ and $`L_5`$ are empty, $`x`$ sees $`X_3`$ and $`y`$ sees $`X_5`$. Also $`x`$ sees $`X_4`$. Cells from seven on with index one or two modulo three are seen from $`x`$ or $`y`$ respectively. The displayed union is independent by the distance rule.

In a path both chosen vertices lie on triangles via $`M_3,M_5`$ and $`\widehat X_4`$. Write their two colours as $`a,a+1`$ in the global cyclic order. The internal survivors have only these colours. Earlier external survivors must have colour $`a+1`$, later ones colour $`a`$. For an earlier survivor to see a later vertex, or a later survivor to see an earlier vertex, that other vertex would have to be of colour $`a+2`$. Thus no external edge occurs in $`D(x,y)`$ either. Its independence contradicts consequence 2.

## 5. Rook terms and the remaining hubs

A rook term has a $`3\times3`$ array with rows and columns cliques in $`H`$. Its colours form a Latin square. Permute rows and columns and rename colours to give the addition table modulo three, since fixing the first row and column forces the rest. The pair $`(0,0),(1,1)`$ is nonadjacent in $`H`$. Its only common $`G`$-neighbour in the term is $`(2,2)`$. Both $`(0,2)`$ and $`(2,0)`$ see $`(0,0)`$ in $`H`$ and have the colour of $`(1,1)`$, so any external neighbour of either in $`H`$ also sees $`(1,1)`$. Thus the only possible witness for either vertex in the pair's common $`G`$-neighbourhood is $`(2,2)`$. They miss each other in $`H`$ and hence require distinct witnesses by consequence 3, a contradiction.

All remaining triangle-containing terms are paths with $`p=1`$. Each has a hub $`b`$, the unique distinguished member of $`X_2`$, and a nonempty matching between $`X_1=R_1`$ and $`X_3=L_3`$. The triangles are precisely the matched edges together with $`b`$, because the other vertices of $`X_2`$ see just one endpoint of each matched edge.

Let $`m`$ be the number of these terms. Their hubs form a triangle transversal, so $`m\ge6`$. By Section 2 at least $`n-2k+2`$ disjoint triangles exist, giving $`m\ge n-2k+2`$. Pick one triangle from each of the $`m`$ terms and name them $`T_1,\ldots,T_m`$ in order. Denote the vertex of colour $`a`$ in $`T_i`$ by $`v_{i,a}`$.

## 6. Counting the gaps

Assign every vertex outside the chosen triangles to one of the gaps in the list, including a gap at either end. For a vertex in a triangle-free term use its term's position. A vertex of colour $`c`$ outside the chosen triangle of its own term sees exactly one vertex of that triangle in $`H`$. Put it just after the triangle if it sees colour $`c-1`$, and just before if it sees colour $`c+1`$. This includes vertices of other matched edges at the same hub. Thus every gap vertex of colour $`c`$ sees exactly colour $`c-1`$ in each preceding triangle and colour $`c+1`$ in each following one.

For each $`i\lt m`$ sum the common $`G`$-neighbour counts for the three edges
```math
v_{i,a}v_{i+1,a-1}\qquad(a\in\mathbb Z/3\mathbb Z).
```
The matching in $`H`$ advances colours by one, so these are indeed edges of $`G`$. The six endpoints contribute zero. If another vertex sees colours $`r,q`$ respectively on the two triangles in $`H`$, it contributes for every $`a`$ except $`r`$ and $`q+1`$. This means two contributions when $`q=r-1`$ and one otherwise. Precisely the vertices in the gap between these triangles contribute twice, since every vertex of another chosen triangle also sees the same colour on both.

The sum is therefore $`n-6`$ plus the size of this gap, and it is at least $`3(k-2)`$. Each internal gap has size at least $`3k-n`$.

Combine the two outer gaps. For the same bound on their total size, use the three $`G`$-edges $`v_{1,a}v_{m,a}`$. Now a vertex outside the two triangles contributes twice exactly when it sees the same colour on both. This happens precisely in the outer gaps. The vertices of intermediate chosen triangles see colours differing by two.

Put $`d=3k-n\ge0`$, since every colour class has size at most three. The $`m`$ gap sizes sum to $`n-3m`$. As $`m\ge n-2k+2`$ and $`m\ge2`$, we obtain
```math
2d\le md\le n-3m\le n-3(n-2k+2)=2d-6.
```
The contradiction proves Theorem 1.
