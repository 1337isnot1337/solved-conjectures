# Removing an induced cubic graph on six vertices

Consider Tutte's 3-flow conjecture at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Say a cut is nontrivial here if both shores contain at least two vertices.

**Theorem.** Let $G$ be a simple 5-edge-connected graph in which all nontrivial cuts have size at least eight. Suppose six vertices of degree five induce a cubic graph $F$. There exists a smaller 5-edge-connected multigraph $J$ such that a modulo-three orientation of $J$ gives one of $G$.

The reduction is local. We need no assumptions on the degrees of the other vertices beyond those implied by the cuts. The reduced graph need not satisfy the stronger cut hypothesis. Thus the theorem excludes $F$ in a smallest counterexample among all 5-edge-connected graphs if that counterexample satisfies the stronger cut hypothesis. Minimality within the subclass alone would not suffice.

Write $Z=V(G)\setminus V(F)$. Each vertex of $F$ has two links to $Z$. The complement of $F$ on its six vertices is 2-regular. Hence $F$ is either a triangular prism or $K_{3,3}$. In the prism let $A,B$ be the two triangles. In $K_{3,3}$ use the two color classes.

## The nonzero sum condition

Use divergences in $\mathbb F_3$. Given prescribed divergences on $F$ summing to zero, $F$ realizes them whenever their sum on $A$ is nonzero.

For the prism choose signs on the three matching edges directed in reference from $A$ to $B$. Exactly three sign vectors give the prescribed nonzero sum on $A$. A triangle realizes every zero-sum vector except a nonzero constant, as is seen by directing a cycle or a transitive triangle. Either triangle rules out at most one choice of signs. Indeed its three residual demands would have to be equal to 1 or all equal to $-1$. Both choices of constant could yield sign vectors only if every original demand on that triangle were zero, which the nonzero sum excludes. A choice therefore remains.

For $K_{3,3}$ the problem is to find a matrix of signs on the edges directed in reference from $A$ to $B$, with given row sums and column sums. The required column sums are the negatives of the demands on $B$. By reversing and permuting, suppose the two lists have common sum one in $\mathbb F_3$. Replace each sign by the indicator of a negative sign. Since the row and column lengths are three, these counts are congruent to the original sums. Each sorted list of the desired residues is one of
```math
(1,0,0),\qquad (2,2,0),\qquad (2,1,1).
```
For two lists of the first type use one entry equal to one. For the first and second use all ones except two zeros in different rows of one column, giving counts $(3,3,1)$ and $(3,2,2)$ in the appropriate order. For the first and third use a full row and one more entry. Two lists of the second type use a two by two square. For the second and third use two rows of size two sharing exactly one column. For two lists of the third type use entries at $(1,1),(1,2),(2,1),(3,3)$. Transpose and permute as needed.

Delete all edges of $F$, identify $A$ and $B$ each to one vertex and join the resulting vertices by a single edge. Every orientation of this smaller graph with zero divergences modulo three lifts, by the nonzero sum condition. Indeed the required internal demands in $F$ have total zero and their sum on $A$ must replace the contribution of the added edge.

Cuts that keep the two new vertices together cost at least five as before. For the prism a cut separating them loses just two edges relative to the corresponding nontrivial cut of $G$, so costs at least six. It remains to consider $K_{3,3}$ when some cut separating $A$ from $B$ in $G-E(F)$ costs at most three.

## The exterior of the bipartite graph

Take such a cut with shores $A\cup L$ and $B\cup R$, where $L,R$ partition $Z$. Write $x=e(A,R)$, $y=e(B,L)$ and $k=e(L,R)$, so $x+y+k\le3$. We must have $|L|\ge2$. Otherwise at most three of the six links from $A$ could go to $L$, forcing $x=3$, $y=k=0$ and $L$ a singleton of degree three. The same holds for $R$.

Now
```math
8\le |\delta_G(L)|=6+x+y+k-2x,\qquad
8\le |\delta_G(R)|=6+x+y+k-2y.
```
Consequently $x=y=0$ and $k$ is two or three. All links from $A$ go to $L$ and all links from $B$ go to $R$.

If $|L|=2$, the bound $|\delta_G(L)|=6+k\le9$ and the six links show that both vertices of $L$ see every vertex of $A$. Each needs at least two more incident edges. If they were not adjacent this would require $k\ge4$. Thus $G$ contains $K_{3,5}$ with an extra edge in the class of size five. The same conclusion holds if $|R|=2$. This subgraph realizes every zero-sum demand, as shown below, so contracting it to one vertex gives a smaller 5-edge-connected graph with the lifting property.

Henceforth both $L,R$ have at least three vertices.

## Pairing the twelve links

Choose one distinguished vertex on each of $A,B$. At each distinguished vertex pair its two links together. Match the two remaining vertices of $A$ bijectively to the two remaining vertices of $B$, and at each matched pair join their links in pairs across the two sides, using both links once. Remove $F$ and its links. Each pair of links is replaced by an edge between its two endpoints in $Z$. This gives two edges internal to the sides $L,R$, one per side, and four edges between them. No new loop occurs, by simplicity and the separation of the sides.

Every modulo-three orientation of this replacement lifts. Put one link of each pair in each direction relative to $F$, as specified by the new edge. The required divergences in the two classes are now opposite under the chosen bijection, extended to the distinguished vertices. The distinguished demands are zero. For nonzero sum on $A$ apply the first calculation. Otherwise the two lists of required matrix sums agree and are either zero or a permutation of $(0,1,-1)$. For the latter use the matrix
```math
\begin{pmatrix}1&1&1\\1&1&-1\\1&-1&-1\end{pmatrix}
```
over $\mathbb F_3$. For zero lists the all-ones matrix works.

We choose the two distinguished vertices as follows. For an edge between $u\in L$ and $v\in R$ with exactly two links to $F$ at each endpoint, there is exactly one vertex of $A$ with no link at $u$ and exactly one of $B$ with no link at $v$. Forbid that ordered choice of distinguished vertices. There are at most $k\le3$ forbidden choices among nine. Use any allowed one. We show the resulting graph $J$ is 5-edge-connected.

* A singleton retains its degree. A shore $S$ within just one of $L,R$ with at least two vertices has cut size at least six. Indeed, the replacement can lose at most two edges from the original cut of $S$, since only one pair can be internal to $S$. This handles every cut not splitting both sides, by using the appropriate shore.
* For any partition of $L$ into two nonempty pieces, let $l$ count the edges of $G[L]$ between them. Their cut sizes in $G$ sum to $6+k+2l$. Each size is at least five and at least one is at least eight. Consequently $l\ge2$, and equality requires $k=3$, a singleton piece of degree five and the other piece of cut size eight. The same holds on $R$.
* A cut of $J$ splitting both sides can therefore fail only if it costs exactly four, two internal edges per side, and none of the old or new edges joining $L$ to $R$ crosses. In this event write $u,v$ for the two singletons on the respective sides. Each is incident with two internal edges in its side and has three remaining edges, consisting of links to $F$ and edges joining $L$ to $R$ in $G$.
* If $u,v$ are on opposite shores of this cut, all three old edges between $L,R$ must each be incident with exactly one of $u,v$. Together these vertices therefore have only three links to $F$. Each of the four new edges between $L,R$ would also need exactly one such incidence. This is impossible.
* If $u,v$ are on the same shore, every old edge between $L,R$ incident with either of them must join them to each other. If there is no such edge, each singleton has links to all three vertices on its side of $F$. The edge from the distinguished pair of links at $A$ then crosses the cut because its two ends in $L$ are distinct. If $uv$ is an edge, each singleton has exactly two links to $F$. By our choice of distinguished vertices at least one distinguished pair is incident with its respective singleton. Again its other end is different and the edge crosses the cut. Both cases contradict a cut of size four.

## The auxiliary graph on eight vertices

To verify the earlier assertion about $K_{3,5}$ with one extra edge, orient the extra edge so the remaining column demands on the side of size five are not all zero. This is possible since the two orientations have different effects. As before we need a three by five matrix of signs with prescribed row and column sums over $\mathbb F_3$, of equal totals.

A column of sum zero is constant with either sign. A column of nonzero sum permits the three permutations of a vector with two equal signs and the opposite third sign. Among vectors of its sum these are representatives of the three classes modulo translation by the constant vector $(1,1,1)$. If at least two columns have sum zero, choose one nonzero column to attain the required class of row sums and two constant columns to attain the required translation. The other columns can be assigned arbitrarily first.

Otherwise at least four columns have nonzero sums. Two such columns give at least six possible column-pair sums. For equal sums their six unordered choices give six distinct sums, and for opposite sums the differences give zero and six distinct nonzero values. Divide four nonzero columns into two pairs. Within a plane of nine triples of given sum, the six or more choices for the first pair meet the six or more choices obtained by subtracting the second pair from the required row sums after accounting for the fifth column. This proves the assertion.

The proof does not reduce larger cubic induced subgraphs in general. The restrictions on nontrivial cuts also matter in the argument for preserving connectivity.
