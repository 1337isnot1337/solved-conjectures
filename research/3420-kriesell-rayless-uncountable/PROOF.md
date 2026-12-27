# Kriesell's conjecture for uncountable and for rayless graphs

This note answers [Questions 4.1 and 4.2 of L. Aurichi, P. Magalhães Júnior and R. Monteiro](https://arxiv.org/pdf/2609.11534v1#page=19). Both answers are yes. We cite their paper as [AMM].

## 1. Results

Graphs may have parallel edges, but only finitely many between any two vertices, and no loops. A *cut* of a graph $`G`$ is the set $`E_G(A,B)`$ of all edges between the two sides of a partition $`\{A,B\}`$ of $`V(G)`$ into nonempty sets. The cut *separates* a set $`S`$ of vertices if both sides meet $`S`$. Let $`\ell\ge1`$ be an integer. The set $`S`$ is *$`\ell`$-edge-connected* in $`G`$ if any two of its vertices are joined by $`\ell`$ edge-disjoint paths in $`G`$. By Menger's theorem this holds if and only if every cut of $`G`$ that separates $`S`$ has at least $`\ell`$ edges. An *$`S`$-Steiner tree* is a tree in $`G`$ that contains $`S`$.

**Conjecture K (Kriesell).** Let $`k\ge1`$. If $`S`$ is a $`2k`$-edge-connected set of vertices of a finite graph $`G`$, then $`G`$ has $`k`$ edge-disjoint $`S`$-Steiner trees.

It does not matter here whether parallel edges are allowed. If we subdivide every edge once and keep $`S`$, then $`S`$ stays $`2k`$-edge-connected, and Steiner trees of the new graph give Steiner trees of the old one. For $`S=V(G)`$ the conjecture is the theorem of Nash-Williams and Tutte. DeVos, McDonald and Pivotto [[DMP](https://arxiv.org/abs/1307.7621)] proved the conclusion for all $`(5k+4)`$-edge-connected sets $`S`$.

**Theorem 1.** Let $`k,\ell\ge1`$. Suppose that for every finite graph $`G`$ and every $`\ell`$-edge-connected set $`S\subseteq V(G)`$ there are $`k`$ edge-disjoint $`S`$-Steiner trees in $`G`$. Then the same is true for every rayless graph $`G`$, of any cardinality. The theorem remains true if in the hypothesis and in the conclusion only the sets $`S=V(G)`$ are considered.

For $`\ell=2k`$ this answers Question 4.2. In [AMM] it was proved for rayless graphs in which any two vertices can be separated by finitely many edges. Two consequences do not depend on a conjecture.

**Corollary 2.** Every $`2k`$-edge-connected rayless graph has $`k`$ edge-disjoint spanning trees. Every rayless graph with a $`(5k+4)`$-edge-connected set $`S`$ of vertices has $`k`$ edge-disjoint $`S`$-Steiner trees.

Some condition on rays is needed. For every $`k\ge2`$ Aharoni and Thomassen constructed countable $`2k`$-edge-connected graphs without two edge-disjoint spanning trees [[AT](https://doi.org/10.1002/jgt.3190130110)].

A graph is *finitely edge-separable* if any two of its vertices can be separated by a finite cut. The following theorem answers Question 4.1. Topological Steiner trees and limits of trees are defined in Section 3.

**Theorem 3.** Suppose that Conjecture K is true. Let $`G`$ be a connected finitely edge-separable graph of any cardinality, and let $`S`$ be a $`2k`$-edge-connected set of vertices of $`G`$.

1. There are $`k`$ edge-disjoint topological $`S`$-Steiner trees in $`G`$.
2. For every non-principal ultrafilter $`\mathcal F`$ on $`\mathbb N`$ there are $`k`$ edge-disjoint $`\mathcal F`$-limits of trees of $`G`$ that contain $`S`$.

For $`S=V(G)`$ the first statement holds without assuming the conjecture.

For countable $`G`$ this is proved in [AMM], in Theorems 3.1 and 3.2 and Corollary 3.1. We use Theorem 3.1 and Corollary 3.1.

## 2. Rayless graphs

We use the rank of Schmidt. A graph has rank 0 if it is finite. For an ordinal $`\alpha\gt0`$ a graph has rank $`\alpha`$ if it does not have a smaller rank and there is a finite set $`U`$ of vertices such that every component of $`G-U`$ has a rank smaller than $`\alpha`$. A graph has a rank if and only if it is rayless. Parallel edges play no role in this.

(2.1) *Let $`\alpha\gt0`$, let $`W`$ be a finite set of vertices of a graph $`H`$, and suppose that $`H-W`$ is a disjoint union of finitely many graphs $`J_1,\dots,J_m`$, with no edges between them, that have ranks smaller than $`\alpha`$. Then $`H`$ has a rank smaller than $`\alpha`$.*

If $`m=0`$, then $`H`$ is finite. Let $`m\gt0`$, and let $`\beta`$ be the largest rank of the graphs $`J_i`$. If $`\beta=0`$, then $`H`$ is finite. Let $`\beta\gt0`$. For each $`i`$ there is a finite set $`U_i\subseteq V(J_i)`$ such that all components of $`J_i-U_i`$ have ranks smaller than $`\beta`$. If $`J_i`$ is finite, we take $`U_i=V(J_i)`$. If the rank of $`J_i`$ is positive, this is the definition, since that rank is at most $`\beta`$. Each component of $`H-(W\cup U_1\cup\dots\cup U_m)`$ is a component of some $`J_i-U_i`$. So the rank of $`H`$ is at most $`\beta`$.

*Proof of Theorem 1.* We use induction on the rank $`\alpha`$ of $`G`$. For $`\alpha=0`$ the statement is the hypothesis. Let $`\alpha\gt0`$. We may assume that $`|S|\ge2`$. Let $`U`$ be a finite set of vertices such that all components of $`G-U`$ have ranks smaller than $`\alpha`$, and let $`\mathcal C`$ be the set of these components. For $`C\in\mathcal C`$ let $`N(C)\subseteq U`$ be the set of all vertices of $`U`$ with a neighbour in $`C`$. For distinct $`u,v\in U`$ let $`\mathcal C(u,v)`$ be the set of all $`C\in\mathcal C`$ with $`u,v\in N(C)`$.

Choose a finite set $`\mathcal C_0\subseteq\mathcal C`$ with the following properties.

* If $`\mathcal C(u,v)`$ is finite, then $`\mathcal C(u,v)\subseteq\mathcal C_0`$.
* If $`\mathcal C(u,v)`$ is infinite, then $`\mathcal C_0`$ contains at least $`\ell`$ elements of $`\mathcal C(u,v)`$.
* If $`S\subseteq V(C)`$ for some $`C\in\mathcal C`$, then $`C\in\mathcal C_0`$.

Let $`G_0`$ be the subgraph of $`G`$ induced by $`U`$ and the vertices of all $`C\in\mathcal C_0`$. By (2.1), $`G_0`$ has a rank smaller than $`\alpha`$.

(a) *Let $`C\in\mathcal C\setminus\mathcal C_0`$. A cut of $`G_0`$ with fewer than $`\ell`$ edges does not separate $`N(C)`$.* Let $`u,v\in N(C)`$ be distinct. Then $`C\in\mathcal C(u,v)\setminus\mathcal C_0`$, so $`\mathcal C(u,v)`$ is infinite. For each of at least $`\ell`$ elements $`D`$ of $`\mathcal C_0\cap\mathcal C(u,v)`$ there is a path from $`u`$ to $`v`$ whose inner vertices are in $`D`$. These paths are edge-disjoint paths in $`G_0`$.

Let $`\mathcal C_1`$ be the set of all $`C\in\mathcal C\setminus\mathcal C_0`$ that contain a vertex of $`S`$. If $`C\in\mathcal C_1`$, then $`S\not\subseteq V(C)`$. As $`S`$ is contained in a component of $`G`$, we have $`N(C)\ne\varnothing`$. Let
```math
S_0=(S\cap V(G_0))\cup\bigcup_{C\in\mathcal C_1}N(C).
```

(b) *$`S_0`$ is $`\ell`$-edge-connected in $`G_0`$.* Suppose that a cut $`E_{G_0}(A,B)`$ with fewer than $`\ell`$ edges separates $`S_0`$. By (a), for every $`C\in\mathcal C\setminus\mathcal C_0`$ the set $`N(C)`$ is contained in $`A`$ or in $`B`$. Add the vertices of $`C`$ to a side that contains $`N(C)`$. This gives a partition $`\{A',B'\}`$ of $`V(G)`$ with $`E_G(A',B')=E_{G_0}(A,B)`$. The set $`A`$ contains a vertex of $`S`$, or it meets $`N(C)`$ for some $`C\in\mathcal C_1`$. In the second case $`V(C)\subseteq A'`$. So $`A'`$ meets $`S`$ in both cases. In the same way $`B'`$ meets $`S`$. So a cut of $`G`$ with fewer than $`\ell`$ edges separates $`S`$, a contradiction.

For $`C\in\mathcal C_1`$ let $`G_C`$ be the graph obtained from the subgraph of $`G`$ induced by $`V(C)\cup N(C)`$ by identifying all vertices of $`N(C)`$ to one vertex $`c^*`$ and deleting the loops. As $`N(C)`$ is finite, any two vertices of $`G_C`$ are joined by only finitely many edges. By (2.1) with $`W=\{c^*\}`$, $`G_C`$ has a rank smaller than $`\alpha`$. Let $`S_C=(S\cap V(C))\cup\{c^*\}`$.

(c) *$`S_C`$ is $`\ell`$-edge-connected in $`G_C`$.* Suppose that a cut $`E_{G_C}(A,B)`$ with fewer than $`\ell`$ edges separates $`S_C`$, where $`c^*\in B`$. Then $`A\subseteq V(C)`$ contains a vertex of $`S`$. All edges of $`G`$ between $`A`$ and $`V(G)\setminus A`$ have both ends in $`V(C)\cup N(C)`$, so they are the edges of $`E_{G_C}(A,B)`$. Since $`S\not\subseteq V(C)`$, this cut of $`G`$ separates $`S`$, a contradiction.

By induction, $`G_0`$ has edge-disjoint $`S_0`$-Steiner trees $`T_0^1,\dots,T_0^k`$, and each $`G_C`$ with $`C\in\mathcal C_1`$ has edge-disjoint $`S_C`$-Steiner trees $`T_C^1,\dots,T_C^k`$. The edges of $`G_C`$ are edges of $`G`$, namely those with at least one end in $`C`$. So the graphs $`G_0`$ and $`G_C`$, for $`C\in\mathcal C_1`$, have pairwise disjoint edge sets in $`G`$. Let $`H^i`$ be the subgraph of $`G`$ that consists of $`T_0^i`$ and all edges of the trees $`T_C^i`$ with their ends in $`G`$. The graphs $`H^1,\dots,H^k`$ are edge-disjoint. Let $`s\in S`$. If $`s\in V(G_0)`$, then $`s\in V(T_0^i)`$. Otherwise $`s\in V(C)`$ for some $`C\in\mathcal C_1`$. The path in $`T_C^i`$ from $`s`$ to $`c^*`$ is a path in $`H^i`$ from $`s`$ to a vertex of $`N(C)\subseteq S_0\subseteq V(T_0^i)`$. So all vertices of $`S`$ are in one component of $`H^i`$, and a spanning tree of this component is an $`S`$-Steiner tree.

If $`S=V(G)`$, then $`S_0=V(G_0)`$ and $`S_C=V(G_C)`$ for all $`C\in\mathcal C_1`$. So the proof uses only the statement for sets of all vertices. ∎

## 3. Finitely edge-separable graphs

In this section graphs have no parallel edges, as in [AMM].

**Lemma 4.** Every block of a finitely edge-separable graph is countable.

*Proof.* Let $`B`$ be an uncountable block. It is 2-connected. A connected graph in which all vertices have countable degrees is countable, so $`B`$ has a vertex $`v`$ with uncountably many neighbours. The graph $`B-v`$ is connected. Fix a vertex $`r`$ and a spanning tree of $`B-v`$, and let $`T`$ be the union of the paths in this tree from $`r`$ to the neighbours of $`v`$. The tree $`T`$ is uncountable, so it has a vertex $`w`$ with uncountably many neighbours in $`T`$. All but at most one of them are farther from $`r`$ than $`w`$. By the choice of $`T`$, for each such neighbour $`x`$ there is a path in $`T-w`$ from $`x`$ to a neighbour of $`v`$, and these paths are in different components of $`T-w`$. So there are uncountably many paths from $`w`$ to $`v`$ that have only their ends in common. Hence $`v`$ and $`w`$ cannot be separated by finitely many edges. ∎

Let $`G`$ be connected and finitely edge-separable, and let $`S`$ be a $`2k`$-edge-connected set of vertices with $`|S|\ge2`$. If a path in $`G`$ has both ends in a block $`B`$, then it is contained in $`B`$. So distinct vertices $`b`$ of $`B`$ are in distinct components $`G_B(b)`$ of $`G-E(B)`$, and each vertex of $`G`$ is in exactly one of these components, as $`G`$ is connected. We have $`V(G_B(b))\cap V(B)=\{b\}`$, and every path from a vertex of $`G_B(b)`$ to a vertex outside $`G_B(b)`$ contains $`b`$. Let
```math
S_B=\{b\in V(B): S\cap V(G_B(b))\ne\varnothing\},\qquad \mathcal B=\{B: |S_B|\ge2\}.
```

(3.1) *$`S_B`$ is $`2k`$-edge-connected in $`B`$.* If a cut $`E_B(A,A')`$ separates $`S_B`$, then the same edges form the cut of $`G`$ between the union of all $`V(G_B(b))`$ with $`b\in A`$ and the union of all $`V(G_B(b))`$ with $`b\in A'`$, and it separates $`S`$. So it has at least $`2k`$ edges.

(3.2) *Let $`B,B'\in\mathcal B`$ be distinct, and let $`B=B_0,c_1,B_1,\dots,c_m,B_m=B'`$ be the path between them in the tree of blocks and cutvertices of $`G`$. Then $`B_j\in\mathcal B`$ for all $`j`$, and $`c_j\in S_{B_{j-1}}\cap S_{B_j}`$ for $`1\le j\le m`$.* By symmetry it suffices to show that $`c_j\in S_{B_{j-1}}`$ for all $`j\ge1`$. Then also $`c_j\in S_{B_j}`$, and the sets $`S_{B_j}`$ with $`1\le j\lt m`$ have the two elements $`c_j`$ and $`c_{j+1}`$. As $`|S_{B'}|\ge2`$, there is $`b\in S_{B'}`$ with $`b\ne c_m`$. Let $`s\in S\cap V(G_{B'}(b))`$. The union of $`B_j,\dots,B_m`$ and $`G_{B'}(b)`$ is connected and contains $`c_j`$ and $`s`$. It contains no edge of $`B_{j-1}`$, because $`B_{j-1}\subseteq G_{B'}(c_m)`$ is disjoint from $`G_{B'}(b)`$. So $`s\in V(G_{B_{j-1}}(c_j))`$.

(3.3) *Every $`s\in S`$ is in $`S_B`$ for some $`B\in\mathcal B`$.* Let $`t\in S\setminus\{s\}`$, let $`P`$ be a path from $`s`$ to $`t`$, and let $`B`$ be the block that contains its first edge. The last vertex $`b`$ of $`P`$ in $`B`$ is different from $`s`$, and $`t\in V(G_B(b))`$. So $`s,b\in S_B`$.

### Limits of trees

Let $`\mathcal F`$ be a non-principal ultrafilter on $`\mathbb N`$. The $`\mathcal F`$-limit of a sequence $`(H_n)`$ of subgraphs of $`G`$ consists of all vertices and edges $`x`$ with $`\{n:x\in H_n\}\in\mathcal F`$.

*Proof of Theorem 3(2).* If $`|S|\le1`$, we can use constant sequences of trees with one vertex. Let $`|S|\ge2`$. Let $`B\in\mathcal B`$. By Lemma 4 there are finite sets $`S_{B,0}\subseteq S_{B,1}\subseteq\cdots`$ with union $`S_B`$. By (3.1) $`B`$ has a finite subgraph in which $`S_{B,n}`$ is $`2k`$-edge-connected, namely a union of finitely many paths. By Conjecture K there are edge-disjoint finite trees $`T_{B,n}^1,\dots,T_{B,n}^k`$ in $`B`$ that contain $`S_{B,n}`$. Let $`T_B^i`$ be the $`\mathcal F`$-limit of $`(T_{B,n}^i)_n`$. It contains $`S_B`$, because $`\mathcal F`$ contains all cofinite sets. An edge in $`T_B^i\cap T_B^j`$ would be in $`T_{B,n}^i\cap T_{B,n}^j`$ for some $`n`$. So $`T_B^1,\dots,T_B^k`$ are edge-disjoint. For fixed $`i`$ and $`n`$, the union of the trees $`T_{B,n}^i`$ over all $`B\in\mathcal B`$ is a forest, since every cycle is contained in a block. Fix $`s_0\in S`$. Let $`H_n^i`$ be the component of this forest that contains $`s_0`$. If $`s_0`$ is not in the forest, let $`H_n^i`$ be the tree with the only vertex $`s_0`$. Let $`H^i`$ be the $`\mathcal F`$-limit of $`(H_n^i)_n`$. An edge of $`H^i`$ in a block $`B`$ is an edge of $`T_B^i`$. So $`H^1,\dots,H^k`$ are edge-disjoint.

Let $`s\in S`$. By (3.3) and (3.2) there are blocks $`B_0,\dots,B_m\in\mathcal B`$ and vertices $`s_0=c_0,c_1,\dots,c_m,c_{m+1}=s`$ with $`c_j,c_{j+1}\in S_{B_j}`$ for $`0\le j\le m`$. The set of all $`n`$ for which $`c_j,c_{j+1}\in V(T_{B_j,n}^i)`$ for all $`j`$ is in $`\mathcal F`$, because it is a finite intersection of elements of $`\mathcal F`$. For these $`n`$ we have $`s\in V(H_n^i)`$. So $`s\in V(H^i)`$. ∎

The trees $`H_n^i`$ can be infinite. This cannot be avoided if $`S`$ is uncountable, since an $`\mathcal F`$-limit of finite graphs is countable.

### Topological trees

We recall the definitions of [AMM]. Two rays of $`G`$ are equivalent if for every finite set $`X`$ of edges they have tails in the same component of $`G-X`$. The classes are the *edge-ends* of $`G`$. For an edge-end $`\omega`$ and a finite set $`X`$ of edges let $`C(X,\omega)`$ be the component of $`G-X`$ that contains tails of all rays in $`\omega`$. A vertex $`u`$ *dominates* $`\omega`$ if $`u\in C(X,\omega)`$ for all finite $`X`$. The space $`\|G\|`$ consists of the 1-complex $`G`$ and the edge-ends. Basic neighbourhoods of a vertex are the open stars of radius $`1/n`$ around it. Basic neighbourhoods of $`\omega`$ consist of $`C(X,\omega)`$, all edge-ends $`\omega'`$ with $`C(X,\omega')=C(X,\omega)`$, and the open half-edges of the edges in $`X`$ at vertices of $`C(X,\omega)`$. If $`G`$ is finitely edge-separable, then an edge-end is dominated by at most one vertex, and a vertex dominates at most one edge-end. In this case the space $`\mathrm{E}(G)`$ is the quotient of $`\|G\|`$ in which every dominated edge-end is identified with the vertex that dominates it. ([AMM] describe this quotient also by mutual inclusion in neighbourhoods. We use the description by domination, which is the one their proofs need.) A *topological tree* is a path-connected subspace of $`\mathrm{E}(G)`$ that contains no topological circle. A *topological $`S`$-Steiner tree* is a topological tree that contains $`S`$.

Let $`G`$ be connected and finitely edge-separable. The points of $`\mathrm{E}(G)`$ are the inner points of edges, the vertices, and the edge-ends that are not dominated.

(3.4) *Let $`X`$ be a finite set of edges and let $`D`$ be a component of $`G-X`$. Let $`\hat D`$ be the set of all points of $`\mathrm{E}(G)`$ that are in $`D`$, are edge-ends with a ray in $`D`$, or are inner points of the open half-edges at $`D`$ of edges in $`X`$. Then $`\hat D`$ is open.* If a vertex $`u`$ dominates $`\omega`$, then $`u\in V(D)`$ if and only if $`C(X,\omega)=D`$. So the preimage of $`\hat D`$ in $`\|G\|`$ consists of $`D`$, the open half-edges at $`D`$ of edges in $`X`$, and all edge-ends $`\omega`$ with $`C(X,\omega)=D`$. This set is open in $`\|G\|`$.

In particular $`\mathrm{E}(G)`$ is a Hausdorff space. If $`p,q`$ are distinct points of $`\mathrm{E}(G)`$ that are not inner points of edges, then there is a finite set $`X`$ such that $`p`$ and $`q`$ are in $`\hat D`$ and $`\hat D'`$ for distinct components $`D,D'`$ of $`G-X`$.

(3.5) *Let $`C`$ be a topological circle in $`\mathrm{E}(G)`$. Every open arc in $`C`$ contains an inner point of an edge. If $`C`$ contains an inner point of an edge, then it contains the edge.* If an open arc $`I`$ contains no inner point of an edge, choose distinct $`p,q\in I`$ and $`X`$ as above. The sets $`\hat D`$, for the components $`D`$ of $`G-X`$, are open and disjoint, and they cover $`I`$, since the only points of $`\mathrm{E}(G)`$ outside all of them are the midpoints of the edges in $`X`$. So $`I`$ is not connected, a contradiction. For the second statement let $`e^\circ`$ be the open edge. The set $`C\cap e^\circ`$ is open in $`C`$ and closed in $`e^\circ`$. Each of its points has a neighbourhood in $`C`$ that is homeomorphic to an open interval, and which is therefore open in $`e^\circ`$. So $`C\cap e^\circ`$ is open and closed in $`e^\circ`$.

(3.6) *Let $`B`$ be a block of $`G`$. The inclusion $`B\to G`$ induces a homeomorphism from $`\mathrm{E}(B)`$ onto a closed subspace $`\bar B`$ of $`\mathrm{E}(G)`$. The vertices in $`\bar B`$ are the vertices of $`B`$. If $`B'`$ is another block, then $`\bar B\cap\bar B'`$ is empty or consists of the common vertex of $`B`$ and $`B'`$.*

*Proof.* Let $`X`$ be a finite set of edges of $`G`$. As $`B`$ contains all paths of $`G`$ between its vertices, two vertices of $`B`$ are in the same component of $`G-X`$ if and only if they are in the same component of $`B-X`$. So two rays in $`B`$ are equivalent in $`B`$ if and only if they are equivalent in $`G`$, and a vertex of $`B`$ dominates an edge-end of $`B`$ if and only if it dominates the corresponding edge-end of $`G`$. Let $`u\in V(G)\setminus V(B)`$, say $`u\in V(G_B(b))`$, and let $`X`$ be a finite set of edges that separates $`u`$ from $`b`$. The component of $`G-X`$ that contains $`u`$ does not contain a vertex of $`B`$, because every path from $`u`$ to $`B`$ contains $`b`$. So $`u`$ does not dominate an edge-end with a ray in $`B`$. Hence the map $`\iota:\mathrm{E}(B)\to\mathrm{E}(G)`$ is well defined and injective. The trace on $`\|B\|`$ of an open star is an open star or empty, and the trace of the basic neighbourhood of an edge-end given by $`X`$ is empty or given by a component of $`B-X`$. So $`\iota`$ is continuous.

Let $`O`$ be open in $`\mathrm{E}(B)`$ and let $`p\in O`$. We show that $`\iota(p)`$ has an open neighbourhood in $`\mathrm{E}(G)`$ whose intersection with $`\bar B=\iota(\mathrm{E}(B))`$ is contained in $`\iota(O)`$. Then $`\iota`$ is a homeomorphism onto $`\bar B`$. If $`p`$ is an inner point of an edge, this is clear. Suppose that $`p`$ is an edge-end $`\omega`$ of $`B`$, or a vertex that dominates an edge-end $`\omega`$ of $`B`$. Then $`O`$ contains the basic neighbourhood of $`\omega`$ in $`\|B\|`$ that is given by some finite set $`X\subseteq E(B)`$. Let $`D`$ be the component of $`G-X`$ that contains tails of the rays in $`\omega`$. The component of $`B-X`$ with this property is $`D\cap B`$. So $`\hat D\cap\bar B\subseteq\iota(O)`$, and $`\iota(p)\in\hat D`$.

Now let $`p`$ be a vertex $`b`$ that dominates no edge-end of $`B`$. Then the degree of $`b`$ in $`B`$ is finite. Indeed, suppose that $`b`$ has infinitely many neighbours in $`B`$. Then $`B`$ is 2-connected and $`B-b`$ is connected. By the star–comb lemma [[D](https://diestel-graph-theory.com/), Lemma 8.2.2] $`B-b`$ contains a subdivision of an infinite star whose leaves are neighbours of $`b`$, or a ray with infinitely many disjoint paths, possibly trivial, to neighbours of $`b`$. In the first case the centre of the star cannot be separated from $`b`$ by finitely many edges. In the second case $`b`$ dominates the edge-end of the ray. Both are impossible. Let $`X`$ be the finite set of all edges of $`B`$ at $`b`$, and let $`D`$ be the component of $`G-X`$ that contains $`b`$. Then $`D\cap B=\{b\}`$, so $`\hat D\cap\bar B`$ consists of $`b`$ and open half-edges of $`X`$. The set $`O`$ contains an open star around $`b`$ in $`B`$, of radius $`1/n`$. If we remove from $`\hat D`$ the finitely many compact sets of all points on edges of $`X`$ that have distance at least $`1/n`$ from $`b`$, we obtain the required neighbourhood of $`b`$.

Next we show that $`\bar B`$ is closed. Let $`u`$ be a vertex outside $`B`$. We have seen that there is a finite set $`X`$ such that the component $`D`$ of $`G-X`$ that contains $`u`$ contains no vertex of $`B`$. Then $`\hat D`$ is a neighbourhood of $`u`$ that is disjoint from $`\bar B`$. An inner point of an edge outside $`B`$ also has such a neighbourhood. Let $`\omega`$ be an edge-end of $`G`$ that is not dominated and contains no ray in $`B`$, and let $`r`$ be a ray in $`\omega`$. If $`r`$ had infinitely many vertices in $`B`$, a tail of $`r`$ would be contained in $`B`$. So $`r`$ has a tail in $`G_B(b)-b`$ for some $`b`$. As $`b`$ does not dominate $`\omega`$, there is a finite set $`X`$ with $`b\notin C(X,\omega)`$. Then $`C(X,\omega)`$ is contained in $`G_B(b)-b`$, and it gives a neighbourhood of $`\omega`$ that is disjoint from $`\bar B`$. So $`\bar B`$ is closed, and its vertices are the vertices of $`B`$. The same argument shows that an edge-end that is not dominated does not contain rays in two blocks $`B`$ and $`B'`$, since a ray in $`B'`$ has a tail in $`G_B(b)-b`$ for some $`b`$. As inner points of edges are in one block only, the last claim follows. ∎

*Proof of Theorem 3(1).* If $`|S|\le1`$, a single vertex is a topological $`S`$-Steiner tree. Let $`|S|\ge2`$. By Lemma 4, (3.1) and [AMM, Theorem 3.1], every $`B\in\mathcal B`$ has edge-disjoint topological $`S_B`$-Steiner trees $`T_B^1,\dots,T_B^k`$. By (3.6) we may view them as subspaces of $`\bar B\subseteq\mathrm{E}(G)`$. Let $`T^i`$ be the union of all $`T_B^i`$ with $`B\in\mathcal B`$. Then $`T^1,\dots,T^k`$ are edge-disjoint. By (3.3) they contain $`S`$. By (3.2) they are path-connected, because $`c_j\in T_{B_{j-1}}^i\cap T_{B_j}^i`$ in the notation used there.

Suppose that $`T^i`$ contains a topological circle $`C`$. First we show that all edges of $`C`$ are in one block. Suppose that $`C`$ contains edges $`e`$ and $`e'`$ of different blocks. There is a cutvertex $`c`$ such that $`e`$ and $`e'`$ do not have ends in the same component of $`G-c`$. Let $`Y`$ be the component of $`G-c`$ that contains an end of $`e`$. Let $`O`$ be the set of all points of $`\mathrm{E}(G)\setminus\{c\}`$ that are in $`Y`$, are inner points of edges between $`Y`$ and $`c`$, or are edge-ends with a ray in $`Y`$. An edge-end $`\omega`$ that is not dominated by $`c`$ has a basic neighbourhood given by a component $`C(X,\omega)`$ that does not contain $`c`$, and this component is contained in one component of $`G-c`$. So $`O`$ and its complement in $`\mathrm{E}(G)\setminus\{c\}`$ are open. Both contain points of the connected set $`C\setminus\{c\}`$, a contradiction.

So by (3.5) there is a block $`B`$ that contains all edges of $`C`$, and the inner points of these edges are dense in $`C`$. As $`\bar B`$ is closed, $`C\subseteq\bar B`$. We have $`B\in\mathcal B`$, since $`T^i`$ contains edges of $`B`$. Let $`p\in C`$, say $`p\in T_{B'}^i`$ with $`B'\in\mathcal B`$. If $`B'\ne B`$, then $`p\in\bar B\cap\bar B'`$ is the common vertex of $`B`$ and $`B'`$, and $`p\in S_B\subseteq T_B^i`$ by (3.2). So $`C\subseteq T_B^i`$. By (3.6) this contradicts that $`T_B^i`$ contains no topological circle. So $`T^i`$ is a topological $`S`$-Steiner tree. ∎

*The case $`S=V(G)`$ of Theorem 3(1).* Here $`S_B=V(B)`$ for all blocks $`B`$, and [AMM, Theorem 3.1] is used only for sets of all vertices. This case is [AMM, Corollary 3.1]. It does not need Conjecture K. ∎

## References

* [AMM] L. Aurichi, P. Magalhães Júnior, R. Monteiro, *Kriesell's conjecture for infinite graphs*, [arXiv:2609.11534v1](https://arxiv.org/abs/2609.11534v1).
* [AT] R. Aharoni, C. Thomassen, *Infinite, highly connected digraphs with no two arc-disjoint spanning trees*, J. Graph Theory 13 (1989), 71–74.
* [D] R. Diestel, *Graph Theory*, 5th edition, Springer, 2017.
* [DMP] M. DeVos, J. McDonald, I. Pivotto, *Packing Steiner trees*, J. Combin. Theory Ser. B 119 (2016), 178–213.
