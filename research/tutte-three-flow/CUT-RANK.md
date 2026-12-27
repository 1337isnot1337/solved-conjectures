# A binary cut-rank certificate for a prescribed bisection

This partial result concerns Tutte's 3-flow conjecture, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. We continue the Euler circuit construction in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/INTERLACEMENT.md>. The argument works with the 4-factor before any direction is chosen.

Let $H$ be a connected loopless 4-regular multigraph on $2k$ vertices. Let $I$ be the interlacement graph from an Euler circuit of $H$. For a bisection $S,T$ write $r$ for the binary rank of the adjacency submatrix $I[S,T]$. Put

```math
s(X)=|S\cap X|-|T\cap X|,
\qquad d(X)=|\delta_H(X)|
```

and let $c(X)$ be the number of connected components of the subgraph induced by $X$, counting isolated vertices.

**Theorem.** For every nonempty proper vertex set $X$,

```math
k-r \ \ge\ |s(X)|-\frac{d(X)}2+c(X).
```

In particular if $r\ge k-1$, there is an orientation of $H$ with divergence $2$ on $S$ and $-2$ on $T$. When $r=k$ every such orientation is strongly connected. Adding any perfect matching from $S$ to $T$, directed towards $T$, gives a modulo-three orientation of the resulting 5-regular graph.

## The kernel as a space of even subgraphs

Let $Z_T$ consist of binary edge labels with even sum at each vertex and all four labels equal at each vertex of $T$. Reading around the Euler circuit, record at each vertex $v$ whether the edge label changes on passing through its first visit. The answer at the second visit must be the same, by even parity. For $v$ in $T$ the answer is zero.

Conversely a vector $u$ of change bits on $S$, with no changes on $T$, determines edge labels up to complement, since every change bit occurs twice. These labels have even sum at each vertex. At $v$ in $T$ the two visits have the same label precisely when the number of changes strictly between them is even. Its parity is

```math
\sum_{w\in S,\ vw\in E(I)} u_w .
```

Hence the map from $Z_T$ to change bits has image the kernel of $I[T,S]$ and kernel consisting of the two constant labelings. In particular

```math
\dim Z_T-1=k-r.
```

This also proves that the rank in the theorem is independent of the Euler circuit.

## The cut inequality

Write $e(X)$ for the number of internal edges. The binary cycle space supported on those edges has dimension $e(X)-|X|+c(X)$, by taking a spanning forest. At each vertex in $T\cap X$, imposing equality of all four labels costs at most two more dimensions. Indeed the four labels already have even sum, and within the three-dimensional even subspace the constant labels form a one-dimensional subspace. All vertices outside $X$ already see zero labels. The resulting subspace of $Z_T$ does not contain the all-ones labeling, because $X$ is proper. It follows that

```math
k-r \ge e(X)-|X|+c(X)-2|T\cap X|
     =s(X)-d(X)/2+c(X).
```

Here we used $2e(X)+d(X)=4|X|$. Interchanging $S,T$ preserves the rank and gives the absolute value.

If $r\ge k-1$, the inequality gives $2|s(X)|\le d(X)$. The required outdegrees are three on $S$ and one on $T$. Their sum on $X$ is $2|X|+s(X)\ge e(X)$ and the full sum is the number of edges. Give each vertex as many slots as its prescribed outdegree and match each edge to a slot at one of its endpoints. Hall's condition holds since any set of edges with endpoint set $X$ has size at most $e(X)$. Orient each edge away from the matched endpoint. At full rank the inequality is strict for every nonempty proper set, so every cut has both directions.

## How the path count fits

Fix a perfect matching $M$ with $G=H+M$. A transversal chooses one endpoint of each matching edge. For distinct $a,b$ the path count $P(a,b)$ from the companion note obeys

```math
P(a,b)\equiv
\sum_{S}
\det_{\mathbb F_2} I[S\setminus\{a\},T\setminus\{b\}]
\pmod 2 ,
```

where the sum runs over transversals $S$ containing $a$ but not $b$, with $T$ their complements. The empty determinant is one. Each determinant counts modulo two the interlacement matchings missing $a,b$ that cross this bisection. A matching together with $M$ consists of a path from $a$ to $b$ and possibly cycles. The path has odd length and a unique two-coloring with $a$ in $S$. Every cycle supplies two choices independently, including a two-edge cycle. The disconnected terms therefore cancel.

Thus an odd path count guarantees a transversal of cut-rank at least $k-1$. Testing the individual ranks avoids cancellation across different bisections. For instance take the complete bipartite graph with classes of size five and remove a perfect matching to get $H$. In the word given at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/INTERLACEMENT-CHECKS.md> all path counts are even. Choose $S$ to contain four vertices of the first class together with the partner of its fifth vertex, and $T$ the rest. Each class of this bisection induces a star in $H$. In $Z_T$ all edges touching $T$ have a common label by connectivity of that star. Subtract the corresponding constant labeling. The result is an even subgraph on the other star, so it is zero. The kernel identity gives $r=k$.

## A family that defeats every choice

For any bisection $S,T$, write $z_S$ for the dimension of the binary cycle space on $H[S]$. Let $B$ be the matrix of parities of edge counts between connected components of $H[S]$ and $H[T]$, with the latter indexing columns. Then

```math
k-r+1=z_S+c(T)-\mathop{\mathrm{rank}}_2 B.
```

Indeed, each component on $T$ has a single label in $Z_T$. The resulting column vector $u$ extends to the internal edges of $S$ exactly when $Bu=0$. The prescribed degree parities must sum to zero on each component, and this suffices by pairing odd vertices along paths. The space of differences has dimension $z_S$. In particular $k-r\ge z_S$ since the all-ones vector belongs to the kernel of $B$. By symmetry $k-r\ge z_T$ as well.

Start with a simple 5-regular 5-edge-connected graph $Q$ of order $m$ with a perfect matching whose deletion leaves it connected and an orientation compatible with that matching. Replace each vertex by a clique of order five, attaching the five former edges to distinct vertices. Call the result $G$.

* The graph $G$ is simple, 5-regular and 5-edge-connected. A cut splitting no clique descends to $Q$. Splitting at least two cliques already costs eight edges. A split of one clique costs at least six internal edges unless it isolates one vertex within that clique. In that case there are four internal cut edges. If every external edge avoided the cut, then the intact cliques would occupy a single side, since deleting a vertex leaves $Q$ connected. Indeed, two resulting components would each need five edges to that vertex. But one vertex of the split clique would then have an external edge crossing the cut.
* Keep the old edge directions. At a vertex with four outgoing edges, give the three clique vertices bearing any three of those edges, including its matching edge, a cyclic triangle. Direct all six edges from this triangle to the other two vertices. Between these last two direct the edge from the one with the incoming external edge to the other. The triangle vertices have outdegree four and the remaining vertices have outdegree one. Reverse the construction for a vertex with four incoming edges. Retain the old matching and match the four remaining vertices of each clique by two edges between the triangle and its complement. These are majority edges at both ends. Deleting the new matching leaves every clique connected and contracts to the connected graph obtained by deleting the old matching from $Q$.
* Now take **any** perfect matching of $G$ with connected complement $H$, and **any** transversal $S$ with complement $T$. Each clique contains a monochromatic triangle. All its edges survive in $H$ because the matching crosses the bisection. The $m$ triangles, one per clique, have disjoint supports. Hence $z_S+z_T\ge m$ and $k-r\ge m/2$.

For a starting graph take the complete graph on six vertices. Direct two disjoint triangles cyclically, direct all edges between them from one triangle to the other, and choose a matching between the triangles. Repeating the construction gives unbounded rank deficit even among simple 5-edge-connected graphs admitting compatible orientations. The first graph after replacement has 30 vertices. Since an odd path count implies a deficit at most one, no choice of matching with connected complement or Euler circuit makes that earlier path test succeed on any of these replacements.
