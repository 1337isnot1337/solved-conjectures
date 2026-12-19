# The square-factor case, including every equality graph

**Partial theorem for [#933](https://github.com/1337isnot1337/solved-conjectures/issues/933).** Let $G$ be a finite simple cubic graph with a spanning union of vertex-disjoint 4-cycles. The cycles may have chords. Then
```math
c_{\rm ind}(G)\ge \frac{|V(G)|}{2}.
```
For connected $G$ equality holds exactly for the [joined three-square examples](TIGHT-FAMILY.md), including the original twelve-vertex example. Thus equality for any $G$ in this class requires and suffices that each connected component be one of those examples.

Here $`c_{\rm ind}`$ is the maximum order of an induced 2-regular subgraph. [Henning, Joos, Löwenstein and Sasse, Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15) asks for the inequality for **every** cubic graph. A vertex partition into squares is an extra hypothesis.

## Selecting the cycles

Fix the spanning squares. The remaining edges form a perfect matching. Contract each square to a vertex, retaining the cyclic order of its four ports (original vertices). The matching gives a 4-regular multigraph $R$, with loops and parallel edges allowed. Work with one connected component at a time.

Color the edges alternately red and blue on an Euler circuit of $R$. Its length is even. Each vertex has two ports of each color, counting both ends of a loop. In fact any such coloring works. Orient the blue 2-factor cyclically, including any loops or two-edge cycles.

Select the red ports in every square. When they are opposite, select also the tail port of the outgoing blue edge. The selected vertices of a square now form a path with the red ports as ends. Every red matching edge joins two selected vertices, and no blue edge does, since its head port is unselected. Hence the selected set induces a union of cycles of order
```math
2|V(R)|+\#\{\text{squares with opposite red ports}\}.
```
In particular, equality forces adjacent red ports at **every vertex in every coloring** with two ports of each color.

## Separating the two-edge cuts

Assume equality from here through the necessity argument. Group vertices of $R$ by the equivalence relation of being on the same side of every cut of size two. Fix a class $A$. Each component $U$ of $R-A$ has exactly two edges to $A$.

Indeed every nonempty proper vertex set has cut size at least two by connectivity and parity. Every vertex outside $A$ is in a side of a two-edge cut disjoint from $A$. Choose all inclusion-maximal such sides. Two that overlap have union of cut size two by submodularity, since their intersection has cut size at least two. Two disjoint ones joined by an edge would also have union of cut size at most two. Neither can occur for distinct maximal sides. Each side is connected, since otherwise its cut size would be at least four. This proves the assertion.

Replace each $U$ and its two joining edges by one **marked edge** between the two ports in $A$, possibly a loop. Call the result $K$. It is 4-regular and every nonempty proper cut has size at least four. A smaller cut would lift to a cut of the same size separating members of $A$ in $R$, by assigning each $U$ to the side of one of its two attachments.

In any coloring of $R$ as above the two edges leaving $U$ have the same color, by parity. Conversely every coloring of $K$ with two ports of each color extends to $R$. Take an Euler coloring of $R$ and use its restriction on each $U$ and its two boundary edges, swapping colors there if necessary to agree with the marked edge. Thus $K$ also has adjacent red ports everywhere in **every** such coloring.

We will use a second consequence for transferring an improvement back to $G$. Within the squares of $A$ keep their cycle edges and the unmarked matching edges. Allow each marked edge to be either restored or deleted. Suppose a selection induces a union of cycles on this local graph. Regard a restored marked edge as active if both its ends were selected. Every other marked edge can be deleted without changing the induced subgraph. For each $U$, choose an Euler coloring of $R$, swapped to make its two boundary edges red if active and blue otherwise. In the squares of $U$ select just the red ports. These are adjacent in pairs by equality on $R$. Their two boundary ports are selected exactly in the active case. Therefore the degrees on both sides are correct, even when both ends of an inactive marked edge in $A$ were selected. Each outside square contributes exactly two vertices, independently for each $U$. It follows that **no** such local selection can exceed $`2|A|`$ vertices.

## Which 4-regular parts can force adjacent red ports?

A one-vertex $K$ consists of two loops. Coloring one loop red shows that both loops must join adjacent ports. Such edges cannot be unmarked by simplicity of $G$. Deleting both marked edges and selecting the whole square gives four vertices, a contradiction.

Suppose $`|A|\ge2`$. There are no loops in $K$ since every edge cut separating one vertex from the rest has size at least four. At $`v\in A`$ prescribe one opposite pair of ports red and the other pair blue. In $`H=K-v`$, write $`r(w),b(w)`$ for the numbers of prescribed red and blue edges from $v$ to $w$. A feasible coloring is equivalent to an $f$-factor in $H$ for $`f(w)=2-r(w)`$. This is impossible by the adjacency condition.

Use [Tutte's factor criterion for multigraphs, Theorem 1.1 in this statement](https://dwest.web.illinois.edu/pubs/btutgen.pdf#page=2). Write functions on sets for their sums, $`e(S)`$ for the internal edge count and $`e(S,T)`$ for the edge count between disjoint sets. There are disjoint $`S,T\subseteq V(H)`$ with positive deficiency
```math
D=q+f(T)-f(S)-\sum_{w\in T}d_{H-S}(w).
```
Here $q$ counts components $W$ of $`H-S-T`$ with $`f(W)+e(W,T)`$ odd. Let $`\epsilon_W`$ be 1 for these components and 0 otherwise. The deficiency is even, since modulo two the degree sum is the number of edges from $T$ to the remaining components, and $`f(V(H))=2|V(H)|-2`$ is even. Using $`d_H(w)=4-r(w)-b(w)`$ gives
```math
\begin{aligned}
D &= q+r(S)+b(T)-2(|S|+|T|)+e(S,T)
  \\ &= 2-e(S)-e(T)-b(S)-r(T)
      -\frac12\sum_W\bigl(|\delta_K(W)|-2\epsilon_W\bigr).
\end{aligned}
```
For the second line sum degrees in $K$ over $`S\cup T`$ and use the four edges at $v$. Every component in the last sum has cut size at least four. Hence $`D\ge2`$ forces that sum to be empty, $S$ and $T$ to be independent and $`b(S)=r(T)=0`$.

So $`K-v`$ is bipartite with the two red neighbors in one part and the two blue neighbors in the other (counting multiplicity). It is connected, since different components would each need four edges to $v$. A path between differently colored neighbors gives an odd cycle through $v$. As this argument applies at every $v$, the graph $K$ contains an odd cycle and **every odd cycle is spanning**.

On such a spanning odd cycle an edge between nonconsecutive vertices would give a shorter odd cycle. Thus the only extra edges are parallel to cycle edges. Successive multiplicities sum to four, so odd length forces multiplicity two everywhere. At each vertex both edges to the same neighbor occupy opposite ports, by the red and blue neighbor condition.

## Finishing the classification

Upon restoring all marked edges, this is exactly the [ring of square blocks](RINGS.md) of odd length $`k=|A|`$. For $`k\ge5`$ it admits $`6\lfloor k/2\rfloor\gt 2k`$ selected vertices by pairing successive squares into six-cycles, a contradiction. Thus $K$ is a doubled triangle. At most one of its edges is marked, as the following local improvements show.

* If two marked edges share an interface, delete both and restore the others. The two squares of that interface together induce two disjoint 4-cycles.
* If two marked edges are on different interfaces, delete one at each and restore the others. Select the whole square where these interfaces meet. The other two squares give a six-cycle across their intact interface. In each of them take the two ports at the intact interface and the single port at the deleted edge. This avoids any edge to the full square and selects ten vertices altogether.

Both contradict the transfer bound of six. Consequently each class is a three-square block $B$ with at most one matching edge missing. If there is more than one class, each has exactly two edges to the other classes. Contracting the classes gives a connected 2-regular multigraph, possibly a pair of vertices with two parallel edges. This is precisely a cyclic assembly of copies of $B$ with one interface edge removed from each. All choices of the removed edge are equivalent by permuting the squares and the two ports at each side together with their matched ports.

Conversely the [joined examples proof](TIGHT-FAMILY.md) shows equality for every such assembly. Each block contributes at most six whether zero or two crossing edges are used, and six is attainable while avoiding both exposed ports. This proves both directions.

## Checks and scope

Run `python3 check_squares.py` in this directory. The [finite check](check_squares.py) generates connected matching patterns by numbering squares in order of discovery and rotating each new square so the first edge enters port zero. This retains a representative of every connected case through four squares, with repetitions allowed. For each it computes the optimum by enumerating the binary cycle space of the **original cubic graph** and checking induced degrees. Every induced union of cycles occurs in that space. It compares equality against a direct recognition of the joined family by its doubled interfaces. It also checks larger rings, joined examples and both multiple-attachment improvements.

The run on 12 December 2026 counted 1, 8, 101 and 1,712 connected patterns for one through four squares respectively. Only two patterns, both on three squares, attained equality. For nine squares with two attachments to a central block, the two examples had optima 20 and 22, against a half-order bound of 18.

The checker includes an obstruction to one proposed stronger approach. On the 10-cycle with matching $`\{49,57,02,68,31\}`$ (labels 0 through 9), no two induced unions of cycles together cover the vertices. Enumerating all vertex subsets gives optimum six for one union. This graph satisfies the conjecture.

This is a written partial proof. The unrestricted case remains open. The square-factor bound and the tight family are Lean-verified; see the [formalization scope](FORMALIZATION.md).
