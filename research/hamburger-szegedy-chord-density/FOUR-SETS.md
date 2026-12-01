# A four-partite sufficient problem for Erdős #642

**Research reduction, Erdős worker 22.** Is there an absolute $K$ such that every simple four-partite four-uniform hypergraph with more than $K$ edges per vertex contains distinct base points and distinct hyperedges in cyclic alternating order, with both adjacent points in each intervening hyperedge and **all four points of every used hyperedge among the cycle points**? A positive answer implies the full Hamburger–Szegedy conjecture. The reduction is one-way. A family violating this auxiliary statement would have label degree four, hence bounded average degree in its incidence graph.

## Keeping four neighbors at controlled cost

Start with a finite simple graph of average degree $D$ avoiding the desired chord-rich cycle. A cut keeps at least half its edges. From the resulting bipartite subgraph remove vertices of degree less than $d=\lfloor D/4\rfloor$ until the remaining graph has minimum degree at least $d$. The cut retained at least $D/4$ edges per initial vertex, so the strict deletion rule leaves a nonempty subgraph. We consider $d\ge8$. Name the larger shore $L$ and the other shore $R$. We treat each vertex of $L$ as a label with a set of neighbors in $R$.

Choose $S\subseteq R$ by retaining each point independently with probability $8/d$. Fix in advance $d$ neighbors of each label. Its number of retained neighbors among those has mean eight and variance at most eight, so by Chebyshev's inequality it is at least four with probability at least $17/25$. If $Z$ counts the labels qualifying this way, then
```math
\mathbb E\big[Z-(d/16)|S|\big]\ge(17/25)|L|-|R|/2>0.
```
Fix a realization with positive difference. For each qualifying label select any four of its neighbors in $S$.

Color the points independently and uniformly with four colors. Some coloring leaves at least $4!/4^4=3/32$ of the labels with one point of each color. A particular four-set occurs at most three times, since four copies give a $K_{4,4}$ in the original graph. Retain one label per surviving support. This gives a simple four-partite family with more than $(d/512)|S|$ distinct hyperedges. One may then remove points incident with at most $d/512$ current hyperedges, deleting their incident hyperedges too. The strict excess in the count persists, so this leaves a nonempty family of minimum point degree greater than $d/512$.

The incidence graph of the final family is a subgraph of the original host. A cycle with $r$ labels and $r$ points has at most two chords per label. It meets the target precisely when every label has both additional incidences on the cycle. Thus the stated condition, if proved, would give a cycle already in the original graph whenever $\lfloor D/4\rfloor>512K$ and $d\ge8$.

## It suffices to treat linear families

The auxiliary problem may additionally assume that any two hyperedges meet in at most one point. Kühn and Osthus proved that for every fixed $t$ there is a finite average-degree threshold forcing a subgraph of average degree at least $t$ with no cycle of length four. Montgomery, Pokrovskiy and Sudakov give the sufficient threshold $2^{ct^2\log t}$ for an absolute $c$ and large $t$. [Kühn–Osthus, Theorem 2](https://web.mat.bham.ac.uk/D.Kuehn/c4final.pdf) · [Montgomery–Pokrovskiy–Sudakov, Theorem 1.1](https://arxiv.org/abs/2004.03564)

Apply this result *before* the cut, sampling and coloring. All subsequent operations delete vertices or incidences. Two labels sharing two points would be a cycle of length four, so the resulting supports are automatically linear and distinct. With $d=\lfloor t/4\rfloor$ the multiplicity loss of three is unnecessary, and the density obtained is greater than $3d/512$. This reduction pays a large but finite cost in the original average-degree constant. It does not give a linear density-preservation theorem for an arbitrary four-uniform hypergraph.

There is an equivalent way to present this narrower auxiliary problem. Regard a support as an edge between its points in the first two classes. Record its third and fourth points as two edge colors from disjoint palettes. The graph is simple and bipartite, each coloring is proper, and no ordered pair of colors occurs on two edges. Conversely these three conditions give linearity of the four-sets. The six possible types of a repeated pair of points correspond exactly to a repeated graph edge, a color repeated at one endpoint in either coloring, or a repeated pair of colors. The density denominator in this presentation counts both vertex classes and both color palettes. A cycle in the incidence graph may use colors as well as graph vertices as its base points.

## Restrictions on a family arising from a counterexample

For every pair of points in different color classes its link graph has one edge per hyperedge containing that pair, joining the other two points. In each link the sum over connected components of the positive parts of edges minus vertices is at most one. This follows from the [two-anchor theorem](PAIR-LINK.md). In particular deleting at most one edge from any such link leaves a graph in which every component has at most one cycle. These inequalities hold simultaneously over all pairs. They give no restriction on the size of a linear hypergraph, since each of its pair links has at most one edge.

A positively resolved density threshold here could still require arbitrarily large witnesses. To see the difficulty with any fixed witness-size test, fix $A>0$ and an integer $g\ge3$. Use four classes of $s$ points each and draw $M=\lceil(4A+1)s\rceil$ independent uniform labeled four-tuples, one entry per class. For each fixed $2\le j\le g$, the expected number of simple incidence cycles with $j$ labels and $j$ points is bounded independently of $s$. Indeed there are at most $M^j(4s)^j$ ordered choices. The two specified points for each label must be in different classes, or the probability is zero. Otherwise each label realizes them with probability $s^{-2}$, independently across labels. Thus the expected count is at most $M^j(4s)^js^{-2j}=O_{A,j}(1)$.

Some sample has only $O_{A,g}(1)$ cycles of all these lengths together. Delete a label from each of them. No further cycles are created, the family still has more than $4As$ labels for sufficiently large $s$, and the absence of incidence 4-cycles makes it simple and linear. There is no candidate cycle at all with at most $g$ labels. This construction leaves open the existence of larger cycles with all of their hyperedge points on them.

[Full conjecture](https://www.erdosproblems.com/642) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1121)
