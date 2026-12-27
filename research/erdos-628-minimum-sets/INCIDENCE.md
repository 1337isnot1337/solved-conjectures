# Prescribed splits with few independent triples through a vertex

OpenAI Codex and Cinna Davis · 27 December 2026

This research note concerns Erdős problem 628, <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. The unrestricted conjecture at <https://github.com/1337isnot1337/solved-conjectures/issues/546> remains open.

**Theorem.** Let $`2\le s\le t`$ and let $`G`$ be a finite simple graph with $`\chi(G)=s+t-1`$. Suppose that each vertex belongs to at most two independent triples. If $`\omega(G)\lt s`$, then $`V(G)`$ can be partitioned into sets inducing graphs of chromatic numbers at least $`s`$ and $`t`$, respectively.

Consequently if $`4\le s\le t\le s+2`$, the same conclusion holds under the weaker clique bound $`\omega(G)\lt\chi(G)`$. Indeed, when an $`s`$-clique exists this follows from Lemma 2.1 and Theorem 1.10 in Longbrake and Tariq, <https://arxiv.org/pdf/2406.15164#page=4>.

The incidence hypothesis allows the triples to intersect. We use a coloring of the hypergraph of all independent triples to put at least $`2s-1`$ and $`2t-1`$ vertices on opposite sides with no triple on either side.

## Sizes of the two color classes

Let $`\mathcal H`$ be a finite simple hypergraph on $`n`$ vertices with edges of size three and maximum degree at most two. Write $`\tau`$ for the minimum size of a set meeting every edge.

**Lemma 1.** For each integer $`r`$ with $`\tau\le r\le n-\tau`$, there is a red and blue coloring with exactly $`r`$ red vertices in which every edge meets both colors.

**Proof.** First construct such a coloring with $`\tau`$ red vertices. Take a largest collection of disjoint pairs of intersecting edges, where disjoint means that no hyperedge occurs in two pairs. Let $`q`$ be the number of pairs and $`e`$ the number of hyperedges. Every transversal has at least $`e-q`$ vertices. To see this, assign each hyperedge to a point where it meets the transversal. Points receiving two assignments give disjoint pairs of intersecting edges. There are at most $`q`$ such points and none receives more than two assignments.

For each pair choose one common point and color it red. The remaining unpaired edges are pairwise disjoint. In each of them choose one point to color red, with the condition that no paired edge receives more than one of these further red points.

Here is the application of Hall's theorem that gives the choices. Each point of an unpaired edge has a destination, either the other edge through the point, which must be paired, or a private destination for a point of degree one. Use a different private destination for every such point. Each paired edge is the destination of at most two points, as it has already used one point in its pair. For $`j`$ unpaired edges their $`3j`$ distinct points therefore offer at least $`3j/2`$ distinct destinations. Distinct representatives exist. Choose a corresponding point in each unpaired edge.

Now $`e-q`$ points are red. Color every other point blue. Each paired edge has one or two red vertices, and every unpaired edge has one. This proves that $`\tau=e-q`$ and supplies the required initial coloring.

For interpolation, while blue vertices outnumber red ones, pair one red and one blue vertex within each hyperedge. Regard these pairs as edges of a multigraph on the $`n`$ vertices. It has maximum degree at most two, and each component is a path, an even cycle or an isolated vertex. Some component contains more blue than red vertices. It is an alternating path with blue ends, allowing an isolated blue vertex, and the excess is exactly one. Interchanging the two colors throughout this component increases the red count by one. Each original hyperedge retains a chosen pair of opposite colors. This reaches every size up to half the order, and reversing the two colors gives the rest. $`\square`$

**Lemma 2.** If $`\mathcal H`$ contains $`b`$ disjoint edges and $`n\ge3b+1`$, then $`\tau\le n-2b-1`$.

**Proof.** Let $`M_1,\ldots,M_b`$ be the disjoint edges and $`x`$ a vertex outside their union. Consider all other edges contained in
```math
 W=\{x\}\cup\bigcup_{i=1}^b M_i .
```
Any $`j`$ of those other edges use at most two incidences with $`x`$. Their other incidences use at least $`3j-2`$ distinct points of the $`M_i`$, since each such point is on at most one other edge. Hence they meet at least $`j`$ distinct $`M_i`$. By Hall's theorem we can assign to each other edge in $`W`$ a distinct $`M_i`$ meeting that edge. In each assigned $`M_i`$ choose a point in this intersection. Choose any one point from every unassigned $`M_i`$. These $`b`$ points together with all vertices outside $`W`$ meet every edge, giving the bound. $`\square`$

## Proof of the theorem

Suppose there is no split. Write $`b=t-1`$ and $`m`$ for the minimum order of an induced subgraph needing $`s`$ colors. We have $`m\ge s+1`$ by the absence of an $`s`$-clique.

By the absorption lemma at <https://github.com/1337isnot1337/solved-conjectures/blob/727ae84b3c615df501313b80a3ac633a08b46a2f/research/erdos-628-minimum-sets/DESCENT.md>, a minimum set $`A`$ can be chosen so that adding any exterior independent set of size one or two leaves its chromatic number equal to $`s`$. The complement $`G-A`$ requires exactly $`b`$ colors by subadditivity and failure of the split. Each class in such a coloring has at least three vertices. A smaller class could be absorbed into $`A`$, saving one color in $`G`$.

Thus the hypergraph of independent triples contains $`b`$ disjoint edges and
```math
 n=|V(G)|\ge m+3b\ge s+3t-2\ge (2s-1)+(2t-1).
```
Lemma 2 gives $`\tau\le n-(2t-1)`$. Choose
```math
 r=\max\{2s-1,\tau\}.
```
Then $`r\le n-(2t-1)`$ and $`r\le n-\tau`$. The latter uses both $`2s-1\le2t-1\le n-\tau`$ and $`2\tau\le n`$, which follows from the initial coloring in Lemma 1.

Apply Lemma 1. The red side has at least $`2s-1`$ vertices and the blue side has at least $`2t-1`$. Each side has independence number at most two in $`G`$, so they need at least $`s`$ and $`t`$ colors, respectively. This is the forbidden split. $`\square`$

## Scope

The proof also works at the stated incidence bound whenever $`n\ge 2s+2t-2`$ and a set of at most $`n-2t+1`$ vertices meets every independent triple. This last condition can be checked without assuming the absence of an $`s`$-clique.

The independence-two case is due to Balogh, Kostochka, Prince and Stiebitz, <https://doi.org/10.1016/j.disc.2008.11.016>. The claw-free result at <https://github.com/1337isnot1337/solved-conjectures/blob/22e8e8ad5f4983c021c93b12064fa26b7173b377/results/erdos-628-antiprismatic/CLAW-REVIEW.md> has a different hypothesis. No restriction on claws is used here. The hypergraph arguments are included to specify the exact size conditions. No priority claim is made for them.
