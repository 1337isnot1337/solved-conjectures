# Three middle layers can exceed half density

A tempting sufficient route to Erdős #86 is to show that every square-free subgraph on three consecutive central vertex layers retains at most one half of the edges in that band, up to a vanishing error. This statement fails by a fixed amount. There is also a corresponding obstruction to one local matching argument for arbitrary endpoint labels.

**Proposition.** For every positive integer $m$, the subgraph of $Q_{8m}$ induced by vertex layers $4m-1$, $4m$, and $4m+1$ has a square-free spanning subgraph of edge density at least $1/2+2/(81e)$ relative to that band.

The host here has only two edge layers. Its density is measured using those layers. Balogh–Hu–Lidický–Liu also study three middle layers, but their Section 6 concerns vertex families avoiding a Boolean poset, a different extremal quantity. [Balogh et al., Section 6](https://arxiv.org/abs/1201.0209)

## A family with missing exchange rectangles

Put $k=4m$, and view the middle layer as the Johnson graph on the $k$-subsets of $[2k]$. Its distance is $d(X,Z)=\lvert X\setminus Z\rvert$. Independently choose each $k$-set as a center with probability $1/B_{m+1}$, where
```math
N_s=\binom{k}{s}^2,\qquad B_t=\sum_{s=0}^t N_s
```
are the sphere and ball sizes in this distance. Let $A$ be the union of the balls of radius $m$ around the chosen centers.

Call $X$ good if its ball of radius $m+1$ contains exactly one chosen center $Z$, and $d(X,Z)=m$. Such a vertex is in $A$. Its sets
```math
I_X=X\cap Z,\qquad J_X=[2k]\setminus (X\cup Z)
```
both have size $k-m=3m$. If $i\in I_X$ and $j\in J_X$, the exchange $X-i+j$ has distance $m+1$ from $Z$. It is outside $A$. Indeed, any other center covering $X-i+j$ would be at distance at most $m+1$ from $X$, contradicting uniqueness.

For a fixed $X$, the probability of being good is exactly
```math
\frac{N_m}{B_{m+1}}\left(1-\frac1{B_{m+1}}\right)^{B_{m+1}-1}.
```
For $1\le s\le m$ we have $N_{s-1}/N_s\le1/9$, and $N_{m+1}/N_m\le9$. Hence $B_m\le(9/8)N_m$ and $B_{m+1}\le(81/8)N_m$. Also $(1-1/B)^{B-1}\ge e^{-1}$ for $B\gt1$, by $\log(1+u)\le u$ at $u=1/(B-1)$. Thus the expected fraction of good vertices is at least $8/(81e)$. Fix a center choice attaining at least that fraction.

## Retaining the edges

Every edge of the band meets exactly one middle vertex $X$. At a good vertex keep the downward edges removing members of $I_X$ and the upward edges adding members of $J_X$. At any other vertex keep all downward edges and no upward edges.

A full square in this band would have two middle vertices, each admitting its two-step path from the square's bottom to its top. Both middle vertices would have to be good, since each uses an upward edge. If the path through one good vertex $X$ is retained, its other middle vertex is $X-i+j$ for $i\in I_X$ and $j\in J_X$. This latter vertex lies outside $A$ and cannot be good. The graph is therefore square-free.

Each middle vertex has $2k$ possible edges in the band. A good vertex retains $6m$ of them, and another vertex retains $4m$. The density is one half plus one quarter of the fraction of good vertices, giving the claimed constant.

## Consequences for the proof routes

For the binary label given by membership in $A$, a fixed positive fraction of middle vertices have a large missing rectangle in their bipartite graph of same-label exchanges. The matching number of that exchange graph at any good vertex is at most $2m$, because the complement of $I_X\cup J_X$ is a vertex cover of size $2m$. In particular, an asymptotically perfect same-label exchange matching cannot be assumed for most vertices of an arbitrary fixed finite labeling.

In the retained subgraph, the selected upward edges at a good middle vertex come in pairs. Adding all cube edges in the next higher edge layer would complete squares through those pairs. Extending the construction to an ambient density excess would require controlling precisely these inter-layer conflicts. The band result by itself does not resolve the whole-cube conjecture.

## The next edge layer costs more than this construction gains

The obstruction at the next layer can be counted. Start with the alternating baseline that retains both the edge layer from rank $k-1$ to $k$ and the one from rank $k+1$ to $k+2$. Replace the first two edge layers by the construction above. Write $g$ for the number of good middle vertices. The gain in those two layers is exactly $2mg$.

Consider any completion obtained by deleting edges from the baseline in the edge layer from rank $k+1$ to $k+2$. At a good vertex $X$, a pair of distinct directions $i,j\in J_X$ gives a square with top $Y=X+i+j$. The two lower edges are retained. At least one of the two edges into $Y$ in directions $i,j$ must therefore be deleted. There are $g\binom{3m}{2}$ such constraints.

At a fixed top $Y$, if two pairs share a direction, their bottom vertices are either the same or differ by a single Johnson exchange. In the latter case they cannot have different centers. A center at distance $m$ from one would be at distance at most $m+1$ from the other, contradicting its good-vertex condition. Consequently all pairs at $Y$ involving one fixed direction have the same center $Z$. Whenever a pair comes from $Z$, both directions are in $Y\setminus Z$, which has size $m+2$. Any one deleted edge into $Y$ thus meets at most $m+1$ constraints.

It follows that at least
```math
g\frac{\binom{3m}{2}}{m+1}
```
edges must be deleted from the outer layer. For $m\ge2$ this exceeds the gain $2mg$ whenever $g\gt0$. The same uniqueness condition that keeps the middle-layer gain square-free prevents different centers from sharing a repair edge in the next layer. A construction exploiting overlapping centers would have to control the middle squares and the outer repairs at the same time.
