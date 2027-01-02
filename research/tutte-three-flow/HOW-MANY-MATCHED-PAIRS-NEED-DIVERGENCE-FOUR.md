# How many matched pairs need ordinary divergence four

Let $G$ be a loopless quintic graph and fix a bisection $\sigma$ of its vertices. A flow realizes $\sigma$ if its unit currents, directed to have value one, give integer divergence $3\sigma_v$ at every vertex. Let $M$ be any physical perfect matching whose edges have opposite signs at their ends. The minimum number of pairs requiring ordinary divergences of magnitude four is the cost of a bipartite perfect matching described below. It allows the flow to vary while preserving $\sigma$.

There are simple five-edge-connected graphs with a specified full flow for which this cost is $n/26$ for **every** physical matching compatible with its signs. If a different full flow changes $t$ signs, its cost for any compatible matching is at least $n/26-5t/2$. The examples can have arbitrarily large girth and cyclic edge connectivity. Thus even after selecting the physical matching anew, passing to a strict lift can require changing a positive fraction of the signs of an existing full flow.

## The matching that records the large pairs

Color the vertices by $\sigma$. If any monochromatic component has more edges than vertices, the bisection is infeasible. Otherwise make a bipartite multigraph $B$ on all the monochromatic components that are trees. For every physical edge between two such components of opposite colors, keep an edge in $B$ with its physical identity. A bisection is feasible exactly when $B$ has a perfect matching. This is the quintic component-matching characterization. [Orienting the monochromatic components and matching their roots](MONOCHROMATIC-COMPONENT-MATCHING.md).

In detail, a positive vertex requires exactly one incoming edge and a negative vertex exactly one outgoing edge. A monochromatic component consumes one such incidence for each internal edge. Hence it is a pseudoforest. A unicyclic component uses them all. Each tree has exactly one incidence left over, at a freely selectable root. All bichromatic edges point from positive to negative except the ones serving these leftover incidences. These reversed edges are precisely a perfect matching $R$ of $B$. Conversely, root each tree at the endpoint of its selected edge, orient it away from its root on the positive side and toward the root on the negative side. Give the cycle in each unicyclic component either direction and orient the attached branches by the same rule. Orienting the bichromatic edges as specified gives a full flow.

At an edge of $M$ the ordinary divergence equals $3\sigma_v$ minus the signed matching incidence. Its absolute value is four precisely when that edge is reversed and two otherwise. Both ends have opposite ordinary divergences, so contracting $M$ gives an Euler orientation. Consequently the **exact set** of matching edges with ordinary divergence of magnitude four is $M\cap R$. In particular, writing $u$ for the number of unicyclic monochromatic components, the generating polynomial counting the oriented physical flows with these signs is
```math
        2^u\sum_{R\ \mathrm{perfect\ in}\ B}
                    \prod_{e\in M\cap R} z_e .
```
A minimum-cost perfect matching of $B$ with price one on the physical edges of $M$ and zero elsewhere therefore gives the optimum. A strict repair with the same bisection and an arbitrary new physical matching exists exactly when the full bichromatic graph and $B$ have perfect matchings that use disjoint physical edges. The two matching problems have different vertex sets.

## A positive fraction survives matching and sign changes

Take an integer $r\ge2$. On each side put $r$ disjoint four-leaf stars, with centers $c_a$ and leaves $\ell_{a,i}$ for $0\le i<4$. Also put an $8r$-cycle on vertices $u_{a,i,b}$ with $b=0,1$, in lexicographic order. The index $a$ is taken modulo $r$. Between the two sides join corresponding centers and corresponding cycle vertices. Join every leaf $\ell_{a,i}$ to the four opposite cycle vertices
```math
        u_{a,i,0},\quad u_{a,i,1},\quad u_{a-1,i,0},\quad u_{a-1,i,1}.
```
The resulting graph is simple, quintic, and has $n=26r$ vertices. The two sides give the specified signs. Their stars are the only monochromatic trees. The only edges of $B$ are the $r$ edges between corresponding centers, so each must be reversed. Each is also the only bichromatic edge at its centers, so every opposite-sign physical perfect matching contains it. Such a matching exists. Take the center pairs, match each leaf $\ell_{a,i}$ to the opposite $u_{a,i,0}$, and use the remaining diagonals on the cycle sites with $b=1$. This proves the exact cost $r$ and supplies the full flow.

Every nontrivial cut with at least two vertices on both sides has width at least six. After deletion of the edges on the two large cycles the remaining graph is connected: consecutive stars of one sign share an opposite outer neighbor through their leaves, and the two sides' stars are linked through the centers. Every remaining edge lies on a six-cycle going through a center link, corresponding leaves and a cycle-site diagonal. Thus splitting both large cycles costs at least four on those cycles and at least two in the remaining graph. If one cycle splits, take the shore avoiding the entire other cycle. At width at most five it contains at most three outer vertices, since each pays one diagonal in addition to the two cycle crossings. Write $s$ for the shore size and $k$ for its number of outer vertices. The other sites induce a forest of subgraphs of double stars. If any such site is present, the shore has at most
```math
       (s-k-1)+2k+(k-1)\le s+4
```
internal edges, counting the forest, outer-to-leaf edges and internal outer edges. For $s\ge5$ this gives width at least $3s-8\ge7$. For $2\le s\le4$, simplicity and degree five give width at least eight. The same small-order bound covers a shore of outer vertices alone. If neither outer cycle splits, separating them pays $8r$ diagonals, while a shore disjoint from both is a forest. Thus every minimum cut is a singleton cut.

Now consider any other bisection admitting a flow, together with any physical matching across its signs. Suppose $a$ signs on the stars and $b$ on the outer cycles changed. Discard a double star if it contains a changed site or if an incident outer site changed. At most $a+2b$ double stars are discarded because every outer site touches two leaves. In a retained double star each of the two stars is still an entire monochromatic tree. Its center edge is still forced into the physical matching. If that edge is absent from $R$, each of its two stars must acquire a distinct partner tree through an unchanged outer vertex. All alternative partners used anywhere are distinct. Such a partner cannot contain an intact outer cycle. Over the original cycles that do contain changed outer vertices, the unchanged outer vertices lie in at most $b$ nonempty consecutive runs. Each run belongs to one monochromatic component, so at most $b$ partner trees are available. At most $b/2$ retained pairs can therefore avoid a large divergence. The number of large pairs is at least
```math
       r-a-2b-b/2\ \ge\ r-\tfrac52(a+b).
```
In particular a strict flow on any reselected physical matching has sign distance at least $n/65$ from this bisection. The same estimate holds after reversing all its signs.

## Girth and cyclic cuts

Take finite covers of one fixed graph above, for example $r=2$, and pull back the bisection. A star lifts to disjoint copies of the star, and an outer cycle lifts to disjoint cycles. A center has the same unique opposite neighbor, each outer site still touches two leaves, and the chosen physical matching lifts. The exact center count and the run argument therefore give the same bounds in terms of the new order.

These covers can be chosen with girth tending to infinity and a common expansion constant $h>0$. In a random lift of the fixed connected quintic base, the new adjacency eigenvalues have absolute value at most $4+\epsilon$ with probability tending to one for any fixed positive $\epsilon$. The old largest eigenvalue below five remains bounded away from five. Applied to a centered shore indicator, this spectral gap bounds the cut width below by $h$ times the size of its smaller shore. For every fixed girth bound the probability of avoiding all shorter cycles has a positive limit by the joint Poisson law of short cycles. Thus both requirements hold simultaneously in arbitrarily large covers. [Bordenave, Corollary 24](https://arxiv.org/pdf/1502.04482#page=32). [Greenhill, Janson and Ruciński, Lemma 5.1](https://arxiv.org/pdf/0907.0958#page=18).

In a cyclic cut both shores contain at least the girth $g$ in vertices, giving width at least $hg$. A forest shore of $s$ vertices and $c$ components has width $3s+2c$. Once $hg>5$, the examples are five-edge-connected with only singleton five-cuts. They carry actual full flows throughout; the lower bound concerns how far sign choices must move to remove the large ordinary divergences.

[Physical cut and sign-change replay](verify_magnitude_four_matching_changes.py).
