# Strong target pebbling via disjoint paths

The [Lean verification](VERIFICATION.md) proves the same thresholds using a matching argument. It includes [an explicit check of the legal moves and least thresholds](PebblingSemantics.lean).

An extension for [issue 311](https://github.com/1337isnot1337/solved-conjectures/issues/311). The [Strong Target Conjecture, Conjecture 10](https://arxiv.org/pdf/2504.10460#page=6) asks whether every nonzero demand $D$ of mass $t$ and support size $s$ satisfies $\pi(G,D)\le\pi_t(G)-s+1$. Here $\pi_t(G)$ is the maximum single-vertex threshold for $t$ pebbles. A move spends two pebbles at one vertex to place one at a neighbour.

The [existing proof](README.md) deals with complete multipartite graphs. We keep its lower bounds, reservation of demand and direct deliveries. [Alcón, Gutierrez and Hurlbert, Theorem 3](https://arxiv.org/pdf/1903.00554#page=2) already give the single-target formula for graphs with a universal vertex. Their minimum-cut obstruction and disjoint paths motivate the argument here. The extension treats simultaneous demands with the full support discount, and allows a different common neighbour for each delivery.

## Statement

Let $G$ be a finite simple connected noncomplete graph on $n$ vertices with vertex connectivity $\kappa$. Write $a=n-\kappa$. Assume the following common-neighbour condition.

> For every vertex $u$ and every two vertices $v,w$ outside its closed neighbourhood, the three vertices have a common neighbour. Allow $v=w$.

Then for every $t\ge1$,

```math
\pi_t(G)=\max(n+2t-2,4t+a-2),\qquad
\pi(G,D)\le\pi_t(G)-s+1.
```

The condition holds on any join of two nonempty graphs, since any non-neighbours of $u$ must be on its side of the join. Examples include all connected complete multipartite graphs with a part of size at least two and all noncomplete graphs with a universal vertex. It also holds if the complement has maximum degree $c\ge1$ and $n\ge3c$. For three distinct vertices as in the condition, the union of their closed complement neighbourhoods has size at most $3(c+1)-4=3c-1$, counting the repeated occurrences of $u,v,w$. For two distinct vertices it has size at most $2c$. A vertex outside this union works. In particular the complements of cycles of length at least six satisfy the conclusion, have no universal vertex and are outside the complete multipartite class.

## Proof

Take a minimum vertex cut $S$ and split its complement into nonempty sides $P,Q$ with no edge between them. Fix $r\in Q$. For a configuration $C$ define

```math
\Phi(C)=
\sum_{v\in P}\lfloor C(v)/2\rfloor+
\sum_{v\in S} C(v)+
2\sum_{v\in Q\setminus\{r\}}\lfloor C(v)/2\rfloor+2C(r).
```

Every move is nonincreasing. A pair in $P$ buys at most one unit of potential in $S$, and a pair in $S$ buys at most two units in $Q$. The reverse moves and moves within one part satisfy the same monotonicity. Put $4t-1$ pebbles at a single vertex in $P$ and one at every other vertex outside $S$ except $r$. This has mass $4t+a-3$ and potential $2t-1$, ruling out delivery of $t$ pebbles at $r$. For the other bound put $2t-1$ at one nonroot vertex and one at each other nonroot vertex. The mass is $n+2t-3$, and root mass plus the sum of nonroot pair counts never increases, starting at $t-1$.

Start with mass $M\ge\max(n+2t-s-1,4t+a-s-1)$. Reserve as much demand as possible in place. Write $e$ for the initial total deficit and $J$ for its support. Make direct moves using surplus pairs to adjacent deficient vertices until none is possible. Suppose $k>0$ units of deficit remain on a set $B$. Each initially nondeficient target already had a reserved pebble, and each member of $J\setminus B$ needed at least one direct delivery. Hence

```math
t-e\ge s-|J|,\qquad |J|-|B|\le e-k.
```

Let $p_i$ be the count of disjoint pairs of surplus pebbles at $i$, $p=\sum_i p_i$, $`A=\{i:p_i>0\}`$, and $O$ the vertices with an odd surplus. Put $q=|O|$. Each vertex in $J$ has no surplus. No edge joins $A$ to $B$. We used $e-k$ moves, so

```math
M=t+e+2p+q-2k.
```

Since $q\le n-|J|$, if $p<k$ then $M\le n+2t-s-2$, impossible. If $p\ge2k$, two pairs suffice for each deficit using the common-neighbour condition. For any two sources send one output each to a common neighbour of both sources and the destination, then relay a pebble to the destination.

It remains to treat $1\le h=2k-p\le k$. We need $h$ deliveries spending just one pair each. The second lower bound on $M$ gives

```math
q\ge 2h+a-1+2(t-k)-|J|\ge 2h+a-1-|B|.
```

### Routing the one-pair deliveries

Make a network with a source copy of each $i\in A$ of capacity $p_i$, a destination copy of each $b\in B$ of capacity its remaining deficit, and an internal copy of each $v\in O$ of capacity one. A vertex can have both a source copy and an internal copy. Join a supersource to the source copies and the destination copies to a supersink. Between copies, follow the edges of $G$ from sources to internal vertices, in both directions between internal vertices, and from internal vertices to destinations. Use capacity $h$ for the graph arcs and the supersource and supersink connections, with split nodes for the stated vertex capacities.

Suppose a cut costs less than $h$. It can only cut vertex capacities. Let $X,Y,Z$ be respectively the sets whose source, destination and internal capacities it cuts. Both $A\setminus X$ and $B\setminus Y$ are nonempty since the total source and destination capacities are at least $h$. The union

```math
(A\setminus X)\cup(O\setminus Z)\cup(B\setminus Y)
```

has size at least $q+|B|-|Z|-|Y|\ge a+h>a$ because $O$ and $B$ are disjoint. Fewer than $\kappa$ vertices were omitted, so the union induces a connected graph. A shortest path between the remaining source and destination sets in this graph contains no other surviving source or destination in its interior, since such a vertex would shorten the path. Thus every interior vertex has a surviving internal copy. There is at least one interior vertex because no direct delivery remains. The corresponding network path avoids the cut, a contradiction.

Integral max-flow therefore supplies $h$ paths. Use simple paths, deleting loops if necessary. Their internal copies are disjoint. A designated pair starts a path and each internal singleton combines with the incoming pebble to forward a pebble. Using a singleton at a vertex leaves all its designated pairs available. Thus these routes deliver $h$ units using $h$ pairs. There remain $p-h=2(k-h)$ pairs, enough by the common-neighbour condition. This proves the claimed demand bound and gives the exact formula by taking $s=1$.

For a complete graph on at least two vertices all deliveries can be direct. If any deficit is left, $p=0$ and the first mass bound alone gives the contradiction. Thus $\pi_t=n+2t-2$ and the strong inequality also holds there. For one vertex both thresholds equal $t$.

## Verification and scope

Run `python3 -I -B check_routing.py`. The [checker](check_routing.py) generates all graph isomorphism types of orders three through six, tests the common-neighbour condition and computes vertex connectivity by exhaustive deletion, then determines target reachability independently by recursion on legal moves. It checks all demands of total mass one through three and all starting configurations at the stated thresholds, as well as failure just below each single-target threshold. This covers 62 graphs and 23,368,431 configuration and demand pairs at the upper thresholds. Of these graphs, 44 are outside the complete multipartite class, 15 have no universal vertex, and five have vertex connectivity below minimum degree. The [six-vertex example](VERIFICATION.md#a-six-vertex-example) illustrates the difference between the two demands. The [standalone Lean proof](StrongTarget.lean) and [replay instructions](VERIFICATION.md#reproduction) cover arbitrary order and mass under the stated condition. Independent mathematical review is pending. The unrestricted conjecture remains outside this result.
