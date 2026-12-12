# Saving copies by grouping visits

In [the fixed-order construction](schedule.md) a visit gives a vertex two copies enclosing exactly one copy of each neighbor. The visits are still disjoint here. Several of them can start at the same count for their respective vertices. We give a sufficient condition and a way of arranging the remaining visits around such a group.

Fix a semi-transitive orientation of a graph with $`n`$ vertices. Use $`u\prec v`$ for strict reachability and $`\delta(u,v)`$ for the minimum number of backward steps from $`u`$ to $`v`$ in the graph. The distance is infinite if they are disconnected. Omit any set $`A`$ of sources and assume the remaining set $`B`$ has size $`m\ge1`$. All reachability and distances are taken in the whole graph.

Divide a linear extension of $`B`$ into nonempty consecutive intervals. In each interval $`I`$ choose a nonempty group $`W_I\subseteq I`$ subject to the following rules, writing $`W=W_I`$.

1. The directed graph on $`W`$ with arcs $`x\to y`$ for distinct vertices with $`\delta(x,y)\le1`$ is acyclic.
2. On $`I\setminus W`$ join two vertices if they are incomparable. No connected component of this graph lies entirely in the set

```math
 \{z:\text{ there are }x,y\in W\text{ with }x\prec z\prec y\}.
```

A singleton group always works.

**Theorem.** Put $`s=\sum_I(|W_I|-1)`$. Then

```math
 R(G)\le m+1-s .
```

In particular the [half-order bound](README.md) holds when $`s\ge m+1-\lfloor n/2\rfloor`$.

For example, when $`|A|=\lceil n/2\rceil`$, just one saving suffices. Take the whole of $`B`$ as an interval. Either of the following conditions suffices.

- Two incomparable vertices have distance at least two in one direction.
- Two comparable nonadjacent vertices belong to the same component or consecutive components of the incomparability graph of $`B`$, in the component order below.

In the first case there is no vertex strictly between the two. In the second case a component of the remaining graph entirely between the two would have no incomparability edges to either removed vertex. It would therefore be a whole intervening component of the original graph. Rule 1 follows in this case from the distance property for nonedges in [the previous note](schedule.md).

## Ordering the vertices around a group

Call a step from $`z`$ to $`v`$ allowable if $`v\not\prec z`$. An incomparability component can be ordered cyclically using only allowable steps. Start with one vertex. While some vertex of the component is missing, choose a missing one $`x`$ incomparable with an included vertex $`u`$, using connectedness. Traverse the current cycle from just after $`u`$ up to and including $`u`$. Insert $`x`$ before the first vertex to which it has an allowable step. Such a vertex exists because of $`u`$. Its predecessor can step to $`x`$, either because that predecessor is $`u`$, or because the step from $`x`$ to the predecessor was not allowable.

Distinct components are totally ordered, with every vertex of the earlier one below every vertex of the later one. Indeed an outside vertex comparable to both ends of an incomparability edge must lie on the same side of both. Propagate along paths in each component.

Now take the components on $`I\setminus W`$. Put a component before $`W`$ if it contains a vertex not strictly above any member of $`W`$. These components form an initial segment of the component order. Rotate each of their cyclic orders to end at such a vertex. In every remaining component all vertices are strictly above some member of $`W`$, so by rule 2 some vertex is not strictly below any member of $`W`$. Put those components after $`W`$ and rotate each to start at such a vertex. Preserve the component order on either side.

Order $`W`$ itself topologically by rule 1. For any earlier $`x`$ and later $`y`$ in this group we have $`\delta(y,x)\ge2`$. Thus every step within the rearranged interval is allowable. More strongly, the visit immediately before $`W`$, if present in the interval, can step to **every** member of $`W`$. Likewise every member can step to the first subsequent visit if present.

## Counting levels

Keep the intervals in their original order. Give the visits successive levels starting at zero, using one common level for each $`W_I`$ and a separate level for each other visit. There are $`m-s`$ levels. We check that these are upper bounds in the recurrence of [the scheduling theorem](schedule.md).

- At equal levels, the distance from any later vertex to an earlier one is at least two.
- At consecutive levels, it is at least one. This follows from the ordering just constructed inside each interval. Across two intervals the original linear extension precludes any backward reachability.
- When the levels differ by at least two, nonnegativity of distance suffices.

Consequently the maximum level in the recurrence is at most $`m-s-1`$. Adding two for the visit itself gives the theorem.

## Checks

Run `python3 check_groups.py` with assertions enabled. [The script](check_groups.py) uses the generation and direct word checks in [check_schedule.py](check_schedule.py) and the orientation test in [check_tours.py](check_tours.py). It omits all sources and tries every interval and group in the numerical linear extension, maximizing the total saving by dynamic programming. It then constructs the word and checks the bound and every two-letter projection. The orientation inputs are exhaustive over forward arc subsets through five vertices and sampled through nine, skipping edgeless graphs and orientations that fail semi-transitivity.

```text
n   words   s >= 1   s >= 2   crossed the half-order threshold
2       1        0        0           0
3       7        0        0           0
4      60        6        0           3
5     837      208        0          25
6     895      362       10         122
7     724      412       62         133
8     583      449      123         185
9     493      405      178         143
```

The last column counts $`m+1-s\le\lfloor n/2\rfloor\lt m+1`$. This comparison concerns the bound with the stated omitted sources. Other methods could already prove the result for some of these inputs.

The function `example` also tests a family with $`r`$ intervals, each consisting of a directed three-vertex path and a vertex incomparable with all three. Connect both maximal vertices of each interval to both minimal vertices of the next, and an initial source to the first two minimal vertices. All arcs are covers, so the orientation is semi-transitive. The two endpoints of each three-vertex path form a group. This saves $`r`$ copies relative to the bound $`4r+1`$ with just the initial source omitted.

These checks illustrate a partial theorem. There is no independent review or formal verification.
