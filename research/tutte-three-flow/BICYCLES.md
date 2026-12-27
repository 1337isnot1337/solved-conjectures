# Connected bisections with two cycles on each side

**Partial result toward Tutte's 3-flow conjecture**, <https://github.com/1337isnot1337/solved-conjectures/issues/375>. Call a connected graph on $k$ vertices with $k+1$ edges bicyclic. We count parallel edges separately, so two parallel edges can form a cycle.

**Theorem.** Let $G$ be a finite loopless 5-regular multigraph with a bisection $P,N$ such that both induced subgraphs are connected and bicyclic. If either induced subgraph has two distinct cycles sharing a vertex, then $G$ admits a nowhere-zero integer 3-flow.

Write $k$ for the size of one side. Both sides have $k+1$ internal edges and $3k-2$ crossing edges. In particular this given bisection cannot itself give divergence three at every vertex of $P$ and negative three at every vertex of $N$. We will change the bisection.

## Two elementary ways to finish

An orientation with outdegree one or four everywhere suffices. Indeed its divergences are multiples of three. If $D$ is the incidence matrix, with positive sign at the tail, the system

```math
Dz=D\mathbf1/3,\qquad 0\le z\le1
```

has the fractional solution $\mathbf1/3$ and thus an integral one by network flow integrality. Then $\mathbf1-3z$ is an integer circulation.

We will use two rules.

1. Suppose the vertices of $P$ have indegree one except for $p$ of indegree two, and the vertices of $N$ have outdegree one except for $q$ of outdegree two. If there are two edge-disjoint directed paths from $p$ to $q$, reverse them both. Then $p$ has outdegree one and $q$ has indegree one. All other degrees are unchanged.
2. Suppose a bisection gives two induced pseudoforests, so each component is a tree or has exactly one cycle. If the tree components of the two sides can be perfectly matched by crossing edges, direct the selected edges from the second side to the first and all remaining crossing edges in the other direction. Orient each tree of the first side away from the endpoint of its selected edge, and each tree of the second side toward that endpoint. On the first side direct each unique cycle cyclically and its attached trees outward, and reverse this rule on the second side. All first-side vertices have indegree one and all second-side vertices have outdegree one. This criterion also appears at <https://github.com/1337isnot1337/solved-conjectures/blob/c3e9c8070b9be793579330710839ef1eb1880465/research/tutte-three-flow/README.md>.

## Three classes of edges at a root

Orient all crossing edges from $P$ to $N$. On the first side use the internal orientations below as given. On the second side use their reversals. In describing the construction on a single side we temporarily regard crossing edges as pointing out of the side.

Suppose first that a side contains two distinct cycles meeting at a vertex. Repeatedly remove leaves. The remaining connected graph has minimum degree two, and its total degree excess over two is two. It has either one vertex of degree four or two vertices of degree three. In the first case it consists of two cycles meeting only at the degree-four vertex. In the second case follow the maximal paths with internal vertices of degree two. Either three paths join the two degree-three vertices, or a path joins two disjoint cycles. Only the last case lacks intersecting cycles.

Choose as root $p$ a vertex of degree greater than two in this remaining graph, in the intersecting case. Deleting $p$ from the original side leaves trees. For each such tree $T$, let $t$ count its edges to $p$. One tree has $t=3$ or two trees have $t=2$, and all others have $t=1$. Indeed $\sum_T(t-1)=2$ by the internal edge count.

Direct one edge into each tree from $p$, its internal edges away from that entry, and the remaining edges at the tree back to $p$. Only $p$ has internal indegree two. Every crossing edge can be reached from $p$ by following the directed path in its tree, or directly if the crossing edge is at $p$. Group these edges by the first step of the resulting route. There are three groups since $p$ has three outgoing edges. Routes to different groups are edge-disjoint.

A direct crossing forms a group of size one. The group from $T$ has size

```math
5|T|-2(|T|-1)-t=3|T|+2-t.
```

All three groups are nonempty. Their sizes modulo three, up to order, are $2,1,1$ in the case of a triple attachment and $0,0,1$ in the case of two double attachments.

If both sides contain intersecting cycles, do this on both sides, at roots $p,q$. Two crossing edges lie in different groups on both sides. Indeed, if every pair differed on at most one side, choosing two edges in different first-side groups would force both, and hence every edge, into one second-side group. The two routes give the paths of rule 1.

## The opposite side has two disjoint cycles

We may suppose that the intersecting cycles are on $P$. On $N$ there are two disjoint cycles joined by a path with at least one edge, with trees attached to this graph. Let $Q$ be the joining path, including its two endpoints on the cycles. Deleting all edges of $Q$ partitions $N$ into connected sets $U_q$, one for each $q$ on $Q$. At the endpoints they are unicyclic, and at the internal vertices they are trees.

For each choice of $q$, orient both cycles cyclically, the joining path toward $q$, and the attached trees outward before reversing all these internal directions as prescribed above. Before reversal the root $q$ has indegree two and every other vertex of $N$ has indegree one. The crossing edges at $U_q$ fall into three nonempty groups accessible from $q$ before reversal, with edge-disjoint routes for different groups. Indeed direct crossings and trees at $q$ give groups as before. At an endpoint the outgoing step along the cycle gives one group containing the crossings at the rest of that cycle and its attached trees. These vertices form a nonempty tree joined twice to $q$, and the group has three times the order of that tree.

Color the crossing edges according to their three groups at $p$, with colors $1,2,3$. If two colors appear at any $U_q$, there are two edges there differing both in color and in group at $q$, by the same pair argument. These give two directed paths from $p$ to $q$ in the actual orientation. We are done by rule 1.

Otherwise every $U_q$ sees just one color. The number of its crossing edges is $3|U_q|$ at an internal vertex of $Q$, and $3|U_q|-1$ at an endpoint, by subtracting the internal degrees and the incidences of the joining path. Consequently the three color totals are congruent, in some order, to $2,2,0$ or $1,0,0$ modulo three. The case $2,1,1$ at $p$ is impossible.

## Repartitioning the last case

Both endpoint sets have the same color, which we name $3$. On $P$ there are two trees $T_1,T_2$ doubly attached to $p$, of colors $1,2$ respectively. The third group cannot be a direct edge, since it includes the crossings of both endpoint sets. It comes from a tree $T_3$ attached once to $p$.

Let $N_i$ be the union of all $U_q$ of color $i$. All crossings go between $T_i$ and $N_i$ for some $i$. Counting them for $i=1,2$ gives $|N_i|=|T_i|$ since these $N_i$ include neither endpoint set. Exchange $T_1,T_2$ with $N_1,N_2$. This preserves balance.

On the new first side there is one tree on $p$ and $T_3$, and one tree for each maximal run of colors $1,2$ along $Q$ (a maximal consecutive interval avoiding color $3$). On the new second side there are the trees $T_1,T_2$, the two unicyclic end components of $N_3$, and the intervening trees of color $3$ between successive runs. There is at least one run, since both $T_1,T_2$ have crossing edges.

Match the tree containing $p$ to $T_1$. Choose a run containing color $2$ and match it to $T_2$ by an original crossing edge. Match every earlier run to the intervening tree immediately after it, and every later run to the intervening tree immediately before it, using edges of $Q$. This matches the tree components perfectly. Rule 2 finishes the proof.

## Scope

For a connected bisection of a 5-regular graph the two induced edge counts agree. With $k-1$ or $k$ edges on each side, rule 2 applies immediately if the graph is connected. The theorem handles $k+1$ when two cycles meet on at least one side. It leaves the case of two disjoint cycles joined by a path on each side. No existence theorem for such connected bisections in arbitrary 4-edge-connected graphs is assumed or proved.
