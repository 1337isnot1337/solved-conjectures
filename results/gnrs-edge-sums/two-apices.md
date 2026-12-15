# What changes with two apices

Here is an exact remaining problem for edge sums. This reduction uses the [prescribed-distance technique](height.md) and [bounded-adhesion transport](transport.md). Lee and Poore already characterize edge sums via constrained embeddings, as discussed in the [source notes](audit.md). The point here is the reduction from **all fixed genera and all fixed numbers of apices** to a single planar orientation question.

**Theorem.** The following assertions are equivalent. A uniform constant in each assertion is independent of the size of the graph.

1. For planar graphs with unit edges and integer heights increasing by exactly one along each directed edge, there is a nonnegative measure of upward closed sets charging every edge exactly one in total and separating every pair by at least a uniform positive fraction of its undirected distance. One can restrict to connected simple graphs of maximum degree three.
2. Every finite connected weighted planar graph admits the cut representation below for every 1-Lipschitz height.
3. Edge sums of arbitrary graphs that become planar upon deletion of at most two vertices have uniformly bounded $`L_1`$ distortion.
4. For each fixed $`g,a`$, edge sums of arbitrary graphs that become graphs of orientable genus at most $`g`$ per component upon deletion of at most $`a`$ vertices have bounded distortion depending only on $`g,a`$.

The edge sums allow single-vertex joins and deletions of joining edges as in the [first theorem](README.md). There is no assumption on the degrees or the lengths incident to an apex. We do **not** prove these assertions in general.

## Heights and cuts

Use a finite measure on subsets with membership sets $`A_x`$ for the vertices. For a prescribed 1-Lipschitz height $`h`$ require, simultaneously,

```math
\mu(A_x)-\mu(A_y)=h(x)-h(y),\qquad
c d(x,y)\le\mu(A_x\triangle A_y)\le d(x,y)
```

for a uniform $`c>0`$. Call this property H. Only mass differences are specified. On any unit edge directed up one level, this forces nesting modulo null sets, with exactly one unit gained. Conversely, exact edge charges by upward closed sets force the required differences by telescoping along paths and imply the upper bound by the triangle inequality.

In fact the proof of [prescribed distances](height.md) preserves the mass differences for each of its individual heights. For a bounded scalar random function $`F`$, sweep the sets $`\{F>t\}`$ on a common finite interval containing all values. Their masses differ by $`\mathbb E F(x)-\mathbb E F(y)`$. Both the centered construction and the two sweeps with opposite perturbations have expectation $`h`$. This observation applies before averaging different prescribed heights.

### Reduction to simple subcubic unit graphs

To pass from arbitrary planar lengths to (1), take a large integer $`N`$ and round $`Nh(v)`$ down to integer levels. Replace an edge of length $`l`$ by a path of the smallest integral length at least $`Nl`$ that is at least the absolute level difference and has its parity. This length lies between $`Nl`$ and $`Nl+3`$. Assign successive changes of one with appropriate signs. Before joining these paths, split each high-degree vertex into a path of ports in the given cyclic order, one per incident edge, all at its rounded level, with a two-edge up-down path between consecutive ports. This fits in the vertex disk. For large $`N`$ all old edge paths have length at least three, hence even parallel edges cause no problem. Remove any original loops first.

Select one representative port per original vertex. Projecting the port paths to points gives the lower distance bound after rescaling by $`1/N`$. Lifting one fixed shortest path per pair gives convergence of these distances since the number of ports is fixed. The levels divided by $`N`$ converge to $`h`$. Restrict the measures to these representatives and divide weights by $`N`$. Discard constant cuts. Every nonconstant oriented cut has bounded weight since it separates some pair. Compactness of a finite box gives a limiting measure for (2). The converse follows by nesting.

## From planar heights to edge sums

We spell out the locality needed to pass from (2) to (4). In a fixed excluded-minor class consider a nonempty set $`Z`$ covered by a bounded number of shortest paths (singletons allowed). First suppose the small cells of Section 2 of [the height proof](height.md) have property H for the prescribed height, with sets of mass at most $`4R`$ on a cell of scale $`R`$. Use the binary laws and centered sweeps there. For the remaining pairs use the same large-distance tests with height $`h`$. Near a covering path $`P`$ use the tests with $`u=d(\cdot,P)`$ and also $`u=d(\cdot,p_0)`$, where $`p_0`$ is an endpoint of $`P`$. The latter is exact along $`P`$ regardless of the prescribed height. If both points are within $`l/5`$ of $`P`$ at distance $`l`$ from each other, the latter difference is at least $`l/5`$. Thus H holds on the whole graph. All tests have the required mean differences.

For genus at most $`g`$, take the shortest-path cut graph used previously or use (2) directly in genus zero. On one cell take the induced subgraph on the closed ball of radius $`2R`$ about a cell vertex. It misses the cut graph and is planar. The cell distances are unchanged since shortest paths between cell points stay in this ball. The given height remains 1-Lipschitz. Apply (2) on this ball. One detail is essential here. A plain cut representation with small pair distances need not have small union mass. To dispense with the individual mass bound in the binary experiment, split the sets at one reference point.

Fix a cell vertex $`o`$. For any sets from H, run two independent hit experiments as in Section 1 of the height proof, one on $`A_x\setminus A_o`$ and the other on $`A_o\setminus A_x`$, complementing the bit in the second experiment. Choose between the two laws with equal probability. Each tested set has mass at most $`R`$. The sum of the two symmetric differences is the original symmetric difference. The sum of the two masses capable of a reverse change for $`h(x)\le h(y)`$ is

```math
\mu((A_x\setminus A_y)\setminus A_o)+\mu((A_x\setminus A_y)\cap A_o)
=\mu(A_x\setminus A_y).
```

Consequently the same three bit estimates hold, with the lower constant halved. This removes the individual mass hypothesis altogether.

Next, for $`a`$ exceptional vertices take them as $`Z`$, using singleton covering paths. Each cell and its radius-$`2R`$ ball now lie inside a bounded-genus component. Apply the preceding conclusion and the same split experiment. The padding hypothesis follows by deleting at most $`a`$ branch sets from a clique model and applying Euler's inequality, as in the edge-sum proof. Hence all these pieces satisfy H. Choosing the height to be distance from one prescribed endpoint gives an exact pair. Reweighting does not change the graph class, so the [gluing result](gluing.md) proves (4). Clearly (4) implies (3).

## Forcing an arbitrary height with two apices

Assume (3), so every instance admits a nonexpanding embedding with a uniform lower constant $`c>0`$. Fix a planar graph and translate the prescribed height so $`0\lt h(x)\lt L`$ everywhere. Choose the translation and $`L`$ so every $`h(x)`$ and $`L-h(x)`$ exceeds the original diameter. Add vertices $`s,t`$, edge $`st`$ of length $`L`$, and edges $`sx,xt`$ of lengths $`h(x),L-h(x)`$. The extended height has values zero and $`L`$ at the new vertices. Hence these added edges are shortest, and original distances do not decrease. Use shortest distances as edge lengths throughout.

There must be a cut metric on this augmented graph between $`c d`$ and $`d`$ attaining $`L`$ on $`st`$. Otherwise the maximum ratio on $`st`$ subject to the bounds is some $`q<1`$ by compactness of the nonconstant cut weights. At every edge of a copy attach a fresh copy by identifying its distinguished edge with that edge, scaling lengths to match. Keep the shared edge. Repeat below each new copy to any finite depth. This is an allowed tree of edge sums. Each copy stays isometric since detours through adjoining copies cannot shorten a joining edge.

Take the embedding from (3), rescaled to be nonexpanding with lower constant $`c`$. The distinguished edges of bottom copies have ratio at most $`q`$. Thus all edges of a parent have ratio at most $`q`$, giving this same upper bound on every parent pair. Dividing its metric by $`q`$ preserves the lower bound, so its distinguished edge had ratio at most $`q^2`$. Induction gives an arbitrarily small ratio at the top, contradicting $`c`$. Here $`q\ge c>0`$. The argument uses the fixed augmented graph, so no uniform estimate for $`1-q`$ is needed.

Orient the attaining cuts away from $`s`$. Since every $`s,x,t`$ path of two edges has length $`L`$, both edges must attain their lengths. Therefore $`\mu(A_x)=h(x)`$ and restriction to the planar graph gives H. This proves (2).

## A plane-dual formulation

Equivalently, take the plane dual of a graph in (1) and orient each dual edge from the left to the right face of its upward primal edge. This is Eulerian by telescoping heights around each face walk. Bridges give loops. The problem is to fractionally decompose the dual arcs into directed simple cycles, allowing loops and digons, so that the total weight of cycles separating two primal vertices is at least a constant times their primal distance.

Indeed an upward closed cut gives a balanced set of dual arcs by telescoping its indicator. Decompose this set into directed simple cycles. Two separated vertices lie on opposite sides of at least one such cycle by parity of crossings on a primal path. Conversely each directed simple cycle gives a cut, oriented towards the side entered by the upward primal edges, and all its crossing edges enter that side. Arc loads one are exactly the desired edge equations.

One can start with a connected Eulerian plane multigraph and recover the integral primal height by integrating unit increments with the corresponding orientation. The sum around each primal face is zero by balance, and face boundaries generate the cycle space. This gives the same problem without a degree restriction, allowing parallel primal edges, already handled by subdivision.

## Known input and an explicit boundary

When at most a fixed number of source vertices occur in (1), join a new root to the sources, assigning positive lengths equal to their levels after a common positive shift. Every vertex can be reached along an increasing path from some source. The shifted height is therefore radial. The new graph has bounded genus since each extra edge can be routed through its own handle. To keep the original metric unchanged take the common shift larger than the diameter plus the absolute minimum height. The bounded-genus radial result gives (1) in this case. Reversing heights handles boundedly many sinks.

A separate obstruction affects larger cliques. In a graph with three terminals mutually at distance two and two distinct centers at distance one from each terminal, exact preservation of all three terminal distances by a nonexpanding cut metric forces the centers to coincide in that metric. Both centers must lie between every terminal pair. On each positive-weight cut a center must take the majority bit of the three terminals, since two equal bits force that bit along their shortest path. This explains why prescribing an entire triangle exactly cannot simply replace prescribing a single edge.
