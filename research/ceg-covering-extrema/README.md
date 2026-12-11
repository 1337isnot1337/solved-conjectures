# Chung–Erdős–Graham covering products

Research on [#1255](https://github.com/1337isnot1337/solved-conjectures/issues/1255) and [#1258](https://github.com/1337isnot1337/solved-conjectures/issues/1258). These are working proofs awaiting independent review. The full maximum and equality problem is open in this note.

## Question and scope

For each order n and uniformity r, which hypergraphs without isolated vertices minimize and maximize the product of the minimum vertex cover size τ and the minimum edge cover size ρ? We take n ≥ r ≥ 3. Repeated edges do not affect either parameter. A vertex cover meets every edge. An edge cover has union the entire vertex set.

The [1979 paper, pp. 600–601](https://users.renyi.hu/~p_erdos/1979-16.pdf) treats the graph case separately, proves general bounds and asks for the exact extremizers. See also [Chung's problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CoveringNumbers.html) and [survey, problem 102](https://fanchung.ucsd.edu/wp/ep.pdf). The paper gives the asymptotically sharp upper bound rn²/(4(r−1)). The aim here is an exact finite theorem. See [source and priority checks](sources.md).

## The minimum

The minimum equals the ceiling of (n−1)/(r−1). The minimizers are exactly the families with a common vertex in which that many edges already cover all vertices.

Indeed, with a common vertex one edge accounts for that vertex and each edge covers at most r−1 others. Cover the other n−1 vertices by groups of size r−1, padding the last group from earlier ones if necessary, and append the common vertex. Conversely let b be the ceiling of n/r. If τ ≥ 2 the product is at least 2b. This is strictly larger than the proposed minimum since

```math
n-1 \le br-1 \le (2b-1)(r-1).
```

## A one-unit interval for the maximum at prescribed τ

Write k = τ. The largest independent set has size n−k, where independent means containing no whole edge. Put

```math
k=(q-1)r+d+1,\qquad 0\le d\le r-1,\qquad
h=n-k-r+1,\qquad n=qr+d+h .
```

Thus q is the ceiling of k/r, and h ≥ 0. When h = 0 every r-set is an edge and ρ is the ceiling of n/r. For h ≥ 1 the maximum possible ρ is between q+h and q+h+1 inclusive, with the lower value exact for d = 0.

For the lower example take a complete r-graph on k+r−1 vertices. Choose a fixed (r−1)-set inside it. Attach h more vertices separately to that set, one new edge per vertex. A transversal of the complete part needs k points, and one can choose it meeting the fixed set. All h attached edges are forced in an edge cover. They leave k points, covered optimally with q more edges from the complete part. This is the construction from the 1979 paper with the core size varied.

For the bound, greedily choose q disjoint edges. Before the last choice the unused set still has r+d+h points, more than the independence number r+h−1. If d = 0, cover the remaining h points individually. Otherwise adjoin any r−d of the used points to the d+h unused ones. The resulting r+h points contain an edge, which covers at least d unused points. Cover the rest individually. We call the upper value ρ = q+h+1 the exceptional case.

## Excluding the exceptional case when q = 1 and h ≥ 2

Assume d ≥ 1 and equality at the upper value. Write blocks for complements of edges. They have size d+h, and every d-set is contained in a block since τ = d+1. The least number of blocks with empty intersection is h+2. In particular any j blocks have intersection of size at least h+2−j, since each remaining point can be excluded by a further block.

Take any block and any d-set outside it. A block containing that d-set meets the first in exactly h points. Write H for this intersection. Every block contains all but at most one point of H by the three-block bound. For each a in H, form the nonempty family of sets P outside H for which

```math
(H\setminus \{a\})\cup P
```

is a block missing a. Call this family the class of a. Its members have size d+1. Two members of the same class intersect in at least one point, and members of different classes in at least two.

**Forcing a common point.** Fix P in the class of a. Take any d-set X outside both H and P. This is possible since r−1 ≥ d. A block containing X cannot contain H, for then it would meet the block of P in only h−1 points. Nor can it miss another point of H, since its outside part could meet P in at most one point. Hence its outside part is in the class of a and meets P in a singleton, say y.

By the three-block bound every member of every other class contains y. Indeed the intersection of the two blocks just found contains only h−2 points of H after intersection with a block of another class. Each class has such a singleton pair, and there are at least two classes. Applying the argument to a second class, its singleton must be y because all its members contain y. Thus y belongs to every member of every class.

**Colouring disjoint sets.** Put I equal to H together with y. Every block contains at least h of these h+1 points. Let U be the remaining r+d−1 points. Every d-set X of U belongs to at least one block, necessarily

```math
(I\setminus \{a\})\cup X
```

for some a in I. Give X all such colours a. Every colour occurs because no vertex is isolated. Disjoint d-sets must have the same unique colour by the two-block bound. Each has a disjoint partner because the size of U is at least 2d.

If U has at least 2d+1 points, two d-sets differing by one replacement have a common disjoint partner. All d-sets then have the same colour, a contradiction.

If U has exactly 2d points, complementary d-sets have the same colour. Choose two d-sets differing by one replacement and of different colours, which exist because one can go from any d-set to any other by successive replacements. The first and the complement of the second meet in a singleton. From a third colour choose a d-set missing that point, using complementation if needed. Complete this choice to one d-set of every colour. Their h+1 blocks have empty intersection both inside I and outside it. This contradicts ρ = h+2 and proves the exclusion.

## Reduction after a partial matching

In an exceptional example with q ≥ 2, delete the vertices of any q−1 disjoint edges. Among the remaining r+d+h vertices, at least h−1 are isolated in the induced hypergraph.

Indeed, the induced transversal number is at least d+1. If it exceeded this, the induced independence number would be at most r+h−2. Choose one remaining edge and then another covering at least d+1 new vertices by the same augmentation argument, adding r−d−1 old points to the unused set. This would give an edge cover of size at most q+h in the original graph. Thus the induced transversal number equals d+1. If there are i isolates, removing them leaves a system on r+d+h−i vertices. Its edge cover number is at least h−i+2, since the deleted matching and at most i other original edges suffice to cover everything else. The preceding exclusion forces h−i ≤ 1.

This argument treats isolates created by deletion separately. It does not imply that the original graph has isolated vertices.
