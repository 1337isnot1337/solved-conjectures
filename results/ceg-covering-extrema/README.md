# Chung–Erdős–Graham’s covering product problem

**The minimum is ⌈(n−1)/(r−1)⌉. The maximum is given by an [explicit formula](#maximum-product-and-extremizers) with an equality test that includes ties.** Both answers hold for every uniformity r ≥ 3 and every order n ≥ r.

For large orders the maximizing systems have a particularly simple form. Each has a core and a fixed set of r−1 core points. Each outside point belongs to exactly one edge, obtained by adjoining it to the fixed set. Every core r-set missing a member of the fixed set is forced. All remaining core edges are optional. The [classification and count](structure.md) apply for n−r+1 ≥ max(74, 2r²). For example, there are exactly 59 isomorphism classes of maximizing triple systems on 80 points.

[Lean verifies the extrema and both equality tests](../../lean/Conjectures/CoverProductMain.lean). The additional classification and count in the preceding paragraph remain written. See the [verification record](../../docs/verification/shared-lean-20261218.md#coverproductmain) and [finite checks](verify.py). There has been no independent mathematical review or external refereeing. See the [source and self-review record](sources.md).

## Question and scope

For each order n and uniformity r, which hypergraphs without isolated vertices minimize and maximize the product of the minimum vertex cover size τ and the minimum edge cover size ρ? We take n ≥ r ≥ 3. Repeated edges do not affect either parameter. A vertex cover meets every edge. An edge cover has union the entire vertex set.

The [1979 paper, pp. 600–601](https://users.renyi.hu/~p_erdos/1979-16.pdf) treats the graph case separately, proves general bounds and asks for the exact extremizers. See also [Chung's problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CoveringNumbers.html) and [survey, problem 102](https://fanchung.ucsd.edu/wp/ep.pdf). The paper gives the asymptotically sharp upper bound rn²/(4(r−1)). See [source and priority checks](sources.md).

## The minimum

The minimum equals the ceiling of (n−1)/(r−1). The minimizers are exactly the families with a common vertex in which that many edges already cover all vertices.

Indeed, with a common vertex one edge accounts for that vertex and each edge covers at most r−1 others. Cover the other n−1 vertices by groups of size r−1, padding the last group from earlier ones if necessary, and append the common vertex. Conversely let b be the ceiling of n/r. If τ ≥ 2 the product is at least 2b. This is strictly larger than the proposed minimum since

```math
n-1 \le br-1 \le (2b-1)(r-1).
```

## Maximum product and extremizers

For each possible transversal number k from 1 to n−r+1 put q = ⌈k/r⌉, d = k−(q−1)r−1 and h = n−k−r+1. Compute b(k) by the following rules.

- If h = 0, use b(k) = ⌈n/r⌉.
- If h = 1 and either d = r−1 or (q,n,k) is one of (1,7,3), (1,11,5), (1,13,6), (1,15,7), use b(k) = q+2.
- In every other case use b(k) = q+h.

**The maximum of τρ is the largest k b(k) in this list.** All listed products are attainable. The complete system gives the first case and the [complete core construction](#the-complete-core-construction) gives the last. The exceptional examples in the middle case are supplied by [parity](boundary.md#the-divisibility-obstruction-giving-examples) and [intersecting blocks](finite.md). The [matching induction](all-matchings.md) proves the upper bound when h ≥ 2. When h = 1 the [parameter comparison](boundary.md) and [small cases](finite.md) exclude every further exception that could equal or exceed the best ordinary product. The formula makes no claim about the greatest ρ at fixed k when even the one-unit upper bound is strictly below the maximum product.

For example at order 15 and uniformity 8, the seven-set construction on 15 points gives τρ = 7 × 3 = 21, beating the ordinary maximum 20. At order 16 and uniformity 9 the corresponding construction is impossible by the [colour count](finite.md#the-colour-count). The maximum is 20, attained at both (τ,ρ) = (4,5) and (5,4).

Here is a uniform structural test for all ties, using only containment and disjointness. Retain each pair (k,b) with b = b(k) attaining the largest product. A system without isolates is extremal if and only if it passes the following two tests for one retained pair.

- Every set of n−k+1 points contains an edge.
- Form the family of all sets of size at least two contained in an edge. It must contain no disjoint collection with sum of (size minus one) equal to n−b+1. Equivalently, for every partition of n−b+1 into parts between 1 and r−1, forbid the matching whose sizes are those parts increased by one.

Indeed the first test says τ ≥ k. A forbidden matching in the second test can be enlarged part by part to original edges, covering any unused points individually, for a total of at most b−1 edges. Conversely an edge cover of size at most b−1 partitions the points by assigning each to a covering edge. Discard empty parts and singletons. The sum of (size minus one) is at least n−b+1, so shrinking parts and dropping singletons yields the forbidden matching. Passing both tests forces the maximum product, and an extremizer must occur at a retained pair by the upper bounds including ties.

## The complete core construction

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
