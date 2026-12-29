# A minimum-diameter packing has a large unit-contact component

**Related work.** [Mingyu Jeong, Theorem 11](https://hexagonmath.org/pdf/2612.00324v1#page=26) gives connectivity of the entire contact graph when the number of minimizing classes is finite. The enclosing-radius bound below applies even at orders with infinitely many classes.

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [tracking issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). This covers arbitrary exact optimizers, not just rigid, lattice, or finite-order examples. It does not establish eventual nonuniqueness.

**Proposition.** Let A be a planar unit-separated set of at least two points attaining the least diameter D for its cardinality. Its unit-contact graph joins two vertices precisely when they are at distance one. Some connected component has enclosing radius at least D/2, diameter at least sqrt(3) D/2, and at least 1+sqrt(3) D/2 vertices (with the last bound interpreted integrally).

**Proof.** Suppose all components have enclosing radii strictly below D/2. Choose an enclosing center c_i and radius r_i for each component. No pair at distance D is internal to one component, since its enclosing diameter is less than D. Translate component i by minus t times c_i, with t positive and small. This preserves every within-component distance, and all cross-component distances are initially strictly greater than one. The separation constraints therefore persist by continuity and finiteness.

Let x, y in different components i, j realize distance D. Their difference is the sum of c_i−c_j and a vector of length at most r_i+r_j. Hence
```math
(x-y)\cdot(c_i-c_j)\ \ge\ D(D-r_i-r_j)\ >\ 0.
```
The derivative of the squared cross-distance at t=0 is minus twice this dot product, so each diametral pair becomes strictly shorter for all sufficiently small positive t. Other distances start below D and remain below D for small t. The translated set is feasible and has diameter strictly below D, a contradiction.

By Jung's planar enclosing-circle theorem, the minimum enclosing radius of a component is at most its diameter divided by sqrt(3). Apply this to the component with radius at least D/2. Two points realizing its diameter can be joined by a simple path of unit edges, of length at most the number of vertices minus one. The triangle inequality proves the claimed size bound.

In particular the component has order at least a constant times the square root of the total cardinality. To see that D is of that order from below, cover the points by disjoint-interior discs of radius one half. Their union has area n pi/4 and diameter at most D+1, so the planar isodiametric inequality gives D+1 at least sqrt(n).

## When a component can slide

Let S be a proper unit-contact component. If it has no diametral pair with the complement, translating S by any sufficiently small vector preserves both the unit-separation constraints and the diameter upper bound. If there are diametral cross pairs, the same conclusion holds whenever there is a translation direction v with a strictly negative dot product with every oriented difference x−y of such a pair, with x in S. The cross-unit distances are all slack, and every active upper constraint then decreases to first order. At least one original diametral pair must remain, or optimality would be violated. A nonzero such translation changes a cross-distance as a nonconstant function of the parameter. Because any congruence class has only finitely many distance values, a full interval of attainable cross-distances requires infinitely many distinct congruence classes at the exact optimum.

Thus if the optimum has finitely many isometry classes at its size, every proper unit-contact component is incident to diametral cross pairs with directions that cannot be placed in one open semicircle. This does not eliminate a single connected contact graph, nor a collection of mutually locked components. Further progress requires a geometric obstruction for these locked possibilities or another proof that the number of global minimizers grows.

## Scope and prior work

The target is Erdős's full eventual divergence of the number of optimal shapes, stated in [his 1994 paper, page 268, §3.2](https://mathematica-pannonica.ttk.pte.hu/articles/mp05-2/mp05-2-261-269.pdf#page=8). The [recent Jeong manuscript](https://github.com/rathmango/erdos-103/blob/151464d8b74e12284ff6d11a2a4de154be4bcd6c/paper/erdos103_paper.tex) proves a plateau bound and a triangular-lattice bridge and gives conditional noncongruent twins. Its tested local flexibility mechanisms provide context for the component motion; none of the arguments here certifies a new packing's optimality. No independent review or global resolution is claimed.
