# Parallel-slip layers require a doubled staircase of diameter connections

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. Extends the [two-group bracing test](parallel-interface-bracing.md) to multiple layers by using the geometry of diameters and balance of tangential sliding forces. It does not establish the required layer partition in general.

**Theorem.** Partition an exact optimizer into $`g\ge2`$ nonempty groups in a noncollinear packing, in strictly ordered, disjoint horizontal slabs. Assume every unit contact between groups is vertical. If optimizer multiplicity is finite, then there is a cut between two consecutive groups such that:
1. Every nonvertical diameter joining different groups goes from a group below the cut to a group above it.
2. Every pair of groups linked by a nonvertical diameter is linked by at least one with positive horizontal component and one with negative horizontal component (orient each from lower to higher group).
3. Order the lower groups from bottom to top and the upper groups from top to bottom. The linked group pairs form one monotone staircase in these two indices: start at $`(1,1)`$, end at the two maximal indices, and increase one index by one at each step. In particular there must be at least $`2g-2`$ nonvertical intergroup diameters.

The theorem concerns independent horizontal translations of the groups, and these conditions are necessary, not sufficient for overall rigidity.

## A geometric nesting lemma for diameters

In any planar point set of diameter $`D>0`$, let two diameter chords have positive vertical components when oriented upward. If their horizontal components have the same strict sign, their vertical projection intervals are nested (one contains the other).

Scale to $`D=1`$. For the two unit chord vectors $`u,v`$, write $`u=\cos\alpha\,e+\sin\alpha\,f`$, $`v=\cos\alpha\,e-\sin\alpha\,f`$ in orthogonal axes. If $`\alpha=0`$, the opposite-endpoint distances force the centers to agree, so assume $`\alpha>0`$. Write the chord center difference in these axes as $`(a,b)`$. The two opposite-endpoint distances involving $`(u+v)/2`$ are at most one, so
```math
 a^2+b^2+2\cos\alpha\,|a|\le\sin^2\alpha.
```
Consequently $`|b|\le\sin\alpha-\cot\alpha\,|a|`$, by the tangent upper bound on the square root of the right side after solving for $`b^2`$ (or by its concavity). The unit vertical vector $`n`$ is outside the open angular interval between $`u,v`$, and the angle of $`n`$ to $`e`$ is at least $`\alpha`$ and less than $`90^\circ`$. Thus $`|n\cdot e|\le\cot\alpha\,|n\cdot f|`$. The center difference in vertical projection is therefore at most $`\sin\alpha\,|n\cdot f|`$. This is exactly the difference of the projected half-lengths of the two chords, since $`(u-v)/2=\sin\alpha\,f`$. That proves interval nesting.

## Sliding, balance, and the separating cut

Assign each group an independent horizontal translation velocity $`t_i`$. Every unit contact is stationary on this subspace, and every intragroup diameter is stationary. A nonvertical intergroup diameter with horizontal component $`d_x`$, oriented from lower group $`i`$ to higher group $`j`$, gives the inequality $`d_x(t_i-t_j)\ge0`$. A positive-sign chord thus gives an arc $`i\to j`$ carrying the ordering $`t_i\ge t_j`$; a negative-sign chord gives $`j\to i`$.

The resulting directed multigraph must be strongly connected. Otherwise a nonconstant assignment of translation velocities consistent with the order on its strongly connected components is feasible. Such a velocity is not globally Euclidean: its vertical coordinate vanishes at all sites, so two different horizontal coordinates force any Euclidean angular velocity to be zero, leaving only a constant translation. A nontrivial motion gives infinite multiplicity by [first-order lifting](general-first-order-lift.md).

At any group there cannot be two incidences of the same sign with groups on opposite sides in vertical order. Their intervals would not nest: one reaches strictly lower than every point of the middle slab and the second reaches strictly higher, with both other ends in the middle slab. If a group has neighbors both above and below it, this forces both kinds of incidences at that group to be all incoming or all outgoing: after fixing the sign of an incidence below, all incidences above must have the opposite sign (hence the same arc orientation at that vertex), and then the reverse reasoning fixes the signs below. Strong connectivity forbids either a pure source or a pure sink. Therefore every group is either lower-type (all its neighbors are above), or upper-type (all are below), and every group is incident to both signs. An upper-type group cannot lie below a lower-type group, since taking one positive-sign chord at each would give disjoint rather than nested vertical intervals. This proves the separating cut.

## Monotone transport forces the same group pairs in both signs

Strong connectivity gives a strictly positive circulation on all arcs: each arc belongs to a directed cycle, so sum one cyclic unit flow for each arc. View its positive-sign flow and negative-sign flow as two nonnegative matrices, both indexed by the lower groups in increasing order and the upper groups in **decreasing** order. Flow conservation says the two matrices have the same row sums and the same column sums. Nesting says their supports have no inversion: two occupied cells $`(i,j)`$, $`(i',j')`$ cannot have $`i<i'`$ and $`j>j'`$, since the chord at the lower bottom group would also have the lower top group, contradicting nesting.

An inversion-free transport matrix is uniquely specified by its marginals. Let $`R_i,C_j`$ be the cumulative row and column sums, and $`F_{ij}`$ the total in the first $`i`$ rows and $`j`$ columns. If $`F_{ij}<\min(R_i,C_j)`$, there is positive mass in a first-$`i`$ row in a later column, and positive mass in a later row in a first-$`j`$ column. That is an inversion. Thus $`F_{ij}=\min(R_i,C_j)`$, which determines the entries by taking differences. The two sign matrices coincide and, since every arc was assigned positive flow, their supports coincide. This proves the doubled adjacency.

Finally list the occupied cells in increasing row, then increasing column. Both coordinates are nondecreasing, no row or column is omitted, and successive cells cannot strictly increase both coordinates: that would disconnect all earlier supports from all later supports as a graph of group pairs, contrary to strong connectivity. Hence each successive occupied cell increases exactly one coordinate, by one. Counting these steps gives $`g-1`$ occupied cells and the stated cable lower bound.

For example, a parallel-slip layer stack cannot be rigid merely because each adjacent interface passes a separate force test: a single global circulation forces the same ordered transport pattern on both signs. A tilted or nonparallel intergroup contact stops the independent-slide argument, and the current approximate patches need not provide exact global slabs. No resolution of #103 is claimed.
