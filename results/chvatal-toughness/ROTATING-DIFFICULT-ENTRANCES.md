# Chvátal’s toughness conjecture: rotating a difficult entrance

**Status:** endpoint-rotation obstruction for one arbitrary-degree entrance
under the asymmetric separator allocation hypotheses. No unrestricted
resolution, independent review, or priority claim.

Use a clique separator S and oriented minimum path covers of the
components H_i of G−S. There are p_i paths in H_i. Exits miss at
most d_i actual boundary vertices, let b_i=p_i+d_i+1, and assume
δ_t(H_i)≥b_i as in [the asymmetric allocation](DEFECT-TOLERANT-INTERFACES.md).
Every entrance but one may be assumed to have internal degree ≤t−1;
we now analyze the single exceptional entrance without a degree bound.
Keep all exit vertices and all other entrance vertices fixed.

## The moving-entrance rotation and its neighborhood

In the exceptional component H, a cover is oriented so that every
path runs from its entrance to a fixed exit. The moving entrance is x.
For a neighbor z of x which is **internal** to a current path, do one
of two operations:
* if z is on x's path, break the edge from z to its predecessor y,
  and add xz, reversing the prefix. The new entrance is y;
* if z is on another path, break the edge from z to its successor y,
  and add xz. The other path's prefix now runs through x to x's old
  exit; its suffix starts at the new moving entrance y.

These operations preserve the minimum cover count, fix all exits
and other entrances, and still give one entrance and one exit per
path. A singleton path is allowed: its vertex carries both labels,
but pivots are never singletons. Let R be all movable entrances
reachable from the original one, Z the fixed endpoint vertices in H,
and F0 the original path forest. Then
```math
N_H(R)\setminus Z\ \subseteq\ N_{F_0}(R),\qquad
|N_{F_0}(R)|\le2|R|,
```
where neighborhoods here are external. Indeed pick z outside R∪Z
neighboring an attainable x and use a corresponding rotated cover.
If an original forest edge at z was ever removed, at the first
such removal either z itself became an entrance (impossible) or
its partner became an entrance in R. Otherwise both original
incident edges are still present (z is always internal); the next
rotation at z uses one of them and makes its other endpoint
attainable. This is the Pósa neighborhood argument for the
specified one-sided linear-forest rotation. Also every vertex of R
is nonadjacent to every other fixed entrance in H: in its realizing
cover they are ends of distinct paths, so adjacency would merge
a minimum cover.

## A genuine Hall obstruction after rotations

First match all generic slots and all nonexceptional entrances
using the earlier allocation; its Hall proof also works after the
one exceptional demand is omitted. Now give the exceptional
left slot the union list N_S(R), leaving every other list unchanged.
An augmenting path from that unmatched slot would choose some
first separator neighbor of one attainable entrance. Realize the
corresponding rotations, then use the augmenting path; all lists
on the other slots stayed the same and the exit bound is unchanged.
Thus this wins unless there is a genuine alternating Hall obstruction.

In the obstructed case let L be the reachable left slots
(including the unmatched exceptional) and Y their neighbor set.
Every Y vertex is matched, hence |Y|=|L|−1. There is a vertex
of S−Y: total space |S| is at least total demand, and the
matching misses the exceptional. Let J be components with any
generic slot in L. Then B_j⊆Y for j∈J. If H lies in J,
delete Y, the δ-maximizing cuts in J, and the internal
neighbors of chosen entrances outside J. The latter entrances
are independent and inexpensive to isolate. A vertex of S−Y
gives an extra surviving component, so toughness gives
|Y|≥sum_{j∈J}δ_j plus the count of selected entrances outside J
plus t. But the left count is at most sum_{j∈J}b_j plus that
same count, contradicting |Y|=|L|−1. Hence H is not in J.

Otherwise let X consist of the selected ordinary entrances
outside J, and take a maximum independent I_R⊆R. Delete Y,
the separate maximizing cuts in J, the internal neighbors
of X, R−I_R, and N_H(R). This leaves every vertex of X and
I_R isolated: X is independent and is anticomplete to R within
H as above, and there are no intercomponent outside edges.
In particular no vertex of X is incident to the extra deletions
for the rotation set. The cost for the rotation terms is at
most 3|R|−α(H[R])+|N_H(R)∩Z|. With the extra component in
S−Y, toughness therefore yields
```math
|Y|\ge \sum_{j\in J}\delta_j+|X|
+(t+1)\alpha(H[R])+t-3|R|-|N_H(R)\cap Z|.
```
Since |Y|=|L|−1≤sum_{j∈J}b_j+|X| and δ_j≥b_j, failure implies
```math
(t+1)\alpha(H[R])+t\le3|R|+|N_H(R)\cap Z|.
```
A strict reverse inequality certifies an actual assignment
and Hamilton lift while retaining all the exit bounds. The
remaining obstacle is that a large rotation set can be dense
and have small independence; its volume alone does not give
the required tough cut. No endpoint-neighborhood property
is assumed for the exceptional entrance.

Primary rotation context: [Pósa (1976)](https://doi.org/10.1016/0012-365X(76)90068-6)
and [Draganić et al., rotations of linear forests, §3](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/hamiltonicity-of-expanders-optimal-bounds-and-applications/EEC052A6F6EA9C20F583B6C249B1C7CE).
The specific point here is which end to cut on a different
path to keep its labelled exit invariant, and using a union
list from all legal rotations in the Hall test.

## Iterating over a few exceptional entrances

The same argument can handle e exceptional entrances sequentially.
First match the generic and ordinary demands. When extending to
another exceptional entrance, keep the previously handled
exceptional matches fixed and forbid their e_0≤e−1 separator
vertices in the new augmenting-path test. They remain fixed
entrance vertices in the cover. The still-unhandled exceptional
entrances also keep their vertex labels, but demand no slot until
their turn. Add the e_0 reserved separator vertices to the
separating cut in the preceding proof; at least one separator
vertex still survives because the number of current matched
and reserved slots is smaller than the total available space.
The case H∈J is impossible as long as t>e_0. Otherwise failure
requires
```math
(t+1)\alpha(H[R])+t-e_0\le3|R|+|N_H(R)\cap Z|.
```
The rotations, augment and final lift preserve all earlier fixed
exceptional assignments.

For example, suppose each component containing an exceptional
entrance is b-degenerate, t+1≥3(b+1), and
2p_i+e≤t+1 in these components. Here degeneracy guarantees
α(H[R])≥|R|/(b+1) by greedy coloring. Since the number of
protected endpoint vertices is at most 2p_i−1 and
t−e_0≥t−e+1>2p_i−1, the displayed failure inequality is
impossible at every stage. In contrast to a maximum-degree
assumption, the exceptional entrance may have arbitrarily
large internal degree in a bounded-degeneracy component.
The ordinary entrance, exit and shore-defect assumptions
are still required.
