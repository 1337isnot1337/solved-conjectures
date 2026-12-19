# Checkpoint 11: a common-leaf induction target for arbitrary shapes

Consider the more constrained *packing condition* in
which one host vertex x is a leaf of every nontrivial prescribed
tree, with no restriction on the tree shapes. For each i≥2 pick an
actual leaf of T_i and delete it, marking the old neighbor on
T_i−leaf as its attachment vertex. For i=2 the remaining tree is
a singleton with the mark on it.

There is a common-leaf packing if and only if there is some
choice of deletions for which the resulting rooted trees of
orders 1,...,n−1 pack the edges of K_(n−1) with distinct image
labels for their marked roots. In the forward direction, delete
x from a packing: its edges are disjoint and exhausted, so every
mark is distinct and the old colors fill the old complete graph.
In the reverse direction add one x-root spoke per rooted copy.
The marks use every old vertex once. This gives the required
trees and fills the full edge set exactly.

For a fixed unrooted old packing and fixed choices of reduced
tree shapes, the root-image sets consist of all vertices at
which adding back the removed leaf produces the prescribed
shape. The test is ordinary distinct representatives, including a
free singleton using the only label left. Different pruning
choices must be searched unless root sets already account for
them. Failure for one fixed lower packing says nothing about
another packing or the original conjecture.

The executable enumerates every lower packing up to global
relabelling (fix a representative embedding of the largest lower
tree) and attempts distinct labels for all attachments. Tree
isomorphism representatives are generated inductively by adding
a leaf at each position and using canonical signatures. For each
order n=3,...,7 it covers every entire family of tree shapes;
by order 7 there are 396 such families. This is a sanity check of
the strengthening, not a new finite-order frontier. The useful
remaining question is whether the exact representatives
constraint invalidates the induction or can be guaranteed by
choosing a suitable lower packing for arbitrary mixed shapes.

A simple trap: requiring one acyclic tournament orientation of
the whole host, with each tree oriented away from a distinct
marked root, is too strong. In the transitive order the last
vertex has no outgoing edges, so it belongs to every nontrivial
tree as a leaf, and is the root of the singleton. Deleting it
and iterating forces nested vertex sets. Equivalently, the first
vertex has indegree zero, so it can occur only in the one tree
whose root it is. Therefore its entire (n−1)-edge star must be
that color, forcing the largest prescribed tree to be a star;
the same argument on the residual clique forces all stars.
Distinct roots alone do not force acyclicity, and are always
available in any ordinary packing by Hall's condition on the
different tree orders. No acyclicity assumption is used in
the common-leaf equivalence above.

## Free embedding matters, even for paths

For odd m≥5 the shared-endpoint Walecki path packing of K_m
cannot serve as a fixed lower embedding in this reduction for
the all-path family on K_(m+1). To extend a nontrivial old path
by a leaf to a longer path, its attachment label must be an
endpoint, and all m−1 old nontrivial paths have their endpoints
in the same pair. Hall fails for any three of them.

Nevertheless the all-path family does have a packing with a
common leaf for every n. For odd n use the same Walecki splitting,
whose paths already share an endpoint. For even n split K_(n+1)
by that construction, then delete one common endpoint from all
paths. Each path loses exactly one edge, so the remaining paths
on 1,...,n vertices decompose K_n and retain the other endpoint.
The all-star family also admits a common leaf: use stars centered
at j with leaves 1,...,j−1 for j=2,...,n.

## A stronger rooted formulation also passes the first screen

Demand distinct locations for preassigned rooted *types* in the
lower trees, rather than searching multiple prunings and allowing
the desired upper shape to select its root types. This would imply
the common-leaf formulation, which in turn would imply the
original conjecture. The unrestricted exact packings at m=2,...,6
cover all rooted shape families in this screen (1, 2, 8, 72, and
1,440). This is an experiment, not a proof that this stronger
formulation holds at arbitrary order. The fixed Walecki failure
already rules out a proof by arbitrary old placements.
