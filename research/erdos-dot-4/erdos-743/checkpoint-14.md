# Checkpoint 14: color-component relabeling and a frozen packing

Status: preliminary #743 research; neither a proof nor a counterexample to
the Tree Packing Conjecture. This note concerns improving an already
existing decomposition without changing any prescribed tree shape.

## Exact criterion for a two-label batch

Let c(uv) be the color containing uv in a tree packing of K_n. Fix labels
x and y. Build an auxiliary graph on colors with one edge
c(xz)--c(yz) for every z other than x,y; discard loops. Choose some colors
and interchange host labels x,y in each chosen tree. The new trees
decompose K_n if and only if the chosen set is a union of components of
the auxiliary graph. Indeed, the only possibly changed edge pair for
each z is {xz,yz}. If the colors differ, selecting precisely one of them
creates a collision and a hole; selecting both or neither is valid. If
they agree, the whole pair is invariant. The edge xy and every edge
disjoint from {x,y} are invariant, and each chosen tree is replaced by
an isomorphic copy. This also shows that any isolated color in the
auxiliary graph is unchanged by the transposition.

Write a_x(O), a_y(O) for the numbers of trees in component O missing
x or y respectively. One move can reduce the deficiency of x to exactly
sum_O min(a_x(O),a_y(O)), by independent choices in each component.
The deficiency at every other vertex except y stays fixed, and the sum
of the deficiencies at x and y is unchanged. Thus a direct common-leaf
repair at x is possible exactly when every component has at least one
side present in all its colors.

## A frozen example at every order n >= 5

At K_5, take the following edge sets by order:

    5: 01 02 13 24
    4: 03 04 14
    3: 23 34
    2: 12

These are paths of the requisite orders, partitioning all edges. Every
vertex is missing a color; deficiencies are (2,1,1,1,1).
For each label pair, the nonloop color links form just one nontrivial
component, as is visible in the table:

    01: 52 45    02: 52 43 45    03: 53 43
    04: 54 43    12: 53 45       13: 54 23 43
    14: 54 25 53 23: 54 25 53    24: 54 24
    34: 54 35

Consequently any permitted two-label batch is either trivial or
equivalent to a global transposition. Repetition cannot create a common
leaf, since this property is invariant under global relabeling.

For an infinite extension, add a spanning star centered at the next
host label. Swapping old labels compares two edges of the same new
color at the added center, so the auxiliary graph on old colors is
unchanged. For a swap involving the added center, each other affected
color links to the star color, so there is again at most one nontrivial
component. The spanning star contains every label, leaving old
deficiencies unchanged; its center is absent from all smaller colors.
Repeat. This refutes the two-label reconfiguration strategy in
isolation, not a strategy that also uses other shape-preserving moves.

## Reproducible small checks

The companion checker enumerates each packing modulo global relabeling
through order 6 and computes exact connected components for two-label
batches. It independently enumerates the one-step outcomes obtained by
applying possibly different permutations of a fixed set of at most k
host labels to each color. For these more general moves, it generates
all distinct local images of each tree and takes a tuple iff the images
are edge-disjoint. The fixed set is shared across colors; up to k is
implemented by padding the support with fixed labels.

At K_5, the explicit frozen witness has no one-step common-leaf repair
on up to three labels, but has a repair on four. The K_6 plateau witness
from checkpoint 12 also requires four labels for one such move. Neither
example excludes chains of three-label moves. The K_5 witness already
has a common-leaf packing of its shape family (all paths), so is not a
counterexample to the existence of a good packing.

The remaining gap is a repair mechanism, or a sufficiently flexible
initial construction, for every arbitrary sequence of shapes. There is
no proof that combining bounded-support batches and two-edge trades
reaches a common-leaf packing, let alone a proof of the full conjecture.

## Continuing prior-art audit

- The Shoal exact-title record states the full problem, lists the
  bounded-degree and largest-tree partial results, and showed zero
  routes at this check:
  https://shoal.club/shoal/tree-packing-conjecture/blob/main/README.md
- Janzer–Montgomery, *Packing the largest trees in the tree packing
  conjecture*, arXiv:2403.10515 / DOI 10.4171/JEMS/1794: scope remains
  the largest linear subset, not a full-order or rooted decomposition.
