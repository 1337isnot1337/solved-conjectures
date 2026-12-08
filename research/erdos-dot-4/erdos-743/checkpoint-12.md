# Checkpoint 12: one-swap descent trap for common-leaf induction

This tests the strengthening introduced in checkpoint 11, with
arbitrary lower tree shapes, not the original conjecture alone.
For a labeled packing P of K_n let d_P(v) be the number of
nontrivial colors absent at v. Its minimum is zero exactly
when a common leaf exists: there are n−1 incident edges and
n−1 colors, so all present means each appears once.

An elementary two-edge exchange takes one edge from each of
two distinct colors and exchanges their colors. Call it legal
only when each resulting tree remains isomorphic to its
original tree. Moving the position of a best vertex is allowed.

In K6 label vertices 0,...,5 and use the following edge sets
in descending tree order (digits denote an unordered edge):

    T6: 01 02 03 04 15
    T5: 12 24 34 45
    T4: 13 14 23
    T3: 05 25
    T2: 35

They partition K6, and the deficiency vector is (3,2,1,1,2,1).
Every legal single exchange in this packing is on this list:

    15↔25  15↔35  12↔13  24↔14  12↔05
    45↔25  23↔35  05↔35  25↔35

For direct verification, among the 85 unordered pairs in
distinct colors, try both resulting edge sets for connectivity
and compare their canonical unordered rooted-string minima
to the old colors. Checking the listed pairs gives minima 1
in each case. Thus strict single-swap descent can stop short.
But this state is not isolated, and the shape sequence does
not disprove the strengthening: exchange 15↔35 first, then
12↔15 using its new color. Both swaps preserve all shapes
and move the minima 1→1→0. Vertex 2 is a common leaf at the end.

The accompanying check finds no strict-descent trap at n=4,5
among all packings with one fixed representative per largest
shape. It also verifies all 13,130 such K6 packings with no
isolated positive-deficiency configuration, and independently
constructs the two-step plateau witness.

## Independent recursion for distinct prescribed root types

If root labels are merely required to be distinct, global
relabeling allows setting the root of every order-k tree to
host label k−1 simultaneously. Then a complete exact search
can enumerate all edge masks for each fixed rooted tree and
solve a binary exact cover of the remaining edge mask,
descending by order. This avoids enumerating the space of
unrooted lower packing snapshots. The second checker confirms
all 69,120 rooted families at host order 7. This is data for
the stronger rooted condition, not a finite frontier for
the original conjecture.

The open step is a shape-independent mechanism for long
plateaux or a constructive way to select rooted embeddings
with all root labels distinct; the n=6 trap forbids the
most direct monotone local argument.

## Infinite family of strict-descent traps

Adjoin any number of largest spanning stars to the K6 trap,
using one new label as the center at each extension. The largest
star is immovable under an elementary exchange: removing one of
its edges leaves at least two edges with its center, hence the
received edge would also have to touch the center. Every host edge
at that center already belongs to the star, so no other color can
supply one. Delete that center and repeat. All newly adjoined
stars are therefore frozen in the entire two-edge-swap component,
and the legal swaps are exactly those on the K6 packing.

At any original vertex every adjoined star appears once, so
deficiency is unchanged from K6. Each added center misses at
least the five original colors, so cannot improve the global
minimum. This gives a strict-descent trap for every n≥6, with
the same two-step plateau exit. It does not prove an obstruction
to algorithms that spend enough neutral moves; in particular
it does not refute either the common-leaf or original conjecture.

## Are neutral moves enough in these small orders?

A separate exact graph exploration identifies packings under global
relabelling of the host, keeping the colors distinguished by order.
For a representative P, enumerate every legal pair exchange before
projecting to the quotient. Quotient adjacency preserves reachability
of the common-leaf property because the property and moves commute
with every relabelling. At n=4,5,6 the numbers of states are 2, 28,
and 3549; the numbers of components are 2, 6, and 43. Each component
contains a common-leaf state. At n=6 the largest distance to one of
those states is 4, with a largest component of 376 states. These
small-order checks do not supply a uniform length bound.
