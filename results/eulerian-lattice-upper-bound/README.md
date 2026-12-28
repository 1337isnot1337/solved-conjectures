# Kalai's generalized upper bound conjecture fails for Eulerian lattices

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Kalai proved that a simplicial $`d`$-polytope with at least as many facets as the cyclic polytope $`C(d,n)`$ has at least as many faces of every dimension. He conjectured the same for all Eulerian lattices of rank $`d+1`$, a class that contains the face lattices of all convex polytopes. [Hinman's paper on shellable spheres](https://arxiv.org/pdf/2409.08427) lists this as open Conjecture 4.3.

**The conjecture for Eulerian lattices is false.** There is an Eulerian lattice of rank 6 with

```math
(f_0,f_1,f_2,f_3,f_4)=(784,\ 5880,\ 27440,\ 35280,\ 12938).
```

The cyclic polytope $`C(5,117)`$ has fewer facets, $`12882`$, but more edges, $`6786`$.

The conjecture fails for $`d=5`$, $`d=7`$ and all $`d\ge9`$, there by an arbitrarily large factor. It is true for $`d\le4`$. The cases $`d=6`$ and $`d=8`$ remain open.

## The example

There is a 16-vertex triangulation of a closed 4-dimensional complex with $`f=(16,120,560,720,288)`$ and Euler characteristic 24, the numbers of the well-known K3 surface of [Casella and Kühnel](https://doi.org/10.1016/S0040-9383(99)00082-8). An Eulerian lattice of rank 6 needs Euler characteristic 2.

Take 49 disjoint copies. For 1174 of the 1176 pairs of copies, choose a facet in each of the two that has not been used before, and merge these two facets into one. Every merger lowers the Euler characteristic by one, from $`49\cdot24=1176`$ to 2. Two merged facets share at most one copy, so intersections of faces are still faces and the result is a lattice. No edges are added, and most facets survive.

## What it does not show

The same conjecture for convex polytopes is Conjecture 4.2 in Hinman's paper. His Conjecture 4.4 is for shellable spheres. Both remain open. The lattices here are not face lattices of spheres, because a merged facet has a boundary with two components.

## Verification

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/eulerian-lattice-upper-bound/PROOF.md) is complete except for one finite check of the 16-vertex complex. A [short program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/eulerian-lattice-upper-bound/check_lattice.py) does that check. It also builds the whole lattice with 784 atoms and verifies all of its intervals from the definition. It needs Python 3.8 or later and no other packages, and takes a few seconds.

```sh
cd results/eulerian-lattice-upper-bound
python3 -I -B check_lattice.py
```

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3690) with Claude Opus 5.6.

**Lean status:** full. The theorems, the case $`d\le4`$ and the finite check of the complex are [proved in Lean](FORMALIZATION.md).

Nothing here is externally refereed. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/eulerian-lattice-upper-bound/AUDIT.md) records the readings and the search for earlier work.
