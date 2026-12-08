# Checkpoint 15: bounded-support relabeling obstructions

Preliminary #743 research, not a counterexample to existence of a packing.

## A support-size barrier for simultaneous relabelings

For odd n=2h+1 let the Walecki Hamilton cycles C_i (0<=i<h) have
finite sequence i,i-1,i+1,...,i-h modulo 2h and infinity at both ends.
For the first a lengths e=1,...,a, where sum_{e=1}^a(e+1)<=h,
allocate disjoint consecutive blocks of e+1 labels in [0,h-1].
For block [L,L+e] use cycle i=L+floor((e+1)/2). Its first e+1
finite labels are precisely that block. The centers are distinct,
so remove the resulting e-edge path from each selected C_i, leaving
the complementary (n-e)-edge path. Bijection-match the unassigned
e up to h to the unused cycles, splitting these anywhere into e
and n-e edges. This partitions K_n into paths of every length and
the paths of orders 2,...,a+1 are pairwise vertex-disjoint.

Consider any sequence of batches, each applying per-color label
permutations supported on a shared set (possibly different per batch).
Let U be the union of supports. Every color initially disjoint
from U stays pointwise fixed, and all color incidence outside U
stays fixed. If a common leaf x is created and x was not initially
a common leaf, then x is in U and every initial color meets U.
For the constructed packing with a>=2, no initial common leaf exists,
so |U|>=a=(1+o(1))sqrt(n). In particular, at most s labels per batch
requires at least ceil(a/s) batches. Even order follows by adding a
largest spanning star, which leaves old deficiencies unchanged.
This lower bound applies to simultaneous relabelings, not arbitrary
shape-preserving edge exchanges (the latter may not be relabelings
supported on the touched edge endpoints).

## Exact mixed and three-label tests

At K5 and K6 the union of two-edge swaps and two-label batch moves has
the same component count as two-edge swaps alone, and every component
has a common leaf. Since the union adds edges, the equal counts also show
that no components merge in these orders. At K6 worst distance to a
common leaf is still four under the mixed moves.

For batches with up to three labels but *without* two-edge swaps, K5
has one frozen class with no common leaf:
  
    5: 01 02 13 24
    4: 03 23 34
    3: 04 14
    2: 12

The exhaustive checker verifies the component is a singleton modulo
global relabeling. This differs from the checkpoint 14 example, for
which chains of three-label batches were not excluded.

The three-label trap extends when a new spanning star is added. In
any batch, follow the move by one global permutation of the support
that restores the star center. This changes neither quotient outcome
nor whether the other edges decompose the remaining old clique.
For each lower color the composite permutation maps its occupied old
labels to old labels and fixes them outside the support. Its restriction
to occupied labels can be extended to a permutation of the old part of
the support, fixing the new label. Thus all lower changes after the
global restoration are already allowed old moves. The star center
cannot be a common leaf since it is absent from all smaller colors.
Neither this obstruction nor the support-size bound excludes combining
different types of moves or starting with a different packing.
