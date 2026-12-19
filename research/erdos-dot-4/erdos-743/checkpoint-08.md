# Checkpoint 08 draft: assigning complementary path pairs by cycles

Let m=2h+1 and consider a Hamilton-cycle decomposition of K_m.
Choose any bijection of its cycles with e=1,...,h. To the e-cycle
assign the two lower path lengths e and m-e. Let R be the proposed
top tree on the old vertices and the new vertex x. Orient R away
from x. For each old arc u->v of R, remove uv from its cycle and
give that cycle the spoke xv instead. Those spokes are distinct
and exactly complement the spokes in R. This leaves m edges for
each complementary pair and exactly the right total for the top.

Under the additional budget of at most two arcs on each cycle,
there is an exact test for this policy:

* Zero cuts: split the cycle at distance e.
* One cut: append x to the cut cycle at the indicated endpoint.
  The resulting path is spanning and can be split after e edges.
* Two cuts with disjoint endpoints: the two child vertices must
  belong to different path components of the cut cycle. Then x
  links the components in a spanning path, and that path splits
  after e edges. Equivalently the two arcs point the same way
  around the original cycle. If they point opposite ways, the two
  child endpoints lie on one common segment, giving a cycle and
  a disjoint nontrivial path. The cycle needs two simple paths
  on its own and hence no two-path split is possible.
* Adjacent cuts: inward orientation is impossible (unique
  parent). For the same direction, use x to join the singleton
  and the other component into a spanning path. For outward
  orientation, the two child endpoints lie on the long segment;
  the spokes close it into an m-cycle instead, with the common
  tail vertex isolated. Split this cycle at distance e.

Thus the relevant condition is two per color with no opposed
disjoint pairs. No wedge count is required. Unlike simple grafts,
the two lower paths may freely exchange old edges within a cycle.
The task is to find such a labeling of R and a Hamilton-cycle
decomposition (or overcome this sufficient policy). This addresses
only the one-arbitrary-tree/all-other-paths case of the full problem,
not the arbitrary-tree sequence. The full Gyárfás original special
case is also not resolved by this reduction.

## Reproducible tests and remaining gap

The checker reconstructs both paths in every modified cycle and
checks the entire edge ledger, not only the local certificate. A
seeded search found a fully checked packing for all 688 unlabeled
top shapes at orders 4, 6, 8, 10, and 12 (counts 2, 6, 23, 106, 551).
This is a test of the cycle restriction, not a new finite-order
claim for the full conjecture.

A seeded swap search also finds exact certificates for the previous
four-center fixture at r=3,6,12,16 (n=28,52,100,132). In particular
the concrete packing proved unextendible under the old no-transfer
rules at n=100 does extend under this paired-cycle move. Those
copies use direct lower-to-lower transfers, counted in the receipt;
the checkpoints do not claim minimum recourse.

Next proof target: either a universal oriented two-per-color labeling
for these Walecki cycles, or the precise obstruction to that labeling
and a larger useful cycle budget. A scalar per-cycle count is not
enough; the signs of disjoint cuts matter. This remains far from a
full arbitrary lower-shape induction.

## Related prior art

[Tidwell's dissertation, Chapter 4](https://etd.auburn.edu/bitstream/handle/10415/8047/DMTidwell%20Dissertation.pdf?sequence=2#page=31)
uses double-rainbow paths in Hamilton-cycle decompositions. Lemma
4.0.10 constructs one for Walecki; Lemmas 4.0.14–15 use linear forests
with at most two edges per color in a different Hamilton-decomposition
problem. This overlaps the bounded color budget, not the oriented
child-spoke split or the arbitrary-tree target as stated here.
The Luong-Le–Isaak abstract also uses Hamiltonian decompositions for
a specified radius-two top tree; full proof comparison is outstanding.
No novelty assertion is made for the cycle repair.
