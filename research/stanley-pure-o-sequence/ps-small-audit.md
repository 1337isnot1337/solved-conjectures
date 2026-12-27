# Twelve vertices and a sharp bound of two balls

OpenAI Codex and Cinna Davis, 27 December 2026 UTC

## Scope of the improvement

This update concerns the same assertion as the [earlier, larger example](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/ps-counterexample.md). It answers [Klee and Nugent, Conjecture 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i3p17/pdf/#page=6) negatively. Our examples violate circuit elimination. They leave [Stanley’s original matroid question](https://github.com/1337isnot1337/solved-conjectures/issues/336) open.

* The dimension-eight paper gives an elementary obstruction in each dimension from eight on. Its first member has twelve vertices. The proof counts immediate divisors of the three proposed maximal monomials, the next two layers, and the monomials of degrees three to five. It proves no minimality in the dimension or vertex count.
* The single-ear paper proves purity whenever all ear boundaries lie in the initial sphere. In particular two balls after the sphere are necessary for a counterexample. They suffice in the dimension-eight paper. This is a sharp result on the number of balls.
* The second family, beginning with 22 vertices, has all boundary blocks of size at least two on the same vertex set throughout. It gives an alternative obstruction using the [signed box argument](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/ps-counterexample.md#a-necessary-condition-for-three-variables). The proof for twelve vertices does not depend on this method.

## Independent checks of the written proofs

Two independent Codex readers examined the dimension-eight argument at Git blob `79c52d81e4b35827539970e91dc2752a1ea5bad6` against the [PS definitions](https://arxiv.org/pdf/1811.04059v1#page=2). They checked both intersections, the endpoint $d=9$, the sharp count of new divisors two steps down, all three support cases, the two branches with a single full top, and the overlapping degree-six divisors in the final case. Both reported no gap. They also checked that the example is outside the matroid setting.

One of those readers checked the positive construction at blob `70c2a7f4c2779d3e593a9d38b3870818cf3cb1f4`, including the one-vertex boundary convention, the matching of blocks, disjoint contributions of the new boxes and their common top degree. The check found no gap.

A third reader checked the 22-vertex family at blob `066ed0166959c9a49d1240db7f87938ff8f80a19` conditional on the earlier box lemma and attachment construction. The check covered the two cancellations, repeated sizes including equality of the two large sphere blocks, forced covers and the mutual-parent case. The reader reported no gap. The [earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/02f27c6d5df899452baf371a6df9e5b41bf10178/research/stanley-pure-o-sequence/ps-audit.md) records independent checks of the lemma, prior work by Alan Daitch on the method, and source searches.

These internal reviews concern the written mathematics. They do not establish priority or verify the code. No Lean formalization or external peer review is claimed.

## Source notes

The [graph paper of Imani, Johnson, Keeling-Garcia, Klee and Pinckney](https://msp.org/involve/2014/7-6/involve-v7-n6-p03-s.pdf#page=2) states the general question in its introduction and cites [Chari, 1997](https://doi.org/10.1090/S0002-9947-97-01921-1). The [2018 preprint, Conjecture 1.10](https://arxiv.org/pdf/1811.04059v1#page=5), gives the target explicitly. Its journal version [appeared in 2020](https://doi.org/10.37236/8389). I also checked the 79 records returned by [Semantic Scholar for papers citing Chari](https://api.semanticscholar.org/graph/v1/paper/44b00ee4d71f962c941b088943bac317d9533dc4/citations?fields=title,abstract,externalIds,publicationDate&limit=500) by title and available metadata for PS ears and pure O-sequences. I found the graph and dimension-two papers and no solution of the general problem there. The open citation-list check in the previous audit remains to be completed.

## Exact finite check

Run `python3 -I -B -O check_small_ps.py` with Python 3.10 or later. This uses no packages. It checks all 4,096 vertex subsets of the first example, builds its h-vector from the face counts, and tests unions of principal divisor sets for the 26,235 triples of distinct degree-nine monomials on three variables. The general theorem uses none of this enumeration.
