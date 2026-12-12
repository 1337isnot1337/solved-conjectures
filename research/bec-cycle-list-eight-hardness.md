# Eight-vertex cycles suffice for hard two-sided packing lists

**Status:** Complete strengthening of the [bounded-cycle reduction](https://github.com/1337isnot1337/solved-conjectures/blob/e6f4279ca1aa49b5579fd04a95a17f432fb57114/research/bec-cycle-list-bounded-hardness.md), for the constrained decision problem only. Direct audit; no independent review, formal verification, or priority claim.

Deciding whether two graphs pack respecting the simultaneous red-column and blue-row lists remains NP-complete when every allowed component is a singleton or an alternating cycle on at most eight vertices. In the unpadded construction both input graphs are matchings with isolated vertices. The disjoint fixed-star padding from the [original construction](https://github.com/1337isnot1337/solved-conjectures/blob/1437860bce51450bf166ac1496d8af100e1268d2/research/bec-cycle-list-complexity.md) also applies if exact degree-product equality is imposed.

## Use singleton placements for missing banks

Repeat the occurrence-copy construction from the first addendum: an original clause has one copy in each of banks A, B and C; the copies of each original variable are linked by a directed cyclic chain of implications, inserting a fresh copy in a different bank between any two consecutive copies in the same bank. A variable with just one occurrence needs no chain. Each real copy is in at most three clauses: one original clause and the two implications incident with it, or only two implications for an inserted copy.

Keep each implication as one binary clause instead of doubling it into two ternary clauses. Supply the absent bank in the packing construction with a distinct dummy literal that is always false. Implement that dummy by a singleton placement, not a free Boolean choice. For an A or B dummy, use its own all-singleton red block and choose the red vertex that is fixed at the required column in the clause's row. For a C dummy, use its own all-singleton blue column and choose the vertex fixed at the clause's A row. Every clause now has the same three geometric tests as in the original reduction, but a dummy test always holds. Logical choices are exactly the real copy bits. The implications force all copies of the original variable to agree, so the system is satisfiable exactly when the original 3-SAT instance is.

## Compact list cycles

A cycle on a cyclic sequence of $q$ target positions is encoded as usual by giving source $i$ targets $p_i,p_{i+1}$, with cyclic indices. A source selected for a literal must reach its designated target exactly in its false state. At target index $j$ choose source $j$ when the false bit is 0, and source $j-1$ when the false bit is 1.

In a red A or B block there are at most three designated targets. They need no spacers between them. Pad the sequence with spare columns up to three positions if necessary. Different clause edges use different rows, so even if their selected sources coincide, their red vertices remain distinct. A selected source cannot hit that same designated target in its other bit.

In a blue C column, each clause uses a different A row and at most three are designated. The selected sources must be distinct because they are each used for one blue edge. A collision of selected source indices occurs only when two adjacent designated positions in cyclic order have requested bits 0 and 1 respectively, including wraparound. Arrange the 0 positions consecutively, followed by the 1 positions consecutively. If both groups are nonempty, insert a single spare at the transition from the 0 group to the 1 group. There is then no adjacent 0-to-1 pair in the cyclic sequence. Pad to at least three positions if necessary. This uses at most four positions, so the blue alternating cycle has at most eight vertices. Both placements of every moving blue edge endpoint use A or spare rows, never a B row.

## Verify the correspondence

In a collision involving clause $t$ the red B endpoint is in row $\beta_t$. On the blue side, only the fixed B endpoint of that same clause can occupy this row, because all other B rows are different and no C endpoint ever uses a B row. Thus the other endpoint of that collision must be precisely the selected C endpoint of clause $t$. The collision is equivalent to the three false tests, including any fixed dummy test.

This argument permits an inactive red or blue source to move to another designated target: a different clause's blue edge cannot collide, so only the designated target *for the current clause* matters. The selected blue sources are distinct within every moving column, and dummy columns are used once. The logical edge sets remain matchings. The existing dimensions with $m$ now denoting the number of mixed clauses have ample spare positions and leave the fixed padding columns untouched. Reduction size stays polynomial, and a packing with given matching factors is verifiable in polynomial time.

This refines the earlier separation of two-choice collisions (2-SAT) from the NP-complete constrained problem. It does not show hardness or failure of unrestricted Bollobás–Eldridge–Catlin. Compare [Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488) for the general forbidden-bijection model; no priority claim is made for this restricted result.
