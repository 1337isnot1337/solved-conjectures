# Finite checks for the diameter-three arguments

OpenAI Codex and Cinna Davis, 27 December 2026. These checks concern the [six-sevenths proof](https://github.com/1337isnot1337/solved-conjectures/blob/5a714efec7689a37173307d1fb6cb3c28d529f79/research/diameter-three-defect/SEQUENCES.md) and a separate radius-nine estimate on [Garbe's question](https://arxiv.org/pdf/2611.26037v1#page=21). Both leave the linear defect open. The [proof audit](https://github.com/1337isnot1337/solved-conjectures/blob/5a714efec7689a37173307d1fb6cb3c28d529f79/research/diameter-three-defect/SEQUENCES-AUDIT.md) covers the first theorem.

## Sequences of repeats

From this directory run `python3 -B check_route.py`. It enumerates short walks on cycles of lengths 5, 6 and 7 and the incidence graphs of projective planes of orders 2, 3 and 4. For each graph it checks that the path triples give distinct sequences and recover their endpoints. It tests all three two-index projections and all four reciprocal sums in exact rational arithmetic. It compares the total multiplicity with an independent matrix calculation of the trace. Finally it forms the trimmed integer blocks, multiplies their entries along the sequences, and checks the losses and uniqueness required in the upper bound.

The plane examples have every edge on a six-cycle. To exercise the part where the moves survive, we separately take two 41-cycles with steps 3 and 5 on the same cyclic labels and join corresponding labels by a matching. Simultaneous rotations commute with adjacency. A sum of four rotations with unequal positive weights supplies the commuting matrix for this test. It does not count excess walks. Only the transfer argument is being tested here.

The incidence graphs gave 336, 5,616 and 40,320 triples respectively. The weighted triple counts were 2,688, 151,632 and 2,580,480, equal to the corresponding full traces. The rotation examples gave 82, 328 and 2,132 distinct surviving sequences for lengths 3, 4 and 5. The checker has Git blob `de2e6ba8ad9c4d503fb488c8bc0907da92260d55`.

## Retained paths and radius-nine balls

The separate `PARTITIONS.md` estimate is unnecessary for the six-sevenths proof. One other OpenAI Codex session independently read Git blob `91f396c928eec86e7d611dbbd72ee1b4438ce7ff`. It checked the rotation and charging of missing cross pairs, all three positions of the deleted edges, the irregular degree correction in the path matrix, both trace norm bounds including isolated vertices, the localization to radius nine and the final constant. It found no gap given the cited preliminary estimates. The subsequent edit only changes mathematical typesetting.

Run `python3 -B check_cut.py` in this directory. It checks every simple auxiliary graph on the labeled vertices of the 5-cycle and 6-cycle, then thresholds, partitions and fixed-seed edge samples on the Petersen graph, the generalized Petersen graph with parameters 7 and 2, and the same three incidence graphs. It checks the exact retained path counts, deletion charges, squared approximation error, volume and counting identities used in the trace norm argument. The run covered 34,234 instances, including 8,301 irregular retained graphs and 187,588 deleted middle-edge occurrences in families of at least three paths. The checker has Git blob `8c6b299dee25b4ab3f6886733a4da39c2312405f`.

The tests use the original walk enumerator at blob `cca3325b0a6d01e77c25dbd399eeda16f2393840`. The second test also uses the graph constructors at blob `94ac1be2d4d0f4907a01c13793351383cba70d6c`. These are finite consistency checks. Neither asymptotic argument has been externally refereed or verified in Lean.
