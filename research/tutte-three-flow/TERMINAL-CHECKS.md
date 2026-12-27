# Six-terminal cut and lift checks

The written proof in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SIX-TERMINALS.md> is independent of the finite experiments. Its application at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/BIPARTITE-SIX.md> gives a reduction in a hypothetical smallest counterexample to <https://github.com/1337isnot1337/solved-conjectures/issues/375>. It does not construct a flow for an arbitrary graph without the configuration.

## Written review

Two independent Codex sessions read both texts on 27 December 2026. They checked the four-terminal cost and parity argument, deletion in the zero-cut case, both sets of radii, the transfers of connectivity, the handling of loops and the lift of all demand lists. Neither reported a gap. Both had previously read the sign matrix proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CUBIC-SIX.md>. The two SHA-256 values for this review were `3aac6ad202461a0262ffacc828effc5925608d26540d5a878f973dfb6e88e312` for the cut proof and `c0436fb12d7077828729118d529fe9dafe2b12448c5c1603db407cda941f4f07` for its application.

These readings were of the mathematics. The code has no independent review or formal verification. A bounded search for the forbidden subgraph and related results on flow-critical graphs and terminal cuts did not identify a previous proof of these exact statements. In particular the older work on <https://www.sciencedirect.com/science/article/abs/pii/S019566982100144X> concerns 3-flow-critical graphs. We make no priority claim.

## Finite experiments

Run <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_terminals.py> with Python 3.10 or newer, assertions enabled, alongside <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_six.py>. The program checks the pointwise membership estimates for every two distinct labels in the three systems of radii, the two simultaneous membership counts in the rectangle, and all 27 lists of opposite paired demands on $K_{3,3}$.

It also generates all labelled loopless multigraphs with the six terminals of degree two, with zero, one or two other vertices. In the last case the edge between the other vertices has multiplicity from zero through four. To add the edges at a terminal, choose a multiset of higher-indexed neighbors of the remaining size, respecting the degree caps at other terminals. Each edge multiset is generated exactly once. Cuts are computed directly. Only graphs satisfying the two cut hypotheses are counted, with the first three terminals forming one class.

| Other vertices | Graphs counted | Triple cut at least three | Otherwise, 2 matchings | 3 matchings | 4 matchings | 6 matchings |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 130 | 84 | 18 | 18 | 9 | 1 |
| 1 | 1,626 | 1,228 | 90 | 108 | 153 | 47 |
| 2 | 165,942 | 141,813 | 2,826 | 3,564 | 10,917 | 6,822 |

Every graph with a triple cut of size less than three had a suitable matching. The tests also found at least two matchings in each such example. The theorem needs only one.
