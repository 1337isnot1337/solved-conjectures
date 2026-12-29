# Best-balanced orientations of graphs of any cardinality

**Earlier reduction.** [Aurichi, Magalhães Jr. and Pinto, Theorem 4.1](https://arxiv.org/pdf/2510.06449v1#page=7) reduce well-balanced orientations of arbitrary graphs to the locally finite case. The additional requirement here is smoothness. For 2-edge-connected graphs there is a further condition on infinite cuts. Our reduction takes the countable best-balanced theorem as input.

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3425

[PROOF.md](PROOF.md) answers the question in [Remark 9.9 of A. Assem, M. A. Mahmoud and B. Miraftab](https://arxiv.org/pdf/2611.33366v1#page=31). Every graph, of any cardinality, has a smooth well-balanced orientation, as Nash-Williams proved for finite graphs. If the graph is 2-edge-connected, the orientation can be chosen so that every infinite cut has as many arcs in each direction as it has edges.

The proof reduces the statement to their theorem for graphs with countably many edges, which is a preprint of November 2026 and was not checked here.

Status: two independent internal readings found no gap in the reduction (27 December 2026). They took the countable theorem and Laviolette's decomposition theorem as given, as the proof does. It is kept on this branch as a modest extension of the countable theorem and has no catalogue entry. No computation and no Lean formalization.
