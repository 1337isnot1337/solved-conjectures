# Best-balanced orientations of graphs of any cardinality

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3425

[PROOF.md](PROOF.md) answers the question in [Remark 9.9 of A. Assem, M. A. Mahmoud and B. Miraftab](https://arxiv.org/pdf/2611.33366v1#page=31). Every graph, of any cardinality, has a smooth well-balanced orientation, as Nash-Williams proved for finite graphs. If the graph is 2-edge-connected, the orientation can be chosen so that every infinite cut has as many arcs in each direction as it has edges.

The proof reduces the statement to their theorem for graphs with countably many edges, which is a preprint of November 2026 and was not checked here.

Status: two independent internal readings found no gap in the reduction (27 December 2026). They took the countable theorem and Laviolette's decomposition theorem as given, as the proof does. It is kept on this branch as a modest extension of the countable theorem and has no catalogue entry. No computation and no Lean formalization.
