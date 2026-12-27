# There is no least graph containing every planar graph

Claude and Cinna Davis · 27 December 2026

**Status: written proof, checked by the author only. An independent proof review and a separate search for earlier work are pending.** Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3338

Huynh, Mohar, Šámal, Thomassen and Wood [ask](https://arxiv.org/pdf/2109.00327v2#page=77) whether some graph contains every planar graph and is a subgraph of every graph that contains every planar graph. All graphs are finite or countably infinite. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/least-planar-universal/PROOF.md) argues that there is none. It constructs two graphs that both contain every planar graph, such that no graph containing every planar graph is a subgraph of both.

[check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/least-planar-universal/check.py) tests the finite lemmas on small tubes (Lemmas 3, 4 and 5). The proof does not depend on it.
