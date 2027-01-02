# Chen’s prescribed-parity exact-one-marker conjecture

Given an undirected graph and a matching of prescribed demand pairs, with one required parity per demand, either t different demands have simple paths of vertex congestion at most two, or a vertex set of size bounded only by t meets every eligible path. This answers the second question in [Chen, Problem 6.5](https://arxiv.org/pdf/2609.26158#page=14).

* [Complete proof](PROOF.md).
* [Source and prior-resolution audit](SOURCES.md).
* [Independent AI mathematical review](REVIEW.md).
* [Why congestion two is necessary](WHY-CONGESTION-TWO.md), even for all-even demands.
* [Cover lower bound](COVER-LOWER-BOUND.md): order t log t even for all-even demands with private terminal leaves.
* [Signed supply edges and shared terminals](SIGNED-EXTENSION.md).
* [Research issue #1012](https://github.com/1337isnot1337/solved-conjectures/issues/1012).

Cinna Davis’s written proof passed an independent AI mathematical review. There is no external human refereeing. **Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorem and its extensions by a different argument and assumes no published theorem. Chen’s moving-core question in Problem 6.6 remains open. [First question of Problem 6.5](../chen-parity-free-exact-one-marker/) · [Annular routing replay](verify_annulus.py)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean proof with Claude Opus 5.6 in [#4033](https://github.com/1337isnot1337/solved-conjectures/pull/4033). The formalization adapts [Jayden’s parity-free proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean).
