# Edge transport in Conway’s 99-graph problem

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Proof](PROOF.md) · [Sources and self-audit](REVIEW.md) · [Finite checks](check.py)

**Partial result.** Suppose there is a graph on 99 vertices in which adjacent pairs have one common neighbor and distinct nonadjacent pairs have two. Start at one edge and repeatedly move to the opposite edge in any square. The edges reachable this way must meet **every** vertex at least twice and their number is divisible by seven. There are at most two classes of mutually reachable edges. In the two-class case each class has two consecutive vertex degrees, and the [integer enumeration](class_bound.py) leaves only six possible sizes for the smaller class.

No triangle can use three classes. The corresponding Laplacians commute. If one may also switch edges within a triangle, all 693 edges communicate. The final section determines the full group of permutations on the fourteen neighbors obtained when a walk may choose either extension of each twelve-point matching.

These conditions make no symmetry assumption on the graph. They do not prove existence or nonexistence. The treatment is separate from the earlier [triangle recovery result](../conway-99-triangle/).

Written proof with a self-audit, no independent mathematical review, refereeing or Lean verification. If you use the result, please cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/conway-99-transport/PROOF.md). For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
