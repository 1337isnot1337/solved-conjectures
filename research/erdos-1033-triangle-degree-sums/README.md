# How large a degree sum must a triangle have?

**Candidate full estimate for [Erdős problem 1033](https://www.erdosproblems.com/1033) · [issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361).** [Complete argument](PROOF.md) with the [final scalar exclusion](unequal.md), [integer checker](check_unequal.cpp) and [algebra checks](check_identities.py). The claimed lower bound holds for all graphs above the Mantel threshold and matches the optimized example up to an additive constant. Self-audit in progress. No independent review or Lean verification.

## Research history

The entries below record the scope at the time of each intermediate result. The proof above gives the current dependency order.

**A joint gap estimate, 12 December 2026.** [Counting common neighbors with a second measure](joint-gap.md) keeps the full tight triangle count available and bounds the same gap in the price inequality.

**Price balance, 12 December 2026.** [Counting the two parts of a signed measure](price-balance.md) gives a quadratic restriction from one top pair. It bounds internal edges separately in the two neighborhoods and includes the cost of the missed mass. [Symbolic substitutions](check_price_balance.py).

**The exceptional vertex, 12 December 2026.** [Moving vertices before the signed count](exceptional-vertex.md) forces a vertex with many exceptional neighbors, on both sides when its degree is small enough. The common neighbors on one such edge consume a quantified part of the available degree sum. In a second range the exceptional neighbors enlarge an independent set.

**Unequal endpoints, 12 December 2026.** [A size estimate for the witness classes](witnesses.md) removes the size hypothesis from the previous application of the two-sided count. It gives simultaneous bounds in three measures and a lower bound on the mass exposed by the minimum. The estimate distinguishes triangles seen in full by the smaller endpoint.

**The maximum class is independent, 12 December 2026.** [A counting argument and finite certificate](equal.md) rule out equal endpoint degrees on a largest edge in the maximizing reduction. The [integer replay](check_equal.py) covers the full parameter box and uses no external flag-algebra bound. Every sampled triangle through the minimum now has three distinct degrees.

**Exceptions in both parts, 12 December 2026.** [A degree-class criterion](both-parts.md) pays for violations of both internal edge bounds using disjoint sets of missing cross pairs. It does not require a dominating edge. In the maximizing reduction it yields two simultaneous restrictions on the sizes of the classes in a top triangle.

**The maximum edge sum, 12 December 2026.** In the finite maximizing reduction, after averaging the minimum class, [every edge of largest endpoint sum](top-edge.md) has a maximum-degree endpoint. The proof uses the two regularity measures and [two cubic expansions](check_top_edge.py). This still permits an edge of largest sum to miss some vertices.

**The union of maximum-degree neighborhoods, 12 December 2026.** [A class-size criterion](maximum-neighborhoods.md) gives the sharp coefficient even when the chosen maximum-degree vertices have different neighborhoods and some edges outside their class have no witness in it. There is a quantitative correction for vertices missed by the whole class. See the [symbolic checks](check_maximum.py).

**Edges with no witness, 12 December 2026.** The [missing-neighbor argument](charges.md) allows edges outside an independent set to violate the degree-sum bound used in the original cut theorem below. It charges those edges to missing pairs and gives a sufficient condition in terms of internal degrees, with [symbolic checks](check_charges.py). The independent set need not be regular.

**Two neighborhoods, 12 December 2026.** The [partition theorem](two-neighborhoods.md) proves the sharp bound when a dominating edge has each endpoint of largest degree among the neighbors of the other. More generally it suffices to partition the graph into two parts satisfying three degree bounds. Both parts may contain edges. The [scalar argument](two-block-scalar.md) includes an [exact computer-assisted check](check_two_blocks.py). The remaining obstruction for this approach is a set of vertices missed by both neighborhoods.

**One neighborhood, 12 December 2026.** The [new inequality](neighborhood.md) gives the sharp coefficient if a vertex with a neighbor of degree at least half the order satisfies a single inequality relating the number of edges among its nonneighbors to their degrees into the neighborhood. The [symbolic checks](check_neighborhood.py) cover the scalar algebra. Finding such a vertex in every possible counterexample remains open here.

**Local optimality without a cut assumption.** The [degree-distribution theorem](local.md) shows that no counterexample can have a normalized degree distribution arbitrarily close to the optimized butterfly law. At equality it recovers the four classes, even for graphons. The argument permits exceptional vertices of arbitrary degree and makes no assumption on the support of the edges.

Write $`d(v)=\deg(v)/n`$ throughout. For an independent set $`A`$ let $`D`$ be the mean of $`d`$ on $`A`$. Say that the following condition holds if $`A`$ is nonempty, $`D\ge 1/2`$, and for **every edge outside** $`A`$ its two endpoints have a common neighbor in $`A`$ of degree at least $`D`$. There is no restriction on how the witnessing neighbor varies with the edge.

**Theorem.** Under this condition every graph with more than $`n^2/4`$ edges has a triangle with normalized degree sum greater than $`y=1.463877226961\ldots`$, the optimized butterfly coefficient. This coefficient is best possible even under the condition. The proof needs neither a given butterfly partition nor any uniformity of the bipartite graphs across the cut.

In fact the proof gives the stronger inequality

```math
D + \max_{uv\in E(G-A)}(d(u)+d(v)) \gt y
```

for **every** independent set of mean degree at least $`1/2`$ in a graph above the threshold. The edge set in the maximum is nonempty by the bipartite bound. This conclusion concerns a sum of degrees and by itself does not produce a triangle. The common-neighbor assumption is used only for that last step in the cut proof.

* [The cut inequality](cut.md) charges excess degree to neighbors and identifies a sharp loss from the neighbors of one vertex.
* [Scalar optimization](optimization.md) gives the algebraic coefficient and handles the boundary of the feasible region.
* [Extremal structure](extremizers.md) derives the butterfly proportions from equality and checks sharpness using the prior construction.
* [Source and scope](sources.md) distinguishes the old disproof from this target. [Exact arithmetic checks](check.py) verify the scalar calculations.

**Unrestricted reduction.** The [finite regularity criterion](regularization.md) is equivalent to the existence of a counterexample. It uses a regular weighted matrix and a distribution on triangles. The maximizing choice also satisfies explicit restrictions on the largest degree for the second distribution.

**Graphon continuation, 12 December 2026.** The [variation argument](clone-kkt.md) tests all strictly compatible new vertex classes with a common multiplier. The [minimum-degree argument](minimum-block.md) forces a positive-mass class of minimum degree in a hypothetical density maximizer and describes its neighbors after averaging its rows. These written arguments are unreviewed. They do not exclude all counterexamples. [Discussion and source checks](https://github.com/1337isnot1337/solved-conjectures/issues/1361#issuecomment-7643400532).

**Remaining question.** If every triangle has degree sum at most $`y`$, a putative counterexample of density above the threshold must defeat every such choice of $`A`$. An edge detected by the inequality might have no common neighbor in $`A`$, or all of its common neighbors in $`A`$ might have degree below the mean. Picking a vertex of maximum degree does not remove these possibilities.

**Lean status.** Not formalized. The [mathematical self-review](REVIEW.md) describes the proof checks. No independent review.
