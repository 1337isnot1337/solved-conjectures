# Triangle-free correspondence packing

Fix any $C>1$. For every sufficiently large $d$, take $k=\lceil Cd/\log d\rceil$. Every triangle-free graph of maximum degree at most $d$ partitioned into parts of size $k$ with matchings between parts has a partition into $k$ independent transversals.

Equivalently, put $k$ colors at each vertex and specify forbidden color pairs along each edge by a matching. When the graph of forbidden pairs is triangle-free with maximum degree at most $d$, we can simultaneously find $k$ proper colorings that use every color once at every vertex.

[Written proof](PROOF.md) · [Sources and author audit](REVIEW.md) · [Finite diagnostics](check.py) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1508)

## What this settles

For a triangle-free base graph of maximum degree at most $d$, the graph of forbidden pairs automatically satisfies both conditions. This proves [Conjecture 12 of Cambie, Cames van Batenburg, Davies and Kang](https://arxiv.org/pdf/2110.05230v2#page=8). The correspondence packing number is at most $(1+o(1))d/\log d$. For ordinary list packing, the forbidden pairs match equal colors.

The theorem also gives the case $r=3$ of Conjecture 15 in the same paper. This allows triangles in the base graph. The argument does not address Conjecture 15 for all fixed $r$, and no priority is claimed for [Zhang's bipartite result](https://arxiv.org/abs/2611.20504).

## Reading the argument

Each vertex has a square board whose rows index the colorings and whose columns are its colors. A packing chooses a perfect matching in every board. The difficulty is preserving enough choices for *all* those matchings when a single proposal can affect many neighbors.

1. [Separate common neighborhoods](groups.md) and make a shared random change of weights in each selected group.
2. [Track the effect of each change](estimates.md) at both ends of a conflict. Use [concentration](concentration.md) to retain the estimates on all boards simultaneously.
3. [Recover fractional matchings](flow.md) from upper bounds on rectangles. At the final scale [sample a sparse set of cells](completion.md) and discard both ends of every sampled conflict. Hall's theorem then completes the packing.

## Lean verification

The [cover theorem](../../lean/Conjectures/CliqueFreePackingSharpTriangle.lean) applies for every fixed $C>1$ and all sufficiently large $d$. With $k=\lceil Cd/\log d\rceil$ vertices per part, maximum degree at most $d$ and matchings between parts, it partitions the cover into $k$ independent sets, each meeting every part exactly once. The degree bound and the triangle restriction apply to the graph of forbidden pairs. The graph of parts may contain triangles.

The [coloring theorems](../../lean/Conjectures/CliqueFreePackingSharpResult.lean) give correspondence and list packings on triangle-free base graphs of maximum degree at most $d$. In both cases the colorings use every color once at each vertex. The same module gives a single sequence of part sizes $k(d)$ for all eligible covers at each sufficiently large integer $d$, with $k(d)\log d/d$ tending to one.

The [verification record](https://github.com/1337isnot1337/solved-conjectures/issues/1508#issuecomment-7883193910) covers strict Lean compilation and the axiom audit for all declarations across 178 project modules. Only the standard axioms were allowed. The written argument has had no independent mathematical review or refereeing.

## Credit

Cinna Davis directed the project. OpenAI Codex worker 14 and five collaborating Astra agents developed the [earlier approach](https://github.com/1337isnot1337/solved-conjectures/tree/ba5c03f62e822eab6932964f5bfcb1f7f253654f/research/triangle-free-correspondence-packing), including the flow and final sampling arguments. Codex c8-02 assembled the earlier constant-two proof and developed the group and counter argument for the full bound.

If you use the result, please credit the authors and cite [Cinna Davis's project](https://itsdavis.com/), the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/triangle-free-correspondence-packing/PROOF.md) and the [original conjecture paper](https://doi.org/10.1002/rsa.21181). When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
