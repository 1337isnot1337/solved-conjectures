# Gyárfás–Sumner for edge-stable graphs and shift subgraphs

[Hodor, Illingworth, Micek and Steiner](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) give the general qualitative theorem for all finite graphs. The results here concern restricted classes. In particular, the edge-stable argument gives polynomial dependence on the clique bound for a fixed forest and fixed dimension.

**Lean status:** partial. [`GyarfasSumnerSetDefined.lean`](../../lean/Conjectures/GyarfasSumnerSetDefined.lean) proves the [theorem for arbitrary set-defined classes](PROOF.md) for a finite forbidden forest, using only the standard axioms. The shift-subgraph, edge-stable, algebraic and comb-or-ladder results are not formalized. See the [formalization scope](FORMALIZATION.md). An [external Lean proof](#external-lean-proof-of-the-mission-goal) outside the shared package proves the edge-stable bound in terms of neighborhood Littlestone dimension. Its statement does not include the half-graph formulation or the geometric applications.

**Polynomial bound for every edge-stable class.** Fix a finite forest
$`F`$ and an upper bound $`D`$ on neighborhood Littlestone dimension.
For every finite graph $`G`$ meeting the bound and excluding $`F`$
as an induced subgraph,

```math
 \chi(G)\le p_{D,F}(\omega(G))
```

for a polynomial depending only on $`D`$ and $`F`$. Equivalently,
the class can have any fixed bound on semi-induced half-graph length.
No tuple representation is required.

* [Rank induction and explicit recurrence](edge-stable/PROOF.md)
* [Source, scope and audit](edge-stable/AUDIT.md)
* [Finite tests of the rank inequalities](edge-stable/check.py)

The proof breaks neighborhoods into pieces. A piece that resists
being covered by sets of smaller rank determines a prediction of
adjacency. Few predictions can contain any given vertex. Recording
indices in local maximal cliques controls a prediction meeting its
own piece and keeps the bound polynomial.

## Geometric applications

For each fixed dimension, the bound applies to intersection graphs of
affine lines and to orthogonality graphs of spheres. These give positive
answers to the line question in Problem 4.1 and all of Problem 4.2 of
[Davies and Yuditsky](https://doi.org/10.5802/igt.17). Our argument leaves the segment question in Problem 4.1 to the general theorem below.

* [Proof for both families](algebraic/PROOF.md)
* [Source and scope](algebraic/README.md)
* [Exact geometric checks](algebraic/check.py)

## Explicit exponent for equality tests

**Theorem for all set-defined classes.** Fix a dimension $`d\ge1`$
and a finite forest $`F`$. Represent vertices by distinct tuples of
$`d`$ labels. A common Boolean test of which entries of one tuple equal
which entries of the other decides adjacency. Every finite such graph
with no induced copy of $`F`$ satisfies

```math
\chi(G)\le C(d,F)\,\omega(G)^{2^d-1}.
```

Thus every hereditary set-defined class that is not polynomially
$`\chi`$-bounded contains all forests. This proves the case asked about
after [Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev, Conjecture
1.12](https://arxiv.org/pdf/2607.23754v2#page=8). Their Corollary 1.6
covers nearly full classes. The theorem works for arbitrary tuple sets.

* [Proof with explicit constants](PROOF.md)
* [Source comparison and audit](AUDIT.md)
* [Finite tests with two negative controls](check.py)

The argument chooses an edge pattern whose target labels determine as
few positions as possible. If tree growth fails, a partition either
removes a pattern or makes one more position a function of others. If
growth succeeds, predicting labels of future children prevents chords
between branches.

## A separate theorem allowing edge deletion

[The shift-subgraph theorem](shift/README.md) answers Problems 1.13 and
1.14 of the same paper. In the union of any fixed number of shift
subgraphs, high chromatic number of even one constituent forces any
prescribed induced tree. Every constituent may have arbitrary edges
deleted. Those deletions need not preserve the original equality test.

* [Shift-subgraph proof](shift/PROOF.md)
* [Source and verification record](shift/AUDIT.md)
* [Finite checks for the two reductions](shift/check.py)

## Hasse diagrams and the general theorem

The earlier [comb-or-ladder argument](hasse/PROOF.md) forces either a comb or a ladder in Hasse diagrams of sufficiently high chromatic number. See the [source comparison](hasse/AUDIT.md) and [checks](hasse/check.py). The [general qualitative theorem](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) also answers the arbitrary-tree question in [Davies and Yuditsky, Problem 4.3](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9).

**Priority correction, 26 December 2026.** [Hodor, Illingworth, Micek and Steiner](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) give the general qualitative theorem. Fix a finite tree and a clique bound. Among finite graphs satisfying the clique bound and excluding that tree as an induced subgraph, the theorem bounds the chromatic number independently of graph order. The authors [credit large language models for the mathematical ideas](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/a6ddb25a09861a21d057407c49386b3de282a165/README.md) and [GPT-6 with OpenAI Codex for formalization](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/formalization.yaml). The linked statement is dated 13 December, before the [14 December comb supplement](https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/gyarfas-sumner-set-defined/combs/PROOF.md). A Hasse diagram has no triangle since the long edge would bypass a cover. A graph mapping to a shift graph is triangle-free since the two larger neighbors of a least pair in a putative triangle would have the same first label. In the third case, with spine length $n$ counted in vertices and $`n\ge2`$, the closed-walk balance condition through length $n+3$ includes triangles, which cannot have equal numbers of forward and backward arcs. Thus clique bound two already gives all three qualitative tree consequences of the supplement. For [Erdős 738](https://www.erdosproblems.com/738), compactness supplies finite induced subgraphs of arbitrarily high chromatic number, so an infinite triangle-free graph of infinite chromatic number contains every finite tree as an induced subgraph. The general theorem gives no polynomial dependence in its statement. The earlier polynomial estimates and explicit constructions have separate scope.

The arguments here have author checks. Only the set-defined theorem has local Lean verification. The shift-witness Conjecture 1.11 remains outside these results.

<details>
<summary>Credit and citation</summary>

If you use these results, please credit [Cinna Davis](https://itsdavis.com/)
and cite the [edge-stable proof](edge-stable/PROOF.md),
[geometric applications](algebraic/PROOF.md), [set-defined proof](PROOF.md),
[shift-subgraph proof](shift/PROOF.md) or [comb-or-ladder proof](hasse/PROOF.md)
you used. For the Hasse result credit OpenAI Codex and Cinna Davis.
Credit [Davies and Yuditsky](https://doi.org/10.5802/igt.17) for
the line, sphere and Hasse diagram questions. Give the original [Gyárfás–Sumner problem](https://arxiv.org/abs/2302.08922)
or the relevant [specific questions](https://arxiv.org/abs/2607.23754v2) by Sarosh
Adenwalla, Samuel Braunfeld, Tomáš Hons, John Sylvester and Viktor
Zamaraev. Where author context helps, link to Cinna Davis on
[GitHub](https://github.com/1337isnot1337) or
[X (Twitter)](https://x.com/1337isnot1337).

</details>

## External Lean proof of the mission goal

[Polynomial Gyárfás–Sumner for bounded neighborhood dimension](../../integrations/prove2me/missions/gyarfas-sumner-set-defined/goal.lean) · [Lean proof](../../integrations/mission-proofs/polynomial_bound.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the theorem of the [edge-stable proof](edge-stable/PROOF.md) in terms of neighborhood Littlestone dimension. For every finite forest $`F`$ and $`D\ge0`$ there are $`C`$ and $`k`$ such that every finite graph of dimension at most $`D`$ with no induced $`F`$ and $`\omega(G)\le w`$ has a proper coloring with $`C(w+1)^k`$ colors. The statement gives no values for $`C`$ and $`k`$. The shared theorem `gyarfas_sumner_set_defined` concerns graphs given by equality tests on $`d`$-tuples, with exponent $`2^d-1`$. The half-graph formulation, the explicit recurrence, the line and sphere applications and the shift-subgraph and Hasse diagram results are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
