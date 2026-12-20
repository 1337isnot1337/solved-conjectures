# Gyárfás–Sumner for edge-stable graphs and shift subgraphs

**Lean status:** partial. [`GyarfasSumnerSetDefined.lean`](../../lean/Conjectures/GyarfasSumnerSetDefined.lean) proves the [theorem for arbitrary set-defined classes](PROOF.md) with no hypotheses and only the standard axioms. The shift-subgraph, edge-stable, algebraic, comb-or-ladder and caterpillar results are not formalized. See the [formalization scope](FORMALIZATION.md).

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
[Davies and Yuditsky](https://doi.org/10.5802/igt.17). The segment question
in Problem 4.1 remains open here.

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

## Full combs in Hasse diagrams

For every fixed path length, sufficiently high chromatic number forces
an induced path with one extra leaf at **every vertex**, including
consecutive positions. This gives every caterpillar of maximum degree
at most three. The case of an arbitrary excluded tree in
[Davies and Yuditsky, Problem 4.3](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
remains open.

For graphs that map to a shift graph, **every fixed caterpillar** is
forced, with no restriction on how many vertices receive the same
pair of labels. The proof covers multiple leaves per position in this
case. The [coloring lemma](combs/COLORING.md) controls differences of
unions of neighborhoods. In a Hasse diagram the proof switches to an
earlier leaf when a later vertex would spoil the induced tree.

* [Proofs of the three caterpillar results](combs/PROOF.md)
* [Scope, sources and checks](combs/README.md) · [Finite diagnostics](combs/check.py)
* Earlier [comb or ladder proof](hasse/PROOF.md), [audit](hasse/AUDIT.md) and [tests](hasse/check.py)

The caterpillar supplement has an internal review by a second AI worker. The earlier arguments have author checks only. Only the set-defined theorem has Lean verification.
The shift-witness Conjecture 1.11 and the [unrestricted Gyárfás–Sumner
conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/320)
remain outside the conclusions.

<details>
<summary>Credit and citation</summary>

If you use these results, please credit [Cinna Davis](https://itsdavis.com/)
and cite the [edge-stable proof](edge-stable/PROOF.md),
[geometric applications](algebraic/PROOF.md), [set-defined proof](PROOF.md),
[shift-subgraph proof](shift/PROOF.md) or [Hasse diagram proof](combs/PROOF.md)
you used. For the Hasse result credit OpenAI Codex and Cinna Davis.
Credit [Davies and Yuditsky](https://doi.org/10.5802/igt.17) for
the line, sphere and Hasse diagram questions. Give the original [Gyárfás–Sumner problem](https://arxiv.org/abs/2302.08922)
or the relevant [specific questions](https://arxiv.org/abs/2607.23754v2) by Sarosh
Adenwalla, Samuel Braunfeld, Tomáš Hons, John Sylvester and Viktor
Zamaraev. Where author context helps, link to Cinna Davis on
[GitHub](https://github.com/1337isnot1337) or
[X (Twitter)](https://x.com/1337isnot1337).

</details>
