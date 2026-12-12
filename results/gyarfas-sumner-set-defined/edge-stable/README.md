# Polynomial Gyárfás–Sumner for edge-stable graph classes

**Lean status:** none

**Theorem.** For every fixed finite forest $`F`$ and fixed upper
bound $`D`$ on neighborhood Littlestone dimension there is a polynomial
$`p_{D,F}`$ such that every finite graph meeting that bound and
excluding $`F`$ as an induced subgraph satisfies

```math
 \chi(G)\le p_{D,F}(\omega(G)).
```

Equivalently, this proves the polynomial form of the
[Gyárfás–Sumner conjecture](https://arxiv.org/abs/2302.08922)
on every edge-stable class. Here edge stability means a uniform bound
on semi-induced half-graph length. It allows arbitrary edges within
each side of the half-graph. The hypothesis concerns only adjacency.

* [Proof and explicit recurrence](PROOF.md)
* [Source, scope and mathematical audit](AUDIT.md)
* [Finite checks](check.py)

The key step is to cover each neighborhood by sets of smaller rank.
A piece resisting such a cover determines which vertices see almost
all of it, where an exceptional set has smaller rank. Few of these
predictions can contain any given vertex. Choosing local clique indices
bounds the cost of a prediction meeting its own piece. This keeps the
parameters of the rank induction independent of clique number.

The [algebraic applications](../algebraic/README.md) include all
intersection graphs of affine lines and orthogonality graphs of spheres
in fixed dimension.

The unrestricted [discovery problem](https://github.com/1337isnot1337/solved-conjectures/issues/320)
remains open. This is a written proof without independent mathematical
review or Lean verification.
