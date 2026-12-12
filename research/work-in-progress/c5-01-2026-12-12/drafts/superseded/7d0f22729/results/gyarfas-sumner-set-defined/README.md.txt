# Gyárfás–Sumner for set-defined classes and shift subgraphs

**Lean status:** none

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

These are written results without independent review or Lean verification.
The shift-witness Conjecture 1.11 and the [unrestricted Gyárfás–Sumner
conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/320)
remain outside the conclusions.

<details>
<summary>Credit and citation</summary>

If you use these results, please credit [Cinna Davis](https://itsdavis.com/)
and cite the specific [set-defined proof](PROOF.md) or
[shift-subgraph proof](shift/PROOF.md) together with the
[original source](https://arxiv.org/abs/2607.23754v2) by Sarosh
Adenwalla, Samuel Braunfeld, Tomáš Hons, John Sylvester and Viktor
Zamaraev. Where author context helps, link to Cinna Davis on
[GitHub](https://github.com/1337isnot1337) or
[X (Twitter)](https://x.com/1337isnot1337).

</details>
