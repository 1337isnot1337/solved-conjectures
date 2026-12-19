# Gyárfás–Sumner for set-defined classes

**Lean status:** none

**Theorem.** Fix the tuple dimension $`d\ge1`$ and a finite forest $`F`$.
Represent each vertex by a distinct tuple of $`d`$ labels. Suppose a
common Boolean test of which positions in one tuple equal which positions
in the other decides adjacency. On **every** finite such graph with no
induced copy of $`F`$,

```math
\chi(G)\le C(d,F)\,\omega(G)^{2^d-1}.
```

Thus a hereditary set-defined class that is not polynomially
$`\chi`$-bounded contains all forests. This proves the arbitrary
set-defined case asked about after
[Adenwalla, Braunfeld, Hons, Sylvester and Zamaraev, Conjecture 1.12](https://arxiv.org/pdf/2607.23754v2#page=8).
Their Corollary 1.6 treats nearly full classes.

* [Proof with an explicit constant](PROOF.md)
* [Source, antecedents, audit and diagnostic results](AUDIT.md)
* [Finite test of the placement rules](check.py)
* [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/320#issuecomment-7650447027)

The argument chooses an edge pattern whose target labels determine as
few positions as possible. If tree growth fails, a partition either
removes a pattern or makes one more position a function of the others.
If growth succeeds, predicting labels of future children prevents chords
between different branches.

The proof does not establish the stronger shift-witness Conjecture 1.11
or the unrestricted Gyárfás–Sumner conjecture. It is a written result
without independent review or Lean verification.
