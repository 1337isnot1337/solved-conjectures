# Green–Ruzsa’s prediction for distinct sumsets modulo a prime

Green and Ruzsa [predicted on p. 7](https://people.maths.ox.ac.uk/greenbj/papers/sumsets-sumfreesets.pdf#page=7) that the number of different outputs $`A+A`$ for $`A\subseteq\mathbb Z_p`$ would be $`O(p^2 2^{p/3})`$. The [written disproof](PROOF.md) gives

```math
 |\{A+A:A\subseteq\mathbb Z_p\}|\gg
 \frac{p^{2+\alpha}}{(\log p)^2}2^{p/3},\qquad
 \alpha=\frac7{12}\log_2(3/2)>\frac13.
```

The two outlying points in the construction make a long interval of the sumset record a binary word. Different rotations of that word can realize many additional patterns near zero. The sharp multiplicative order remains open.

The [companion theorem for differences](DIFFERENCES.md) gives the asymptotic count of $`A-A`$ with an exponential relative error, correcting several lower bounds in the case $`k=l=1`$. It is recorded with the sumset result as a related calculation.

[Sources and scope](SOURCES.md) · [Checks and review status](REVIEW.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1480)

These are written proofs with finite checks. Independent mathematical review and external refereeing are outstanding.

**Lean status:** partial. [`GreenRuzsaPrimeSumsets.lean`](../../lean/Conjectures/GreenRuzsaPrimeSumsets.lean) proves the sumset lower bound with explicit quantifiers and the disproof of the prediction, using only the standard axioms. The difference companion is not formalized. See the [formalization scope](FORMALIZATION.md).
