# Pommerenke's questions on discriminants and capacity

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For a compact set $`E`$ in the plane with logarithmic capacity $`\kappa`$ let $`\Delta_n(E)`$ be the largest value of $`\prod_{\mu\ne\nu}|w_\mu-w_\nu|`$ for $`n`$ points of $`E`$.

**Theorem.** Let $`n\ge2`$.

* For every compact set, $`\Delta_n(E)\ge n^n\kappa^{n(n-1)}`$. Discs give equality.
* For every connected compact set, $`\Delta_n(E)\le16^n\,n^n\kappa^{n(n-1)}`$.

In 1964 [Pommerenke](https://doi.org/10.1007/BF01112141) proved the lower bound for connected sets and the upper bound with the factor $`(4e^{-1}\log n+4)^n`$ in place of $`16^n`$. He asked whether the lower bound holds for all compact sets. [Problem 7.1](https://arxiv.org/pdf/1809.07200v2#page=161) in *Research Problems in Function Theory* by Hayman and Lingham repeats this and asks whether the logarithm can be replaced by a constant. The 2018 edition reports no progress. Both answers are yes. The best constant in the second part lies between 4 and 16. The exact maximum for a given $`n`$ is known as the problem of the maximum $`n`$-th diameter. By the reviews we found, it is solved only for $`n\le4`$.

## The proof

* **Lower bound.** Approximate $`E`$ by sets $`\{|p|\le R^m\}`$ with a polynomial $`p`$. For $`n`$ equally spaced points on a circle $`|\zeta|=\rho`$ take preimages of their $`m`$-th powers under $`p`$. There are finitely many choices. The largest product over all choices is the exponential of a subharmonic function, and the maximum principle at infinity gives the bound. The same proof gives a lower bound for all polynomials in $`n`$ variables.
* **Upper bound.** The product is the square of a Vandermonde determinant, which can be written with Faber polynomials. Grunsky's inequality says that the correction terms come from a contraction. A weighted Cauchy–Binet inequality then separates the contraction from the points, and Hadamard's inequality gives a product that is at most $`16^n n^n`$.

Two exponents in the printed text of Problem 7.1 are misprinted. The proof explains this and answers the question as Pommerenke's paper states it.

## Verification

**Lean status:** full. All three theorems and their consequences are [formalized in Lean](FORMALIZATION.md).

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/discriminants-and-capacity/PROOF.md) is complete and uses no computation. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/discriminants-and-capacity/REVIEW.md) describes the independent readings, a numerical check and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3431).
