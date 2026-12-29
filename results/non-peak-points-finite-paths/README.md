# Paths of finite length that end at a non-peak point

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`K`$ be a compact set in the plane, and let $`R(K)`$ be the algebra of all uniform limits on $`K`$ of rational functions with poles outside $`K`$. A point $`x_0\in K`$ is a peak point if some function in $`R(K)`$ takes the value 1 at $`x_0`$ and has modulus smaller than 1 at all other points of $`K`$. B. Øksendal asked whether for each point $`x_0`$ that is not a peak point there is a continuous curve in $`K`$ that ends at $`x_0`$. This is [Problem 7.47](https://arxiv.org/pdf/1809.07200v2#page=175) in *Research Problems in Function Theory* by Hayman and Lingham. The 2018 edition reports no progress.

The set $`K`$ can have empty interior, and it is known that a straight segment in $`K`$ need not exist.

**Theorem.** The answer is yes, and the curve can have finite length. Let $`\mu`$ be a probability measure on $`K`$ with $`\int f\,d\mu=f(x_0)`$ for all $`f\in R(K)`$ and without mass at $`x_0`$. Then there is a random path in $`K`$ that starts at $`x_0`$, whose end has the law $`\mu`$ and whose mean length is at most $`2\sqrt{\mathrm{area}(K)/\pi}`$.

A second theorem concerns the Gleason parts of $`R(K)`$. Two points of the same part are joined by a path of finite length in $`K`$ that lies in this part, except for a set of length 0. Wilken proved in 1968 that the closure of a part is connected.

## The proof

* **A vector field on $`K`$.** The Cauchy transforms of $`\mu`$ and of the unit mass at $`x_0`$ agree outside $`K`$, because $`\mu`$ represents $`x_0`$. The real and imaginary parts of their difference give an integrable vector field that lives on $`K`$. Its divergence is the unit mass at $`x_0`$ minus $`\mu`$.
* **Transport.** After smoothing, this field has a flow that carries a mass near $`x_0`$ to a mass near $`\mu`$. The mean length of the orbits is at most the integral of the length of the field.
* **Limit.** The orbits have limits of finite length. These limits have length 0 outside $`K`$. Since they start in $`K`$ and $`K`$ is closed, they never leave $`K`$.

The first theorem can also be deduced from Smirnov’s decomposition of vector fields into curves (1993). Havin and Smirnov used it in 1998 for approximation problems on sets without curves of finite length.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3786) with Claude Opus 5.6.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-peak-points-finite-paths/PROOF.md) is complete and uses no computation. **Lean status:** full. Both theorems, Proposition 3 and Lemma 4 are [formalized in Lean](FORMALIZATION.md). The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-peak-points-finite-paths/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3487).
