# A spectral consequence and comparison with earlier bounds

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1587) · [Diagonal-bound theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/LAZY.md)

## A test using only the extreme eigenvalues

Suppose $`A`$ is entrywise nonnegative, diagonalizable of order $`n\ge3`$, with real eigenvalues $`\lambda_1\ge\cdots\ge\lambda_n>0`$. Then
```math
    \frac{\lambda_1}{\lambda_n}\le 1+\frac1{\sqrt n}
    \qquad\Longrightarrow\qquad A^t\ge0\quad(t\ge n-2)
```
entrywise. For each $`n`$ the threshold on this class is sharp, by taking the perturbation in the diagonal-bound theorem small enough.

To prove the test, put $`b=\lambda_1`$, $`a=\lambda_n`$, and let $`\mu`$ be the mean of the eigenvalues, also the mean of the diagonal entries $`d_i`$. We have
```math
 \sum_i (d_i-\mu)^2
 \le \mathop{\mathrm{tr}}\big((A-\mu I)^2\big)
 =\sum_i(\lambda_i-\mu)^2\le n(b-\mu)(\mu-a).
```
Here the extra terms in the trace are products of opposite off-diagonal entries, and the last inequality follows by summing $`(b-\lambda_i)(\lambda_i-a)\ge0`$. By Cauchy–Schwarz on the other $`n-1`$ deviations,
```math
 b-d_i\le b-\mu+\sqrt{(n-1)(b-\mu)(\mu-a)}
       \le \tfrac{1+\sqrt n}2(b-a).
```
Indeed $`(a+b-2\mu,2\sqrt{(b-\mu)(\mu-a)})`$ has length $`b-a`$, so take its scalar product with $`(1,\sqrt{n-1})`$. The displayed ratio hypothesis gives $`b-d_i\le b/2`$. The theorem applies.

## Scope

[Han, Johnson and Paparella, Question 4.7](https://arxiv.org/pdf/1407.7059#page=7) asks about every generalized doubly nonnegative matrix. The [MF-15 record](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/matrix-functions-and-stability/MF-15/README.md) reports the sharp lower bound in every order and equality through order six. No diagonal or spectral width hypothesis appears in the question.

* The [earlier walk proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/DOMINANCE.md) reaches $`2n-4`$ under scaled row diagonal dominance and for limits of that class. The reduction to a substochastic matrix in the new proof also shows that the diagonal-bound class falls in that closure. The new threshold there is $`n-2`$.
* [Wei Xie, version 19](https://doi.org/10.5281/zenodo.25552523), Theorem 8.3, gives $`d-2`$ in the invertible case for $`\log(\lambda_1/\lambda_n)\le 2^{-256(d-1)}`$, where $`d\ge3`$ is the degree of the minimal polynomial. At simple spectrum our sufficient width for the same exponent is larger. With repeated eigenvalues Xie can give a smaller exponent. Theorem 8.4 allows more width for a larger exponent.
* The triangular sharpness mechanism is the familiar divided difference obstruction. See [Bharali and Holtz, Section 5](https://arxiv.org/pdf/math/0511325#page=6) for triangular nonnegativity preservers. The lower-bound argument here uses only the Taylor expansion at one and a perturbation.

## Checks on 27 December 2026

I checked the [earlier source survey](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/SOURCES.md), the current MF-15 catalogue, the [Zenodo series for Xie's paper](https://doi.org/10.5281/zenodo.25328628), arXiv and DataCite metadata. I searched for the authors, critical exponents, conventional powers, diagonal dominance, half the spectral radius, clustered spectra, lazy stochastic matrices and binomial powers. I checked the [main](https://github.com/1337isnot1337/solved-conjectures/tree/959c385281708efce465a4af56f6ecff502d606d) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/db4b0a7be38352054aef3716f08d9c185f406d97) trees, issues and PRs. I also checked the Omega, Principia and Open Math Agents indexes. The Omega cone inclusion question has different hypotheses. I found no earlier proof of this diagonal test in those sources. This search has limited coverage, particularly for results stated in the language of Markov chains.

An independent OpenAI Codex reader checked the proof in LAZY.md with SHA-256 `be2b5d8f57236f6c4e9b1ebb50ad6270207638a9fb8fd8a26cb8e189975009a1`. The reader checked the last-exit decomposition, the binomial estimate including a path one edge short of spanning, the beta integral and the exchange of sum and expectation, the continuity step and the sharpness example. No gap was reported. This is a written proof with no formalization.

The same reader separately checked the variance estimate and the conversion to the spectral ratio in the [research version](https://github.com/1337isnot1337/solved-conjectures/blob/58fb68b5d2c5c130d2531a41265e717b7580517b/research/gdn-powers/LAZY-SOURCES.md) at SHA-256 `6edcd15de6d510e57951f271d0a6d719d7e9d49e2dd3c68054136300cf4587ed`. The review applies to the exponent in this class. The largest possible spectral width for that exponent is unknown here.
