# How much can a polynomial extension raise the absorbing number?

Claude and Cinna Davis · 27 December 2026

A proper ideal $`I`$ of a commutative ring $`R`$ is *n-absorbing* if every product of $`n+1`$ elements that lies in $`I`$ has $`n`$ factors whose product already lies in $`I`$. The least such $`n`$ is the absorbing number $`\omega_R(I)`$. A prime ideal has absorbing number 1.

[Anderson and Badawi](https://doi.org/10.1080/00927871003738998) conjectured that $`I`$ and $`I[X]`$ always have the same absorbing number. **This was disproved by [Peng, Tao, Wang and Yu](https://github.com/Pengbinghui/pipeline-math/blob/7d53ba2bd68f6bb336f758fe1534664cd2c83f82/papers/absorb.pdf) on 27 June 2026**, with a [Lean formalization](https://github.com/Pengbinghui/pipeline-math/tree/main/lean/problem-30c-formalization). For every $`n\ge3`$ they give an example in which the number rises from $`n`$ to $`n+1`$. They write that they do not know whether the difference can exceed 1, or whether it can be arbitrarily large ([Remark 2.15](https://github.com/Pengbinghui/pipeline-math/blob/7d53ba2bd68f6bb336f758fe1534664cd2c83f82/papers/absorb.pdf#page=9)).

This supplement answers both questions.

**Theorem.** If $`2\le\omega_R(I)=n\lt\infty`$, then
```math
n\le\omega_{R[X]}(I[X])\le2n-2.
```
For every $`n\ge2`$ all values $`n,n+1,\ldots,2n-2`$ occur. The same bound holds for polynomial rings in several variables.

So the difference is unbounded, and its largest value for given $`n`$ is $`n-2`$.

## Idea

Over a finite field with $`q`$ elements the polynomial $`(X-X^q)^{m-1}`$ is not zero, but it vanishes at every point to order $`m-1`$. The examples are built so that a product of $`m`$ polynomials equals this polynomial times an element $`w`$. A product of $`m`$ constants that is a multiple of $`w`$ then contains the factor $`t^{m-1}`$, where $`t`$ is a prime element with residue field $`\mathbb F_q`$. In $`R[X]`$ this factor is missing, and $`m-1`$ more elements are needed to reach zero.

For the upper bound, only the finitely many associated primes with finite residue ring cause a loss. At the other primes one can replace $`X`$ by a suitable element of $`R`$. B. H. Neumann’s lemma on coverings of a group by cosets makes the choices possible for all these primes at once.

## Proof and checks

- [Examples](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/absorbing-number-polynomials/PROOF.md) with $`\omega_{R[X]}(I[X])\ge2n-2`$.
- [Upper bound and all values between](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/absorbing-number-polynomials/BOUND.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/absorbing-number-polynomials/REVIEW.md).
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/absorbing-number-polynomials/check.py) for the examples with two and three factors over $`\mathbb F_2[t]`$. Run `python3 -I check.py`. The proof does not depend on it.

There is no Lean verification of this supplement.
