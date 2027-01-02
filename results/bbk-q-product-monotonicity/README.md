# Positivity of differences of odd q-products

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For integers $`k\ge1`$ and $`n\ge0`$ let

```math
G_{k,n}(q)=\frac{(1-q^{2k-1})(1-q^{2k+1})\cdots(1-q^{2k+2n-3})}{(1-q)(1-q^3)\cdots(1-q^{2n+1})} .
```

**Theorem.** If $`n\ge1`$ and $`k\ge n+1`$, then every coefficient of the power series $`G_{k,n}-G_{k+1,n-1}`$ is nonnegative.

This is [Conjecture 5.2](https://arxiv.org/pdf/2601.04014v1#page=16) in *On a conjecture of Andrews and Bachraoui* by Koustav Banerjee, Kathrin Bringmann and William J. Keith (January 2026). They show that it implies their Conjecture 5.1, that every $`G_{k,n}`$ has nonnegative coefficients. So both conjectures hold.

The paper writes a series of Andrews and El Bachraoui for two-colour partitions as $`F_{k,1}(q)=\sum_{n\ge0}q^{n+1}G_{k,n}(q)`$. Positivity of the whole sum was a separate conjecture, which Chern and Wang [proved in January 2026](https://arxiv.org/abs/2601.19845). They first rewrite the sum with other summands, so their proof does not decide the sign of the coefficients of a single $`G_{k,n}`$. Up to the factor $`1/(1-q^{2n+1})`$, each $`G_{k,n}`$ is a [quotient of two q-binomial coefficients](https://arxiv.org/pdf/2601.04014v1#page=16).

## The proof

Cancelling common factors turns the difference into $`q^{2n+1}(1+q+\cdots+q^{2k-2n-3})P_{n,k-1}(q)`$ with

```math
P_{a,b}(q)=\frac{\prod_{j=1}^{a-1}(1-q^{2b+1+2j})}{\prod_{j=1}^{a}(1-q^{2j+1})} .
```

For $`k=n+1`$ the difference is zero. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/PROOF.md) shows that $`P_{a,b}`$ has nonnegative coefficients for all $`1\le a\le b`$ except $`a=b=2`$, where the coefficient of $`q^7`$ is $`-1`$. It has three parts.

* **Large $`b`$.** If $`b\ge a^2+3a`$, then $`P_{a,b}`$ is the Hilbert series of a graded ring, a polynomial ring modulo a regular sequence. Dimensions are nonnegative.
* **Small $`a`$.** The coefficients satisfy a reflection law about their middle degree and are periodic afterwards. For $`a\le80`$ this leaves finitely many coefficients, which a program computes exactly.
* **The rest.** For $`a\ge81`$ and $`b\lt a^2+3a`$ a saddle point estimate with explicit constants shows that the coefficients increase in steps of three up to the middle. The reflection law handles the upper half.

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both conjectures and Theorem 2 without assuming a published result, and the Lean kernel carries out its finite computations. The written proof depends on the computations below. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/REVIEW.md) names the parts that independent readers checked, the outputs of the programs and the search for earlier work.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4041](https://github.com/1337isnot1337/solved-conjectures/pull/4041).

```sh
cd results/bbk-q-product-monotonicity
python3 small.py                                          # a few seconds
python3 phi.py                                            # a few seconds, needs mpmath
python3 cert.py                                           # a few seconds, needs mpmath
g++ -O3 -march=native -std=c++17 -o low low.cpp && ./low 81 2631 5264    # about 2 minutes
g++ -O3 -march=native -std=c++17 -o rect rect.cpp && ./rect 6 80         # about 25 minutes
```

The C++ programs need an x86-64 processor. All programs except `small.py` end with `ALL OK` when every check passes. `small.py` prints the single negative case. A failed check gives a nonzero exit status.
