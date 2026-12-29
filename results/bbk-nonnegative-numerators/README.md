# Nonnegative numerators for odd q-products

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For integers $`k\ge1`$ and $`n\ge0`$ let

```math
G_{k,n}(q)=\frac{(1-q^{2k-1})(1-q^{2k+1})\cdots(1-q^{2k+2n-3})}{(1-q)(1-q^3)\cdots(1-q^{2n+1})} .
```

**Theorem.** For all $`k\ge1`$ and $`n\ge0`$ there are polynomials $`z_0,\dots,z_n`$ with nonnegative integer coefficients such that

```math
G_{k,n}(q)=\frac{z_0(q)}{1-q}+\frac{z_1(q)}{1-q^3}+\cdots+\frac{z_n(q)}{1-q^{2n+1}} .
```

This is [Conjecture 5.4](https://arxiv.org/pdf/2601.04014v1#page=16) in *On a conjecture of Andrews and Bachraoui* by Koustav Banerjee, Kathrin Bringmann and William J. Keith (January 2026). The authors arrived at it from the formulas in their proofs for $`k=5,6,7`$ and from computer data. They note that it would give another proof that a two-colour partition series of Andrews and El Bachraoui has nonnegative coefficients. That positivity itself was [proved by Chern and Wang](https://arxiv.org/abs/2601.19845) in January 2026. The $`z_j`$ depend on $`k`$ and $`n`$. No choice depending only on $`k`$ and $`j`$ can work, as $`k=1`$, $`n=0,1`$ shows.

The theorem is stronger than Conjecture 5.1 of the same paper, that every $`G_{k,n}`$ has nonnegative coefficients. It neither contains nor follows from [Conjecture 5.2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-q-product-monotonicity/README.md), but the proof uses the estimates from the proof of that conjecture.

## The proof

A telescoping sum writes $`G_{k,n}`$ as $`1/(1-q)`$ plus polynomials with nonnegative coefficients times

```math
P_{a,b}(q)=\frac{\prod_{j=1}^{a-1}(1-q^{2b+1+2j})}{\prod_{j=1}^{a}(1-q^{2j+1})},\qquad 1\le a\le n,\quad a\lt b .
```

So it is enough to split each $`P_{a,b}`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/PROOF.md) has three cases.

* **Large $`b`$.** Here $`P_{a,b}`$ is the Hilbert series of a graded ring $`L`$ of dimension 1. Filter $`L`$ by the elements killed by powers of the variables, one variable at a time. On each quotient one variable acts injectively, and dividing by it leaves a finite-dimensional space. The Hilbert series of these spaces are the numerators.
* **Other pairs.** The coefficients of $`P_{a,b}`$ increase in steps of three up to the middle degree, and near the middle they increase by a lot. There one can subtract periodic sequences with periods $`5,7,\dots,2a+1`$. A reflection law shows that what remains still increases in steps of three, and finally becomes constant.
* **48 small pairs.** Their numerators are listed in [`pairs.json`](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/pairs.json).

## Verification

The proof is written and depends on the computations below and on those of the proof of Conjecture 5.2. **Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the conjecture for positive $`k`$ when $`n\le15`$ or $`k\le17`$. It also covers two ranges where one parameter is large relative to the other. The general statement still assumes the finite check for $`16\le a\le80`$ and estimates from the first proof for $`a\ge81`$. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bbk-nonnegative-numerators/REVIEW.md) names the parts that independent readers checked, the outputs of the programs and the search for earlier work.

```sh
cd results/bbk-nonnegative-numerators
python3 tails.py                                          # about 2 minutes, needs mpmath
g++ -O3 -march=native -std=c++17 -o steps steps.cpp && ./steps 9 80      # about 16 minutes
```

The C++ program needs an x86-64 processor. Both programs end with `ALL OK` when every check passes, and a failed check gives a nonzero exit status.
