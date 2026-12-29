# Hegarty's conjecture on essential subsets in integer bases

An integer basis of order $`h`$ is a set of positive integers for which every sufficiently large integer is a sum of exactly $`h`$ members, with repetitions allowed, and $`h`$ is the least such positive integer. An **essential subset** is a finite set of members whose removal destroys the basis property at every order, minimal under inclusion. Let $`E(h,k)`$ be the maximum number of essential subsets of size $`k`$ in an integer basis of order $`h`$.

**Theorem.** For every fixed $`k\ge2`$, as $`h\to\infty`$,

```math
E(h,k)\sim \underline R(k)^{-k/(k+1)}
\frac{k+1}{k^2} k^{1/(k+1)}
\left(\frac{h^k}{\log h}\right)^{1/(k+1)}.
```

This proves [Hegarty's Conjecture 1.3, equation (1.9)](https://arxiv.org/pdf/0807.0463v1#page=3), with his constant defined by (2.17)–(2.18). It also answers the question of [Bienvenu, Girard and Lê, p. 3](https://ems.press/content/serial-article-files/37164?nt=1#page=3). Plagne treated the singleton case.

For $`N>k`$, let $`D_k(N)`$ be the minimum directed diameter of the cyclic group of size $`N`$ with $`k`$ generators. That is the least $`t`$ for which some set of $`k`$ nonzero residues represents every residue by a sum of at most $`t`$ terms. Hegarty's $`\underline R(k)`$ is the liminf of $`D_k(N)/(kN^{1/k})`$. The limit exists and equals $`\rho_k/k`$, where $`\rho_k`$ is the least covering radius of the standard simplex over lattices of determinant one in dimension $`k`$. This identifies the constant without requiring an explicit optimal covering in every dimension.

## Stronger estimates

Write $`p_i`$ for the $`i`$th prime and define

```math
V_k(h)=\max\left\{s\ge0:\rho_k\sum_{i=1}^s p_i^{1/k}\le h\right\},\qquad
\delta_k=\frac{1}{4(k^2-1)}.
```

The proof gives

```math
E(h,k)=V_k(h)+O_k\left(V_k(h)^{1-\delta_k}\right).
```

This holds also when sizes at most $`k`$ are counted, orders at most $`h`$ are allowed, or both. In particular, putting $`\alpha=1+1/k`$, the expansion through its first correction is

```math
E(h,k)=
\alpha\rho_k^{-1/\alpha}
\left(\frac{h^k}{\log h}\right)^{1/(k+1)}
\left(
1+\frac{\log\rho_k+\alpha+1-\log\log h}{(k+1)\log h}
+O_k\left(\frac{(\log\log h)^2}{(\log h)^2}\right)
\right).
```

## Two interval questions in prime cyclic groups

The [last question of Section 5](https://www.math.chalmers.se/~hegarty/ess_jun04_2010.pdf#page=14) has a negative answer. For some $`\eta>0`$ and all sufficiently large $`X`$, there are $`\gg X^{3/4}/\log X`$ primes in $`[X,2X]`$ for which the smallest order of a three-element basis is $`\lceil\sqrt{3p}\rceil-2`$ and **none** of the next $`\lfloor\eta(\log p)^{1/4}\rfloor`$ orders occurs. In particular $`C(p,2)=0`$ infinitely often. The [gap proof](gaps.md) uses an L-shaped diagram, a sieve over all candidate shifts and a [prime estimate in a real quadratic sector](sector.md). The proof of Conjecture 1.3 above is independent of this result.

The question about [Hegarty's Theorem 4.4](https://www.math.chalmers.se/~hegarty/ess_jun04_2010.pdf#page=11) has a positive answer. The [interval theorem](intervals.md) realizes every order between $`k\lfloor p^{1/k}\rfloor`$ and $`Cp^{1/k}`$ for every fixed $`C>k\ge2`$ and all sufficiently large primes. For three-element bases one can start at $`(\sqrt3+\epsilon)\sqrt p`$ for every fixed $`\epsilon>0`$.

## Proof and verification

* [Prime costs and overlaps](proof.md) explains why one can add diameter costs on almost all the essential sets. An extra prime gives an integer basis of the required **exact** order.
* [Cyclic diameters](diameter.md) derives the needed quantitative estimate from an effective Hecke operator bound and the simplex correspondence.
* [Prime sum inversion](expansion.md) derives the constant and correction term.
* [Finitely generated monoids](monoids.md) gives the corresponding asymptotic using the rank of the unit group or the number of minimal infinite faces.
* [Uniform bounds over infinite abelian groups](universal.md) gives both sharp exponents, removing a logarithmic loss at fixed order and matching the known upper exponent at fixed size.
* [Source comparison and checks](REVIEW.md) records attribution, the interpretation of the source, the bounded literature search and [finite examples](check.py).

This is a written proof with self-review, without independent mathematical review. The finite checks are supplementary.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) bounds $`E(h,k)`$ using the largest number of distinct primes above $`k`$ whose minimum diameters sum to at most $`h-1`$. Hegarty's asymptotic formula itself has no Lean proof.

 [Issue 1790](https://github.com/1337isnot1337/solved-conjectures/issues/1790) tracks the result.
