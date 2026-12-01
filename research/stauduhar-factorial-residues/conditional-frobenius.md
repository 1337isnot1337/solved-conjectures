# Exponentially few primes with few short repeat lengths

**Partial theorem.** Put $`L=\log\log X`$. There are positive absolute constants $`a,b`$ such that the proportion of primes $`X<p\le2X`$ missing fewer than $`a\sqrt L/\log L`$ factorial residues is at most

```math
O\!\left(\exp\left(-b\frac{\sqrt L}{\log L}\right)\right).
```

This is unconditional. The [larger typical lower bound](unconditional-rate.md) has a weaker exceptional-proportion estimate. Here a repeat at a new length remains likely even after all Frobenius information at the smaller selected lengths is specified.

## A conditional fixed-point count

Order the primes $`q>3`$ congruent to 3 or 11 modulo 14 increasingly. For a finite initial segment, take a uniform random automorphism of the compositum of their splitting fields. At a stage $`q`$, write $`M`$ for the compositum of the previously exposed splitting fields, $`E`$ for the splitting field of $`F_q`$, and $`G`$ for the Galois group of $`E`$ over the rationals. The degree of $`M`$ divides the product of the earlier factorials $`r!`$, hence is coprime to $`q`$.

Conditional on a specified automorphism of $`M`$, the automorphism of $`E`$ is uniform on a coset of the normal subgroup $`K=\mathop{\mathrm{Gal}}(E/(E\cap M))`$ in $`G`$. Indeed the kernel of restriction to $`M`$ maps onto $`K`$, and all fibres have the same size. The index of $`K`$ in $`G`$ divides the degree of $`M`$. It is coprime to $`q`$. Since $`G`$ acts transitively on $`q`$ roots, $`q`$ divides its order and also the order of $`K`$. An element of order $`q`$ in $`K`$ is a full cycle, so $`K`$ is transitive.

In fact $`K`$ is doubly transitive. Otherwise Burnside's prime-degree theorem puts $`K`$ inside an affine group of order $`q(q-1)`$. Its translation subgroup of order $`q`$ would be its unique Sylow $`q`$-subgroup, hence characteristic in $`K`$ and normal in $`G`$. The normalizer in the symmetric group of a regular cyclic group of prime order is its affine group: in cyclic coordinates a normalizing permutation satisfies $`f(x+1)=f(x)+c`$ for fixed nonzero $`c`$. This would put $`G`$ in the affine group, contradicting the [modulo-2 certificate](double-transitivity.md).

For any fixed coset $`gK`$ and root $`z`$, the fraction of $`k\in K`$ with $`gkz=z`$ is $`1/q`$. For an ordered pair of distinct roots it is $`1/(q(q-1))`$. Thus the number $`R_q`$ of fixed roots has conditional first moment 1 and conditional second factorial moment 1. Cauchy–Schwarz yields

```math
\Pr(R_q>0\mid\text{all earlier restrictions})\ge\tfrac12.
```

If $`Z`$ counts the successful degrees in any selected initial segment of size $`N`$, iteration gives $`\mathbf E\,3^{-Z}\le(2/3)^N`$. Markov's inequality gives

```math
\Pr(Z\le N/4)\le\left(2/3^{3/4}\right)^N
```

with base strictly below 1. No assumption about disjoint quadratic subfields or statistical independence enters this conditional estimate.

## Uniform prime counts

Take the selected degrees up to $`Y=\eta\sqrt L`$ for a sufficiently small positive absolute $`\eta`$. Let $`T`$ be the full compositum and $`d=[T:\mathbb Q]`$. The elementary degree bound gives

```math
\log d \le \sum_{q\le Y}\log(q!)\ll Y^2,
```

where the sum is over primes and we used $`\sum_{q\le Y}\log q\ll Y`$. We also have $`\log|d_T|\ll d(\log d+Y^3\log(2Y))`$. To see this, adjoin each root of every selected polynomial in succession. At each step take a power basis up to the relative degree minus one. Multiplication of the bases gives a rational basis of integral elements. Every conjugate of every root has size at most $`Y+1`$, and the total exponent in a basis monomial is at most $`\sum_{q\le Y}q^2\le Y^3`$. Hadamard's inequality applied to the embedding matrix proves the discriminant bound.

Take $`\eta`$ small enough that $`\log(|d_T|d^d)\le(\log X)^{1/2}`$ for large $`X`$. The uniform Chebotarev estimate of Thorner and Zaman now applies at $`2X`$ to each conjugacy class. The main term for any class is bounded by twice its group proportion times $`\mathop{\mathrm{Li}}(2X)`$, even in the presence of an exceptional zero. Its relative error is uniformly bounded in this range. Summing over the conjugacy classes with $`Z\le N/4`$ and dividing by the number of primes in the dyadic interval gives an exceptional proportion $`O((2/3^{3/4})^N)`$. The discriminant bound even gives $`|d_T|<X`$ eventually. The product of the individual polynomial discriminants and of the pairwise resultants has logarithm $`O(Y^4\log(2Y))<\log X`$, so no prime in the interval is exceptional for the collision bookkeeping. [Thorner–Zaman, Theorem 1.1](https://arxiv.org/abs/1803.02823)

For all remaining primes, each of the more than $`N/4`$ successful lengths produces a different nonlast factorial position. Finally $`N\asymp Y/\log Y\asymp\sqrt L/\log L`$, which gives the stated constants.
