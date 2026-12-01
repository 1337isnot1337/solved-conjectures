# Prime degrees with root-count variance one

**Partial theorem.** For each prime $`q>3`$ congruent to 3 or 11 modulo 14, the Galois group of $`F_q(T)=\prod_{j=1}^q(T+j)-1`$ acts doubly transitively on its roots. In particular, for any finite set of $`N`$ such prime degrees, the sum of the root counts has mean $`N`$ and variance exactly $`N`$ in the Chebotarev distribution. Both statements are unconditional.

## A certificate at the prime 2

Write $`q=2k+1`$ and $`Z=T+1`$. In characteristic 2 the polynomial becomes

```math
Z^{k+1}(Z+1)^k-1.
```

It has no roots in the two-element field. Its derivative can vanish only at 0 or 1, because just one of $`k,k+1`$ is odd. Hence its reduction is squarefree.

In the field of eight elements take $`a^3=a+1`$. The nonzero elements form the cyclic group of order seven and $`a`$ generates it. Both $`Z=a`$ and $`Z=a+1=a^3`$ give $`Z(Z+1)=a^4`$. The equation is $`Z[Z(Z+1)]^k=1`$. It holds at the first choice when $`k\equiv5\pmod7`$, and at the second when $`k\equiv1\pmod7`$. These are exactly the two asserted congruence classes for $`q`$. Thus the reduction has an irreducible factor of degree three and no linear factor.

Since the reduction is squarefree, its factor degrees are the cycle lengths of a Frobenius element on the roots of $`F_q`$. This element has no fixed points and has a 3-cycle among its cycles. As $`q>3`$, it cannot be a single $`q`$-cycle.

Irreducibility gives a transitive action of prime degree. By Burnside's prime-degree theorem, a transitive group of this degree which is not doubly transitive acts, in a suitable numbering, by affine maps over the field of $`q`$ elements. Every fixed-point-free affine map there is a nonidentity translation and is a single $`q`$-cycle. Our Frobenius element excludes this possibility. [Müller’s proof of Burnside’s theorem](https://arxiv.org/abs/math/0310200)

## Consequences for collisions

The two orbits on ordered pairs of roots are the diagonal and its complement. Hence the root count $`R_q`$ has second moment 2, first moment 1 and variance 1. Distinct prime degrees have zero covariance by the [coprime-degree argument](missing-in-density.md). For the sum $`S_N`$ over any $`N`$ degrees in these progressions, Chebyshev therefore gives

```math
\Pr\big(\lvert S_N-N\rvert\ge t\big)\le\frac{N}{t^2}.
```

For fixed $`N`$ this is a bound on natural prime density. In particular the upper density of primes missing fewer than $`N/2`$ residues is at most $`4/N`$, using the distinct repeat positions in the earlier lemma. For a rate in terms of the size of the prime one needs estimates uniform in the degrees.
