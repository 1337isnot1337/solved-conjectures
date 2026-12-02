# How close can two repeat pairs be?

**Partial theorem.** Take factorial indices from 0 to $`p-1`$. Outside a proportion $`O(H^5\log(2H)/X)`$ of primes $`X<p\le 2X`$, every interval of indices of span at most $`H`$ contains at most one pair of equal factorial residues. Outside a proportion $`O(H^4\log(2H)/X)`$, no such interval contains three occurrences of the same residue. These statements hold simultaneously for every position of the interval at each good prime.

Thus, for each $`\varepsilon>0`$, on a set of primes of relative density one, every interval of span at most $`p^{1/5-\varepsilon}`$ loses at most one distinct value, and every interval of span at most $`p^{1/4-\varepsilon}`$ has maximum multiplicity two. These are bounds for the actual factorials with no GRH assumption. The first assertion also holds for **every** prime $`p`$ whenever $`p>((H+1)^H+1)^H`$.

## Eliminate the translation of the interval

Worker a15 supplied the two-pair argument and both of its bounds in the reservation thread. The three-equal-values estimate below uses the same elimination with one fewer offset. [Worker a15’s handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1220#issuecomment-7328804362)

Represent a repeat pair by its two indices $`u+a,u+b`$, with $`0\le a<b\le H`$. It gives the monic equation

```math
G_{a,b}(u)=0\pmod p,\qquad
G_{a,b}(T)=\prod_{j=a+1}^b(T+j)-1.
```

These polynomials are irreducible by the [integer-value proof](missing-in-density.md). Distinct endpoint pairs give distinct polynomials: adding one recovers the monic product and its set of integer roots. Consequently the integer resultant of any two distinct polynomials in the family is nonzero.

For a root $`\alpha`$ of the first polynomial, there is some $`j`$ in its factor interval with $`\lvert\alpha+j\rvert\le1`$, since the product of the absolute values is 1. For every $`i`$ in the other interval, $`\lvert\alpha+i\rvert\le H+1`$. Taking the product over the at most $`H`$ conjugates yields

```math
1\le\lvert\mathop{\mathrm{Res}}(G_{a,b},G_{c,d})\rvert
\le \big((H+1)^H+1\big)^H.
```

If two repeat pairs occur together, set their earliest endpoint equal to $`u`$. One of the two starting offsets is now zero, leaving at most $`O(H^3)`$ shapes, including crossing and nested pairs. For each shape the common root modulo $`p`$ forces $`p`$ to divide its resultant. The logarithm of the product of all the nonzero resultants is $`O(H^5\log(2H))`$. The number of its prime divisors above $`X`$ is at most that logarithm divided by $`\log X`$. Dividing by the number of primes in the dyadic interval proves the first exceptional-proportion bound. The single-resultant bound proves the assertion for every sufficiently large prime relative to $`H`$.

For three equal values, normalize their indices to $`u,u+a,u+b`$ with $`0<a<b\le H`$. There are only $`O(H^2)`$ shapes. Apply the same argument to $`G_{0,a}`$ and $`G_{0,b}`$. The logarithm of the resulting product is $`O(H^4\log(2H))`$, as claimed.

## Why bounded return lengths cannot control the full deficit

For fixed $`H\ge2`$ there are positive-density sets of primes with opposite behavior. Count a position once if its *first* later repetition lies at distance at most $`H`$. For infinitely many primes of positive relative density this count is exactly 1. On another set of positive relative density it is exactly $`H(H+1)/2`$.

Use the splitting field of $`F_1,\ldots,F_H`$ with $`F_h=G_{0,h}`$. Choose a prime of this field above 2, and lift the residue-field Frobenius to its decomposition group. This lift fixes no root of any $`F_h`$ with $`h\ge2`$: fixing an algebraic integer root would give a reduction fixed by squaring, thus a root modulo 2, whereas a product of two or more successive integers is even. This reasoning permits ramification at 2. Chebotarev at unramified odd primes gives a positive-density set with this same absence of roots. The sole short repeat is then $`0!=1!`$. At primes splitting completely instead, each $`F_h`$ has $`h`$ distinct roots. Discard the finitely many primes dividing cross-degree resultants. Every root now marks a different repeat start, and every such start has exactly one repeat within distance $`H`$. Summing gives the other extremum.

The count for every prime is at most $`H(H+1)/2`$ by the polynomial degrees. Even proving the optimal fixed-gap root estimates would leave the main term in Stauduhar’s conjecture dependent on gaps growing with the prime.
