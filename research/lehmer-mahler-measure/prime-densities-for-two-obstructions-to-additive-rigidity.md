# Prime densities and changes of the extremal polynomial for binary power sums

Set $`n=\lceil\log_2p\rceil`$. For a multiplier $`x`$ of order at least $`n^2`$, let $`G(x)`$ be the least digit height that generates its full integer relation lattice. Let $`R(x)`$ be the least height of a relation that holds at $`x`$ and fails at $`x^{-1}`$. A word of height $`Q`$ is a difference of sums of $`Q`$ binary words. For fixed thresholds in the intervals

```math
 \frac16\le a<\frac{1-\log_2\theta}{3},\qquad
 \frac1{12}\le b<\frac{1-\log_2\lambda}{6},
```

where $`\theta=1.324717957\ldots`$ is the plastic number and $`\lambda=1.401268367\ldots`$ is the degree-six Salem number below, denote by $`A`$ the prime event that some eligible mark has $`G(x)>p^a`$, and by $`B`$ the event that some eligible mark has $`R(x)>p^b`$. Their densities in every sufficiently large dyadic interval tend to

```math
               \Pr(A)=\frac23,\qquad \Pr(B)=\frac5{12},\qquad
               \Pr(A\cap B)=\frac5{18}.
```

The two events are independent in this limit. Their witnesses at an intersection prime lie in different root sets. The same conclusions hold with the order cutoff $`n`$.

## Which polynomials can occur

The finite classification says the exponents contributed by a fixed unit polynomial $`P`$ of degree $`d`$ are $`(1-\log_2 M(P))/d`$ when positive. Reversal uses reciprocal polynomials. Away from these exponents the prime event is exactly the occurrence of a root from the finite list of qualifying polynomials at order cutoff $`n`$, up to finitely many primes. Increasing the cutoff to $`n^2`$ removes a set of dyadic density zero. For an individual polynomial this follows by counting prime divisors of the nonzero norms of $`\alpha^j-1`$ for $`j`$ up to the cutoff. [Finite classification, uniform bounds and prime densities](the-exact-worst-exponents-for-reversing-binary-power-sums.md#uniform-bounds-and-dyadic-realization)

For $`A`$, the degree bounds and the published low-degree minima used in that classification leave only degree three with $`M<\sqrt2`$. There is no equality with the lower endpoint $`a=1/6`$, since a positive power of the measure of a unit is a unit. A cubic unit of measure in $`(1,\sqrt2)`$ can be inverted and signed so exactly one conjugate is outside the circle and that conjugate is real and positive. Call it $`s=M`$. A cubic nontorsion unit has no unit-circle conjugate, since a nonreal conjugate pair there would leave a real root of absolute value one. If the norm is negative, the two other roots are real of opposite sign and their sum has magnitude less than $`1-1/s`$. The integral trace would lie strictly between one and two. For positive norm the trace $`v`$ is one of $`0,1,2,3`$ and the second elementary symmetric coefficient is $`v s-s^2+1/s`$. On $`1<s<\sqrt2`$ this expression decreases strictly from $`v`$ to $`(v+1/2)\sqrt2-2`$. The only integer possibility is $`v=0`$ and second coefficient $`-1`$. This gives $`T^3-T-1`$ and its sign and reciprocal transforms.

For $`B`$ the same degree bounds leave only reciprocal sextics of measure below $`\sqrt2`$. Degrees at least twelve give strictly less than $`1/12`$, as do degrees two, four, eight and ten by the certified minima. A reciprocal irreducible sextic has the form $`T^6+aT^5+bT^4+cT^3+bT^2+aT+1`$. If $`M\le\sqrt2`$, its coefficient bounds give $`|a|\le8`$, $`|b|\le21`$, $`|c|\le28`$. For every $`1\le k\le3`$ and $`1\le t\le32`$, the sum of the $`t`$th powers of all $`k`$-fold products of distinct conjugates has square at most $`\binom6k^2 2^t`$. Indeed each product has magnitude at most $`M`$. These are necessary integer tests and Newton's identities evaluate them exactly. Of the 41,667 coefficient triples, 61 pass. Integer division by the cyclotomic polynomials of degree at most six leaves precisely

```math
             P(T)=T^6-T^4-T^3-T^2+1,\qquad P(-T).
```

The sextic screen uses only integer arithmetic and records every coefficient and exponent range. The window comparisons below use rational intervals. The two polynomials have the required measure as the trace calculation below shows. [Replay the finite screen and both group counts](verify_prime_densities_for_additive_relations.py) · [Exhaustive low-degree measure bounds](https://doi.org/10.1080/10586458.2008.10128872)

## Computing the two densities

The plastic cubic is irreducible by the rational root test and has discriminant $`-23`$. Its splitting field has group $`S_3`$. Four of the six permutations fix at least one of the three roots. Sign and reciprocal transforms preserve the existence of a root modulo the prime.

For the sextic write $`P(T)=T^3 f(T+T^{-1})`$, where $`f(S)=S^3-4S-1`$. The cubic is irreducible and has discriminant $`229`$. Two roots lie in $`(-2,0)`$ and one lies in $`(2,3/\sqrt2)`$ by the signs at $`-2,-1,0,2,3/\sqrt2`$. The last trace gives a real reciprocal pair with larger member $`\lambda<\sqrt2`$. Each of the other pairs lies on the unit circle.

In the totally real splitting field $`K`$ of $`f`$, put $`a_i=s_i^2-4`$ for the three roots $`s_i`$. Their product is $`f(2)f(-2)=1`$. Each $`a_i`$ has a negative real conjugate, so none is a square in $`K`$. The product of two has the same square class as the remaining one. Their square classes consequently have rank two. The nonsquare also proves the sextic irreducible, since even over $`K`$ the roots above $`s_i`$ require a quadratic extension. The sextic splitting field is $`K(\sqrt{a_1},\sqrt{a_2},\sqrt{a_3})`$. Its group has order 24 and acts by permuting the three pairs and flipping an even number of them, since the product of the chosen square roots is rational. This is the whole group of even signed permutations on three coordinates, isomorphic to $`S_4`$ by its action on the four sign triples of product one. An element fixes a sextic root precisely when it fixes a pair without flipping it. Of the 24 elements, fourteen fix no root, nine fix two and one fixes all six.

The cubic and sextic splitting fields meet in $`\mathbb Q`$. A nontrivial intersection would give a nontrivial quotient of $`S_3`$ and thus a common quadratic subfield. The unique quadratic subfields are $`\mathbb Q(\sqrt{-23})`$ and $`\mathbb Q(\sqrt{229})`$, the latter already occurring in the trace cubic field's normal closure. Chebotarev applied to the resulting direct product gives the three densities. In fact the number of high-generation marks is $`0,4,12`$ with probabilities $`1/3,1/2,1/6`$. The number of high-reversal marks is $`0,4,12`$ with probabilities $`14/24,9/24,1/24`$. Multiplication by four in the cubic case and two in the sextic case counts the distinct root sets of the transforms, which are disjoint away from the prime factors of fixed nonzero resultants. [Chebotarev's density theorem](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf)

## Enlarging the binary window

Now write $`n=\lceil c\log_2p\rceil`$, with $`c\ge1`$. The line associated to a fixed measure $`m`$ and degree $`d`$ is $`(1-c\log_2 m)/d`$ while this is positive. The generating-height maximum starts on the plastic cubic line and changes directly to the degree-ten Lehmer line at $`c=2.08696\ldots`$. The reversal maximum starts on the degree-six line, moves to the degree-eight line at $`c=1.14110\ldots`$, and to the Lehmer line at $`c=1.18010\ldots`$. Both descriptions hold through at least $`c=3.50`$. In particular, at width $`\lceil3\log_2p\rceil`$ both worst exponents equal $`(1-3\log_2 M_{10})/10`$, where $`M_{10}=1.176280818\ldots`$ is Lehmer's measure.

Here any nonreciprocal polynomial of degree at least three lies below or on the plastic line whenever its exponent is positive, by Smyth's lower bound. Degree two contributes at most the golden ratio line and stays below the plastic one for $`c\ge1`$. For reciprocal degrees $`4,6,8,10`$, use the exhaustive minima $`M_4,M_6,M_8,M_{10}`$. For degrees $`12`$ through $`54`$ the measure is at least $`M_{10}`$. Degree $`56`$ and higher contribute at most $`1/56`$, below or equal to the Lehmer line up to $`c=(1-10/56)/\log_2 M_{10}>3.50`$. Imprimitive substitutions preserve measure and raise degree, so cannot improve a positive maximum over their reciprocal ancestors. The listed breakpoints follow by intersecting the remaining lines. Explicitly the crossing for degrees $`i<j`$ and the indicated measures is

```math
             \frac{j-i}{j\log_2 M_i-i\log_2 M_j}.
```

The existence of any finite width multiplier $`c`$ where the worst reversal exponent becomes zero remains open. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169) · [Boyd's low-degree tables](https://doi.org/10.1090/S0025-5718-1980-0583514-9) · [Mossinghoff, Rhin and Wu](https://doi.org/10.1080/10586458.2008.10128872)
