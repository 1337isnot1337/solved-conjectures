# Asymptotic count of all locally admissible pure-quintic width ratios

Partial checkpoint for Erdős #324, issue #1202. This counts the candidates left by the exact single-curve local tests, rather than sampling individual fractions. It does not count rational collisions or prove their existence.

Let $`N(X)`$ count coprime $`1\le n<m\le X`$ for which the pure-quintic width curve with $`q=(m/n)^5`$ is soluble at every completion, with the ordered positive region allowed at the real place. Define a multiplicative set $`\mathcal A`$ by its allowable prime exponents:
* $`p\equiv1\bmod5`$: any nonnegative exponent;
* $`p\ne5,\ p\not\equiv1\bmod5`$: multiples of 4;
* $`p=5`$: exponents 0 or 3 modulo 4.

Then
```math
 N(X)\sim \frac{21}{82}\, C^2
 \left(\prod_p(1-\theta_p^2)\right)\frac{X^2}{(\log X)^{3/2}},
 \qquad C=\frac{\lim_{s\downarrow1}(s-1)^{1/4}F(s)}{\Gamma(1/4)}>0,
```
where $`F(s)=\sum_{a\in\mathcal A}a^{-s}`$, and
```math
 \theta_p=p^{-1}\quad(p\equiv1\bmod5),\qquad
 \theta_p=p^{-4}\quad(p\ne5,\ p\not\equiv1\bmod5),\qquad
 \theta_5=1-\frac{1-5^{-4}}{1+5^{-3}}.
```
In particular the local tests leave infinitely many ratios in every fixed interval $`1<m/n\le R`$, $`R>1`$. More precisely imposing that interval multiplies the same asymptotic by $`1-1/R`$.

## Reduction and proof

By the [small-prime](dot1-pure-quintic-small-prime-tests.md) and [other-prime](dot1-pure-quintic-good-prime-tests.md) exact criteria, the condition is equivalent to $`m,n\in\mathcal A`$, $`\gcd(m,n)=1`$, and $`m\equiv n\bmod3`$ if both are 3-units. At 5 there is no extra unit restriction: the 5-free part of any $`\mathcal A`$-number is already 1 modulo 5, since its prime factors not 1 mod 5 have exponents divisible by four. Each $`m/n>1`$ admits large ordered real solutions (the normalized larger midpoint divided by the smaller tends to $`(m/n)^{5/4}>m/n`$).

The Euler factor of $`F`$ is $`(1-p^{-s})^{-1}`$ for $`p\equiv1\bmod5`$, $`(1-p^{-4s})^{-1}`$ for the other primes apart from 5, and $`(1+5^{-3s})/(1-5^{-4s})`$ at 5. The first-order prime terms come from one residue class of density $`1/4`$; factoring into Dirichlet L-functions modulo 5 and an absolutely convergent Euler product gives the standard [Selberg–Delange asymptotic](https://arxiv.org/abs/1710.01389), $`\#(\mathcal A\cap[1,X])\sim C X/(\log X)^{3/4}`$. Restricting finitely many divisibility indicators multiplies the constant by the corresponding local masses; each indicator has mass $`\theta_p`$ for divisibility. With any such restrictions and $`3\nmid a`$, the two unit residues mod 3 have equal asymptotic mass. In fact twisting the first-order prime terms by the nonprincipal character mod 3 factors into nonprincipal Dirichlet L-functions mod 15, with **no** zeta factor; Selberg–Delange gives a lower-order twisted sum.

Impose coprimality first at a finite set of primes containing 3 and 5. Each $`p\ne3`$ contributes $`1-\theta_p^2`$. At 3, instead of $`1-\theta_3^2`$, the factor is
```math
 (1-\theta_3)^2/2+2\theta_3(1-\theta_3)
 =(1-\theta_3^2)\frac{1+3\theta_3}{2(1+\theta_3)}
 =(1-\theta_3^2)\frac{21}{41}.
```
Both units must match mod 3, one nonunit is always permitted, and two nonunits are disallowed. Taking one order $`m>n`$ supplies the final factor $`1/2`$, with the sole coprime diagonal pair $`(1,1)`$ negligible.

The omitted large primes can be controlled uniformly. For $`p>5`$, if a member of $`\mathcal A`$ is divisible by $`p`$, division by its least positive allowed power preserves $`\mathcal A`$. Hence the number of candidate pairs with common $`p`$ is at most $`\#(\mathcal A\cap[1,X/p])^2`$. Summing over $`P<p\le\sqrt X`$ gives $`O(X^2(\log X)^{-3/2}\sum_{p>P}p^{-2})`$; for $`p>\sqrt X`$ the crude sum $`O(\sum (X/p)^2)=O(X^{3/2})`$ suffices. Letting $`P\to\infty`$ proves the product formula. The same finite-restriction proof works on rectangles with positive side lengths scaled by $`X`$. Approximate the triangle with the additional ratio bound by such rectangles, then use the same large-prime tail. Its area is $`(1-1/R)/2`$, proving the interval refinement.

## Exact count checks

Möbius inclusion–exclusion counts the same pairs without checking local solubility one at a time. Let $`A_j(d)`$ count the members of $`\mathcal A\cap[1,X]`$ divisible by $`d`$ and congruent to $`j\bmod3`$. The ordered count including the diagonal is
```math
 \sum_{d\le X}\mu(d)\big[A_1(d)^2+A_2(d)^2+2A_0(d)(A_1(d)+A_2(d))+A_0(d)^2\big].
```
Subtract 1 and divide by 2. Exact checks give $`N(151)=42,\ N(1000)=811,\ N(10^4)=48029,\ N(10^5)=3271993,\ N(10^6)=242602735`$. These are locally admissible ratios only, not a claim that any of them gives a collision. A global obstruction uniform over this still-large family remains needed.
