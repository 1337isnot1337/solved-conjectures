# Pell exponents force primes in all three columns

**Partial theorem.** Suppose two positive starts $`x,y`$ have equal radicals at offsets zero, one and two. Set $`R=\mathrm{rad}(x(x+2))`$ and let $`s`$ be the squarefree part of $`y(y+2)`$. For the fundamental positive integer solution $`t+u\sqrt{s}`$ of the Pell equation with coefficient $`s`$, there is a unique $`J\ge1`$ with

```math
y+1=\frac{\alpha^J+\alpha^{-J}}2,\qquad \alpha=t+u\sqrt{s}.
```

For **each** divisor $`r\ge7`$ of $`4J`$ there is a distinct odd prime $`p_r`$ of the three terms starting at $`x`$. Either row can be used as the given input.

| Condition on $`r`$ | Multiple of $`p_r`$ |
| --- | --- |
| $`r\mid J`$ | $`x`$ |
| $`r\mid 2J`$ and $`r\nmid J`$ | $`x+2`$ |
| $`r\mid 4J`$ and $`r\nmid 2J`$ | $`x+1`$ |

One has $`r\mid p_r-1`$ or $`r\mid p_r+1`$. In the middle column $`r\mid p_r-(-1/p_r)`$, with the Legendre symbol on the right. In particular, if $`J\ge7`$, three distinct primes in the three prescribed terms must support orders $`J,4J,2J`$ respectively. This tests the same exponent against every term even when $`y`$ is arbitrarily large.

## Recovering the exponent from the outer supports

We have $`s\mid R`$, $`s>1`$ and $`f=R/s`$ is squarefree. Consider the finite ring $`(\mathbb Z/p\mathbb Z)[Z]/(Z^2-s)`$ at each $`p\mid f`$. Let $`r_p`$ be the least positive $`k`$ for which $`\alpha^k`$ has zero coefficient of $`Z`$, taking $`\alpha=t+uZ`$. Then

```math
J=\mathop{\mathrm{lcm}}_{p\mid f}r_p ,
```

where the empty least common multiple is one. The powers with scalar reduction form a subgroup of the infinite cyclic group of powers of $`\alpha`$, so the exponents at $`p`$ are exactly the multiples of $`r_p`$. A positive power lies in $`\mathbb Z[f\sqrt{s}]`$ precisely when its exponent is a multiple of the displayed least common multiple. By the [Størmer argument](pell-squareclasses.md), $`y+1`$ is the trace divided by two of the *fundamental* positive solution with coefficient $`R^2/s=f^2s`$. Its exponent is therefore the first such exponent. This includes $`p=2`$ without requiring the ring there to be a field.

## A primitive prime of prescribed order

Here is a specialization of the primitive-divisor argument for real Lehmer sequences. A proof is included to ensure that the prime is unramified and has the exact order needed for the allocation. The corresponding real Lehmer pair is $`\sqrt{\alpha},1/\sqrt{\alpha}`$. [Yabuta on Carmichael and Ward, pp. 439–443](https://www.fq.math.ca/Scanned/39-5/yabuta.pdf) · [Bilu, Hanrot and Voutier](https://doi.org/10.1515/crll.2001.080)

For any $`t\ge2`$, let $`\alpha=t+\sqrt{t^2-1}`$. For $`r\ge7`$ put $`F_r=\alpha^{-\varphi(r)/2}\Phi_r(\alpha)`$, using the cyclotomic polynomial. This is a positive rational integer. It is an algebraic integer fixed by the conjugation $`\alpha\mapsto\alpha^{-1}`$, by reciprocity of $`\Phi_r`$. Möbius inversion of the cyclotomic factorization implies

```math
\log F_r\ge \frac{\varphi(r)}2\log\alpha-\frac12 .
```

Indeed the total absolute error from the factors $`1-\alpha^{-d}`$ is at most $`\sum_{d\ge1}\alpha^{-d}/(1-\alpha^{-d})\le\alpha/(\alpha-1)^2=1/(2t-2)`$. If $`P`$ is the largest prime divisor of $`r`$, then $`\varphi(r)\ge P-1`$. For $`P\ge5`$ the estimate gives $`F_r>P`$, using $`\alpha\ge2+\sqrt3`$. For $`P\le3`$, use $`\varphi(r)\ge4`$ for $`r\ge7`$ to reach the same conclusion.

We show that the primes of $`r`$ can contribute at most $`P`$ to $`F_r`$. Suppose $`p\mid\gcd(r,F_r)`$ and write $`r=p^a b`$ with $`p\nmid b`$. Reduction of $`\Phi_r`$ modulo $`p`$ shows that $`\alpha`$ has exact order $`b`$ in the residue field of a prime ideal over $`p`$, since $`\Phi_r(X)\equiv\Phi_b(X)^{\varphi(p^a)}\pmod p`$. The roots $`\alpha,\alpha^{-1}`$ of $`X^2-2tX+1`$ are either in the prime field or are exchanged by Frobenius. Thus $`b`$ divides $`p-1`$ or $`p+1`$. At $`p=2`$ the root is one, so $`b=1`$. It follows that $`p=P`$.

Normalize the valuation $`v`$ at the prime ideal by $`v(p)=1`$. If $`v(w-1)>1/(p-1)`$ then binomial expansion gives $`v((w^p-1)/(w-1))=1`$. We apply this to $`w=\alpha^{bp^{a-1}}`$. For $`p\ge5`$, $`v(\alpha^b-1)\ge1/2`$ since the field has degree two. For $`p=3`$ the same starting valuation suffices after one cubing. If $`a=1`$ and $`3`$ ramifies, the root reduces to $`1`$ or $`-1`$, giving $`r=3`$ or $`6`$, already excluded. At an unramified prime over $`3`$ the starting valuation is at least one. At $`p=2`$ we have $`b=1`$, $`a\ge3`$, and two squarings starting at valuation at least $`1/2`$ give valuation at least two. These claims about powering follow directly from the binomial formula. Since $`\Phi_r(X)`$ divides $`\Phi_{p^a}(X^b)`$ in $`\mathbb Z[X]`$, this proves $`v_p(F_r)\le1`$.

As $`F_r>P`$, it has a prime divisor $`p_r\nmid r`$. Reduction of $`\Phi_r`$ now gives exact order $`r`$ for $`\alpha`$. This prime is odd and does not divide $`t^2-1`$, since at two or at a repeated root the order is at most two. The order is the same at every prime ideal over $`p_r`$, as the two possible roots are inverses. Thus different required orders give distinct rational primes.

## Assigning the primes

For $`r\mid J`$ the element $`\alpha^J`$ is one modulo $`p_r`$, so $`y+1\equiv1`$. For $`r\mid 2J`$ but $`r\nmid J`$ it is minus one, so $`y+1\equiv-1`$. For $`r\mid 4J`$ but $`r\nmid 2J`$ it has order four, so its trace is zero. The termwise radical equalities transfer the corresponding primes to row $`x`$. In the trace-zero case $`s`$ is minus a nonzero square modulo $`p_r`$, from $`(y+1)^2-sv^2=1`$. Frobenius fixes $`\alpha`$ when $`s`$ is a square and takes it to $`\alpha^{-1}`$ otherwise, proving the more precise middle-column congruence.

The theorem restricts the possible squarefree parts $`s`$ using only row $`x`$. It leaves a specific difficulty at $`J=1`$, when there are no required orders above six. Bennett's uniqueness theorem for three prescribed absolute square classes also leaves this difficulty, since two matching radical triples can a priori have different absolute square classes. [Bennett, Theorem 1.2](https://personal.math.ubc.ca/~bennett/paper14.pdf)
