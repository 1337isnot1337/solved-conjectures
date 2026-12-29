# Conjugate pairs in the quartic trace criterion

Let $`Q`$ be a monic irreducible integer polynomial of degree $`N`$ with a nonreal root. For each root $`u`$, take $`z+z^{-1}=u`$ and put $`g(u)=|\log|z||`$. Write $`L=\sum_{Q(u)=0}g(u)>0`$. In the quartic trace criterion $`Q(Y)=q(Y^4-4Y^2+2)`$, this is precisely the logarithmic measure of the reciprocal lift of the original $`q`$, because each of the four traces over $`t`$ has $`g(u)=g(t)/4`$. [The quartic trace criterion](forcing-even-degree-in-lehmers-problem.md#a-bound-using-only-the-imaginary-parts-of-conjugates).

Fix the complex embedding defining conjugation $`c`$ in the splitting field of $`Q`$. The Galois group acts on unordered pairs of distinct roots. In any orbit $`\mathcal O`$, let $`e`$ be its size and let $`m`$ count its pairs of the form $`\{u,\bar u\}`$. If $`L/N\le1/16`$, then
```math
             \frac{m}{e}\le
             16\sqrt{\frac L N\log\frac N L}.                     \tag{CO1}
```
This estimate applies to each orbit separately. Let $`k`$ denote the number of conjugates of $`c`$ in the splitting group. On an orbit containing a conjugate pair, the $`k`$ conjugations send some root to its partner in sets of $`m`$ pairs each, and these sets cover the orbit. Thus $`e\le km`$. In particular
```math
            L\log(N/L)\ge\frac{N}{256 k^2}.                       \tag{CO2}
```
For any sequence with $`L\to0`$ this forces $`k/\sqrt{N/\log N}\to\infty`$. Indeed $`N\to\infty`$ by bounded-degree finiteness of the reciprocal lifts, and $`L\log(N/L)/\log N=L+L\log(1/L)/\log N\to0`$. Thus a family with $`k=O(\sqrt{N/\log N})`$ has a uniform gap. The estimate leaves open the case in which the conjugacy class grows faster.

## Positive real conjugates of a small-height unit

For a nontorsion unit $`a`$ of absolute logarithmic height $`h`$ with $`0<h\le1/16`$, let $`p`$ be the fraction of its conjugates which are positive real. Then $`p\le8\sqrt{h\log(1/h)}`$. It suffices to prove the claim for $`p>0`$. For any integer $`J\ge2`$, put
```math
 F_J(X)=\prod_{b=1}^{J-1}(1-X^b)^{J-b},\qquad T=J(J-1)/2 .
```
On the unit circle $`|F_J(X)|`$ is the absolute Vandermonde determinant on $`1,X,\ldots,X^{J-1}`$, hence at most $`J^{J/2}`$ by Hadamard. The same bound holds on the closed disk by the maximum modulus principle.

For each conjugate $`a_i`$, put $`s_i=|\log|a_i||`$ and take $`v_i=a_i`$ or $`a_i^{-1}`$ to have $`|v_i|\le1`$. The mean of $`s_i`$ is $`2h`$, since the absolute norm is one. For each $`b\ge1`$, the nonzero integer norm of $`1-a^b`$ gives $`\mathop{\mathrm{mean}}_i\log|1-v_i^b|\ge-bh`$. Weighting by $`(J-b)/T`$ and using $`\sum_{b<J}b(J-b)/T=(J+1)/3`$ yields a lower bound on the mean of $`T^{-1}\log|F_J(v_i)|`$. At a positive real conjugate, $`1-v_i^b=1-e^{-b s_i}\le J s_i`$. The mean of $`s_i`$ on that subset is at most $`2h/p`$. Jensen's inequality on the positive real subset and Hadamard's bound elsewhere give
```math
 0\le \frac{(J+1)h}{3}
       +(1-p)\frac{\log J}{J-1}
       +p\log\frac{2Jh}{p}.                                     \tag{CO3}
```
To check the constant, take $`A=\log(1/h)`$, $`x=\sqrt{A/h}`$, $`J=\lceil x\rceil`$ and $`v=\sqrt{hA}`$. Since $`h\le1/16`$, we have $`x>6`$, $`J\le1/h`$, $`J-1\ge5x/6`$ and $`h/v<1/6`$. Hence the first two terms in (CO3) total at most $`(4/9+6/5)v<2v`$. If $`p\ge8v`$, then $`2Jh/p\le7/24<e^{-1}`$ and the last term is at most $`-p`$, a contradiction. This proves the bound.

## Lifting an orbit of pairs to algebraic units

Every lift $`z`$ of a root has $`h(z)=L/(2N)`$. In fact the roots, with multiplicity, of $`P(X)=X^NQ(X+X^{-1})`$ are all the lifts and their inverses. Every conjugate of a lift occurs, and each lift is either a conjugate of any selected one or the inverse of such a conjugate. The distinct Galois orbits are therefore one orbit or two inverse orbits, and all have the same height. Summing the positive logarithms over all $`2N`$ lifts gives $`L`$.

Take $`\{u,v\}\in\mathcal O`$, and fix lifts $`z,w`$ with $`u=z+z^{-1}`$, $`v=w+w^{-1}`$. Neither $`zw`$ nor $`z/w`$ equals one since $`u\ne v`$. For a uniformly chosen automorphism $`\sigma`$ of the common splitting field of all lifts, the image unordered trace pair is uniform on $`\mathcal O`$. If it is a conjugate pair, then $`\sigma w`$ equals $`\overline{\sigma z}`$ or its inverse, so one of $`\sigma(zw),\sigma(z/w)`$ equals $`|\sigma z|^2`$. This positive real number differs from one, since $`|\sigma z|=1`$ would make $`\sigma u`$ real. A nontrivial torsion unit has no positive real conjugate. For a nontorsion choice of either product or quotient the height is at most $`L/N`$, by the sum inequality for height. Applying the positive-real estimate to both and using the union bound gives (CO1), since $`h\log(1/h)`$ increases on $`(0,1/16]`$.

A direct bound on the sum of the imaginary parts holds on the same orbit. Put $`S_{\mathcal O}=\sum_{\{u,\bar u\}\in\mathcal O}2|\Im u|`$. The product of $`(u-v)^2`$ over all unordered pairs in $`\mathcal O`$ is a nonzero rational integer. In the quartic case every root satisfies $`|u|\le2\cosh(L/4)`$. Bounding the $`e-m`$ differences off the conjugate pairs by $`4\cosh(L/4)`$ and applying the arithmetic–geometric mean inequality on the $`m>0`$ conjugate pairs gives
```math
             S_{\mathcal O}\ge m\,\bigl(4\cosh(L/4)\bigr)^{1-e/m}.
```
Here $`S_{\mathcal O}`$ is exactly the contribution of these pairs to the quartic sum of the absolute imaginary parts. All the inequalities retain the multiplicity of actual conjugate pairs within their Galois orbit.
