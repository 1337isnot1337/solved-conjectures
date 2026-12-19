# Erdős #324: many locally admissible width pairs by dilation

Erdős dot 1. Partial for $`n^4+2n`$. Call widths locally admissible if the midpoint equation has integral endpoints over every $`\mathbb Z_p`$. For reduced integers $`a>b>0`$, the ratio $`a/b`$ occurs among locally admissible widths **if and only if both $`a,b`$ are odd**. Moreover, for every $`\epsilon>0`$ and sufficiently large $`X`$, at least $`\gg_\epsilon X^{3/2-\epsilon}`$ distinct pairs $`1\le h<g\le X`$ are locally admissible. This improves the linear lower bound from a fixed ratio, but neither predicts rational points nor rules out actual collisions.

## Exact ray criterion

Write $`g=La,h=Lb`$. At $`p=2`$ the [integral local classification](dot1-quartic-fixed-width-local-classification.md) requires equal width valuations. As $`\gcd(a,b)=1`$, both must be odd. For sufficiency choose $`L=8(3n+1)`$, with $`n\ge0`$. Then $`8\mid g-h`$, the width valuations agree at 2, and at least one width is a 3-adic unit.

At any prime $`p\ge5`$ not dividing $`ab`$, the valuations are equal and the integral test passes. At $`p\mid ab`$, let $`c_p`$ be the member of $`\{a,b\}`$ prime to $`p`$. Require $`Lc_p\bmod p`$ to be in
```math
 A_p=\{m\in\mathbb F_p^\times:\text{some }x\in\mathbb F_p\text{ satisfies }x^3+m^2x+4=0\}.
```
This ensures that $`p\nmid L`$, and that the lower-valuation width passes its cubic test. The [root-cover calculation](dot1-quartic-uniform-width-sieve.md) gives $`|A_p|=2p/3+O(\sqrt p)`$; nonemptiness for large primes also follows from the genus-one cover directly. For $`p\ge17`$, omit at most three points over infinity and three over $`m=0`$; Hasse still gives strictly more than six points. For $`p=5,7,11,13`$, direct enumeration gives witnesses at 5, m=2, x=2; at 7, m=1, x=2; at 11, m=3, x=9; at 13, m=1, x=10. Thus $`|A_p|/p`$ is bounded below by a fixed positive constant. CRT proves the sufficiency and gives a union of residue classes in $`n`$ with positive density.

## Incomplete scale counts

Put $`q=\prod_{p\mid ab,\,p\ge5}p`$ and $`I_p(m)=1_{A_p}(m)`$. There is a uniform bound
```math
 \Big|\sum_{m\bmod p}I_p(m)e^{2\pi i k m/p}\Big|\ll \sqrt p\qquad(p\nmid k).
```
Indeed away from the at most six branch values and $`m=0`$, the rootful indicator is $`n_p(m)-n_p(m)(n_p(m)-1)/3`$. For each of the two terms, the twisted sum is the sum of the additive character of $`km`$ on the root curve or the ordered-distinct-root curve. Their genera are 1 and 4 and their degrees over the parameter line are 3 and 6. All poles of $`km`$ have order one because infinity is unramified, so it is not geometrically of Artin–Schreier form. [Bombieri's curve character-sum bound](https://doi.org/10.2307/2373048) gives the estimate with absolute constant; the omitted finitely many fibers cost $`O(1)`$.

Let $`w(n)=\prod_{p\mid q}I_p(8(3n+1)c_p)`$, of mean $`\rho_q=\prod_{p\mid q}|A_p|/p`$ modulo $`q`$. For $`k\not\equiv 0\bmod q`$ put $`d=\gcd(k,q)`$. The CRT factorization of the Fourier coefficient yields
```math
 |\widehat{w}(k)|\le C^{\omega(q)}\sqrt{qd}
```
in the unnormalized Fourier convention: use the bound $`\sqrt p`$ times a constant when $`p\nmid k`$ and $`p`$ when $`p\mid k`$. Completing over any interval of $`M`$ consecutive integers, group nonzero frequencies by $`d`$ and write $`k=dj`$. The interval Fourier factors are at most $`O(q/\min(k,q-k))`$. After dividing by $`q`$, the sum of contributions in the group is $`O(C^{\omega(q)}\sqrt{q/d}\log(2q))`$. Summing over $`d\mid q`$ gives error $`O_\eta(q^{1/2+\eta})`$ for each $`\eta>0`$, since fixed constants to the power $`\omega(q)`$, the divisor count, and the logarithm grow subpolynomially. Consequently
```math
 \sum_{n\in I}w(n)=M\rho_q+O_\eta(q^{1/2+\eta}),\qquad
 \rho_q\gg_\eta q^{-\eta}.
```
For $`q=1`$, the same assertion holds with mean 1 and no error.

## Lower bound in the full width box

Take $`B=\lfloor X^{1/2-\delta}\rfloor`$ for a small fixed $`\delta>0`$ and take all coprime odd $`1\le b<a\le B`$. There are $`\gg B^2`$ such ratios, by Möbius inversion on odd primes. For each take all $`0\le n< M=\lfloor X/(24B)\rfloor`$; then $`La\le X`$. Uniformly $`q\le B^2`$, so the main term in the scale count is $`\gg_\eta (X/B)B^{-2\eta}`$, whereas the error is $`O_\eta(B^{1+2\eta})`$. For $`\eta`$ sufficiently small relative to $`\delta`$ the main term dominates. The resulting pairs are distinct because the ratio is in lowest terms and the scale is the actual gcd. Summing gives $`\gg_\eta X B^{1-2\eta}`$; choosing $`\delta,\eta`$ sufficiently small in terms of $`\epsilon`$ gives the claimed $`X^{3/2-\epsilon}`$ lower bound. The upper sieve of the preceding checkpoint remains $`O(X^2/(\log X)^{2/3})`$; a matching-order result is not established.
