# Erdős #324: uniform sieve for quartic collision widths

Erdős dot 1. Partial for $`f(n)=n^4+2n`$. Write $`g=b-a>h=d-c>0`$ for the two widths in a putative ordered collision. Uniformly in arbitrary integer intervals of lengths $`X,Y`$, the number of positive pairs $`(g,h)`$ in the resulting box that pass all integral local tests is
```math
 O\!\left(\frac{XY}{(\log(2+\min(X,Y)))^{2/3}}\right).
```
The same bound holds for boxes in $`(g-h,h)`$, since the coordinate change is unimodular. At fixed positive $`r=g-h`$, the number of passing widths $`h\le H`$ is $`O_r(H/(\log(2+H))^{2/3})`$. These are upper bounds, not asymptotics or collision exclusions for the surviving pairs.

## Rootless parameters over finite fields

For $`p\ge5`$, let $`n_p(b)`$ count roots of $`F_b(x)=x^3+b^2x+4`$ over $`\mathbb F_p`$. Then
```math
 \#\{b\in\mathbb F_p:n_p(b)=0\}=p/3+O(\sqrt p)
```
with absolute implied constant. In fact the polynomial is geometrically irreducible over the rational function field in $`b`$. A rational root is integral over the polynomial ring, hence a polynomial in $`b`$; the degrees force a root $`\lambda b+\mu`$. If $`\lambda\ne0`$, then $`\lambda^2=-1`$ from the cubic coefficient, and $`(3\lambda^2+1)\mu=0`$ forces $`\mu=0`$, incompatible with constant term 4. If $`\lambda=0`$, the $`b^2`$ coefficient forces $`\mu=0`$ again. The discriminant $`-4(b^6+108)`$ has six simple zeros, so the geometric Galois group is $`S_3`$. Thus both the root cover and the ordered-distinct-root cover are geometrically connected (the second is the splitting cover of degree six). Inertia at each of the six branch values is a transposition. Infinity is unramified: put $`t=1/b`$ and $`u=tx`$; the transformed equation $`u^3+u+4t^3=0`$ has three simple roots over the algebraic closure at $`t=0`$. Riemann–Hurwitz gives genera 1 and 4 respectively. The Weil bounds and omission of finitely many ramified and infinite fibers give $`\sum_b n_p(b)=p+O(\sqrt p)`$ and $`\sum_b n_p(b)(n_p(b)-1)=p+O(\sqrt p)`$. Outside the six exceptional values, the root count is 0, 1 or 3 and its being zero has indicator $`1-n+n(n-1)/3`$. This proves the estimate.

## Forbidden classes and the sieve

By the [integral tests](dot1-quartic-fixed-width-local-classification.md), when $`p`$ divides precisely one of $`g,h`$, the cubic for the other, unit width must have a root. So forbid the disjoint classes $`(0,b)`$ and $`(b,0)`$ for nonzero rootless $`b`$. The number $`\nu(p)`$ of forbidden ordered pairs is $`2p/3+O(\sqrt p)`$. Its density is $`\delta(p)=\nu(p)/p^2=2/(3p)+O(p^{-3/2})`$, hence $`\prod_{5\le p\le z}(1-\delta(p))^{-1}\asymp(\log z)^{2/3}`$.

For squarefree $`d`$ supported on these primes, CRT gives $`\nu(d)=\prod_{p\mid d}\nu(p)`$ residue pairs that are forbidden at every prime dividing $`d`$. Their box count is $`XY\delta(d)+R_d`$, where
```math
 |R_d|\ll (X+Y)\nu(d)/d+\nu(d)
 \ll (X+Y)d+d^2.
```
The same error holds in the displacement-width box from its own residue-pair count. Use [Selberg's upper bound](https://kskedlaya.org/ant/chap-selberg.html) with level $`D=\lfloor\min(X,Y)^{1/8}\rfloor`$, weights supported on squarefree $`d\le D`$ and bounded by 1. This gives main term $`XY/G(D)`$, for $`G(D)=\sum_{d\le D}\mu^2(d)\prod_{p\mid d}\delta(p)/(1-\delta(p))`$ on the selected primes. The total error over $`d,e\le D`$, using $`R_{[d,e]}`$, is $`O((X+Y)D^4+D^6)`$, a power-saving relative to $`XY`$ for large $`\min(X,Y)`$.

For the lower bound $`G(D)\gg(\log D)^{2/3}`$, take $`z=D^{1/10}`$. The Euler product of $`1+\delta(p)/(1-\delta(p))`$ for $`5\le p\le z`$ counts all divisors on these primes with the required weights. Under normalized weights a prime is included with probability $`\delta(p)`$; the expected logarithm of the divisor is $`\sum_{p\le z}\delta(p)\log p=(2/3)\log z+O(1)`$. Markov's inequality leaves at least half of that product on divisors $`\le D`$, proving the lower bound and the uniform box result.

For fixed $`r`$, at primes $`p\nmid6r`$ the only forbidden residue values are $`h\equiv0,-r\bmod p`$ when $`F_r`$ is rootless, so the sieve density is $`2/p`$ on those primes. Over $`\mathbb Q`$, $`F_r`$ has no integer root for positive $`r`$ divisible by 8 (the candidate divides 4) and has negative discriminant. Its Galois group is $`S_3`$. The prime number theorem in Chebotarev for this fixed field gives the rootless-prime Mertens exponent $`1/3`$, from its 3-cycles. The same argument for $`G(D)`$ works since $`\sum_{p\le z}\delta(p)\log p\le2\log z+O(1)`$; here $`|R_d|\le2^{\omega(d)}\le d`$. Taking $`D=H^{1/8}`$ gives the fixed-displacement claim. If $`8\nmid r`$, the 2-adic test excludes all integral widths.

Exact checks of the nonzero rootless-parameter count at $`p=101,307,1009,3001`$ gave $`34,108,342,990`$, respectively. The sieve intentionally does not rule out the prior infinite norm family of admissible widths, and never uses the unverified rank computations for the four Hasse-failure candidates.
