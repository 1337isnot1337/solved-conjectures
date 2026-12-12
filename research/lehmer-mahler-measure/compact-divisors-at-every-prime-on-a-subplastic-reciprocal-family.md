# Compact divisors at every prime on a subplastic reciprocal family

For primes $`d\ge7`$ let $`S_d(X)=X^{2d}-X^{d+1}-X^d-X^{d-1}+1`$. These are irreducible reciprocal units with distinct conjugates after every positive power. Their Mahler measures converge to a constant strictly between one and the plastic number. [Arithmetic of the family](small-reciprocal-measures-with-unbounded-pure-crossing-denominator.md). [Power reduction](long-power-trace-deficits-with-normalized-discriminant-above-one.md).

**No prime admits a compact model of native degree, even modulo its first power.** More precisely the monic products of cyclotomic polynomials over the integers whose reductions divide $`S_d`$ consist of the constant one, with exactly two additional products $`\Phi_5,\Phi_{10}`$ when $`p=2`$ and $`d\equiv2,3\pmod5`$. These two reduce to the same degree-four factor. This list allows repeated factors and orders one and two. In particular all full compact-lift depths in the [pooled resultant bound](the-median-cyclotomic-resultant-at-the-degree-of-the-input.md) are zero on this family, even though its pooled logarithmic resultant is of order $`d^2`$.

There is also a uniform bound for partial agreement. For every prime $`p`$, every $`T\ge1`$, and every monic cyclotomic product $`C`$ of degree at most $`T`$,
```math
             \deg\gcd_{\mathbb F_p[X]}(S_d,C)\ \ll\ T^{3/4}+1.       \tag{1}
```
The absolute implied constant is independent of $`d,p,T`$ and the factor multiplicities. Capturing a fixed positive fraction of the native degree at even one prime thus requires degree $`\gg d^{4/3}`$ in the compact product. The same degree requirement applies to a fixed positive fraction of the normalized ideal length at any prime-power depth in the full ring of integers. In particular an average over arbitrarily many primes with nonnegative weights summing to one cannot supply a positive fraction at linear degree on these inputs. This excludes a lower bound from a fixed subplastic ceiling alone. It leaves open whether measures **tending to one** must produce a different pattern.

## Complete prime-to-characteristic orbits

Let $`k=\overline{\mathbb F}_p`$. Write an order as $`mp^a`$ with $`p\nmid m`$. In $`k[X]`$ the reduction of $`\Phi_{mp^a}`$ is $`\Phi_m^{\varphi(p^a)}`$. Thus a compact divisor must contain a whole orbit of primitive $`m`$th roots. Every such root $`z`$ has to satisfy
```math
                    z^d+z^{-d}-z-z^{-1}-1=0.                         \tag{2}
```

Suppose first that a prime $`\ell`$ divides $`m`$ exactly once. Fix a primitive $`m/\ell`$th root $`v`$ and set $`z=v\xi`$ for each nonidentity $`\ell`$th root $`\xi`$. On this set (2) uses only the exponents $`0,\pm1,\pm d`$ modulo $`\ell`$. The only linear relation among the $`\ell`$ residue monomials on these points is a multiple of $`1+X+\cdots+X^{\ell-1}`$, by polynomial division. If $`\ell\ge7`$, at least one residue is missing. Yet the constant is $`-1`$ when $`\ell\nmid d`$, and the coefficient of $`\xi`$ is $`-v`$ when $`\ell\mid d`$. This excludes $`\ell\ge7`$.

If $`\ell^2\mid m`$, fix one primitive $`m`$th root $`v`$ and vary $`\xi`$ over **all** $`\ell`$th roots. Each $`v\xi`$ remains primitive. Now every coefficient of the reduced polynomial on the $`\ell`$ residues must vanish. When $`\ell\nmid d`$ its nonzero constant again prevents this. When $`\ell\mid d`$, one has $`\ell=d\ge7`$, and the coefficient of $`\xi`$ prevents it. Consequently $`m`$ divides 30, and $`r=d\bmod m`$ is a unit modulo $`m`$.

For each of these eight conductors compute the coefficient gcd of the integer remainder of
```math
                    X^r+X^{-r}-X-X^{-1}-1\pmod{\Phi_m(X)} .
```
Negative exponents can be reduced modulo $`m`$. The gcd is one except for $`(m,r)=(5,2),(5,3),(10,3),(10,7)`$, where it is two. Thus only $`p=2`$, $`m=5`$ survives the requirement $`p\nmid m`$. At that prime $`S_d`$ is squarefree because the logarithmic derivative of the left side of (2) is $`d(X^d-X^{-d})-(X-X^{-1})`$, which equals one on its zero set in characteristic two for odd $`d`$. Clearing the Laurent unit $`X^d`$ does not change multiplicity. The exponent $`\varphi(2^a)`$ can therefore be at most one, yielding precisely the two products stated above. The [exact verifier](verify_compact_divisors_at_all_primes.gp) checks all eight remainder tables.

## A short binomial and the native degree constraint

Work over $`k`$ and retain two coordinates in
```math
                 F(X,Y)=Y+Y^{-1}-X-X^{-1}-1.
```
It is absolutely irreducible in every characteristic. A rational root of the monic quadratic $`Y^2-(X+X^{-1}+1)Y+1`$ would be integral over the normal Laurent ring $`k[X^{\pm1}]`$, as would its inverse. Hence the root would be a unit $`cX^h`$. Its sum with its inverse cannot equal $`X+X^{-1}+1`$. Gauss's lemma proves the assertion.

For each $`q\ge1`$ two of the $`(\lfloor\sqrt q\rfloor+1)^2>q`$ integer pairs in the square $`[0,\lfloor\sqrt q\rfloor]^2`$ have the same value of $`a+db\bmod q`$. Their nonzero difference gives a binomial $`X^aY^b-1`$ with $`|a|+|b|\le2\lfloor\sqrt q\rfloor`$. Its specialization at $`Y=X^d`$ vanishes modulo $`X^q-1`$, including when $`p\mid q`$. The binomial has no common component with $`F`$. Indeed the Newton polygon of a product is the Minkowski sum of the factor polygons, and the binomial is supported on a segment while $`F`$ has a two-dimensional polygon. In ordinary affine coordinates $`XYF`$ has degree three and the binomial, cleared of Laurent denominators, has degree at most $`|a|+|b|`$. No coordinate axis divides $`XYF`$. Bézout bounds the dimension of their torus intersection algebra by $`6\lfloor\sqrt q\rfloor`$. Substituting $`Y=X^d`$ surjects from this algebra onto the quotient by $`\gcd(S_d,X^q-1)`$. This proves the same degree bound with all multiplicities.

The logarithmic derivative $`D_dF=d(Y-Y^{-1})-(X-X^{-1})`$ has no common factor with $`F`$. A Laurent divisor $`F`$ would force a scalar multiple because the Newton polygon of $`D_dF`$ is contained in that of $`F`$ with the same ambient coordinates. The derivative has no constant term and its $`X`$ coefficient is nonzero. The same Bézout and substitution argument thus gives $`\deg\gcd(S_d,S_d')\le9`$ for every characteristic. In particular the total excess of all geometric root multiplicities over one is at most nine.

For the distinct orders $`q`$ present in $`C`$, sum the square-root bound for its distinct common roots with $`S_d`$, then add nine once for every possible multiplicity excess combined. Their integer budget is $`\sum_q\varphi(q)\le T`$. The required estimate for this budget is
```math
 \max_{\substack{J\ \mathrm{finite}\\\sum_{q\in J}\varphi(q)\le T}}
             \ \sum_{q\in J}\sqrt q\ \asymp\ T^{3/4}.                 \tag{3}
```
To see the upper bound, set $`X=\sqrt T`$ and $`r(q)=q/\varphi(q)`$. Its fourth moment obeys $`\sum_{q\le y}r(q)^4\ll y`$. To see this, expand $`r(q)^4=\prod_{\ell\mid q}(1+h_\ell)`$ with $`h_\ell=(1-1/\ell)^{-4}-1=O(1/\ell)`$ and bound the resulting divisor sums by $`y\prod_\ell(1+h_\ell/\ell)`$. Orders up to $`X`$ cost $`O(X^{3/2})`$ in the objective. At larger orders with $`r(q)\le\sqrt{q/X}`$ one has $`\sqrt q\le\varphi(q)/\sqrt X`$, giving a total at most $`T/\sqrt X`$. In the remaining part of $`2^jX<q\le2^{j+1}X`$, the fourth moment permits only $`O(2^{-2j}2^jX)`$ orders. Summing their contributions over $`j\ge0`$ gives $`O(X^{3/2})`$. All integers up to $`\lfloor\sqrt T\rfloor`$ attain the reverse order of magnitude. This sharpness concerns the integer budget (3). The exponent in the actual gcd bound (1) may be smaller.

Finally let $`\alpha`$ be a root of $`S_d`$ and $`O`$ the full ring of integers of its field. Multiplication by $`\alpha`$ on $`O/pO`$ has characteristic polynomial $`S_d\bmod p`$. Over $`k`$, the nullity of $`C(\alpha)`$ is at most the total algebraic multiplicity of its selected eigenvalues, at most the sum in (3) times six plus nine. On $`O/p^bO`$ each nonunit invariant factor of multiplication by $`C(\alpha)`$ contributes at most $`b`$ to the base-$`p`$ logarithm of the cokernel size. Hence
```math
       \frac{1}{b}\log_p\big|O/(p^b,C(\alpha))\big|
                    \ \ll\ T^{3/4}+1
```
uniformly at every depth $`b\ge1`$, without any hypothesis on the index of the monogenic order.
