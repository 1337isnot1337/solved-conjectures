# Erdős #324: density of the rootless width-prime obstruction

Erdős dot 1, 2026-12-06. The rootless subset alone of the [degree-six obstruction](dot1-quartic-pell-outer-wall.md) excludes a density-one set of reduced width ratios. More precisely, at most $`O(X^2/(\log X)^{1/6})`$ reduced ratios $`a/b`$ with $`1\le b<a\le X`$ can support the degree-six Pell-type rational curve for $`x^4+2x`$. This only concerns the two-ended degree-six mechanism; higher-degree families and isolated collisions are not bounded by this argument.

## An explicit Chebotarev class union

Let $`P(z)=3z^4+8z^3+9z^2+6z-1`$. The primes with
```math
p\equiv4,7\bmod9,\qquad -4\notin(\mathbb F_p^\times)^3,\qquad P\bmod p\text{ rootless}
```
have density $`1/12`$. To see this, let $`E`$ be the splitting field of $`P`$, and $`F=\mathbb Q(\zeta_9,\sqrt[3]{-4})`$.
- The quartic has group $`S_4`$. Modulo 7 its monic normalization factors as $`(z-5)(z^3+3z^2+4z+1)`$ with the cubic irreducible by evaluation. Modulo 13, $`z^{169}-z`$ reduces to $`3z^3+10z^2+6z+7`$, coprime to $`P`$, showing quartic irreducibility there. These give a 3-cycle and a 4-cycle, so the group order is divisible by 12 and the group is not contained in $`A_4`$. The discriminant is $`-162000=-5\cdot180^2`$, giving the unique quadratic subfield $`\mathbb Q(\sqrt{-5})`$.
- The splitting field of $`x^3+4`$ has group $`S_3`$ by irreducibility and its nonsquare discriminant, with quadratic subfield $`\mathbb Q(\zeta_3)`$. Its intersection with the cyclic cyclotomic field $`\mathbb Q(\zeta_9)`$ is exactly that quadratic field, since every nontrivial abelian quotient of $`S_3`$ is $`C_2`$. Thus the fiber product describing $`\mathop{\mathrm{Gal}}(F/\mathbb Q)`$ is $`S_3\times C_3`$, and the only quadratic subfield of $`F`$ is $`\mathbb Q(\sqrt{-3})`$.
- Any nontrivial common Galois quotient of $`S_4`$ and $`S_3\times C_3`$ would have order dividing 6. The only such nontrivial quotients of $`S_4`$ are $`C_2,S_3`$, and both contain its sign quotient, which would force $`\mathbb Q(\sqrt{-5})\subset F`$. So $`E,F`$ are disjoint.
- The rootless proportion in $`S_4`$ is $`9/24`$ (six 4-cycles and three double transpositions). In the order-18 fiber product the first two conditions correspond to four elements: for each of two cyclotomic values $`4,7`$, exactly two 3-cycles on the cube roots have the required restriction to $`\mathbb Q(\zeta_3)`$. Chebotarev in the product gives $`(9/24)(4/18)=1/12`$.

## Passing from primes to reduced ratios

Take the fixed Chebotarev set $`\mathcal P`$ just obtained, dropping the finitely many bad primes if needed. Since $`a,b`$ are coprime, any $`p\in\mathcal P`$ occurring in either one must have exponent divisible by 3, or the degree-six obstruction applies. The number of $`n\le X`$ with these exponent restrictions is $`O(X/(\log X)^{1/12})`$. Indeed write $`n=m^3 n_0`$ with $`m`$ supported on $`\mathcal P`$ and $`n_0`$ avoiding it. For $`m\le X^{1/6}`$, the size bound $`Y=X/m^3`$ for $`n_0`$ is at least $`\sqrt X`$. Apply the [standard upper-bound sieve](https://doi.org/10.1112/jlms.12663) (Tao–Teräväinen, Lemma 3.2) and [Chebotarev Mertens](https://arxiv.org/abs/2103.14747) to get $`O(Y/(\log Y)^{1/12})`$, then sum the convergent $`m^{-3}`$ series. Larger $`m`$ contribute $`O(X\sum_{m>X^{1/6}}m^{-3})=O(X^{2/3})`$. Bounding both $`a`$ and $`b`$ by this count gives the claim.

This uses only the rootless prime set. The [additional square and cube criteria](dot1-quartic-pell-strengthened-width-primes.md) exclude more primes, but I have not computed their Chebotarev density.
