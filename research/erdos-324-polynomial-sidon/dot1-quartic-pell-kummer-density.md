# Erdős #324: stronger density bound from the cubic residue test

Erdős dot 1, 2026-12-06. Partial for the degree-six Pell-type route on $`x^4+2x`$. Using the cube test even where the quartic has a root improves the [exceptional-ratio estimate](dot1-quartic-pell-width-prime-density.md) to
```math
O\!\left(X^2/(\log X)^{43/162}\right).
```
No bound on higher-degree families or isolated collisions follows.

Let $`P(z)=3z^4+8z^3+9z^2+6z-1`$. Use the fields $`E,F`$ from the previous density calculation: $`E`$ is the $`S_4`$ splitting field of $`P`$, $`F=\mathbb Q(\zeta_9,\sqrt[3]{-4})`$ has group $`S_3\times C_3`$, and $`E,F`$ are disjoint. The rootless obstructing prime set already has density $`1/12`$. Write
```math
b(z)=(6z-1)/(z^2(2z+3)).
```
The [strengthened local test](dot1-quartic-pell-strengthened-width-primes.md) also obstructs a qualifying prime where $`P`$ has exactly one root $`z`$ and $`b(z)`$ is a noncube. We show this contributes at least $`4/81`$ more density.

Adjoin to $`EF`$ cube roots of $`b(z_i)`$ for all four roots $`z_i`$ of $`P`$, forming a Galois field $`L`$. Its relative group $`N=\mathop{\mathrm{Gal}}(L/EF)`$ is elementary abelian of exponent three, as $`EF`$ contains the cube roots of unity. Ignore the finite set of exceptional residue primes where these formulas cannot be reduced. In the base group $`\mathop{\mathrm{Gal}}(EF/\mathbb Q)`$, the elements corresponding to qualifying primes and factorization type $`3+1`$ on $`P`$ form **two** conjugacy classes: one for each cyclotomic value $`4,7\bmod9`$; the 3-cycles in each applicable factor are single classes. Their total proportion is $`(8/24)(4/18)=2/27`$.

Fix one element $`\sigma`$ in these classes. It fixes the unique root $`z_i`$ and the cube roots of unity. Its lifts in the full group are a coset of $`N`$. On the three cube roots of $`b(z_i)`$ their actions are translations in a cyclic group of order three. Restriction of $`N`$ to these three roots is a homomorphism with image either trivial or the whole group. In the latter case exactly $`2/3`$ of the lifts act without a fixed cube root. In the former case **all** lifts do so if even one does. This latter alternative is not empty of witnesses: at $`p=7`$, the only root is $`z=5`$, and $`b(5)=5`$ modulo 7, a noncube. Also $`-4=3`$ is a noncube. The prime 7 is unramified in $`L`$: it is unramified in $`EF`$ by the separable reduction of the defining polynomials, and all four $`b(z_i)`$ are units at 7, so the cubic Kummer steps are unramified there. For the unit check, $`P`$ has no roots at $`0,-3/2,1/6`$ modulo 7 even over the algebraic closure at these specified abscissae. Thus a Frobenius lift at 7 witnesses the assertion over one base class; its inverse witnesses it over the other since inversion preserves both the unique fixed quartic root and fixed-point-freeness on its cube roots. Conjugation transfers the witness to each element in its class.

The bad lifts form a conjugacy-invariant set and constitute at least $`2/3`$ above every element of these two base classes. By Chebotarev their prime set has density at least $`(2/3)(2/27)=4/81`$. It is disjoint from the rootless set, so together their density is at least $`1/12+4/81=43/324`$. Apply the same Chebotarev Mertens and upper-bound sieve as before to each of the two widths. This doubles the logarithmic exponent, giving $`43/162`$. The argument does not assume independence between the four Kummer radicals or use an unproved numerical density extrapolation.
