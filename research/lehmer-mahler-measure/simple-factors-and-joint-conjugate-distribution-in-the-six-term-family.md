# Simple factors and joint distributions for the reciprocal six-term family

Consider $`P(X)=A(X)\pm X^m A^*(X)`$, with $`A=1+cX^a+eX^D`$ a nonreciprocal signed trinomial, $`0<a<D`$ and $`c,e\in\{-1,1\}`$. Uniformly as $`m/D\to\infty`$, every noncyclotomic irreducible factor has degree $`d`$ satisfying
```math
                                  d/D\longrightarrow\infty .
```
Every such factor is eventually simple. When $`\gcd(a,D,m)=1`$, choose any two nontorsion roots $`x,y`$ with $`y\notin\{x,x^{-1}\}`$. Along any sequence with $`m/D\to\infty`$, the simultaneous Galois conjugates of $`(x,y)`$ converge in distribution to product Haar measure on the two unit circles. This includes pairs chosen from the same irreducible factor. The two conjugates are taken under the same embedding.

## Degree and multiplicity

If $`d/D`$ stayed bounded along a subsequence, the uniform mass formula $`m\log M(f)/d=\log M(A)+o(1)`$ would give $`M(f)\to1`$. The theorem on the three lowest exponents of a bounded signed sum would then give $`D=o(d)`$, a contradiction. [Factor mass formula](the-mahler-mass-of-each-factor-in-reciprocal-trinomial-pairs.md). [Short end triples](short-end-triples-and-exact-resultants-in-the-six-term-residual.md).

Write $`R=\mp A/A^*`$ with the sign chosen so that $`x^m=R(x)`$ at every nontorsion root. The common roots of numerator and denominator are torsion. A repeated nontorsion root would satisfy $`mR(x)-xR'(x)=0`$. Clearing denominators gives a polynomial of degree at most $`2D`$. Its constant term is nonzero since $`m>0`$ and $`R(0)\ne0`$. Thus its roots have degree at most $`2D`$, which eventually excludes every noncyclotomic factor.

## A bound on multiplicative relations

Suppose $`x^p=\zeta y^q`$, with coprime positive integers $`p,q`$, where $`\zeta`$ has exact order $`k`$. If $`p\ne q`$, then
```math
        \max([\mathbb Q(x):\mathbb Q],[\mathbb Q(y):\mathbb Q])
                            \le 2pqD\,\varphi(k).
```
The same bound holds when $`p=q=1`$ unless $`k`$ divides $`\gcd(a,D,m)`$.

Choose integers $`u,v`$ with $`qu+pv=1`$ and set $`w=x^u y^v`$. Then $`x=\zeta^v w^q`$ and $`y=\zeta^{-u} w^p`$. Over $`K=\mathbb Q(\zeta)`$ the element $`w`$ satisfies
```math
          R(\zeta^v w^q)^p=\zeta^m R(\zeta^{-u} w^p)^q .
```
Clearing denominators gives degree at most $`2pqD`$. If $`p\ne q`$ the rational functions on the two sides are distinct: $`R`$ is nonconstant with finite nonzero value at zero, and if $`s`$ is its first positive Taylor exponent, the first positive exponents after the indicated substitutions and powers are $`qs`$ and $`ps`$. The degree estimate applies because both $`x`$ and $`y`$ belong to $`K(w)`$.

For $`p=q=1`$ the only possible identity is $`R(\zeta X)=\zeta^mR(X)`$, and evaluation at zero forces $`\zeta^m=1`$. The numerator and denominator of $`R`$, scaled separately to constant term one, are
```math
       U=1+cX^a+eX^D,\qquad V=1+ceX^{D-a}+eX^D .
```
For $`a\ne D-a`$, the coefficients in degrees $`a`$ and $`D-a`$ of $`U(\zeta X)V(X)-U(X)V(\zeta X)`$ force $`\zeta^a=\zeta^{D-a}=1`$. No product of two nonconstant terms contributes below degree $`D`$. For $`a=D-a`$ nonreciprocity forces $`e=-1`$, and the degree-$`a`$ coefficient again forces $`\zeta^a=1`$. Conversely rotations of order dividing all three exponents preserve the polynomial.

## Simultaneous equidistribution

For a sequence of primitive exponent triples, fix integers $`i,j`$, not both zero. An equality $`x^iy^j=1`$ with both coefficients nonzero can be written, after inverting $`y`$ if needed, as $`x^p=\zeta y^q`$, with $`p,q`$ coprime positive and $`k`$ dividing $`\gcd(|i|,|j|)`$. The inverse is also a root since $`P`$ is reciprocal up to sign. The preceding bound and $`d/D\to\infty`$ exclude this equality eventually. The one exceptional identity would require $`p=q=k=1`$ and $`y=x`$ or $`y=x^{-1}`$, excluded by the choice of the pair. If one coefficient vanishes, nontorsion of the relevant root suffices. The argument also excludes any fixed root of unity as the value of that character by raising to its order.

Both root heights tend to zero by the factor mass formula. For each nontrivial fixed character its values thus have height tending to zero. Its nontorsion values equidistribute by Bilu, while any torsion values along a subsequence have orders tending to infinity by the preceding paragraph and hence also equidistribute. Conjugate averages are unchanged by equal repetitions in the joint orbit. The character criterion, together with radial concentration from the heights, gives the claimed product Haar measure. A common power substitution can preserve pairs related by a fixed rotation, explaining the primitivity hypothesis. [Bilu’s equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).
