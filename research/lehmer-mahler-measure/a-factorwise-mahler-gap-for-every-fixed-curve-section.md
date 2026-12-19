# A Mahler gap for the irreducible factors of every fixed curve section

Fix a nonzero $`F\in\mathbb Z[X^{\pm1},Y^{\pm1}]`$. For integers $`n,h\ge1`$ consider the nonzero Laurent polynomial $`F(T^h,T^{hn})`$ up to multiplication by a monomial. There is a constant $`\delta_F>0`$ such that **every nonzero nontorsion root** $`x`$ of every such section satisfies
```math
                            \log M(x)\ge\delta_F .
```
Remove the factors of $`F`$ depending only on $`X`$ before specialization. For the resulting polynomial there is also a constant $`c_F>0`$ such that
```math
                      [\mathbb Q(x):\mathbb Q]\ge c_F hn .
```
In particular the number of noncyclotomic irreducible factors, counted with multiplicity, is bounded in terms of the fixed polynomial. Vertical factors themselves satisfy the first conclusion and have bounded factor count after the power substitution, as proved below. The result permits arbitrary zeros of the leading coefficient in $`Y`$. The constants depend on $`F`$. The primitive directions treated here are $`(1,n)`$.

We first take $`h=1`$ and prove the degree assertion. Factor $`F`$ over $`\mathbb Q`$ and work with one primitive irreducible factor. Clear Laurent monomials and write
```math
      F(X,Y)=\sum_{i=0}^{r} A_i(X)Y^i,\qquad A_r\ne0.
```
Write $`L=\max(2,\lVert F\rVert_1)`$ for a bound on the coefficient length. For a root $`x\ne0`$, let $`f`$ be its primitive integer minimal polynomial with positive leading coefficient, and $`d=\deg f`$. By multiplicativity and Jensen's inequality, $`M(f)\le M(F(T,T^n))\le L`$. In particular the complex conjugates of $`x`$ have modulus at most $`L`$, and $`d\,\mathrm h(x)=\log M(f)\le\log L`$ for the absolute logarithmic height $`\mathrm h`$.

## Components given by monomial equations

The absolutely irreducible components of the rationally irreducible curve form one Galois orbit. If one is a translate of a subtorus, its equation over the algebraic closure can be written $`X^aY^b=\lambda`$ with primitive integer exponents and a fixed algebraic $`\lambda\ne0`$. The other components have conjugate constants. Then $`x^{a+bn}=\lambda`$. If $`a+bn=0`$ the nonzero section has no roots from that equation. If $`\lambda`$ is torsion, all its roots for $`a+bn\ne0`$ are torsion.

For nontorsion $`\lambda`$ every radical $`y^j=\lambda`$, $`j\ne0`$, has a positive measure gap depending only on $`\lambda`$. Indeed with $`K=\mathbb Q(\lambda)`$, $`e=[\mathbb Q(y):K]`$ and $`w=N_{\mathbb Q(y)/K}(y)`$ one has $`w^j=\lambda^e`$. Hence $`\log M(y)=[K:\mathbb Q]\mathrm h(w)\ge\log M(w)`$. The nontorsion numbers $`w`$ have bounded degree, so their Mahler measures have a gap by Northcott's theorem. The identity $`\deg(y)=|j|\log M(y)/\mathrm h(\lambda)`$ now bounds their degrees below by a positive multiple of $`|j|`$. With $`j=h(a+bn)`$ this proves both conclusions when $`b\ne0`$. For $`b=0`$ the same proof gives degree at least a positive multiple of $`h`$, and the vertical polynomial after substitution has degree $`O_F(h)`$.

In the rest of the proof every absolute component has rank-two exponent differences. This is equivalent here to excluding translates of subtori, since univariate polynomials in a primitive Laurent monomial split into linear factors over the algebraic closure.

## Separation from exterior zeros of the leading coefficient

At any complex or $`p`$-adic embedding with $`|x|>1`$ the equation gives
```math
                |x|^n|A_r(x)|\le C_F
\tag{1}
```
using bounded $`|x|`$. At complex embeddings $`|x|\le L`$. For finite places use $`|p|_p=1/p`$. The leading coefficient of $`f`$ is at most $`L`$, and multiplying $`x`$ by this coefficient gives an algebraic integer. Thus also $`|x|_p\le L`$, and only primes $`p\le L`$ can have $`|x|_p>1`$.

Choose small disjoint neighborhoods of the distinct exterior zeros $`\lambda`$ of $`A_r`$ at the place in question. They can be chosen with $`|x|\ge\rho>1`$ in each. If $`x`$ is in such a neighborhood and the zero has multiplicity $`e`$, (1) implies
```math
                         |x-\lambda|^e\le C\rho^{-n}.
```
An equality $`x=\lambda`$ occurs for at most finitely many $`n`$ for each exterior zero. The polynomial $`F(\lambda,Y)`$ is nonzero in the absence of a vertical component, and the $`\lambda^n`$ are distinct. For unequal numbers use the elementary Liouville bound at the chosen place, with $`D=d[\mathbb Q(\lambda):\mathbb Q]`$,
```math
      -\log|x-\lambda|\le
                 D\big(\mathrm h(x)+\mathrm h(\lambda)+\log2\big).
```
Indeed the height of $`x-\lambda`$ is at most the expression in parentheses, and its inverse has the same height. The selected place has weight at least $`1/D`$ in the height sum over the compositum. This proves $`d\gg_F n`$ in every exterior neighborhood, including finite places.

If $`f`$ is nonmonic, there is a prime and a $`p`$-adic conjugate of $`x`$ with $`|x|_p>1`$, by the characterization of algebraic integers. Outside the chosen exterior neighborhoods, $`|A_r(x)|_p`$ is bounded below there. In the factorization of $`A_r`$, every root $`\lambda`$ with $`|\lambda|_p\le1`$ has $`|x-\lambda|_p=|x|_p>1`$, and the remaining root distances are bounded below by the chosen neighborhood radii. The ramification index at the chosen place is at most $`d`$, so $`\log|x|_p\ge(\log p)/d`$. Now (1) gives $`d\gg_F n`$. Hence we can assume $`f`$ monic and that all its complex roots stay outside the fixed exterior neighborhoods.

## Antipodal conjugates

Write $`f(T)=g(T^q)`$ for the largest power of two $`q`$ allowing this expression. Then $`g`$ is the monic irreducible minimal polynomial of $`y=x^q`$, of degree $`d/q`$. It has no two opposite roots. Indeed a monic irreducible polynomial with nonzero constant coefficient sharing a root with its reflection is even. We claim $`q`$ is bounded in terms of $`F`$, uniformly in $`n`$.

For two absolute components the set of torus translations taking the first to the second is either empty or a coset of the stabilizer of the first. That stabilizer is finite. A stabilizing translation multiplies the defining irreducible Laurent polynomial by a Laurent unit. Its exponent support is unchanged, so the multiplier is constant. Ratios of its monomials give two independent character equations on the translation. Thus the union $`E`$ of the component-matching translation sets is finite. The torus points
```math
      ((\zeta x),(\zeta x)^n),\qquad \zeta^q=1,
```
all lie on the curve, and the group $`\{(\zeta,\zeta^n):\zeta^q=1\}`$ permutes these $`q`$ different points. If the group is contained in $`E`$, then $`q\le |E|`$. Otherwise translate the curve by an element outside $`E`$. The two curves contain all $`q`$ points and share no component, giving $`q\le(\deg F)^2`$ by Bézout for the normalized affine equation. This proves the claim.

## A cut tree for a finite set of points in the disk

Let $`A`$ be monic of fixed degree $`k`$ with all its roots in the closed unit disk. For an integer $`N\ge1`$ put $`P(W)=W^N A(W)`$ and $`D=N+k`$. For any finite list of $`b`$ marked complex points $`s_i`$, there is a compact set $`K`$ containing zero and all the marked points, with simply connected exterior and
```math
 \mathrm{cap}(K)\le
 \max\big(2^k,1,\max_i|P(s_i)|\big)^{1/D}
                       4^{-1/(b+4k)} .
\tag{2}
```
Here it suffices that $`b\ge1`$. For $`k=0`$ take the radial segments to the marked points and apply Dubinin's inequality directly.

For $`k>0`$ take the union $`S`$ of the radial segments from zero to the finite critical values of $`P`$, using $`S=\{0\}`$ if all of them vanish. All critical points lie in the disk by Gauss–Lucas, so $`|P|\le2^k`$ at these points. The inverse image $`P^{-1}(S)`$ is a finite plane tree. To see this, put a vertex at zero and at each critical value. The pullback graph has $`D`$ lifts of every open edge and has $`D`$ lifts of every vertex counted with local multiplicities. The finite ramification of a degree-$`D`$ polynomial totals $`D-1`$. Thus its Euler characteristic is one. It has no cycles: a bounded component of its complement would map properly onto the connected unbounded complement of $`S`$ in the plane, which is impossible for a polynomial on a bounded domain. A cycle in a finite plane graph would enclose such a component. A forest of Euler characteristic one is connected. In the case $`S=\{0\}`$ the same count gives a single preimage.

Prune to the minimal subtree $`T`$ containing all distinct roots and all critical points of $`P`$. There are at most $`2k+1`$ such marked vertices, since nonzero critical points outside the roots satisfy $`NA(W)+WA'(W)=0`$. Every branching vertex of the original tree either lies over the sole possible branch value of the target tree as a graph, namely zero, or is a critical point. These are already marked. Suppress unmarked vertices of degree two in $`T`$. There remain at most $`2k`$ arcs, and each open arc maps along one ray in $`S`$. A change of ray would require passing through a zero of $`P`$.

On the sphere minus $`T`$ take the branch $`\Phi=P^{1/D}`$ normalized by $`\Phi(W)/W\to1`$ at infinity. It exists because the exterior is simply connected, all zeros belong to $`T`$, and the order at infinity is divisible by $`D`$. On each side of each open arc its boundary values lie on a single ray, of radius at most $`2^{k/D}`$. This follows from the constant argument of $`P`$ there, local holomorphic roots, and continuity from that side. At a vertex the same limits apply by continuity from its finitely many complementary sectors. At a zero the limit is zero. If $`T`$ is a point, its boundary maps to zero.

Form a radial tree $`K'`$ with these at most $`4k`$ segments and the segments to $`\Phi(s_i)`$ for $`s_i\notin T`$. Its complement has full preimage, in the exterior of $`T`$, mapped properly to it: no sequence approaching $`T`$ can have an image limit outside $`K'`$. This map has total degree one, since the target is connected and infinity has a unique simple preimage. Thus the preimage maps conformally to the exterior of $`K'`$. Its complement $`K`$ contains $`T`$ and all marked points. Exterior conformal radius at infinity gives $`\mathrm{cap}(K)=\mathrm{cap}(K')`$ by the normalization of $`\Phi`$. Dubinin's inequality for the capacity of a union of radial segments gives (2). If the radial tree reduces to zero its capacity is zero directly. [Dubinin's inequality and the normalization of capacity, in Dimitrov, Section 3](https://arxiv.org/abs/1912.12545).

## The linear bound at the complex place

For the bounded power $`q`$ above define
```math
   A(W)=\prod_{j=2,4}\ \prod_{\substack{A_r(\lambda)=0\\|\lambda|=1}}
                                (W-\lambda^{qj})^{e_\lambda},
```
where the inner product is over distinct roots with multiplicities indicated by the exponents. An empty product is one. For $`j=2,4`$, the polynomial $`A(X^{qj})`$ is divisible by the unit-circle part of $`A_r(X)`$. On $`1\le|X|\le L`$ away from the exterior neighborhoods the remaining factors of $`A_r`$ are bounded away from zero. Thus $`|A(X^{qj})|\le C_F|A_r(X)|`$ there. The range of $`q`$ is finite.

Take $`N=\lfloor n/(4q)\rfloor`$, positive for sufficiently large $`n`$, and mark $`s_i=y_i^j`$ for every conjugate $`y_i`$ of $`y=x^q`$ and $`j=2,4`$. Each equals $`x_i^{qj}`$ for a conjugate $`x_i`$ of $`x`$. At $`|x_i|>1`$ the previous estimate and (1) give
```math
               |P(s_i)|=|x_i|^{qjN}|A(x_i^{qj})|\le C_F .
```
At $`|x_i|\le1`$ this follows from $`|A(s_i)|\le2^k`$. Hence (2) applies with $`b=2d/q`$ and a fixed constant $`C>1`$ bounding its maximum.

The square root of $`\prod_i(1-y_i^2t)(1-y_i^4t)`$ with constant term one has integral Taylor coefficients. The two reversed characteristic polynomials are congruent modulo four by Dimitrov's Lemma 2.1, and his Proposition 2.2 applies to their product. The series is nonrational. The squares of the $`d/q`$ distinct conjugates are distinct because $`g`$ has no opposite roots. If the product were a square, the minimal polynomial of $`y^2`$ would divide the characteristic polynomial of $`y^4`$ and have the same degree. Equality contradicts the distinct heights $`2\mathrm h(y)`$ and $`4\mathrm h(y)`$.

In $`t=1/W`$ the series extends as a single-valued holomorphic function to the simply connected exterior of $`K`$, since $`K`$ contains all its finite branch points and zero in the $`W`$-plane. Bertrandias's criterion forces $`\mathrm{cap}(K)\ge1`$. Thus
```math
               \frac{2d}{q}+4k\ge\frac{(N+k)\log4}{\log C}.
```
Since $`q,k`$ are bounded and $`N=\lfloor n/(4q)\rfloor`$, this proves $`d\gg_F n`$. The finitely many smaller $`n`$ and earlier exact coincidences with exterior roots can be included by reducing the positive constant. [Dimitrov, Lemma 2.1, Proposition 2.2 and Corollary 5 (Bertrandias)](https://arxiv.org/abs/1912.12545).

## Measures and power substitutions

For $`h=1`$ the normalized specialization has at most $`s=|\mathrm{supp}(F)|`$ terms and degree $`O_F(n)`$. For a nonzero nontorsion algebraic integer root Dobrowolski's Lemma 1 gives
```math
                    M(x)\ge1+\frac{0.31\,d}{s!\deg F(T,T^n)}.
```
The degree bound gives the gap on nonvertical components. Nonmonic primitive minimal polynomials already have measure at least two. [Dobrowolski, *Mahler's measure of a polynomial in terms of the number of its monomials*, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3).

Now let $`\alpha=x^h`$ on a nonvertical component with $`d_\alpha=[\mathbb Q(\alpha):\mathbb Q]`$. If $`\alpha`$ is an algebraic unit then $`M(\alpha)\le L`$, and it has a rational relation on at most $`s`$ powers in an exponent interval of width $`O_F(n)=O_F(d_\alpha)`$. The sparse division-line theorem gives a uniform positive lower bound for $`\log M(x)`$. If $`\alpha`$ is not a unit, neither is $`x`$, and $`M(x)\ge2`$. As $`\mathrm h(x)=\mathrm h(\alpha)/h`$,
```math
          [\mathbb Q(x):\mathbb Q]
            =h d_\alpha\frac{\log M(x)}{\log M(\alpha)}
            \gg_F hn .
```
The specialized polynomial has degree $`O_F(hn)`$. Summing the factor degrees proves the bounded count, including multiplicity. Reinstating the finitely many rational components and their multiplicities gives the assertion. [Sparse division-line theorem without field or torsion restrictions](a-sparse-division-line-gap-without-field-torsion-bounds.md).

The exterior-zero separation compares exponential approximation in $`n`$ with a height inequality in the degree. For a direction $`(u,v)`$ with growing $`u`$ the analogous comparison for $`x^u`$ supplies a scale of $`v/u`$. The constants here concern the fixed curve and the primitive directions $`(1,n)`$. [All primitive directions for Boyd's curve](a-uniform-mahler-gap-for-boyds-primitive-specializations.md).
