# Sums of translation lengths in products of hyperbolic three-spaces

Let $`L`$ be the infimum of the positive logarithmic Mahler measures of integer polynomials, and $`L_{\mathrm{nr}}`$ the infimum for monic reciprocal irreducibles all of whose roots are nonreal. Consider the compact arithmetic orbifolds arising from the norm-one groups of maximal orders in quaternion **division** algebras over number fields $`F`$ with at least one complex place, ramified at every real place. If $`F`$ has $`r`$ complex places, the group acts on $`(\mathbb H^3)^r`$. For an infinite-order element $`g`$, denote its translation length in the $`j`$th curvature-minus-one factor by $`\ell_j(g)`$. Allow all $`r\ge1`$, all the indicated fields and orders, and arbitrary infinite-order elements. Then
```math
       L\ \le\ L_{\mathrm{nr}}
       =\inf_g\sum_{j=1}^r\ell_j(g)
       \ \le\ 2L .
       \tag{TL1}
```
In particular a single positive lower bound for these **sums**, independent of the number of factors, is equivalent to the full Lehmer gap. The Riemannian product lengths in this same family have infimum zero. Pham and Thilmany relate uniform discreteness for fixed Lie groups to the form of Lehmer's conjecture in which the number of roots outside the unit circle is bounded. Here all numbers of factors occur in one infimum. [Pham and Thilmany, *Arithmetic groups and the Lehmer conjecture*](https://arxiv.org/abs/2005.13726).

## A nonreal representative for every small measure

Start with any monic reciprocal irreducible of measure $`M>1`$. Repeatedly replace a polynomial $`Q(X^2)`$ by $`Q`$ until the polynomial is no longer even. This preserves irreducibility, reciprocity and measure and halves the degree at each step. Let $`P`$ be the final polynomial and $`\alpha`$ one of its roots. No conjugate of $`\alpha`$ is purely imaginary. Such a conjugate would occur together with its negative by complex conjugation, forcing $`P`$ to be even by irreducibility. Also $`\mathbb Q(\alpha^2)=\mathbb Q(\alpha)=K`$, since degree two over the first field would again make $`P`$ a polynomial in $`X^2`$.

If every root of $`P`$ is nonreal, use $`\alpha`$. Otherwise $`K`$ has a real embedding, so $`i\notin K`$. For $`\beta=i\alpha`$ one has $`\mathbb Q(\beta)=K(i)`$ because $`-\beta^2=\alpha^2`$ generates $`K`$. Its conjugates are all the $`\pm i\sigma(\alpha)`$, for the distinct embeddings $`\sigma`$ of $`K`$. They are nonreal and form reciprocal pairs. The minimal polynomial is $`P(iX)P(-iX)`$, with measure exactly $`M^2`$. Thus every reciprocal irreducible of measure $`M>1`$ gives a nonreal reciprocal irreducible of measure $`M`$ or $`M^2`$.

For the full infimum it suffices to consider reciprocal irreducibles by multiplicativity, Smyth's lower bound for nonreciprocal algebraic integers, and Lehmer's example below that bound. This proves both inequalities in (TL1). [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169). [The nonreal reduction and the additional even-polynomial condition](forcing-even-degree-in-lehmers-problem.md#a-uniform-gap-with-all-roots-nonreal-would-also-suffice).

## From quaternion elements to lengths and back

Write $`B`$ for the quaternion algebra. Its projective norm-one order group is an arithmetic lattice in the product of $`r`$ copies of $`\mathrm{PSL}_2(\mathbb C)`$, with compact archimedean factors discarded. Division makes the quotient compact. Lift $`g`$ to a norm-one order element, still denoted $`g`$. Its reduced characteristic polynomial is $`X^2-tX+1`$. It generates a quadratic field $`E=F(g)`$, since a noncentral element of a quaternion division algebra cannot have split minimal polynomial over the center. Write $`\alpha`$ for the image of $`g`$ under one embedding of $`E`$. It is an algebraic unit and its inverse is conjugate under the nontrivial automorphism over $`F`$. At every real place of $`F`$ the two eigenvalues have modulus one, since the local group is compact. Thus $`E`$ has no real places. [Voight, *Quaternion algebras*, chapters 32 and 35](https://jvoight.github.io/quat-book.pdf). [Quaternion embedding and lattice criteria](https://www.numdam.org/item/10.1016/j.crma.2017.07.002.pdf).

At a complex place choose either eigenvalue $`\alpha_j`$. The translation length of the induced Möbius transformation equals $`2|\log|\alpha_j||`$. It vanishes for an elliptic factor. Above the pair of conjugate embeddings of $`F`$ the four eigenvalues are $`\alpha_j,\alpha_j^{-1},\overline{\alpha_j},\overline{\alpha_j}^{-1}`$, counted with embedding multiplicity. Their positive log-moduli sum to precisely this length. Summing over all embeddings of $`E`$ gives
```math
       \sum_{j=1}^r\ell_j(g)=[E:\mathbb Q(\alpha)]\log M(\alpha).
       \tag{TL2}
```
The other projective lift changes every eigenvalue by a sign and gives the same result. The right side is positive for an infinite-order element by Kronecker's theorem.

If $`\mathbb Q(\alpha)`$ has no real place then its minimal polynomial already gives $`L_{\mathrm{nr}}\le\log M(\alpha)`$. Otherwise every real embedding of $`\mathbb Q(\alpha)`$ extends only to complex-conjugate pairs of embeddings of $`E`$. Thus the multiplicity in (TL2) is even. The preceding nonreal representative has measure at most $`M(\alpha)^2`$ and again gives $`L_{\mathrm{nr}}\le\sum_j\ell_j(g)`$.

Conversely, take a monic reciprocal irreducible with all roots nonreal, and choose a root $`\alpha`$ of measure greater than one. Put $`E=\mathbb Q(\alpha)`$ and $`F=\mathbb Q(\alpha+\alpha^{-1})`$. The extension is quadratic by reciprocity. At every real place of $`F`$, the trace $`t`$ lies strictly between minus two and two, since otherwise the extension has a real embedding. Every conjugate above such a place has modulus one. There is at least one complex place since $`M(\alpha)>1`$. At each complex place the trace is nonreal because it generates $`F`$, so the eigenvalues are off the unit circle.

Choose a quaternion algebra ramified at all the real places of $`F`$. Add one finite prime inert in $`E/F`$ if there are an odd number of real places, or two inert primes if there are no real places. Such primes exist by Chebotarev. The resulting ramification set is nonempty of even size, so it defines a division algebra. No ramified place splits in $`E`$, giving an embedding $`E\hookrightarrow B`$ by the quadratic embedding criterion. A maximal order containing the integers of $`E`$ exists. Indeed for any full order $`\mathcal R`$ in $`B`$, the left order of the full lattice $`\mathcal O_E\mathcal R`$ contains $`\mathcal O_E`$ and lies in a maximal order. The element $`\alpha`$ has reduced norm one there. Equation (TL2) gives precisely $`\log M(\alpha)`$, since $`E=\mathbb Q(\alpha)`$. This proves the equality in (TL1). [The one-factor Salem construction](half-turn-lengths-in-compact-arithmetic-three-orbifolds.md).

## The ordinary Riemannian product length can tend to zero

Fix a primitive Salem generator $`\lambda>1`$ in $`K=\mathbb Q(\lambda)`$, meaning the generator of the positive norm-one units at its expanding embedding, relative to $`\mathbb Q(\lambda+\lambda^{-1})`$. The class of $`-\lambda`$ in $`K^\times/\mu(K)`$ is indivisible by any prime. Indeed $`K`$ embeds into the reals so $`\mu(K)=\{\pm1\}`$. In a putative relation $`\lambda=\pm b^p`$ the sign is positive for even $`p`$ and can be absorbed into $`b`$ for odd $`p`$. The element $`b`$ is a unit. Its relative norm is a root of unity and is positive at any compact place, hence is one. Taking the sign of $`b`$ positive at the expanding embedding contradicts primitivity of $`\lambda`$.

For every $`m\ge1`$ let $`\gamma^{2m}=-\lambda`$. The norm argument for indivisible classes gives $`[\mathbb Q(\gamma):K]=2m`$, so $`P_\lambda(-X^{2m})`$ is the minimal polynomial of $`\gamma`$, where $`P_\lambda`$ is the minimal polynomial of $`\lambda`$. This polynomial is monic, reciprocal and has no real roots. Its $`2m`$ outside roots are exactly the roots of $`X^{2m}=-\lambda`$, all of modulus $`\lambda^{1/(2m)}`$. The inverse pairs from the outside roots give distinct traces, and complex conjugation pairs those traces. The other traces lie in $`(-2,2)`$. Consequently there are exactly $`m`$ complex trace-field places. The construction above gives a compact quotient of $`(\mathbb H^3)^m`$ and an element with
```math
       \ell_1(g)=\cdots=\ell_m(g)=\frac{\log\lambda}{m},\qquad
       \sum_{j=1}^m\ell_j(g)=\log\lambda,\qquad
       \left(\sum_{j=1}^m\ell_j(g)^2\right)^{1/2}
                   =\frac{\log\lambda}{\sqrt m}.
```
The last expression is the translation length in the usual Riemannian product metric, since each individual translation attains its infimum on its axis. It tends to zero even with this one fixed Salem generator. The sum in (TL1) retains the full logarithmic measure throughout. [The norm argument giving irreducibility at every exponent](forcing-even-degree-in-lehmers-problem.md#one-polynomial-with-every-power-substitution-irreducible).
