# The exceptional dilations of a slow binary endpoint law

How many scalars $`c\in\mathbb F_p^\times`$ make the sum $`X+cX'`$ substantially less spread out than the independent pair $`(X,X')`$? At reductions of a small-measure source, the answer at each dilation is controlled by the height of one ratio of endpoint differences. The number of dilations at a prescribed entropy loss has a sharp exponent. A support version applies unconditionally to Lehmer's Salem number and the plastic number.

Let $`K=\mathbb Q(\alpha)`$ for a nontorsion algebraic unit of degree $`d`$ and logarithmic Mahler measure $`H=\ln M(\alpha)`$. At any reduction $`x`$ modulo a prime $`p`$, take $`n\asymp\ln p`$, $`B=nH`$, and use the endpoint $`X=\sum_{i<n}B_i x^i`$ of independent fair bits. Let $`X'`$ be an independent copy. Use Rényi entropies $`H_s`$, including log support, Shannon entropy and negative log peak at orders zero, one and infinity. Suppose $`H\to0`$ and $`d\ln(2n)=o(B)`$. For every scalar $`c`$ there is a unique native slope $`z_c\in K^\times`$ if two distinct pairs of endpoint values have the same image at $`c`$. Otherwise assign height $`+\infty`$. Write $`h_K(z)=d\,h(z)`$, where $`h`$ is the absolute logarithmic Weil height. Uniformly over scalars, reducing roots and $`0\le s\le\infty`$,
```math
 H_s(X+cX')=B+\min\{B,h_K(z_c)\}+o(B).                                  \tag{1}
```

Put $`E_s=H_s(X)`$, $`M_s(t)=\#\{c\in\mathbb F_p^\times:H_s(X+cX')\le t\}`$ and $`b(t)=\min\{B,(t-B)_+\}`$. Uniformly in $`s,t`$,
```math
 \begin{aligned}
 \ln(1+M_s(t))&=2b(t)+o(B) &&(t\lt 2E_s),
 \\ M_s(t)&=p-1 &&(t\ge2E_s).
 \end{aligned}                                                           \tag{2}
```
Thus for each fixed $`0<\beta<1`$ there are $`\exp[(2\beta+o(1))B]`$ dilations at entropy at most $`(1+\beta)B`$. The exact threshold matters when $`\beta`$ tends to one. The estimates hold at every prime along every sequence satisfying the hypotheses, with no order test. Existence of nontorsion units with $`H\to0`$ remains open.

## A collision identifies the slope at the same prime

Write $`\mathcal S`$ for the distinct length-$`n`$ native endpoints. At each embedding put $`R_\sigma=n\max(1,|\sigma\alpha|)^{n-1}`$ and $`W=\ln\prod_\sigma R_\sigma=d\ln n+(n-1)H`$. All embedding products count conjugate pairs twice. The following finite argument just requires
```math
                             2W+d\ln2\lt\ln p.                             \tag{3}
```
Fix a prime ideal of the maximal order $`\mathcal O_K`$ above the evaluation kernel in $`\mathbb Z[\alpha]`$. Every endpoint difference has modulus at most $`R_\sigma`$ at each embedding. Its nonzero norm is below $`p`$, so distinct endpoints remain distinct on reduction. A nontrivial collision at $`c`$ expresses it as a ratio of nonzero differences $`u,v\in\mathcal S-\mathcal S`$. The denominator has nonzero reduction. If another ratio gives the same $`c`$, the norm of $`uv'-u'v`$ has modulus at most $`2^d e^{2W}<p`$. Thus the ratios coincide in $`K`$. At such a scalar the modular fibers are exactly the native fibers of $`(a,b)\mapsto a+z_cb`$. At all other scalars this map on endpoint pairs is injective after reduction. Different scalars with a collision give distinct native slopes.

Let $`J=\mathcal O_K\cap z^{-1}\mathcal O_K`$ be the denominator ideal of $`z\ne0`$. Taking ideal valuations gives $`\mathcal O_K+z\mathcal O_K=J^{-1}`$ and $`h_K(z)=\ln NJ+\sum_\sigma\ln^+|\sigma z|`$. For a slope $`u/v`$ from differences, $`(v)\subseteq J`$ implies $`h_K(u/v)\le\sum_\sigma\ln\max(|\sigma u|,|\sigma v|)\le W`$.

In a translate of a fractional ideal $`I`$, restrict the embedding coordinates to translated intervals and complex discs with radii $`A_\sigma>0`$, equal on conjugate places. Divide each coordinate by its radius. The maximum-norm distance between distinct scaled points is at least $`(NI/\prod_\sigma A_\sigma)^{1/d}`$ because their unscaled difference generates a subideal of $`I`$. Packing disjoint balls of half that distance in the enlarged unit ball bounds their number by $`3^d\max(1,\prod_\sigma A_\sigma/NI)`$.

In a fiber of $`a+zb`$ the changes in $`b`$ belong to $`J`$. Their modulus at each embedding is at most $`R_\sigma/\max(1,|\sigma z|)`$ by the bounds on changes in both $`a`$ and $`b`$. The outputs belong to $`J^{-1}`$ and have radii at most $`2R_\sigma\max(1,|\sigma z|)`$. Therefore
```math
 \begin{aligned}
 \ln(\text{largest number of endpoint pairs in a fiber})
    &\le(W-h_K(z))_++d\ln3,
 \\ \ln|\mathcal S+z\mathcal S|&\le W+h_K(z)+d\ln6 .
 \end{aligned}                                                            \tag{4}
```
These bounds have no discriminant or index factor.

In the moving regime (3) holds eventually and $`W=B+o(B)`$. The native fair-binary law has largest atom at most $`\exp[-(1-o(1))B]`$ by the one-word peak estimate. Also $`|\mathcal S|\le3^d e^W`$ by packing. Multiplying the fiber bound in (4) by the square of the one-word peak bounds the output peak. Taking the smaller of the support bound in (4) and $`|\mathcal S|^2`$ bounds its support. Both bounds give (1) at every Rényi order, also in the injective case, and $`E_s=B+o(B)`$ uniformly. [Native one-word peak estimate](how-products-of-binary-endpoints-fill-the-multiplicative-prime-cycle.md#entropy-of-one-word-and-reduction-of-products)

## Counting all exceptional scalars

For $`0\le w\le W`$ the number of elements $`z\in K^\times`$ with $`h_K(z)\le w`$ is at most $`\exp[2w+O(d\ln(2n))]`$ whenever $`W=O(n)`$. Indeed the denominator ideals have norm at most $`e^w`$. Summing their inverse norms to the power $`1+1/n`$ bounds their number by $`e^{w(1+1/n)}\zeta(1+1/n)^d`$, since the local Euler factors of the Dedekind zeta function are bounded by those of $`\zeta^d`$. For a fixed denominator round each $`\max(1,|\sigma z|)`$ up to the next dyadic power. There are at most $`(2+w/\ln2)^d`$ shapes and each has product of radii at most $`2^d e^w/NJ`$. Packing in $`J^{-1}`$ bounds its occupancy by $`6^d e^w`$. This proves the claimed count. For $`t<2E_s`$ injective scalars are absent, so (1) and $`h_K(z_c)\le W`$ supply the upper bound in (2), even if $`t`$ tends to the threshold. For $`t\ge2E_s`$, applying a deterministic function to the pair can only decrease its Rényi entropy, giving exactly $`p-1`$ scalars.

For the matching lower bound fix $`0<\lambda\le1`$ and put $`m=\lfloor\lambda n\rfloor`$. Let $`A`$ consist of the distinct **nonzero** native endpoints of this prefix. The peak and embedding bounds give $`\ln |A|=mH+o(B)`$ since $`mH\sim\lambda B\to\infty`$. Its ratio set has
```math
                         \ln |A/A|=2mH+o(B).                              \tag{5}
```
Indeed any product of two elements of $`A`$ generates an integral ideal of log norm $`O(B)`$. Put $`U=\sqrt{B/(d\ln(2n))}\to\infty`$. At most $`dU`$ prime ideals have norm at most $`U`$. Selecting their exponents for the first factor costs $`O(dU\ln(2B))=o(B)`$ in the log count. The larger primes have total multiplicity $`O(B/\ln U)`$, and assigning their copies to either factor also costs $`o(B)`$. For any prescribed factor ideal the logarithms of the embedding moduli of its possible generators in $`A`$ lie in $`[-O(B),O(B)]^d`$, using the nonzero integer norm. Distinct generators up to torsion have log vectors separated in maximum norm by $`\gg 1/[d(\ln(2d))^3]`$ by Dobrowolski's bound applied to their unit ratio. There are at most $`2d^2`$ roots of unity in the field. Packing these vectors costs $`O(d\ln(2n))=o(B)`$. Thus there are at most $`e^{o(B)}`$ ordered factorizations of any nonzero product. Counting $`a/b=c/d'`$ as $`ad'=bc`$ bounds the number of equal ratios by $`|A|^2 e^{o(B)}`$. Cauchy–Schwarz proves (5). [Product and unit-generator estimates](how-products-of-binary-endpoints-fill-the-multiplicative-prime-cycle.md#how-many-native-factorizations-one-value-admits)

These ratios remain distinct modulo $`p`$ by (3). Each gives a genuine collision between $`(a,0)`$ and $`(0,b)`$ at $`c=a/b`$, of height at most $`mH+d\ln(2m)`$ by the numerator and denominator embedding bounds. For uniformity in (2), take any sequence below threshold along which $`b(t)/B\to\beta`$. If $`\beta>0`$, every fixed $`0<\lambda<\beta`$ gives at least $`\exp[(2\lambda+o(1))B]`$ qualifying scalars by (1) and (5). Let $`\lambda\uparrow\beta`$. For $`\beta=0`$ the lower bound on $`\ln(1+M_s(t))`$ is automatic. This also handles $`\beta=1`$ with no assumption about the sign of $`E_s-B`$.

## A fixed Salem or Pisot source

Fix a Salem or Pisot unit $`1<\alpha<2`$, so $`H=\ln\alpha`$. Take $`n\to\infty`$ at any reducing primes satisfying (3). For support cardinality the explicit error in (1) is
```math
 \ln |S_n(x)+cS_n(x)|
      =B+\min\{B,h_K(z_c)\}+O_\alpha(\ln(2n)),                           \tag{6}
```
where $`S_n(x)`$ is the ordinary endpoint set. For $`s=0`$ the full count (2) holds with its $`o(B)`$ error. At the original width $`n=\lceil\log_2p\rceil`$ this applies unconditionally whenever $`\alpha<\sqrt2`$, including Lehmer's Salem number and the plastic number, at every sufficiently large reducing prime.

In fact $`\ln|\mathcal S|=B+O_\alpha(\ln(2n))`$. The upper estimate is the embedding bound. The consecutive gaps in the real binary support are at most one: adjoining the translate by $`\alpha^j`$ preserves this bound since $`\sum_{i<j}\alpha^i\ge\alpha^j-1`$. Its span is comparable to $`\alpha^n`$. Thus a uniform choice of a *distinct endpoint value* has peak $`\exp[-B+O_\alpha(\ln(2n))]`$. Applying (4) with that law proves (6), since its sum has the same support as the fair-bit sum. The denominator count and proof of (5) apply unchanged, using the real support estimate at the prefix. This proves the fixed-source count without requiring a fair-bit entropy hypothesis. [Real support estimate](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#identical-eigenvalues-and-different-endpoints)

In particular the original-width fixed-source examples have $`\exp[(2\beta+o(1))n\ln\alpha]`$ dilations with $`|S_n(x)+cS_n(x)|\le\exp[(1+\beta)n\ln\alpha]`$ for each fixed $`0<\beta<1`$. Their order can exceed $`\sqrt p`$ on a positive fraction of each sufficiently large prime dyad by the norm and divisor-interval sieve. The calculation identifies the arithmetic slopes preserving concentration of these binary endpoints. The uniform single-multiplier growth exponent remains open. [High-order reductions](isospectral-binary-affine-walks-with-different-logarithmic-growth.md#a-positive-proportion-at-orders-above-the-square-root)
