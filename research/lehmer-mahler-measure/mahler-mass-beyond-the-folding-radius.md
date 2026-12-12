# Mahler mass beyond the folding radius

For a real monic polynomial $`F`$ of degree $`d`$ with nonzero constant term, put $`F^*(X)=X^dF(1/X)`$. Write $`M`$ for multiplicative Mahler measure. There is a lower bound for $`P=X^mF\pm F^*`$ which charges the exterior roots of $`F`$ according to their radial displacement. It applies when the seed has many exterior roots. We give an irreducible integral family for which the bound stays positive even though every root approaches the unit circle. We also determine which root can remain appreciably outside in the signed upper-half foldings of a Salem polynomial.

## A clipped lower bound

Let $`a_i=\log^+|\alpha_i|`$ for the roots of $`F`$, with multiplicity, and $`H=\log M(F)=\sum_i a_i`$. Fix $`B>0`$ and put $`U=4\sqrt{H/m}+B/m`$. Whenever $`U\le1`$,

```math
 \log M(P)\ge\sum_i (a_i-2U)_++\log(1-e^{-B}).                         \tag{FM1}
```

There is also a radius $`e^u`$ with $`U\le u\le2U`$ on which $`|F^*|\le e^{-B}|X^mF|`$ and outside which $`F`$ and $`P`$ have equal numbers of roots, with multiplicities.

Indeed, [the circle estimate for reciprocal end blocks](periods-and-exterior-roots-of-reciprocal-end-blocks.md#a-circle-selected-using-the-exterior-roots) bounds the mean log supremum of the contribution of an exterior root with logarithmic radius $`a`$, on $`u\in[U,2U]`$, by six. If $`a\le U/2`$, its pointwise log contribution there is at most

```math
 a+\log\frac{u+a}{u-a}\le 4a/U.
```

Here $`U\le1`$ and $`\log((1+x)/(1-x))\le3x`$ for $`0\le x\le1/2`$. If $`a>U/2`$ the previous mean bound is at most $`12a/U`$. Roots inside the closed unit disk have contribution at most one before taking logs. The sum of mean log suprema is therefore at most $`12H/U`$. Since $`(mU-B)U\ge16H`$, a circle avoiding all seed roots has the asserted domination. When $`H=0`$ one may use any circle in the interval. Rouché's theorem gives the equality of the exterior counts. For a monic polynomial $`A`$ with roots $`\beta`$ and degree $`D`$, Jensen's formula reads

```math
 \frac1{2\pi}\int_0^{2\pi}\log|A(e^{u+i\theta})|\,d\theta-Du
 =\sum_{\beta}(\log|\beta|-u)_+\le\log M(A).
```

Use this for $`P`$ and $`F`$ on the chosen circle. Domination bounds the difference of the two normalized integrals from below by $`\log(1-e^{-B})`$, proving (FM1).

## An irreducible family with growing support

For powers of two $`N\to\infty`$ let

```math
 m=9N/16,\qquad a=\lfloor N^{1/3}\rfloor,\qquad c=\lfloor N^{1/4}\rfloor,
 \qquad b=N-m-a.
```

Set $`Q=X^b-2\sum_{j=0}^{c}X^j`$, $`F=(X^a-2)Q`$ and $`P=X^mF+F^*`$. For all sufficiently large $`N`$, $`P`$ is an irreducible reciprocal unit polynomial of degree $`N`$ with at least $`c+1`$ nonzero coefficients. Its roots all satisfy $`|\log|\beta||=o(1)`$ uniformly and

```math
 2-o(1)\le M(P)\le C                                                     \tag{FM2}
```

for an absolute $`C`$. The seed has $`\gg N/\log N`$ exterior roots.

Indeed the two end blocks are disjoint, and the coefficients of $`F`$ in degrees $`0,\ldots,c`$ are all four. Reduction modulo two gives $`P\equiv X^N+1`$. Since $`P(1)=2(2c+1)`$, the shift $`P(X+1)`$ is Eisenstein at two. The polynomial $`(X-1)Q=X^{b+1}-X^b-2X^{c+1}+2`$ has coefficient Euclidean norm $`\sqrt{10}`$, so Jensen and Cauchy–Schwarz give $`M(Q)\le\sqrt{10}`$, whereas $`Q(0)=-2`$ gives $`M(Q)\ge2`$. At any exterior root of $`Q`$ the triangle inequality gives $`(b-c)\log|z|\le\log(2(c+1))`$. These two lower and upper bounds on the sum and individual summands of $`\log M(Q)`$ give the claimed exterior count.

Here $`H\le\log(2\sqrt{10})`$. Take $`B=\log N`$ in (FM1), giving $`U=O(N^{-1/2})`$. The $`a`$ roots of $`X^a-2`$ already contribute at least $`\log2-2aU=\log2-o(1)`$ to the clipped mass. On the unit circle $`|P|\le2|F|`$, giving the upper bound. For each fixed $`r>1`$, all roots of $`F`$ lie inside $`|z|=r`$ for large $`N`$ and $`F^*/F=O_r(1)`$ on this circle. For the second assertion use $`|Q|\ge r^b-2(c+1)r^c`$ and $`|Q^*|\le1+2r^b/(1-r^{-1})`$, and the analogous two-term bound for $`X^a-2`$. Rouché then puts all the roots of $`P`$ inside the circle. Reciprocity gives the matching inner bound. The number of terms of $`P`$, the exterior count of the seed, and the seed degree all tend to infinity. Multiplication by $`X-1`$ does give a polynomial of bounded support here, so a qualitative gap also follows from the [bounded-sparsity theorem of Dobrowolski and Smyth](https://arxiv.org/abs/1606.04376). Formula (FM2) supplies the explicit lower limit two.

The same lower bound holds uniformly for $`2^c`$ independent choices of the seed. Replace $`\sum_{j=0}^c X^j`$ by $`\sum_{j=0}^c e_jX^j`$ with $`e_0=1`$ and each $`e_j\in\{-1,1\}`$. Now $`M(Q)\le\|Q\|_2=\sqrt{4c+5}`$, so $`U=O(\sqrt{\log N/N})`$, still with $`aU=o(1)`$. The constant term of $`Q`$ is unchanged, and $`P(1)=2F(1)`$ is twice an odd integer for every sign choice. All the irreducibility, exterior-count and annular estimates therefore hold uniformly, as does $`M(P)\ge2-o(1)`$. The coefficients $`[X^j]F=4e_j`$ for $`j\le c`$ recover the signs, and the upper block of $`P`$ recovers $`F`$, so these are distinct irreducible reciprocal unit polynomials. For arbitrary signs this proof gives $`M(P)=O(\sqrt c)`$. An absolute upper bound depending only on $`L`$ still holds if at most $`L`$ signs are changed: the coefficient Euclidean norm of $`(X-1)Q`$ increases by at most $`4\sqrt{2}L`$.

## The exceptional seed root in every signed Salem folding

Fix $`B_0>1`$. Let $`S`$ be the minimal polynomial of a Salem number $`1<\lambda\le B_0`$ of degree $`n`$, and put $`h=\log\lambda`$. For odd $`1\le j<n`$ and $`\tau=\pm1`$, split the polynomial $`G=(X^j-\tau)S`$ into its upper half and the reflected lower half. Removing the initial power of $`X`$ from the upper half gives

```math
 G=X^mF-\tau F^*,\qquad d=\deg F=n+j-m\lt n,\qquad m\ge(n+j+1)/2.
```

For all sufficiently large $`n`$ depending only on $`B_0`$ there is a $`C_{B_0}`$ such that exactly one root of $`F`$ is outside the disk of radius $`\exp(C_{B_0}n^{-1/4}\sqrt{\log n})`$. It is real and positive and satisfies

```math
 |\rho-\lambda|<\exp(-nh/16).                                          \tag{FM3}
```

In particular $`\rho`$ is a Perron algebraic integer. Its minimal polynomial is nonreciprocal. If $`\lambda\le\theta_0-\delta`$ for fixed $`\delta>0`$, where $`\theta_0`$ is the real root of $`X^3-X-1`$, at least $`c_{B_0,\delta} n^{1/4}/\sqrt{\log n}`$ of its other conjugates lie strictly outside the unit disk. All the conclusions apply simultaneously for both signs and every indicated shift.

First, $`\log\|S\|_\infty=O_{B_0}(\sqrt n\log n)`$ on the unit circle. For completeness, form the confluent Vandermonde with the $`n`$ roots of $`S`$ and $`J=\lceil\sqrt n\rceil`$ copies of a single point $`z`$ of modulus one. For each derivative order $`s=0,\ldots,J-1`$ divide its row by $`s!`$. The determinant has absolute value $`|\mathop{\mathrm{disc}}S|^{1/2}|S(z)|^J`$. Each derivative row has Euclidean norm at most $`\sqrt{n+J}\binom{n+J}{s}`$ and each ordinary row has norm at most $`\sqrt{n+J}\max(1,|\alpha|)^{n+J}`$. Hadamard and $`|\mathop{\mathrm{disc}}S|\ge1`$ give

```math
 J\log|S(z)|\le O((n+J^2)\log(n+J))+(n+J)h.
```

At roots on the circle the supremum bound is automatic. Cauchy's coefficient estimate for $`G`$ shows that the suprema of $`F`$ and $`F^*`$ on the unit circle, and $`M(F)`$, are at most $`\exp(C_{B_0}\sqrt n\log n)`$ after increasing the constant. Use (FM1)'s circle with $`B=\log n`$. Its logarithmic radius is at most $`T=C_{B_0}n^{-1/4}\sqrt{\log n}`$. Dobrowolski's bound implies $`h\gg(\log\log n/\log n)^3`$ for large $`n`$. Therefore $`G`$ has exactly one exterior root on the outside of that circle, as does $`F`$. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

To identify it quantitatively put $`s=1/\lambda`$ and $`O(w)=S^*(w)(1-sw)/(w-s)`$. This is holomorphic and zero-free on the open unit disk and $`\log|O(0)|=h`$. Its boundary supremum agrees with that of $`S`$ because the Blaschke factor has modulus one there. Harnack applied to $`\log\|S\|_\infty-\log|O|`$ yields, for $`|w|\le e^{-h/2}`$,

```math
 \log |O(w)|\ge -C_{B_0}\sqrt n\log n/h.
```

On $`|z-\lambda|=\Delta=\exp(-nh/16)`$ we have $`|z|\ge e^{h/2}`$ for large $`n`$. The factor $`|(1/z-s)/(1-s/z)|`$ is at least $`c_{B_0}\Delta`$ and $`|z^j-\tau|\ge|z|^j(1-|z|^{-j})\ge c_{B_0}h|z|^j`$. Consequently

```math
 |G(z)|\ge c_{B_0}h|z|^{n+j}\Delta
            \exp(-C_{B_0}\sqrt n\log n/h),\qquad
 |F^*(z)|\le |z|^d\exp(C_{B_0}\sqrt n\log n).
```

Since $`m\ge n/2`$, the power ratio contributes at least $`\exp(nh/4)`$. The logarithmic losses other than $`\log\Delta`$ are $`o(nh)`$ by Dobrowolski. Rouché applied to $`G`$ and $`G+\tau F^*=X^mF`$ puts one root of $`F`$ inside the small disk about $`\lambda`$. Reality and uniqueness make it positive. It exceeds $`e^T`$, and there were no other roots outside the selected circle. A reciprocal minimal factor of $`\rho`$ would divide both $`F`$ and $`F^*`$, hence $`G`$, although $`\rho`$ is nontorsion and $`\deg F<n`$. Finally, Smyth gives $`M(\rho)\ge\theta_0`$. If $`\lambda\le\theta_0-\delta`$ the other conjugates contribute at least a fixed positive quantity to $`\log M(\rho)`$, with contribution at most $`T`$ apiece. This gives the count. [Smyth's nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

The two maximal shifts give both sides of the original axis. For $`j=n-1`$ the upper halves after removing the factor $`X^n`$ are $`(S-1)/X+1`$ and $`(S-1)/X-1`$; any subsequent removal of powers of $`X`$ preserves the positive roots and their signs. At $`X=\lambda`$ their values are $`1-1/\lambda`$ and $`-1-1/\lambda`$ respectively. Beyond the selected radius a monic upper half has just one simple positive root. Its sign at $`\lambda`$ therefore places the corresponding $`\rho`$ strictly below $`\lambda`$ for the plus sign and strictly above for the minus sign. This pair gives lower-degree approximants to an individual Salem number. The estimates permit the other conjugates of the approximants to supply Smyth's lower bound.
