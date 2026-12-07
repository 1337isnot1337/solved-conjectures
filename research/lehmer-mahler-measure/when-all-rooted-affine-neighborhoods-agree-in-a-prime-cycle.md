# Identical rooted affine neighborhoods with different binary growth

For a prime $`p`$ and $`x\in\mathbb F_p^\times`$, give the affine graph the two directed, labelled edges $`z\mapsto xz`$ and $`z\mapsto xz+1`$. Take distances using edges in either direction. A rooted neighborhood retains all directed edges between its vertices, including their labels and loops. Write $`Y_t(x)`$ for the number of distinct endpoints of the binary words of length $`t`$ from zero. At $`n=\lceil\log_2 p\rceil`$ there is an absolute $`c>0`$ such that a positive proportion of the primes in **each** sufficiently large dyad have two multipliers $`x,y`$ of the same order $`q>\sqrt p/\ln p`$ with

```math
p^{\log_2\lambda}\le Y_n(x)\lt p^{1/4},
\qquad Y_n(y)>p^{0.49},
\qquad R=\lfloor c\ln p\rfloor . \tag{1}
```

Here $`\lambda=1.1762808\ldots`$ is Lehmer’s Salem number. There is a bijection pairing the roots of the two graphs, zero with zero, under which **every** pair of rooted radius-$`R`$ neighborhoods is isomorphic. At each pair one follows the same labelled words. The isomorphism of a neighborhood can depend on its root. The two affine actions also have identical radius-$`R`$ Cayley balls on their groups of transformations. [Smyth, *The Mahler measure of algebraic numbers*](https://arxiv.org/abs/math/0701397)

More generally take any fixed nontorsion algebraic unit $`\alpha`$, with degree $`d`$ and logarithmic Mahler measure $`H=\sum_\sigma\ln^+|\sigma\alpha|`$. Fix $`C>0`$, $`n=\lceil C\ln p\rceil`$, and $`CH<\delta<\min(C\ln2,1/2)`$. On a positive proportion of each large dyad the same conclusions hold with $`Y_n(x)<p^\delta`$, $`Y_n(y)\ge p^{\min(C\ln2,1/2)-o(1)}`$ and $`c=c(\alpha,C,\delta)>0`$. The next formula determines the entire binary partition at the first multiplier. If the infimum of positive $`H`$ is zero, the exponent $`\delta`$ can be arbitrarily small at any fixed $`C`$. The radius constant must then shrink since the formal origin has $`2^R`$ distinct forward endpoints at time $`R\le n`$.

## Exact growth along the slow orbit

Put $`Q=\ln X`$ and $`N=\lceil C\ln(2X)\rceil`$ for the dyad $`X<p\le2X`$. For small fixed $`a>0`$ choose two distinct primes $`b\in[aQ,4aQ]`$ by Bertrand’s postulate. Fix either $`b`$, choose $`\beta^b=\alpha`$ and set $`K=\mathbb Q(\alpha)`$. For every sufficiently large prime $`b`$, $`[K(\beta):K]=b`$. Indeed, a smaller degree $`e`$ would give $`z^b=\alpha^e`$ with $`z=N_{K(\beta)/K}\beta\in K`$. Bézout would then give a $`b`$th root of $`\alpha`$ in $`K`$. These possible roots are algebraic integers of bounded degree and bounded conjugates, so their monic integer polynomials belong to a fixed finite set. No one nontorsion number can be such a root for two different exponents. If $`P`$ is the minimal polynomial of $`\alpha`$, then $`P(T^b)`$ is the minimal polynomial of $`\beta`$ and its logarithmic Mahler measure is $`H`$. [Capelli’s binomial criterion](https://arxiv.org/pdf/0904.3057#page=27)

For $`t=mb+r`$, $`0\le r<b`$, separate the digit positions modulo $`b`$. The powers $`1,\beta,\ldots,\beta^{b-1}`$ are independent over $`K`$. Two binary words agree at $`\beta`$ precisely when they agree separately on every residue class at $`\alpha`$. Thus

```math
Y_t(\beta)=Y_{m+1}(\alpha)^r Y_m(\alpha)^{b-r},
\qquad Y_t(\beta)=2^t\quad(0\le t\le bd). \tag{2}
```

Counting $`\mathbb Z[\alpha]`$ in its real and complex embeddings gives $`\ln Y_j(\alpha)\le jH+O_\alpha(\ln(j+1))`$. The box at each place has radius at most $`j\max(1,|\sigma\alpha|)^j`$, and adjoining a fixed lattice fundamental domain bounds the count by the enlarged volume, with complex places counted twice. Choose $`u`$ strictly between $`CH`$ and $`\delta`$. Making $`a`$ small makes both $`\lfloor N/b\rfloor`$ and $`\lfloor N/b\rfloor+1`$ sufficiently large that (2) gives $`Y_N(\beta)\le X^{u+o(1)}`$ for each of the two primes $`b`$.

Choose one width-$`N`$ word for every distinct endpoint at $`\beta`$. Each difference $`F`$ of two representatives has nonzero integer norm whose absolute value has logarithm at most $`bd\ln N+(N-1)H`$. A zero after reduction at any marked root of $`P(T^b)`$ forces $`p`$ to divide this norm, by the determinant of multiplication in $`\mathbb Z[\beta]`$. The two choices of $`b`$ together therefore cost at most $`X^{2u+o(1)}`$ primes. On all remaining primes every reduction $`x`$ of $`\beta`$ has exactly the partition (2) simultaneously for $`0\le t\le N`$, by padding with zero digits. For $`\alpha=\lambda`$ the real binary sums at width $`j`$ have greatest consecutive gap at most one: on adding the next power the two translates have separation at most one because $`\lambda^j\le1+\sum_{i<j}\lambda^i`$. Hence $`Y_j(\lambda)\ge1+\sum_{i<j}\lambda^i\ge\lambda^j`$ and (2) gives $`Y_n(x)\ge\lambda^n`$. Since $`\log_2\lambda<1/4`$, there is a strict choice of $`u,\delta<1/4`$ giving (1).

## A common finite list of relation tests

Let $`M=\lfloor c_1Q\rfloor`$ with $`0<c_1<a/3`$ and $`5c_1\ln2<1/4`$. Test every nonzero integer Laurent polynomial $`F`$ supported in $`[-M,M]`$ with sum of absolute coefficients at most $`M`$. There are at most $`2^{5M+2}`$ tests, by choosing the coefficient magnitudes by stars and bars and then the signs. The polynomial $`T^M F`$ has degree at most $`2M<bd`$, so its value at $`\beta`$ is nonzero. Its absolute norm has logarithm at most $`bd\ln M+2MH`$. Excluding its dyadic prime divisors for both $`b`$ and all tests removes $`O(X^{1/4}\ln Q)`$ primes.

Let $`L`$ be the normal closure of $`K`$. The primes splitting completely in $`L`$ constitute a fraction $`1/[L:\mathbb Q]+o(1)`$ of each dyad. Remove primes dividing a norm of $`\alpha^j-1`$ for $`1\le j\le\sqrt{2X}/\ln X`$. Their number on the dyad is $`O_\alpha(X/(\ln X)^3)`$ since the log absolute norm is at most $`d\ln2+jH`$. Also remove primes with both candidate $`b`$ dividing $`p-1`$, at most $`O_a(X/Q^2+1)`$ integers. Together with the previous deletions this leaves the stated positive proportion. Choose any marked root $`x_0`$ of $`P`$ and a candidate $`b\nmid p-1`$. The unique solution $`x^b=x_0`$ in $`\mathbb F_p^\times`$ is a root of $`P(T^b)`$ and has the same order $`q`$ as $`x_0`$. [Stevenhagen and Lenstra, *Chebotarëv and his density theorem*](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf)

Among the $`\varphi(q)\ge p^{1/2-o(1)}`$ generators of this same subgroup, at most $`2M\,2^{5M+2}`$ fail any of the Laurent tests by polynomial root counting. For two independent fair width-$`n`$ words, their collision probability averaged over all these generators is at most $`2^{-n}+(n-1)/\varphi(q)`$: identical words have probability $`2^{-n}`$ and every other difference has at most $`n-1`$ roots. Restricting to the passing generators increases this upper bound by at most $`1+o(1)`$. Choose one such $`y`$ with collision probability at most the restricted average. Cauchy–Schwarz gives the stated lower bound for $`Y_n(y)`$.

## Matching vertices, including those with short stabilizers

In the formal affine group $`\mathbb Z[T,T^{-1}]\rtimes\mathbb Z`$ take generators $`z\mapsto Tz`$, $`z\mapsto Tz+1`$ and their inverses. They generate the whole group by conjugating translation by one. A word $`w`$ of length at most $`l=2R+1`$ acts as $`z\mapsto T^{a_w}z+P_w(T)`$ with $`|a_w|\le l`$, exponents of $`P_w`$ in $`[-l,l]`$ and $`\|P_w\|_1\le l`$. Choose $`c`$ so $`4l\le M`$ and $`l<q`$. At either mark, a zero-height word fixes all vertices when $`P_w=0`$ and fixes none otherwise. A word of nonzero height has a unique formal fixed point in $`\mathbb Q(T)`$,

```math
f_w=\frac{P_w(T)}{1-T^{a_w}}. \tag{3}
```

The denominators stay nonzero at both marks. Two distinct such rational functions remain distinct because their cross-difference is a nonzero tested Laurent polynomial of exponent span contained in $`[-2l,2l]`$ and coefficient norm at most $`4l`$. Pair each value $`f_w(x)`$ with $`f_w(y)`$, and pair the remaining vertices arbitrarily. At every paired root the same words of length at most $`2R+1`$ fix the root. This determines the full induced rooted ball: two words of length at most $`R`$ agree there precisely when the inverse of one followed in composition by the other fixes the root. Testing an additional generator between them detects each labelled edge. At a catalogued vertex the reference ball is the formal affine action on $`\mathbb Q(T)`$ at $`f_w`$. In particular $`0`$ has its multiplication loop. Outside the catalogue the reference is the regular Cayley ball of the formal affine group. For the two finite groups of transformations the same test on the identity transformation gives this regular ball at every group element.

The same comparison allows additional labelled affine maps specified by $`z\mapsto T^az+P(T)`$ with $`|a|\le W`$, $`\mathrm{supp}(P)\subset[-W,W]`$ and $`\|P\|_1\le B`$. A word of length $`l`$ in these maps and their inverses has height at most $`lW`$ and translation of coefficient norm at most $`lB`$, supported in $`[-(l+1)W,(l+1)W]`$. Thus the identical all-vertex conclusion at radius $`R`$ holds whenever $`(2l+1)W\le M`$ and $`4lB\le M`$, using the same catalogue construction for the enlarged set of labels.
