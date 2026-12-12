# The Fallat–Xing spread problem for negative lower endpoints

For a real symmetric matrix let $`s`$ be its largest eigenvalue minus its smallest. All entries, including those on the diagonal, vary independently subject to symmetry. Write $`J`$ for the all-ones matrix. Put

```math
-1\lt a<0,\qquad \beta=1-a,\qquad g=2-\beta,\qquad d=4-\beta=2+g,\qquad M=1/d .
```

**Theorem.** For every $`n\ge21`$ the maximum of $`s(A)^2`$ on the entry interval $`[a,1]`$ is

```math
\max_{k\in\{0,\ldots,n\}} F(k),\qquad
F(k)=n^2+\beta(2nk-dk^2)=4Mn^2-\beta d(k-Mn)^2 .
```

The block matrix $`J-\beta 1_K1_K^T`$ gives $`F(k)`$ for $`k=|K|`$ by its trace and squared Frobenius norm (its two nonzero eigenvalues have opposite signs when $`0<k<n`$). The maximizing integer is nearest to $`Mn`$.

The proof uses the spectral shift of [Sahraneshinsamani, Section 4](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/sp08-perron-moment.pdf). The key is to keep **all** the interior eigenvalues in the estimate, at the scale of the integer rounding loss. A four-vertex test then removes the extra signed patterns that arise for negative lower endpoints. We use the same author's discrete face theorem at the last step.

## A bound that detects four rows

Suppose a maximizing $`A`$ beats the displayed maximum strictly. It has both signs of eigenvalues since $`s(A)>n`$ and its operator norm is at most $`n`$. By convexity choose a vertex $`A=J-\beta H`$, with $`H`$ binary and symmetric. In this section eigenvalues are in decreasing order. Set

```math
u=n^{-1/2}\mathbf1,\quad D=H/n,\quad B=A/n,\quad
m=\lambda_1(D)>0,\quad t=\beta m,\quad X=B+tI\succeq0 .
```

Write the extreme eigenvalues of $`X`$ as $`c\pm p`$, and the remaining ones as $`t+b_i`$ for $`2\le i\le n-1`$. Put

```math
\epsilon=M-p^2,\quad S=\sum_{i=2}^{n-1} b_i^2,\quad r=\max(0,-b_{n-1}).
```

We prove

```math
0\le S-\frac g2 r^2
\le\beta(1+g)\epsilon
<\frac{\beta^2(1+g)d}{16n^2}. \tag{1}
```

The strict upper bound follows from rounding $`Mn`$. To see the middle inequality, first assume $`\epsilon\ge0`$. The calculation also works for real $`0\le H_{ij}\le1`$.

Take a nonnegative unit Perron vector $`q`$ of $`D`$. Then $`w=(q^Tu)^2\ge q^TDq=m`$ and $`Xq=\sqrt w\,u`$. On an orthonormal eigenbasis $`Xv_i=Y_i v_i`$ put mass $`Y_i(q^Tv_i)^2/w`$ at $`Y_i`$. This is a probability measure, with no mass at zero, satisfying

```math
\mathbb E Y=1,\qquad
\mathbb E Y^2=u^TXu=1+t-\beta u^TDu,\qquad
\mathbb E(1/Y)\le1/w\le 1/m .
```

Let $`L(Y)=(c+p-Y)(Y-c+p)`$, $`G=\mathbb E L(Y)`$ and

```math
R=2c-1-(c^2-p^2)/m,\qquad R_0=R+\epsilon/m .
```

The factor $`L`$ is nonnegative and vanishes at the extremes. Thus $`G\ge(t-r)\mathbb E(L(Y)/Y)\ge(t-r)R_+`$, where $`R_+=\max(R,0)`$. Here $`t-r\ge0`$ and $`c^2-p^2\ge0`$.

Using $`\mathop{\mathrm{tr}} B^2=2(c-t)^2+2p^2+S`$ and expanding $`G`$ gives

```math
\begin{aligned}
\beta\epsilon&= E+S+gG+\beta^2(u^TDu-\mathop{\mathrm{tr}}D^2),
\\ E&=2(c-t)^2+g(c-1)^2+gt-2gM .
\end{aligned}
```

The last term in the first line is nonnegative by $`H_{ij}^2\le H_{ij}`$. With $`h=c-2M`$, $`k=m-M`$ and $`z=\beta(k-h/2)`$, direct expansion yields

```math
Q=E+gtR_0=2z^2+gd h^2/2,\qquad
mR_0=M(\beta k-2h)+2hk-h^2 .
```

We claim $`gR_+^2\le2Q`$. We may assume $`R>0`$.

1. If $`c<\sqrt M`$, then $`R\le 2c-1\le\sqrt d\,|h|`$.
2. If $`\sqrt M\le c\le 2M`$, the function $`2c-1-(c^2-M)/m`$ is concave in $`m`$. Its tangent at $`m=c/2`$ gives
   $`R\le R_0\le-h/c+4(1-M/c^2)z/\beta`$.
   By Cauchy–Schwarz the square is bounded by $`Q`$ times
   $`2v/g+8(1-v)^2/\beta^2`$, with $`v=M/c^2\in[d/4,1]`$.
   The convex coefficient is at most $`2/g`$ at both endpoints, since $`d+g\le4`$.
3. If $`h\ge0`$, positivity of $`mR_0`$ forces $`k>0`$. Then $`2h(k-M)-h^2\le k^2\le\beta k^2`$, so $`R\le R_0\le\beta k`$. Minimizing $`Q`$ over $`h`$ gives $`Q\ge \beta^2 gd k^2/(\beta^2-3\beta+4)`$, which suffices.

Consequently

```math
\beta(1+g)\epsilon\ge Q+S-grR_+
\ge S-gr^2/2 ,
```

by completing the square in $`\sqrt Q`$. If $`\epsilon<0`$, replace $`H`$ by $`\theta H`$ for some $`0<\theta<1`$ giving $`\epsilon=0`$, using continuity and the spread of $`J`$. The first inequality is now strict because $`H`$ had a nonzero entry. This contradicts $`S\ge r^2`$ and proves (1).

## The forbidden patterns

For a principal four-by-four submatrix $`P`$ of $`H`$, write $`C=J/(2-g)-P`$ and denote its decreasing eigenvalues by $`\gamma_i`$. Interlacing in $`A/\beta`$ and (1) give

```math
(\gamma_2)_+^2+(1-g/2)(-\gamma_3)_+^2
< (1+g)(2+g)/16. \tag{2}
```

Indeed the second largest and second smallest eigenvalues counted here are distinct positions. We discard the other squares. The following masks, up to simultaneous permutation, violate (2).

- Start with the three rows $`101,011,110`$. Extend by a fourth row $`1001`$, $`1000`$ or $`0000`$, filling the fourth column by symmetry.
- Write $`T_i`$ for the square mask of order $`i`$ whose entries are one exactly at positions $`j+k\le i+1`$ (one-based). Use the notation $`(i,j,z)=T_i\oplus T_j\oplus 0_z`$, omitting empty summands. The masks $`(3,1,0)`$, $`(2,2,0)`$, $`(3,0,1)`$, $`(2,1,1)`$ violate (2).
- In $`(2,0,1)`$, duplicate either of the first two indices, copying its row and column, including its diagonal in the intersection.

Here is a reproducible integer certificate. [check_patterns.py](check_patterns.py) gives the nine masks explicitly with rational interval endpoints and witnesses. Run `python3 -I -B check_patterns.py`. On each interval $`[l,b]`$, $`C(g)`$ increases in the positive semidefinite order. For a positive witness $`x`$ the script verifies that $`(x/1000)I-C(l)`$ has at least two negative eigenvalues. For a positive witness $`y`$ it does the same for $`(y/1000)I+C(b)`$. It counts sign changes of leading principal minors starting with 1, checking nonvanishing throughout, i.e. the signs of the pivots in symmetric elimination. A zero witness simply bounds a positive part by zero. The final integer comparison verifies

```math
x^2+(1-b/2)y^2>10^6(1+b)(2+b)/16 .
```

The script checks contiguous coverage of $`[0,1]`$ for each mask. There are 25 intervals altogether. No floating point eigenvalue test is used.

## Why signs do not add another case

Let $`x,y`$ be orthogonal unit eigenvectors at the top and bottom of $`A`$. Set $`W=xx^T-yy^T`$. Entrywise optimization of the Rayleigh difference gives the value

```math
(g/2)\sum_{ij} W_{ij}+(\beta/2)\sum_{ij}|W_{ij}|.
```

Flipping the signs of both vectors on any subset preserves the absolute-value term. Thus every cut has nonnegative sum of crossing entries of $`W`$, since $`g>0`$. Also $`X_0=\sum_i x_i`$ and $`Y_0=\sum_i y_i`$ satisfy $`X_0^2>Y_0^2`$. Indeed the average signed sum over all sign choices equals $`\mathop{\mathrm{tr}}W=0`$, and the sum is nonconstant unless all off-diagonal entries vanish (multiply by a pair of signs and average). A diagonal $`W`$ would give spread at most $`\beta`$. Take $`X_0>0`$.

There are no zero entries of $`W`$. Otherwise we can change the corresponding entry of $`A`$ symmetrically without altering the Rayleigh difference. Both vectors still attain their respective Rayleigh extremes. If the quotients change then both vectors are eigenvectors of the change with the same nonzero eigenvalue, impossible since its nonzero eigenvalues are simple. Hence both are annihilated by the change. This would give an index where both coordinates vanish. All entries there would then be free, and taking that row and column all ones contradicts $`X_0>0`$ in the top eigenvector equation.

Consequently $`H_{ij}=1`$ exactly for $`W_{ij}<0`$. Call an index **low** if $`|x_i|>|y_i|`$ and **high** otherwise. A low index has $`X_0 x_i-Y_0 y_i\ge W_{ii}>0`$ by the singleton cut, so $`x_i>0`$. All low-low entries of $`H`$ vanish. The high vertices form at most two cliques, according to the sign of $`y_i`$, with loops and no edges between cliques. Within each clique the sets of low neighbors are nested. Indeed for a low $`i`$ and high $`j`$ the edge condition compares $`y_i/x_i`$ with $`x_j/y_j`$, in the direction determined by the sign of $`y_j`$.

If a low vertex meets both cliques, it gives the first three rows $`101,011,110`$ above with one high neighbor from each. Every other high vertex must meet this low vertex by the first forbidden extension (interchange the two highs as needed). Every other low vertex must meet both selected high vertices by the next two extensions. Repeating the high-vertex argument with each such low vertex forces **all** high-low edges. The cut separating lows from highs then has strictly negative sum, impossible.

We have therefore obtained a direct sum of two nested patterns and a zero block, with each low having neighbors in at most one clique. Merge equal rows within each pattern, retaining one representative per class. With $`m`$ distinct nonempty low neighborhoods strictly nested in a clique, the high classes are the $`m`$ successive differences starting from the empty set, possibly followed by the unused part of the clique. Ordering these high classes first, then the lows in decreasing neighborhood order, gives $`T_{2m}`$ or $`T_{2m+1}`$ respectively. This includes the case of a clique alone. All isolated lows give just one more class. Thus $`H`$ is obtained from $`(i,j,z)`$ with $`i\ge j`$, $`z=0,1`$ by duplicating indices.

## Finishing the reduction

The case $`i=0`$ has no high vertex, contrary to $`\mathop{\mathrm{tr}}W=0`$. If $`j=z=0`$ there is an all-one row of $`H`$, contrary to the singleton cut. Each $`T_i`$ contains every smaller $`T_k`$, by successively deleting the middle index (the last high for odd order, the first low for even order). Hence the four direct-sum obstructions imply

- $`i\le2`$ by $`(3,1,0)`$ and $`(3,0,1)`$,
- $`j\le1`$ by $`(2,2,0)`$, and
- if $`i=2`$ then $`j+z=1`$ by $`(2,1,1)`$.

In $`(2,0,1)`$ the duplication obstructions leave exactly one vertex in each of the first two classes. Thus $`\lambda_1(H)<2`$ and $`s(A)\le n+2\beta`$. But

```math
\max F(k)\ge n^2+\beta(n^2/3-3/4)>(n+2\beta)^2
```

for $`n\ge21`$.

The pattern $`(2,1,0)`$ gives precisely the pattern of entries

```math
\begin{pmatrix}
a&a&1
\\ a&1&1
\\ 1&1&a
\end{pmatrix}
```

with positive integer multiplicities. [Sahraneshinsamani, Theorem 2.1 and discrete certificate](https://github.com/snima/sp08-perron-moment-continuations/blob/9937d10b31801552228f964ac5ca938158b1b88c/certificates/verify_sp08_face210_discrete_all_a.py) gives the required integer bound for this face for all $`n\ge9`$. The certificate uses block proportions, so its squared bound is $`\max F(k)/n^2`$.

When $`i=1`$, one clique with isolated lows is the candidate itself. Two cliques without lows are impossible since all indices would be high. It remains to consider two cliques of sizes $`x\ge y>0`$ and $`z>0`$ isolated lows, now using letters for multiplicities. On the three normalized block indicators the matrix is

```math
vv^T-\beta\mathop{\mathrm{diag}}(x,y,0),\qquad v=(\sqrt x,\sqrt y,\sqrt z)^T .
```

It has one positive and two negative eigenvalues by congruence, and the larger negative eigenvalue is $`-\beta r`$ with $`0<r<y`$. Indeed the secular equation there is

```math
\beta=\frac{x}{x-r}+\frac{y}{y-r}-\frac zr ,
\qquad
z=gr+\frac{r^2}{x-r}+\frac{r^2}{y-r} .
```

The first right side increases from minus infinity to plus infinity, and interlacing places the smaller eigenvalue at or below $`-\beta y`$. This includes $`x=y`$. Put $`w=y-r`$. The squared spread is

```math
2(n^2-\beta g(x^2+y^2))-2\beta^2 r^2-(n-\beta(x+y)+\beta r)^2
```

by the sum and sum of squares of the two extreme eigenvalues. Subtracting $`F(x)`$ and substituting for $`z`$ gives

```math
\frac{s(A)^2-F(x)}{\beta}=
-2(\beta-1)(x-r)w-gw^2-2r^2\left(1-\frac w{x-r}\right)\le0 ,
```

since $`w\le x-r`$. This eliminates the last pattern and proves the theorem.

## Exact choice of the root in the cited face certificate

For clarity, the floating point anchor calls in the external verifier can be dispensed with for the part used here. Take its normalized masses $`x,y,z>0`$ on the three groups of $`(2,1,0)`$. Write $`T`$ and $`e_2`$ for the trace and the second elementary symmetric function of the three quotient eigenvalues, $`\Gamma=T^2-3e_2`$, and $`D`$ for the cubic discriminant. The seven negative-parameter patches in Part 2 of the linked program certify, by rational Bernstein coefficients,

```math
W(W-\Gamma)^2-D\ge0
```

for the indicated choice $`W=F(nu)/n^2`$ with $`u=x,z`$ or $`x+z`$. This polynomial in $`W`$ is the product over the three squared gaps. To identify the largest one, it suffices to know $`W>\Gamma`$ since the polynomial strictly increases above $`\Gamma`$.

In the interior $`-1<a<0`$ the quotient has negative determinant $`-\beta^2(1+a)xyz`$ and a positive diagonal entry. A repeated eigenvalue could only be the positive one. In that case the quotient is $`\lambda I-vv^T`$ with $`\lambda>0`$. Its three off-diagonal entries force $`v_1^2=-ax`$, so the first diagonal entry $`ax`$ gives $`\lambda=0`$, impossible. Thus $`D>0`$ and the certified inequality precludes $`W=\Gamma`$.

Each patch at fixed $`a`$ has connected interior (linear inequalities in the masses). In the closure of patches 1, 2, 4a and 4b use $`x=0,z=M`$. There the selected $`W`$ is the squared spread of a single clique with a third eigenvalue zero strictly between its two extremes, giving $`W>\Gamma`$. For patches 3, 5a and 5b use $`z=0,x=M`$. At $`a=0`$ the latter point has $`\Gamma=(1-M)^2<W=4M`$, and the patches vary continuously with $`a`$ (equivalently use the unit-cube parametrizations in the certificate). Hence in each connected open patch $`W>\Gamma`$ throughout, with the squared-gap bound extending to the boundary by continuity. This supplies the root choice using just the exact part of the cited check.
