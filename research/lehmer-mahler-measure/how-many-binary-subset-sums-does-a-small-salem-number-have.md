# How many binary subset sums does a small Salem number have?

Let $`\beta`$ be a Salem number of degree $`d`$, and write
$`S_n=\{\sum_{j=0}^{n-1}b_j\beta^j:b_j\in\{0,1\}\}`$.
Let $`\vartheta`$ be the plastic number, the real root of $`\vartheta^3=\vartheta+1`$. If $`1<\beta<\vartheta`$, then

```math
                    |S_n|\asymp_\beta \beta^n n^{d-2}.                 \tag{1}
```

The lower bound holds locally in the following geometric sense. Choose one embedding from each conjugate pair on the unit circle, and project the elements of $`S_n`$ to the expanding real place and these complex places. A translate of the product of an interval of length $`c_\beta\beta^n`$ and a real $`(d-2)`$-dimensional ball of radius $`c_\beta n`$ is within distance $`C_\beta`$ of the projected set. All constants, including the starting length, depend on the chosen algebraic number.

## Two choices of signs

First suppose $`\beta<2^{1/3}`$. The next section extends the construction to every $`\beta<\vartheta`$ in the theorem.

Write $`u=d-2=2s`$ and let $`z_1,\ldots,z_s`$ be the chosen conjugates. On $`V=\mathbb C^s`$ use the real Euclidean inner product. Put

```math
 R=\mathrm{diag}(z_i^3),\qquad D=(z_i^2)_i,\qquad
 L=u,\qquad c=\min_{\|w\|=1}\sum_{j=0}^{L-1}|\langle w,R^jD\rangle|.
```

The angles of the $`z_i`$, measured in turns, are rationally independent together with one. Indeed, if $`\prod_i z_i^{h_i}`$ is a root of unity, take an automorphism of the normal closure carrying $`z_j`$ to $`\beta`$. Only its reciprocal maps to $`\beta^{-1}`$, so taking absolute values gives $`\beta^{h_j}=1`$. In particular the $`u`$ eigenvalues $`z_i^{\pm3}`$ are distinct. The vectors $`R^jD`$ for $`0\le j<u`$ span $`V`$ over the reals by the complex Vandermonde determinant, so $`c>0`$. Any larger $`L`$ also works with the corresponding $`c`$.

Write $`\rho=\beta^3`$ and $`B=\beta^2`$. By Kronecker's approximation theorem the sequence $`(z_i^{3j+1})_i`$ is dense in the product of the $`s`$ unit circles. Choose a positive $`M\equiv1\bmod3`$, large enough that

```math
 A=1+\beta^M,\qquad E=(1+z_i^M)_i,\qquad
                 B\le(2-\rho)A,\qquad L\|E\|\le c/2.                  \tag{2}
```

For $`N=L\lfloor(n-M)/(3L)\rfloor>0`$, place the same sign $`a_j`$ at positions $`3j,3j+M`$ and a freely chosen sign $`b_j`$ at position $`3j+2`$, for $`0\le j<N`$. All these positions are distinct and below $`n`$. Replace each varying sign $`e`$ by the bit $`(1+e)/2`$ and set the unused bits to zero. Before this fixed translation and division by two, the real and complex projected coordinates are given in descending Horner order by the two updates

```math
             y'= \rho y+A a+B b,\qquad z'=Rz+E a+D b.                 \tag{3}
```

For every prescribed sign $`b`$ and $`|y|\le A`$, one can keep $`|y'|\le A`$. Indeed $`\rho y+B b\in[-2A,2A]`$, and subtracting or adding $`A`$ puts it in $`[-A,A]`$. This freedom holds at every individual step.

To control the unit-circle coordinates, consider a block of $`L`$ steps beginning at $`z`$. Take $`w=R^Lz/\|z\|`$ when $`z\ne0`$, and any unit vector otherwise. Choose all the $`b`$ signs in this block so that the projection of their displacement on $`w`$ is $`-\sum_{j<L}|\langle w,R^j D\rangle|\le-c`$. Then choose the $`a`$ signs one at a time by the real rule. Their projection adds at most $`L\|E\|\le c/2`$. The total displacement from $`R^Lz`$ has norm at most $`K=L(\|D\|+\|E\|)`$, giving

```math
                 \|z_{\mathrm{next}}\|^2\le \|z\|^2-c\|z\|+K^2.            \tag{4}
```

For $`\|z\|\ge T=4K^2/c+c`$ the norm decreases by at least $`c/4`$. The ball of radius $`T+K`$ is invariant at block boundaries. Given targets $`|\theta|\le A\rho^N`$ and $`\|\eta\|\le cN/(8L)`$, initialize (3) at $`y_0=-\rho^{-N}\theta`$ and $`z_0=-R^{-N}\eta`$. After $`N`$ steps the state is the resulting signed word minus the target in both coordinates. The real error is at most $`A`$, and (4) brings the complex error within $`T+K`$. Since $`n-3N`$ is between $`M`$ and $`M+3L`$, this proves the claimed covering after the translation and scaling.

## Paired digits up to the plastic number

Suppose $`\beta(\beta^2-1)<1`$. Choose $`h\ge1`$, put $`m=2h+1`$ and write $`S=\sum_{r=0}^{h-1}\beta^{2r}`$. We may take $`S+1>\beta^m`$ since
```math
                   \frac{S+1}{\beta^{2h}}\longrightarrow\frac{1}{\beta^2-1}>\beta.
```
We use $`h`$ signs to control the expanding coordinate in each step, leaving one sign free. Put $`R=\mathrm{diag}(z_i^m)`$, $`D=(z_i^{2h})_i`$, and take $`L=d-2`$. The same Vandermonde argument gives $`c=\min_{\|w\|=1}\sum_{j<L}|\langle w,R^j D\rangle|>0`$. By the angular independence proved above, arbitrarily large $`M\equiv1\bmod m`$ have $`E=(1+z_i^M)_i`$ arbitrarily small. Choose one for which, with $`A=1+\beta^M`$ and $`B=\beta^{2h}`$,
```math
                   B\le A(S+1-\beta^m),\qquad Lh\|E\|\le c/2.
```

In step $`j`$, put the same sign $`a_{j,r}`$ at $`mj+2r`$ and $`mj+2r+M`$ for each $`0\le r<h`$. Put the free sign $`b_j`$ at $`mj+2h`$. These positions are disjoint because their residue classes modulo $`m`$ are distinct. The expanding update in descending Horner order is
```math
                y'=\beta^m y+B b_j+A\sum_{r=0}^{h-1}a_{j,r}\beta^{2r}.
```
The possible signed sums in the last term have extrema $`\pm AS`$ and maximum gap at most $`2A`$. Indeed the unsigned subset sums of $`1,\beta^2,\ldots,\beta^{2h-2}`$ have maximum gap at most one. Adjoining $`\beta^{2r}`$ takes the union with a translate whose first point lies at most one past the preceding span, since $`\beta^2<2`$ implies $`\beta^{2r}\le 1+\sum_{i<r}\beta^{2i}`$. Rescaling by $`2A`$ and translating gives the signed claim. Whenever $`|y|\le A`$, the first two terms of the update have combined magnitude at most $`A(S+1)`$. Thus for either prescribed $`b_j`$ the paired signs can keep $`|y'|\le A`$.

The compact update is $`z'=Rz+D b_j+\sum_{r<h} a_{j,r}(z_i^{2r}E_i)_i`$. The paired signs perturb the compact displacement by at most $`h\|E\|`$ per step. In $`L`$ steps the free signs therefore give exactly the drift estimate (4), with $`K=L(\|D\|+h\|E\|)`$. For $`N=L\lfloor(n-M)/(mL)\rfloor>0`$ all positions fit, and $`M\le n-mN<M+mL`$. The same initialization gives a fixed error for targets $`|\theta|\le A\beta^{mN}`$ and $`\|\eta\|\le cN/(8L)`$. Converting signs to bits proves the claimed local covering throughout the enlarged range.

## Counting and comparing consecutive blocks

Cover the target by balls of the fixed error radius centered at the binary words. Comparing volumes gives the lower bound in (1). For the upper bound the expanding coordinates of the words have size $`O_\beta(\beta^n)`$, the contracting ones have size $`O_\beta(1)`$, and the $`u`$ real coordinates from the complex places have size $`O(n)`$. Partition this box into cubes of side $`1/4`$. Two distinct algebraic integers in one cube would have a difference of norm less than one in absolute value. This proves the upper bound with the same powers. The covering also gives a finite set of possible errors. Every point of $`\mathbb Z[\beta]`$ in the projected target, with contracting coordinate in any prescribed bounded interval, differs from a binary word by an element of a fixed finite subset of $`\mathbb Z[\beta]`$. Indeed all embeddings of that difference are bounded.

For every integer $`k\ge1`$, $`S_{kn}=\sum_{j\lt k}\beta^{jn}S_n`$. It follows that

```math
            \frac{|S_{kn}|}{|S_n|}\asymp_\beta
                  k^{d-2}\beta^{(k-1)n}
             \asymp_\beta \prod_{\sigma}
                    \sum_{j\lt k}|\sigma(\beta)|^{jn}.                  \tag{5}
```

Both comparisons have constants independent of $`k,n`$. The last product is the explicit constant for these powers in the Conlon–Lim theorem on sums of algebraic dilates, since $`\mathbb Q(\beta^n)=\mathbb Q(\beta)`$ as all the conjugates have distinct $`n`$th powers. Equation (5) compares with that constant directly. The ratio bounds come from (1) even when the dilates vary with $`n`$. Repeated binary block sums thus attain the general algebraic growth scale up to fixed factors. A degree-independent lower bound for $`\log\beta`$ would need information beyond (1), whose constants can deteriorate with $`\beta`$. [Conlon and Lim, Theorem 1.2](https://arxiv.org/pdf/2508.18586).

## Reducing the binary words in a prime field

Let $`x`$ be any root of the minimal polynomial of $`\beta`$ in $`\mathbb F_p`$, and let $`S_n(x)`$ use the same binary digits there. Uniformly in $`p,x,n`$,

```math
                |S_n(x)|\asymp_\beta \min\{p,\ \beta^n n^{d-2}\}.       \tag{6}
```

Indeed a nonzero difference of two native words has contracting coordinate bounded by $`1/(1-\beta^{-1})`$ and each unit coordinate bounded by $`n`$. When two distinct elements of $`S_n`$ have the same residue, the nonzero norm of their difference is divisible by $`p`$. Their expanding real coordinates are therefore at distance at least $`p(1-\beta^{-1})/n^{d-2}`$. The whole real interval has length at most $`\beta^n/(\beta-1)`$. In particular reduction is injective when $`C_\beta\beta^n n^{d-2}<p`$ and, at every length, its largest fiber has size at most

```math
                      1+C_\beta\beta^n n^{d-2}/p .
```

Divide (1) by this multiplicity to get the lower bound in (6). The upper bound follows from (1). If one samples uniformly among the distinct native sums, the largest modular point mass is thus comparable to $`1/\min(p,\beta^n n^{d-2})`$ with constants depending only on $`\beta`$. The law obtained by sampling digit strings weights native sums by their numbers of representations.

In particular the least length at which any sufficiently small fixed positive proportion of the field is reached is

```math
                \frac{\log p-(d-2)\log\log p}{\log\beta}+O_\beta(1),   \tag{7}
```

where the constant may also depend on the chosen proportion. A fixed number of consecutive blocks of this length covers the whole field. The blocks are nonzero multiplicative translates of the first word set, so the repeated Cauchy–Davenport bound applies. These conclusions require no order hypothesis on the reduced root.


The [exact check for Lehmer's polynomial](verify_binary_salem_subset_sums.py) certifies a simultaneous choice $`M=3006193`$ and block length $`L=2000`$ by isolating the four unit-circle traces and evaluating the Chebyshev recurrences with outward integer rounding.
