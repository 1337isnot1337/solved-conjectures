# A positive smoothed operator with an uncommon equation

For $`ax+by=ax'+by'`$, separate two meanings of the random benchmark $`1/8`$.

1. The **exact weighted** inequality requires at least $`1/8`$ for every weighting on every sufficiently large finite interval, as in [Dong, Mani, Pham and Tidor, Definition 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4).
2. **Asymptotic optimality** means that the minimum monochromatic fraction tends to $`1/8`$. One can take the minimum over actual two-colorings or over weightings.

**Theorem.** For every pair of nonzero integer coefficients, asymptotic optimality is equivalent to positive semidefiniteness of the smoothed operator of the paper after reducing to coprime positive coefficients. For $`a=1,\ b=4`$ this operator is even positive definite, and the two minima are $`1/8+O(1/n)`$. Yet the exact weighted inequality fails for arbitrarily large $`n`$. Hence the equivalence suggested after Definition 4 fails when asymptotic minimization is understood at the level of limiting fractions.

The implication from a negative smoothed direction to uncommonness is due to Dong, Mani, Pham and Tidor. We give the matching asymptotic lower bound and a discrete construction separating the two criteria. This supplements the [two ranges](PROOF.md) for [Question 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13). The [integer-ratio supplement](INTEGER-RATIOS.md) treats the other integral ratios.

## 1. The asymptotic criterion

Use the notation in [Sections 1–2 of the main proof](PROOF.md#1-the-quadratic-variation), with $`1\le a\le b`$, $`\gcd(a,b)=1`$, $`r=b/a`$. For a real function $`h`$ on $`[0,1]`$, set
```math
 F(t)=\int_0^t h(u)\,du,\qquad M=F(1),\qquad
 C(t)=F(1-t)+M-F(t).
```
The continuum quadratic form, in units of $`b`$, is
```math
 \mathcal H(h)=
 \iint_{[0,1]^2}\left(1-\frac{|u-v|}{r}+r(1-r|u-v|)_+\right) h(u)h(v)\,du\,dv
 +2\int_0^1 C(t)C(t/r)\,dt .
 \tag{1}
```
This is $`b`$ times the quadratic form of [the kernel on pp. 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=7). The two triangular terms come from fixing both variables of one difference. For the four cross pairs, parametrize the two simultaneous differences by $`t`$ and $`t/r`$, then integrate the two starting points independently. Each sum of the two endpoint values integrates to $`C`$ at its difference. The factor 2 includes both signs. Equivalently, when two positions from different pairs are fixed at $`u,v`$, the other two variables have signed sum density given by the convolution of the two interval densities of lengths $`a,b`$, with the appropriate reflection. This is precisely the paper's function $`\alpha_{a,b}`$ in the four cross terms. The coordinate changes use slice measure obtained by dividing surface measure by the Euclidean norm of the coefficient vector.

For $`|f(i)|\le1`$, let $`h`$ be its step extension on the $`n`$ equal subintervals, in order. Uniformly in $`f`$,
```math
 \frac{b}{n^3} Q(f) \ \ge\ \mathcal H(h)-O_{a,b}(1/n).
 \tag{2}
```

Indeed $`D_1`$ uses the matrix $`(n-a|i-j|/b)_+`$ multiplied entrywise by the same-residue indicator modulo $`b`$. The first matrix is positive semidefinite by interval overlap. The indicator minus $`1/b`$ is positive semidefinite as the Gram matrix of the centered coordinate vectors in $`\mathbb R^b`$. Their entrywise product is positive semidefinite by tensoring Gram vectors. Thus dropping the indicator and multiplying by $`1/b`$ gives a lower bound. Similarly one can replace the indicator modulo $`a`$ in $`D_2`$ by $`1/a`$. After normalization these two new matrices give the double integral up to $`O_{a,b}(1/n)`$ by Lipschitz continuity of its kernels on the mesh cells.

The discrete endpoint sum at difference $`d\ge0`$ equals $`n C(d/n)`$. Thus the normalized cross term is a Riemann sum at points $`t=bd/n`$ for the last integral in (1), with the zero-difference term counted once. Since $`F`$ is 1-Lipschitz and bounded by 1 the error is uniform. This proves (2).

If $`\mathcal H\ge0`$, (2) and $`R(f)\ge0`$ bound the weighted fraction below by $`1/8-O_{a,b}(1/n)`$, using that the number of solutions has order $`n^3`$ by the difference parametrization. Constant probabilities give $`1/8`$. The deterministic minimum has the same error bound since uniform independent coloring has this expectation up to $`O_{a,b}(1/n)`$. Only $`O_{a,b}(n^2)`$ solutions have a repeated coordinate.

Conversely, if $`\mathcal H`$ has a negative direction in $`L^2`$, it has a bounded step-function direction by continuity. For this fixed function sampled at $`i/n`$, $`b Q/n^3`$ tends to $`\mathcal H`$ by the difference-parametrized Riemann sums, just as in [the negative range](PROOF.md#2-uncommonness-by-a-chain-of-frequencies). For the autocorrelations the two mesh variables are the normalized difference $`bd/n`$ and the starting location $`i/n`$. The integrands are Riemann integrable even with the interval cutoffs. Scaling the fixed direction by a sufficiently small constant yields a strict fixed saving, as the fourth-order term is bounded after normalization. Independent rounding again loses $`O_{a,b}(1/n)`$ in expectation. This proves the criterion for both minima.

## 2. Positive definiteness at ratio four

Take $`r=4`$. The form splits into the reflection-symmetric and reflection-antisymmetric parts of $`h`$. Indeed the cross term uses only the symmetric part, and the remaining kernels are reflection-invariant. On the antisymmetric part, of mean zero, the two autocorrelation terms are nonnegative. The first equals $`\frac12\int F^2`$, strictly positive for nonzero $`h`$.

For symmetric $`h`$, let $`G=F-M/2`$, so $`G(1-t)=-G(t)`$. Write $`G_0`$ for the extension by zero from $`[0,1]`$. Expanding (1) yields
```math
 \mathcal H(h)=
 \frac12\int G^2+16\int_{\mathbb R}(G_0(t)-G_0(t-1/4))^2\,dt
 +8\int_0^1 G(t)G(t/4)\,dt
 +16M\int_0^{1/4}G(t)\,dt+\frac{39}{8}M^2 .
 \tag{3}
```

To see the mean terms explicitly, the long-difference integral is $`M^2-\frac12\int F(M-F)`$, by integrating over cuts. For the short difference use $`16\int_{\mathbb R}(F(t)-F(t-1/4))^2\,dt`$, extending $`F`$ by 0 on the left and $`M`$ on the right. The two end pieces contribute $`32\int_0^{1/4}(G+M/2)^2`$. Finally $`C(t)=M-2G(t)`$ and $`\int_0^1G=0`$. Combining gives (3).

Let $`x_j(t)=G((j+t)/4)/2`$ for $`j=0,1,2,3`$. Then $`\int_0^1 \|x\|^2=\int_0^1G^2`$. Let $`T`$ have diagonal 2 and immediately adjacent entries $`-1`$, all other entries zero, in dimension four. Write $`u=(1,0,0,1)^T,\ v=(1,0,0,-1)^T`$. Using $`x_3(t)=-x_0(1-t)`$, (3) becomes the integral from 0 to 1 of
```math
 x^T(16T+I/2)x+8G(t)u^T x+4M v^T x+(39/8)M^2 .
```

Move $`4\int\|x\|^2`$ to $`4\int G^2`$. For $`E=16T-7I/2`$, the even and odd reflection blocks of $`2E`$ have first diagonal 57, off-diagonal $`-32`$, and last diagonals 25 and 89 respectively. Their determinants are 401 and 4049, so $`E`$ is positive definite. Inverting the two blocks gives
```math
 u^TE^{-1}u=100/401,\qquad v^TE^{-1}v=356/4049,\qquad u^TE^{-1}v=0.
```
Completing the square with linear half-coefficient $`4G(t)u+2Mv`$ in $`x`$ therefore yields
```math
 \mathcal H(h)\ge
 \frac{4}{401}\int_0^1G(t)^2\,dt
 +\left(\frac{39}{8}-\frac{1424}{4049}\right)M^2 .
```
This is positive for every nonzero symmetric $`h`$, up to almost-everywhere equality. The lower bound concerns its primitive. It gives no uniform lower bound by a positive constant times $`\int h^2`$.

## 3. A periodic negative direction on finite intervals

Use the [320 integers](cycle320.txt) in row order, indexed from zero, as one period of $`U:\mathbb Z\to\mathbb Z`$. Define $`Z(i)=\sum_{j=0}^3 U(i-j)`$. Direct integer addition gives
```math
 U(-3-i)=-U(i),\qquad
 \sum_{i=0}^{319} U(i)^2=48896,\qquad
 \sum_{i=0}^{319} Z(i)^2=89568,\qquad
 \sum_{i=0}^{319} Z(i)Z(4i)=-138466.
 \tag{4}
```
The last three values sum to $`-2`$. These identities are a finite certificate. The [checker](check_cycle.py) verifies them using only integer arithmetic. The vector was found by searching for a negative eigenvalue of the sum of these three cyclic forms on the indicated reflection subspace and rounding an eigenvector. Only (4) is needed.

Put $`n=1280m`$, $`N=n/4`$, with $`m`$ a positive integer. Set $`V(i)=U(i)`$ on $`1\le i\le n-4`$, zero elsewhere, and
```math
 f(i)=V(i)-V(i-4),\qquad P(i)=\sum_{j=0}^3 V(i-j).
```
Then $`f`$ is supported on $`[n]`$, symmetric about $`(n+1)/2`$, with total zero in each residue class modulo 4. Indeed $`V(n-3-i)=-V(i)`$. The ordinary prefix sum of $`f`$ is $`P`$, supported on $`1,\ldots,n-1`$, and the step-four prefix at $`i`$ is $`V(i)`$.

The [finite quadratic expansion](PROOF.md#1-the-quadratic-variation) now reads
```math
 Q(f)=
 2\sum_{i\in\mathbb Z}V(i)^2
 +4\sum_{i\in\mathbb Z}(P(i)-P(i-N))^2
 +8\sum_{d=1}^{N} P(d)P(4d).
 \tag{5}
```
The first term follows from the distance-kernel identity (4) in the main proof with zero residue totals. The second follows from overlaps of length-$`N`$ windows with coefficient 4. The last is the cross term with mean zero.

In the first term replacing $`V`$ by $`U`$ on $`[n]`$ costs $`O(1)`$. In the second, $`P`$ differs from $`Z`$ restricted to $`[n]`$ and extended by zero at only $`O(1)`$ positions. Since $`N`$ is a period, the latter difference of translates is zero in the overlap and leaves two end intervals of length $`N`$, each contributing the mean of $`Z^2`$ times $`N`$. The third term likewise agrees up to $`O(1)`$ with the period sum repeated $`m`$ times and multiplied by 8. All errors are bounded independently of $`m`$ since the vector is fixed. Thus
```math
 Q(f)=8m(48896+89568-138466)+O(1)=-16m+O(1).
```

For all sufficiently large $`m`$ choose $`\varepsilon>0`$ small enough that $`|\varepsilon f|\le1`$ and $`Q(f)+\varepsilon^2R(f)\lt0`$. The probabilities $`(1\pm\varepsilon f)/2`$ violate the exact inequality. The direction has zero mean. This also violates weak local commonness on these grids because all sufficiently small positive $`\varepsilon`$ work. No constant fractional saving is possible, by Sections 1 and 2.

[Audit and scope](AUDIT.md) · [Exact checker](check_cycle.py) · [Overview](README.md)
