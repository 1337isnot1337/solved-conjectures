# The prediction lengths of a power polynomial add fair binary entropy on the original sites

Let $`\alpha`$ be an algebraic unit, $`r`$ a positive integer, $`\beta=\alpha^r`$, and $`P`$ the minimal polynomial of $`\beta`$. Put $`d=\deg P`$, $`H'=\ln M(P)`$, $`w=d+k`$ with $`k\ge0`$, and $`n=rw`$. Write $`E_n(\alpha)`$ for minus the logarithm of the probability that two independent fair binary sums on $`1,\alpha,\ldots,\alpha^{n-1}`$ agree. Define

```math
 D(t)=\sum_{z\in\mathbb Z}e^{-z^2/(2t^2)},\qquad
 c_t=4^{-t}\binom{2t}{t},\qquad b(t)=-\ln c_t .
```

The last two definitions use positive integer $`t`$. In the Euclidean norm on coefficient vectors, let $`s_j`$ be the distance of $`X^{j-1}P`$ from the span of its preceding shifts $`P,\ldots,X^{j-2}P`$, with $`s_1=\|P\|_2`$. Write $`\Delta_j`$ for the Gram determinant of the first $`j`$ shifts, so $`s_j^2=\Delta_j/\Delta_{j-1}`$ and $`\Delta_0=1`$. With $`\sigma^2=r/2`$ and $`\tau^2=(r+1/2)/2`$, the collision entropy satisfies

```math
 E_n(\alpha)\ge d\ln D(\sigma)
     +k\ln\frac{D(\sigma)}{D(\sigma e^{-H'})}
     +\sum_{j=1}^k\ln\frac{D(\sigma e^{-H'})}{D(\sigma/s_j)} .       \tag{1}
```

```math
 E_n(\alpha)\ge (d+k)b(r)-\sum_{j=1}^k\ln D(\tau/s_j).               \tag{2}
```

Each summand in (1) is nonnegative. When taking the power preserves the degree, the first two terms give the earlier reflected rank-and-measure bound at stride $`r`$. Both (1) and (2) allow a degree drop. At the width in (3), the binomial estimate (2) exceeds the exact repeated-basis entropy and the earlier reflected estimate optimized over integer strides. [Finite rank-and-measure bound, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression).

## Original bits, binomial ratios and prediction lengths

Identify $`\mathbb Z[\alpha]`$ with its additive lattice and integrate over its character group with Haar probability. Write $`F(z)=\cos^2(\pi z)`$. The collision integral is a product over the $`n`$ original exponents. Group them by their $`r`$ residue classes and apply Hölder with all exponents $`r`$. In each class, restriction to $`\alpha^a\mathbb Z[\beta]`$ sends Haar probability to Haar probability on its dual. Every integral after Hölder therefore equals the integral on the character group of $`\mathbb Z[\beta]`$ of $`\prod_{i=0}^{w-1}F(z_i)^r`$, where $`z_i`$ is the character phase at $`\beta^i`$. This uses the independent bits on the original sites and works for every index of the power order.

The Fourier coefficients of $`F^r`$ are $`p_r(t)=4^{-r}\binom{2r}{r+t}`$ for $`|t|\le r`$. For $`0\le t\le r`$,

```math
 \ln\frac{p_r(0)}{p_r(t)}
   =\sum_{j=1}^t 2\tanh^{-1}\!\left(\frac{j-1/2}{r+1/2}\right)
   \ge\frac{t^2}{r+1/2}.
```

Symmetry gives the same bound for negative $`t`$ within the support, and the probability vanishes outside. Thus the integral is at most $`c_r^w\sum_v e^{-\|v\|^2/(2\tau^2)}`$, where $`v`$ ranges over the integer kernel of evaluation at $`\beta`$ on the $`w`$ positions. For (1) use $`F(z)^r\le\exp(-r\pi^2\min_{j\in\mathbb Z}|z-j|^2)`$. This is at most the characteristic function of the centered integer Gaussian of parameter $`\sigma`$. By Poisson summation that characteristic function equals

```math
 \frac{\sum_{l\in\mathbb Z}\exp(-\pi^2r(z+l)^2)}
      {\sum_{l\in\mathbb Z}\exp(-\pi^2r l^2)} .
```

Choose a centered representative of $`z`$ and pair opposite $`l`$. The inequality follows from $`\cosh\ge1`$. The resulting bound on the integral is $`D(\sigma)^{-w}\sum_v e^{-\|v\|^2/(2\sigma^2)}`$.

Monic division identifies the kernel with the coefficient vectors of $`P`$ times integer polynomials of degree $`\lt k`$. Successive summation in the QR decomposition of its shift basis, starting with the first cofactor coordinate, bounds its Gaussian mass at parameter $`t`$ by $`\prod_{j=1}^k D(t/s_j)`$. Poisson summation shows that each translated one-dimensional Gaussian sum is largest at zero. The lengths $`s_j`$ decrease because shifting the preceding approximation by one gives an admissible next approximation. Each length is at least $`e^{H'}`$. Indeed it is the minimum of $`\|PQ\|_2`$ over monic real $`Q`$ of degree $`j-1`$, and Parseval and Jensen give $`\|PQ\|_2\ge M(PQ)\ge M(P)`$. These bounds prove (1) and (2).

## An excess above two same-width benchmarks

Let $`\alpha`$ vary through power-stable nontorsion units with $`H_0=\ln M(\alpha)\to0`$ and $`d=[\mathbb Q(\alpha):\mathbb Q]`$. It suffices that the degrees stay unchanged at the powers used in the dyadic determinant comparison below. Fix $`a=1/16`$ and choose a power of two $`r`$ with $`a/(2H_0)\lt r\le a/H_0`$. The estimates also hold for dyadic $`r\to\infty`$ with $`rH_0\le a`$. All stride-$`r`$ sites are counted in the original width $`n`$.

For sufficiently large $`d`$ one can choose an integer $`k\asymp\sqrt d\,\ln r/\ln(2d)`$. Put $`n=r(d+k)`$, $`u=n/d`$, $`t=\lfloor u\rfloor`$ and $`j=n-td`$. Distributing $`n`$ independent bits as evenly as possible on $`d`$ basis vectors gives collision entropy $`B_{\mathrm{rep}}(n,d)=(d-j)b(t)+j b(t+1)`$. At that same width the original geometric word satisfies

```math
 E_n(\alpha)-B_{\mathrm{rep}}(n,d)
      \gg \frac{\sqrt d\,(\ln r)^2}{\ln(2d)} .                       \tag{3}
```

For a dyadic index $`r`$, the two-power congruence and the even-column Gram estimate give $`\ln\Delta_d(P)\ge(d/2)\ln(2r)`$. The individual lengths satisfy $`\ln s_j\le\ln\|P\|_2\le K=C\sqrt d\ln(2d)`$ uniformly for $`H'\le a`$. To see the upper bound, reflect each exterior root into the unit disk. At $`\rho=\exp(-1/d)`$ the discriminant estimate bounds the log modulus of the damped folded polynomial above by

```math
 \sqrt{L\big[dL+2(d-1)H'+(d-1)/2\big]},\qquad L=-\ln(1-\rho).
```

Undoing the folding multiplies the boundary modulus by $`e^{H'}`$. Passing from $`\rho`$ to one on the folded polynomial costs a factor at most $`\rho^{-d/2}`$ in this upper bound, since $`|1-z|\le\rho^{-1/2}|1-\rho z|`$ for $`|z|\le1`$. Parseval gives the stated coefficient norm. [Dyadic power determinant, (4)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes) · [Folded discriminant estimate](how-many-channels-carry-the-finite-scattering-determinant.md#a-single-channel-cannot-carry-the-whole-lower-bound).

The first $`d`$ decreasing numbers $`\ln s_j`$ have sum at least $`(d/4)\ln(2r)`$ and are bounded above by $`K`$. At least $`d\ln r/(8K)`$ of them exceed $`(\ln r)/8`$. Otherwise their sum is at most $`d\ln r/8+K d\ln r/(8K)`$. Take $`k=\lfloor d\ln r/(8K)\rfloor`$, eventually positive and at most $`d`$. For $`j\le k`$, comparison of a decreasing Gaussian with its integral gives $`D(\tau/s_j)\le1+\sqrt{2\pi}\tau/s_j`$. Since $`b(r)=\frac12\ln(\pi r)+O(1/r)`$, each $`b(r)-\ln D(\tau/s_j)`$ is at least $`c\ln r`$ for all sufficiently large $`r`$. Distributing the extra $`rk`$ sites in the repeated-basis model costs at most $`rk/(2r+1)\le k/2`$ extra nats, since $`b(t+1)-b(t)=\ln(1+1/(2t+1))`$ for $`t\ge r`$. Combining these bounds with (2) proves (3). Using the exact binomial peaks for the first $`d`$ terms avoids an $`O(d/r)`$ loss.

For comparison with the reflected bound, take any positive integer stride $`v`$, put $`\sigma_v^2=v/2`$ and extend $`f(v)=\ln D(\sigma_v)`$ to positive real $`v`$. For a power-stable source the earlier consecutive-window lower estimate reads

```math
 \frac{n}{v}\ln\frac{D(\sigma_v)}{D(\sigma_v e^{-vH_0})}
       +\min(d,n/v)\ln D(\sigma_v e^{-vH_0}).
```

Poisson summation shows the logarithm of the ratio is at most $`vH_0`$. For $`v\le u`$ the entire expression is thus at most $`d[f(v)+(u-v)H_0]`$. We have $`f'(v)\ge1/(4v)`$ for $`v\ge1`$, since

```math
 f(v)=\tfrac12\ln(\pi v)+\ln\sum_{l\in\mathbb Z}e^{-\pi^2 v l^2},
 \qquad 2\pi^2 v\sum_{l\ge1} l^2e^{-\pi^2 v l^2}\lt\tfrac14 .
```

For the last inequality use $`l^2\ge l`$ in the exponential and the decrease of $`v e^{-\pi^2 v l}`$ for $`v\ge1`$, then sum the geometric power series. Since $`uH_0\le2rH_0\le1/8`$, the upper bound is at most $`d f(u)`$. For $`v\ge u`$ the expression is $`(n/v)f(v)\le d f(u)`$, since the same formula shows $`f(v)/v`$ decreases for sufficiently large $`v`$ and $`u\ge r\to\infty`$. Finally $`B_{\mathrm{rep}}(n,d)/d\ge f(u)`$ for large $`u`$. Stirling gives $`b(t)=\frac12\ln(\pi t)+1/(8t)+O(t^{-2})`$. Linear interpolation of the logarithm between $`t`$ and $`t+1`$ differs from $`\ln u`$ by $`O(u^{-2})`$ uniformly, and $`f(u)=\frac12\ln(\pi u)+O(e^{-\pi^2 u})`$. Thus (3) exceeds both finite benchmarks at width $`n\asymp d/H_0`$ for the stated choice $`r\asymp1/H_0`$. The height term $`nH_0`$ is $`O(d)`$ here. [Reflected finite bound, (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression).

At every degree-one reduction $`x`$ for which the original $`n`$-site partition is native, (3) transfers exactly. The norm condition $`p>n^d\exp((n-1)H_0)`$ suffices. Now let $`x`$ be a slow prime-field mark in the full plateau comparison, with $`N=\lceil\log_2 p\rceil`$, $`h=E_N(x)/N`$ and selected full polynomial $`D`$ of degree $`d_D`$. Let $`\alpha`$ be a root of an irreducible factor of $`D`$ satisfying the power-stability hypothesis above. Whenever $`n\le N`$ the comparison gives

```math
 E_n(x)\ge E_n(\alpha)-C\min(d_D,n)\epsilon(h),\qquad
 \epsilon(h)=\exp[-c\exp(c'/h)].
```

One may instead choose dyadic $`r\asymp1/h`$ with a sufficiently small absolute constant. The bounds $`H_0\ll h`$ and $`d\le d_D\ll Nh/\ln(2+1/h)`$ imply $`rH_0\le a`$ and $`n\le N`$ for small $`h`$. This gives the original subwindow excess with the displayed transfer error, which can be significant compared with (3) as $`d_D`$ varies. The dyadic determinant argument requires the stated degree preservation. The guaranteed gain in (3) divided by the physical width is of order $`(\ln r)^2/(r\sqrt d\ln(2d))`$, which can tend to zero. A positive uniform growth rate for the full cyclic word remains open. [Full plateau and transfer error, (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

The same-width excess above both benchmarks also holds for arbitrary nontorsion units as $`H_0\to0`$. A dyadic power chosen after accounting for degree drops preserves the congruence needed for the determinant bound. Independent residue classes of the original sites restore the lost field-degree factor in the entropy estimate. [Prediction lengths with power-degree loss](which-power-relations-can-approach-the-degree-ceiling-at-a-slow-prime.md).
