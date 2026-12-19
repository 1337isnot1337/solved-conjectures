# The angular resonance count for a single deleted affine state

Let $`p`$ be an odd prime, $`n=\lceil\log_2p\rceil`$, and $`x\in\mathbb F_p^\times`$ have order $`q>\sqrt p`$. Consider the walk $`v\mapsto xv+Z`$ and the principal submatrix $`K`$ obtained by deleting the physical vertex zero from its transition matrix $`D`$. A resonance here means an eigenvalue of $`K`$, counted with algebraic multiplicity. We treat two jump laws, both with Fourier action $`De_l=w(l/p)e_{xl}`$.

| Jump law | Fourier weight $`w(t)`$ | Geometric mean $`r=\exp\int_0^1\ln w(t)\,dt`$ |
| --- | --- | --- |
| Ordinary difference of independent fair bits | $`\cos^2(\pi t)`$ | $`1/4`$ |
| Sparse noise, with mass $`1/(2n)`$ at each of $`\pm1`$ and the rest at zero | $`1-(1-\cos(2\pi t))/n`$ | $`r_n=(1-1/n+\sqrt{1-2/n})/2`$ |

There is an absolute $`\gamma>0`$ such that, at every eligible multiplier and every arc $`I`$ of angles,
```math
 \left|\#\{\lambda\in\mathop{\mathrm{spec}}K:\arg\lambda\in I\}
    -(p-1)\frac{|I|}{2\pi}\right|\ll p^{1-\gamma}.                      \tag{1}
```
For each fixed $`B>0`$ at most $`p^{o(1)}`$ resonances have $`|\ln(|\lambda|/r)|>n^{-B}`$. In (1) one can also omit all eigenvalues outside $`|\ln(|\lambda|/r)|\le p^{-\gamma}`$ by decreasing $`\gamma`$. The ordinary walk was already known to have uniform limiting angular measure and $`p^{o(1)}`$ outliers outside a fixed annulus about $`1/4`$. [Fixed-annulus result for the ordinary difference walk](the-bulk-circle-and-forest-coefficients-of-the-punctured-affine-graph.md#counting-the-inner-and-outer-exceptions)

For sparse noise, take any unit $`z`$, fixed $`A`$, and $`0\le a\le A`$. Uniformly in these choices,
```math
 \#\{\lambda:|\lambda-z|\le a/n\}
  =\frac{2(p-1)}{\pi}\arcsin\!\left(
      \frac{\sqrt{\max\{(a/n)^2-(1-r_n)^2,0\}}}{2\sqrt{r_n}}\right)
       +O_A(p^{1-\gamma}).                                               \tag{2}
```
At the second-order scale $`a=1+b/n`$, the count is at most $`p^{o(1)}`$ for fixed $`b\le1/4`$. For every fixed $`b>1/4`$ it is asymptotic to $`p\sqrt{2b-1/2}/(\pi n^{3/2})`$. Thus the subcritical sparse resonance count has a uniform saving even on a sequence where the number of small singular values of $`zI-K`$ is $`p^{1-o(1)}`$. For the ordinary walk a sector in a sufficiently small fixed neighborhood of $`+1`$ sees only the outliers of the $`1/4`$ circle. Its logarithmic-scale count remains a separate question. [Sparse singular-value criterion](the-spectral-threshold-for-one-expected-noise-step-in-a-binary-window.md) · [Ordinary near-one sector](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#a-test-using-one-angular-sector)

## Fourier cycles and both sides of the annulus

Fix $`0<\eta<1/4`$ and set $`T=\lceil p^\eta\rceil`$. For some $`c_\eta>0`$ and every nonzero frequency $`l`$,
```math
 \frac1T\sum_{i\lt T}\ln w(lx^i/p)=\ln r+O_\eta(p^{-c_\eta}).             \tag{3}
```
The exponential sums on a segment of $`T`$ consecutive powers have relative magnitude $`O_\eta(p^{-c})`$ at every nonprincipal additive character. Erdős–Turán then gives interval discrepancy $`O_\eta(p^{-c'})`$. In the ordinary case apply this to $`\max(\ln\cos^2(\pi t),-3\ln p)`$, of variation $`O(\ln p)`$. The clipped logarithm agrees with the actual one on the odd prime grid. Its circle integral changes by $`O(p^{-3/2}\ln p)`$, since the clipping affects only an $`O(p^{-3/2})`$ neighborhood of the logarithmic singularity. For the sparse case the variation is $`O(1/n)`$ without clipping. Its geometric mean follows by factoring $`w(t)=r_n|1+d e^{2\pi it}|^2`$ with $`d=1/(2nr_n)<1`$. [Bourgain, short exponential sums, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf) · [Multiplicative segments and Fourier estimates](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

Write $`D_0`$ for $`D`$ on the nonconstant Fourier characters. Each nonzero multiplicative orbit is a weighted cycle of length $`q`$. Its eigenvalues are the $`q`$ equally spaced rotations of the positive geometric mean of its weights. Averaging (3) over all starts on that cycle puts its log radius within $`O_\eta(p^{-c_\eta})`$ of $`\ln r`$. The norms of $`D_0^{T}`$ and $`D_0^{-T}`$ are bounded by $`\exp[T(\ln r+O_\eta(p^{-c_\eta}))]`$ and $`\exp[T(-\ln r+O_\eta(p^{-c_\eta}))]`$, respectively, since they are weighted permutations.

Let $`\delta`$ tend to zero with $`T\delta\to\infty`$ and $`p^{-c_\eta}=o(\delta)`$. For $`|s|\le r^{-1}e^{-\delta/2}`$ use the cofactor
```math
 J(s)=\frac{\det(I-sK)}{\det(I-sD_0)}
   =p^{-1}+(1-s)\langle e_0,(I-sD_0)^{-1}P e_0\rangle,\qquad J(0)=1,
```
where $`P`$ projects off the constants and $`e_0`$ is the physical state vector. Split the stationary coordinate in the physical diagonal entry of $`(I-sD)^{-1}`$ and multiply by $`1-s`$. The resulting expression stays analytic at $`s=1`$. Summing in blocks of $`T`$ bounds $`\ln\max|J|\ll T`$. The first block costs $`\exp(O(T))`$ since the forward weights are at most one, and subsequent blocks have ratio at most $`e^{-T\delta/4}`$. Jensen's formula between radii $`r^{-1}e^{-\delta}`$ and $`r^{-1}e^{-\delta/2}`$ counts $`O(T/\delta)`$ resonances with $`|\lambda|\ge r e^\delta`$.

For $`|\lambda|\le r e^{-\delta/2}`$, use instead
```math
 G(\lambda)=\langle e_0,(\lambda I-D)^{-1}e_0\rangle
     =\frac{\det(\lambda I-K)}{\det(\lambda I-D)},\qquad
 G(0)=-\frac1p\sum_{l\in\mathbb F_p}w(l/p)^{-1}.                       \tag{4}
```
Indeed the physical $`e_0`$ has all Fourier coordinates $`p^{-1/2}`$, and $`D^{-1}e_{xl}=w(l/p)^{-1}e_l`$ in that basis. Thus $`|G(0)|\ge1`$ and $`K`$ has no zero eigenvalue. The inverse Neumann series in blocks of $`T`$ gives $`\ln\max|G|\ll T`$. Every shorter inverse product is at most the full block maximum since all inverse weights are at least one. This leaves the same geometric block ratio, including the stationary coordinate since $`r<1`$. Jensen bounds the number with $`|\lambda|\le r e^{-\delta}`$ by $`O(T/\delta)`$. Taking $`\delta=n^{-B}`$ and then arbitrarily small fixed $`\eta`$ proves the subpolynomial outlier assertion.

## Angular moments from the logarithm of the cofactor

Now fix $`\eta=1/8`$, choose $`0<c<\min(c_\eta/2,\eta/2)`$, and put $`\delta=p^{-c}`$ and $`R=r^{-1}e^{-2\delta}`$. Since $`J(0)=1`$, Jensen gives nonnegative mean for $`\ln|J(Re^{i\theta})|`$. Its upper bound $`O(T)`$ therefore bounds the mean of its absolute value by $`O(T)`$. For a single factor $`1-Re^{i\theta}\lambda`$, twice $`j`$ times the negative of the $`j`$th Fourier coefficient of its log modulus is
```math
 e^{ij\arg\lambda}\min\{(R|\lambda|)^j,(R|\lambda|)^{-j}\},\qquad j\ge1.       \tag{5}
```
This follows from the log power series inside the unit circle and factoring out the modulus outside it. At equality the logarithm is integrable and the same formula follows by radial convergence in $`L^1`$. Applying (5) to the two determinants of $`J`$ bounds the difference of the two weighted angular sums by $`O(jT)`$.

On a radius with $`|\ln(|\lambda|/r)|\le\delta`$ the weight in (5) differs from one by at most $`3j\delta`$. All the full nonconstant roots satisfy this condition. The other punctured roots, $`O(T/\delta)`$ in number, cost at most one each when dropping their weights. For $`j<q`$ the bare angular sum on each full cycle is zero. Combining these estimates gives
```math
 \frac1{p-1}\left|\sum_{\lambda\in\mathop{\mathrm{spec}}K}e^{ij\arg\lambda}\right|
 \ll j\delta+jT/p+T/(p\delta).
```
In the angular Erdős–Turán inequality use all $`1\le j\le\lfloor p^{c/2}\rfloor<q`$. The resulting discrepancy is $`O(p^{-c/2}+p^{c/2}T/p+T\ln p/(p\delta))`$, proving (1). All estimates include algebraic multiplicities.

For the sparse disk count the circle of radius $`r_n`$ cuts out an interval of angle half-width $`2\arcsin(\sqrt{\max\{(a/n)^2-(1-r_n)^2,0\}}/(2\sqrt{r_n}))`$, taking its length as zero when there is no intersection. Moving a radial-good modulus from $`r_n`$ to $`r_ne^{O(\delta)}`$ changes this half-width by $`O_A(\sqrt\delta)`$, uniformly at tangency, by the square-root inequality. Apply (1) to the enlarged and reduced arcs and account for the radial outliers. This proves (2) after decreasing $`\gamma`$. Finally,
```math
 n(1-r_n)=1+\frac1{4n}+\frac1{4n^2}+O(n^{-3}).
```
For $`b\le1/4`$ even the tangent gap from $`r_n`$ is $`\gg n^{-3}`$ in radius, so the radial estimate with $`B=4`$ applies. For $`b>1/4`$ expansion of (2) gives the stated asymptotic.

## What a Fourier restriction can see after deleting one site

In the open quantum baker map of Dyatlov and Jin, arithmetic Cantor sets describe the surviving forward and backward directions. A bound on a Fourier transform restricted on both sides gives a resonance gap. Bourgain and Dyatlov obtain an essential scattering gap from Fourier uncertainty for sets regular across a range of scales. The single physical hole here admits the following exact test at the logarithmic width. [Dyatlov and Jin, *Resonances for open quantum maps and a fractal uncertainty principle*](https://doi.org/10.1007/s00220-017-2892-z) · [Bourgain and Dyatlov, *Spectral gaps without the pressure condition*](https://annals.math.princeton.edu/2018/187-3/p05)

Let $`S_t`$ be the set of binary sums of the first $`t`$ powers, $`Y_t=|S_t|`$, and $`E_t=S_t-S_t`$. The two walks have the same possible jumps $`-1,0,1`$. A physical site capable of reaching zero along some path of length at most $`t`$ belongs to $`-x^{-t}E_t`$, and a site reachable from zero in at most $`t`$ belongs to $`E_t`$. Indeed the possible endpoints from $`v`$ at time $`j`$ are $`x^jv+E_j`$. The sets $`E_j`$ and $`x^{-j}E_j`$ are each nested as $`j`$ increases. The safe complement $`A`$ of the two sets has at most $`2Y_t^2`$ missing sites.

Let $`F_j(h)=\prod_{i<j}\cos^2(\pi hx^i/p)`$. The mean of $`F_{2t}`$ is the ordinary binary collision probability, at least $`1/Y_{2t}\ge1/Y_t^2`$. Since $`0\le F_{2t}\le1`$, at least $`p/(2Y_t^2)`$ frequencies have $`F_{2t}(h)\ge1/(2Y_t^2)`$. Shift these frequencies by the multiplier $`x^t`$ and discard zero, obtaining $`B`$. From each resulting frequency the products of the ordinary weights over the next $`t`$ edges, and over the preceding $`t`$ edges, are both at least $`1/(2Y_t^2)`$.

Let $`\mathcal F_p`$ be the unitary physical-to-frequency Fourier transform. The operator $`\mathbf1_A\mathcal F_p^*\mathbf1_B`$ has singular value exactly one with multiplicity at least
```math
 \max\left\{0,\frac{p}{2Y_t^2}-1-2Y_t^2\right\}.                        \tag{6}
```
In fact the span of the frequencies $`B`$ has dimension $`|B|`$, and vanishing on $`A^c`$ imposes at most $`|A^c|`$ linear conditions. For any resulting physical vector, the full and killed evolutions agree at every time $`j\le t`$, both forward and under the adjoint: no allowed branch from its support reaches the deleted site in either direction. In Fourier coordinates each unrestricted product is a weighted permutation. Therefore the norm of each evolved unit vector in this space is at least $`1/(2Y_t^2)`$ for the ordinary walk. For sparse noise the lower bound improves to $`1-2\ln(2Y_t^2)/n`$, since $`1-\cos(2\pi u)\le-2\ln\cos^2(\pi u)`$ and a product of weights $`1-d_i`$ is at least $`1-\sum d_i`$ for $`0\le d_i\le1`$. In particular, if $`t=n`$ and $`Y_n=p^{o(1)}`$, the restricted Fourier transform is exactly isometric on $`p^{1-o(1)}`$ dimensions, and the sparse evolutions there preserve norm up to $`o(1)`$ through the whole window. The discrepancy and resonance counts in (1)–(2) instead use the multiplicative Fourier cycles and their cofactor. No conclusion about the logarithmic number of ordinary outlier resonances near $`+1`$ follows from (6).
