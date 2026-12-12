# The large singular values at a reduction of a fixed algebraic unit

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and write $`H=\ln M(\alpha)`$. At an odd prime let $`x`$ be any root of its minimal polynomial in $`\mathbb F_p`$. For the forward walk with equally likely steps $`z\mapsto xz,xz+1`$, the time-$`t`$ singular value at additive frequency $`h`$ is $`s_t(h)=\prod_{j<t}|\cos(\pi h x^j/p)|`$, where site indices start at zero. Set $`D_{p,t}(a)=p^{-1}\#\{h\ne0:s_t(h)\ge e^{-at}\}`$. If $`t/\ln p\to C>0`$ and $`CH<1`$, then along **all** these prime reductions,

```math
 \frac{\min(H,2)}{40}
 \ \le\ \liminf\frac{-\ln D_{p,t}((\ln2)/2)}t
 \ \le\ \limsup\frac{-\ln D_{p,t}((\ln2)/2)}t
 \ \le\ \frac H2 .                                                       \tag{1}
```

More generally the right endpoint at $`0<a<\ln2`$ is $`H(1-a/\ln2)`$. In (1) the unit is fixed as $`p\to\infty`$. Along any subsequent sequence of units with $`H\to0`$ the bounds, divided by $`H`$, are therefore $`1/40`$ and $`1/2`$. They leave open whether there is a common limiting constant. The numerical threshold $`2^{-t/2}`$ detects exponential growth of ordinary binary sums even without a marked unit. [The fixed-threshold criterion](how-many-singular-values-of-the-forward-affine-walk-can-be-large.md)

## Upper bound for the number of frequencies

The following finite estimate allows the unit to vary with the mark. Whenever $`(2t)^d e^{(t-1)H}<p`$, it gives

```math
 D_{p,t}((\ln2)/2)\le \exp[-t\min(H,2)/40].                              \tag{2}
```

Indeed let $`z=\cos^2(\pi u)`$ and $`Q(u)=z+1/4-(4/9)(z-1/4)^2`$. With $`v=\sqrt z`$ one has $`Q-v=(1-v)(2v-1)^2(v+2)/9\ge0`$. Consequently $`Q`$ majorizes the one-step singular value. Its constant coefficient is $`2/3`$ and its absolute complex Fourier coefficients divided by $`2/3`$ are $`7/24,1/24`$ at harmonics $`\pm1,\pm2`$, respectively. Both are bounded by $`e^{-\lambda j^2}`$ at harmonic $`j`$ for $`\lambda=(\ln24)/4`$.

For any dyadic $`r`$ there is a dyadic stride $`k=er`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. Under successive doublings of $`k`$ the ratio $`k/e`$ stays fixed or doubles and is unbounded. Write $`\beta=\alpha^k`$ and $`s=\ln M(\beta)=rH`$, the latter equality following by counting embeddings. In each consecutive period of $`k`$ positions split the sites into $`r`$ intervals of length $`e`$. Call the union of all sites in the $`u`$th intervals $`U_u`$, retaining the actual sites of any partial last period. Hölder gives

```math
 \mathbb E_h s_t(h)^{1/r}
 \le\prod_{u=0}^{r-1}
 \left(\mathbb E_h\prod_{j\in U_u}Q(hx^j/p)\right)^{1/r}
 \le \left[\frac23\vartheta(\lambda e^{2s})\right]^{t/r},
 \qquad \vartheta(w)=\sum_{l\in\mathbb Z}e^{-wl^2}.                       \tag{3}
```

To see the second inequality, expand each product. Orthogonality keeps the coefficient vectors defining a polynomial $`F`$ with $`F(x)=0`$. Its coefficients have modulus at most two. If $`F(\alpha)\ne0`$ the norm is a nonzero multiple of $`p`$ of modulus at most $`(2t)^d e^{(t-1)H}`$. Hence every surviving vector gives a native relation. Grouping that relation at the sites $`uk/r+j+lk`$ for $`0\le j<e`$ gives $`e`$ separate relations at $`\beta`$, since $`1,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\beta)`$. In a stream of length $`b`$ the sum over its native relations $`G`$ of $`e^{-\lambda\|G\|_2^2}`$ is at most $`\vartheta(\lambda M(\beta)^2)^b`$ by the outer-factor bound. Multiplying over the actual stream lengths proves (3), including empty streams. [Proof of the outer-factor bound (5)](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#erasing-sites-for-an-arbitrary-digit-alphabet)

If $`H<1`$ choose $`1\le s<2`$. Otherwise set $`r=1`$. For $`s\ge1`$ one has $`\vartheta(\lambda e^{2s})\le1+2/(e^{\lambda e^2}-1)<1.006`$. Markov's inequality in (3) supplies a rate at least $`r^{-1}\ln(3/(2\sqrt2\cdot1.006))>1/(20r)`$, which proves (2).

For example, let $`t=\lceil C\ln p\rceil`$, $`\mathrm{ord}_p(x)\ge\kappa t`$, and $`E`$ be minus the log of the largest atom of the ordinary forward bit sum. If $`E\le c_{C,\kappa}t\ln\ln t/\ln t`$, the observed-atom lifting theorem supplies a marked nontorsion unit with $`2d\ln t+tH<\ln p`$, taking the constant small enough. Thus (2) holds there with its absolute constant for all sufficiently large primes, even when the source changes. [Full-width uniform digit transfer](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#transferring-digit-tests-at-every-prime)

## A lower bound from the first part of the trajectory

Fix $`\alpha`$ again. Let $`L`$ be $`\mathbb Z[\alpha]`$ in its real Minkowski embedding, using $`\sqrt2`$ times the real and imaginary parts at complex places. The marked evaluation has kernel $`I\subset L`$ of index $`p`$. Its additive characters give $`p`$ points $`y_h`$ in the dual torus $`\mathbb R^d/L^*`$, with $`\langle y_h,\gamma\rangle=h\bar\gamma/p\bmod1`$ for $`\gamma\in L`$ and its reduction $`\bar\gamma`$. Choose an integer $`0\le m\le t`$ and $`0<\epsilon<1`$. Let $`T`$ be diagonal in these coordinates with entry $`(\epsilon/\sqrt d)\max(1,|\sigma\alpha|)^{-m}`$ on each coordinate of an embedding $`\sigma`$.

The torus function $`w(y)`$ with Fourier coefficients $`e^{-\pi\|T\gamma\|^2}`$ for $`\gamma\in L`$ is positive by Gaussian Poisson summation. Its supremum is $`O_{\alpha,\epsilon}(e^{mH})`$. Indeed its periodized Gaussian expression has prefactor $`\mathrm{covol}(L^*)/\det T`$ and sums $`e^{-\pi\|T^{-1}(y+v)\|^2}`$ over $`v\in L^*`$. This sum is uniformly bounded, as $`\|T\|\le1`$; the determinant is $`(\epsilon/\sqrt d)^d e^{-mH}`$. Weight the uniform frequencies by $`w(y_h)`$ and normalize to a probability $`\nu`$. For every $`0\le j<t`$ and integer $`|l|\le t^{10}`$, orthogonality gives

```math
 \mathbb E_\nu e^{2\pi i l h x^j/p}
 =\frac{\sum_{\xi\in I}e^{-\pi\|T(\xi+l\alpha^j)\|^2}}
        {\sum_{\xi\in I}e^{-\pi\|T\xi\|^2}}
 = e^{-\pi\|T l\alpha^j\|^2}+O_{\alpha,\epsilon}(e^{-t^2}).               \tag{4}
```

For $`\xi\ne0`$, distance $`\|T(\xi+l\alpha^j)\|\le t^2`$ would bound each $`|\sigma\xi|`$ by $`O_{d,\epsilon}(t^{10})\max(1,|\sigma\alpha|)^t`$. Its nonzero norm is divisible by $`p`$, whereas this bound yields $`O_{d,\epsilon}(t^{10d})e^{tH}<p`$ for large $`p`$ by $`CH<1`$. Taking $`l=0`$ also proves that the points in each sum have mutual distances greater than $`t^2`$. Packing disjoint balls of radius $`t^2/2`$ in concentric shells bounds the sum of all nonzero-index Gaussian terms by $`O_d(e^{-t^2})`$. In particular the unweighted mean of $`w`$ on this grid, the denominator of (4), is $`1+O_d(e^{-t^2})`$.

The leading term in (4) is the Fourier coefficient of a centered Gaussian reduced modulo one at variance $`\|T\alpha^j\|^2/(2\pi)`$. For every such Gaussian $`Y`$ the mean of $`f(Y)=-\ln|\cos(\pi Y)|`$ is at most $`\ln2`$. Indeed its Abel Fourier expansion has mean $`\ln2+\sum_{l\ge1}(-1)^l e^{-\pi\|T l\alpha^j\|^2}/l`$, whose alternating correction is nonpositive. For $`j<m`$ the variance is at most $`\epsilon^2/(2\pi)`$ and the mean is $`o_{\epsilon\to0}(1)`$. On a fixed neighborhood of zero the loss is $`O(Y^2)`$. Away from zero the wrapped Gaussian density tends uniformly to zero as the variance vanishes, and the logarithm is integrable.

These mean upper bounds transfer with $`o(1)`$ error uniformly in $`j`$ despite the logarithmic singularity. Truncate $`f`$ at $`3\ln t`$; the result is $`O(t^3)`$-Lipschitz. Majorize the set where truncation occurred by a piecewise linear tent equal to one within distance $`t^{-3}`$ of $`1/2`$ and zero beyond $`2t^{-3}`$. It too is $`O(t^3)`$-Lipschitz. Centered wrapped Gaussian densities are uniformly bounded on that neighborhood at all variances, by summing their Gaussian densities over integer translates, so the tent has mean $`O(t^{-3})`$ there. Convolution with the Fejér kernel of order $`K=\lfloor t^{10}\rfloor`$ changes either test by $`O(t^3\ln K/K)`$ in sup norm, by the first absolute moment of the kernel. Summing its at most $`2K+1`$ coefficients against (4) transfers both tests with error $`o(t^{-3})`$. The loss at an odd-prime grid point is bounded by $`\ln p`$, so undoing the truncation increases the grid mean by only $`O(t^{-3}\ln p)=o(1)`$.

Now fix $`0<a<\ln2`$ and $`0<\eta<a/\ln2`$. Set $`m=\lceil(1-a/\ln2+\eta)t\rceil`$. The weighted expected total loss is at most $`(t-m)\ln2+m\,o_{\epsilon\to0}(1)+o(t)`$. Choose $`\epsilon`$ small in terms of $`a,\eta`$. Markov's inequality shows that a positive $`\nu`$-fraction has total loss at most $`at`$. By the supremum and grid mean bounds this gives at least $`c_{\alpha,a,\eta}p e^{-mH}`$ frequencies. This count tends to infinity since $`CH<1`$, so removing frequency zero costs a vanishing fraction. Send $`p\to\infty`$, then $`\eta\downarrow0`$, to obtain the right side of (1).
