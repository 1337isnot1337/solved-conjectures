# Signed integral moments on one-sided enlargements of the trace interval

For every $`\delta>0`$ and $`\epsilon>0`$ there is a monic irreducible integer polynomial $`P`$ with all roots in $`(-2,2+\delta)`$, with arbitrarily many roots above two, and with
```math
                    \sum_{P(t)=0}\frac1{|P'(t)|}\lt\epsilon .
```
Thus the signed measure with weights $`1/P'(t)`$ has arbitrarily small total variation, all moments integral, and exterior support on the positive side only. It can have arbitrarily many initial zero moments. Its signs alternate at consecutive exterior roots. This gives an obstruction to dropping the exterior sign hypothesis in the [dimension-independent spectral gap](a-uniform-spectral-gap-for-positive-integral-moment-measures.md). Robinson's interval theorem already gives infinitely many irreducibles with all roots in any real interval of length greater than four. The construction here controls the derivatives and the Mahler measure of the reciprocal lift as well. [Interval theorem and Chebyshev construction](https://people.math.rochester.edu/faculty/ttucker/Upstate2012.dir/Slides.dir/Rumely.pdf).

## Rounding a scaled Chebyshev polynomial

Choose rational $`1<r<1+\delta/4`$, let $`c=2(r-1)`$, and put $`I=[c-2r,c+2r]=[-2,4r-2]`$. Define $`C_j(z+z^{-1})=z^j+z^{-j}`$ and $`S_j(t)=r^j C_j((t-c)/r)`$ for $`j\ge1`$. These polynomials are monic and rational, and $`S_j(c+2r\cos\theta)=2r^j\cos(j\theta)`$.

For each fixed $`L`$ and arbitrarily large degrees $`d`$, the coefficients of $`t^{d-1},\ldots,t^{d-L}`$ in $`S_d`$ are even integers. To see this let $`\beta`$ be the root of $`X^2-(t-c)X+r^2=0`$ with leading term $`t`$ at infinity. With $`u=1/t`$, the formal series $`u\beta`$ belongs to $`1+u\mathbb Q[[u]]`$. For $`d>L`$ the desired coefficient at distance $`j`$ from the leading term equals $`[u^j](u\beta)^d`$, since $`S_d=\beta^d+(r^2/\beta)^d`$. For each $`1\le j\le L`$ this coefficient is a rational polynomial in $`d`$ with zero constant term, by the binomial expansion. Taking $`d`$ divisible by twice a common denominator of all these polynomial coefficients proves the assertion.

Start from $`S_d`$. In descending order of $`j=d-L-1,\ldots,1`$ add a real multiple $`a_j S_j`$ with $`|a_j|\le1`$ that rounds the coefficient of $`t^j`$ to an even integer. Finally correct the constant by at most two to make it two modulo four. The resulting monic polynomial $`P`$ is Eisenstein at two. Write its error on $`I`$ as $`E(\theta)=P(c+2r\cos\theta)-2r^d\cos(d\theta)`$. Choose $`L`$ large enough depending on $`r`$ and then $`d`$ large in the progression above. The geometric sum gives
```math
     |E(\theta)|\le 2+2\sum_{j=1}^{d-L-1}r^j\le r^d/4,
        \qquad |E'(\theta)|\le d r^d/4 .
```
The derivative estimate follows by differentiating the individual cosines.

At $`\theta=k\pi/d`$ the values of $`P`$ have alternating signs. Each of the $`d`$ angular intervals between them contains exactly one root. At such a root $`|\cos(d\theta)|\le1/8`$, and the derivative in $`\theta`$ has absolute value at least $`d r^d`$. Since $`|dt/d\theta|\le2r`$, this proves
```math
               \sum_{P(t)=0}|P'(t)|^{-1}\le2r^{1-d}.
```
A fixed angular interval near zero maps strictly above two, so the number of exterior roots grows linearly with $`d`$ for this $`r`$. The Cauchy transform of the asserted signed measure is $`1/P(z)`$ by partial fractions. Its Laurent coefficients are integers, with zero coefficients through $`z^{-(d-1)}`$ and coefficient one at $`z^{-d}`$.

## Mahler measure of the reciprocal lift

The polynomial $`\widetilde P(X)=X^dP(X+X^{-1})`$ is irreducible. The field of a root of $`P`$ is totally real and has embeddings with trace in $`(-2,2)`$. At any such embedding the quadratic $`X^2-tX+1`$ has no real root, so it is irreducible over the trace field. Define $`g(t)=0`$ on $`[-2,2]`$ and $`g(t)=\mathop{\mathrm{arcosh}}(t/2)`$ for $`t>2`$. Each inverse pair then contributes $`g(t)`$ to the logarithmic Mahler measure. There is a uniform bound
```math
       \left|\log M(\widetilde P)-d\log r\right|
                     \le \mathop{\mathrm{arcosh}}(2r-1).
```

In fact $`g(c+2r\cos\theta)`$ is decreasing on $`[0,\pi]`$, and its total variation is the right side of the bound. Sampling once in each of the equal angular intervals changes $`d`$ times the normalized integral by at most this total variation. To evaluate the integral, write
```math
       g(t)=\frac1\pi\int_0^\pi \log|t-2\cos\phi|\,d\phi .
```
This identity follows by factoring $`X^2-tX+1`$ and applying Jensen's formula. For every fixed $`2\cos\phi\in I`$, the average of $`\log|c+2r\cos\theta-2\cos\phi|`$ in $`\theta`$ is $`\log r`$ by the same identity after scaling. Integrating in either order proves the claim. The logarithmic singularities are integrable, also at the common endpoint, as follows from the quadratic behavior of cosine there.

Letting $`r`$ tend to one while choosing $`d`$ sufficiently large gives reciprocal irreducibles whose houses tend to one and for which the signed residue variation tends to zero. One can simultaneously force their Mahler measures to tend to infinity. The multiplicity of expanding inverse pairs is essential in this example.
