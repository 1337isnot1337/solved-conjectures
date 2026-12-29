# The limiting normalized discriminant of the five-term prime trace family

For primes $`d\ge7`$ put $`S_d=X^{2d}-X^{d+1}-X^d-X^{d-1}+1`$, and let $`\varphi=(1+\sqrt5)/2`$. As $`d\to\infty`$ through these primes,

```math
 |\mathrm{disc}(S_d)|=
 d^{2d}(\varphi^{2d}+\varphi^{-2d}-2)
 \left(1+O\!\left(\frac{\log d}{d}\right)\right).
```

In particular the normalized discriminant defect $`2d/|\mathrm{disc}(S_d)|^{1/(2d)}`$ tends to $`2/\varphi>1`$, with error $`O(\log d/d^2)`$. The inputs are irreducible and reduced, and their Mahler measures converge to a constant strictly between one and the plastic number. The positive exterior root has strictly largest modulus. A torsion ratio between different conjugates would persist under an automorphism sending the first to that largest root, which proves reducedness. The limiting discriminant defect is finite. Matveev's necessary condition for measures approaching one requires a divergent defect. [Arithmetic and signature of this family](small-reciprocal-measures-with-unbounded-pure-crossing-denominator.md). [Discriminant condition near measure one](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md). [Proof of the strict largest-root property](long-power-trace-deficits-with-normalized-discriminant-above-one.md).

## Two roots per angular cell

Let $`x_j=2\pi j/d`$ for $`0\le j<d`$. Put $`B(x)+i\psi(x)=\mathrm{arcosh}(1/2+\cos x)`$, with the nonnegative real branch above one and the nonnegative imaginary branch below one. Then $`B,\psi\ge0`$, $`B\psi=0`$ and $`\psi\le2\pi/3`$. Both functions have bounded variation over one period.

The roots of $`S_d`$ have the complete parametrization $`z_{j,\pm}=\exp(ix_j+w_{j,\pm}/d)`$ with

```math
 w_{j,\pm}=\pm(B(x_j)+i\psi(x_j))+O(1/d)
```

uniformly in both indices. Indeed their equation in this coordinate is $`2\cosh w=1+2\cosh(ix_j+w/d)`$. Write $`w_0`$ for either of the two displayed approximations before the error. The only angular branch points are $`x=\pm\pi/3`$ modulo $`2\pi`$. The grid stays at distance $`\gg 1/d`$ from these points, since $`\gcd(d,6)=1`$. The zeros of $`1/2+\cos x-1`$ there are simple, so $`|w_0|\gg d^{-1/2}`$ and $`|\sinh w_0|\asymp |w_0|`$. On $`|w-w_0|=C/d`$, the difference $`|\cosh w-\cosh w_0|\gg C|w_0|/d`$ by the hyperbolic sine product formula. The perturbation $`|\cosh(ix_j+w/d)-\cos x_j|`$ is $`O(|w_0|/d)`$ with a constant independent of the fixed $`C`$ for sufficiently large $`d`$. Rouché's theorem gives one root in each disk for a large fixed $`C`$. The two disks in each cell are disjoint, and their imaginary coordinates stay strictly between $`-\pi`$ and $`\pi`$, so adjacent cells give distinct roots. This accounts for all $`2d`$ roots.

## Derivative product and the cancellation between the two roots

Write $`Q_d(T)=C_d(T)-T-1`$, where $`C_d(z+z^{-1})=z^d+z^{-d}`$. At a root $`z`$,

```math
 z^{1-d}S_d'(z)
   =d(z^d-z^{-d})-(z-z^{-1}).
```

For an inverse pair with trace $`t`$, the product of the absolute values of $`z^d-z^{-d}`$ is $`|(t+1)^2-4|=|(t-1)(t+3)|`$. Thus their product over all roots is $`|Q_d(1)Q_d(-3)|=\varphi^{2d}+\varphi^{-2d}-2`$. Here $`Q_d(1)=-1`$ and $`-3=-\varphi^2-\varphi^{-2}`$. The product of $`|z^{d-1}|`$ is one.

It remains to estimate the factors $`|1-\epsilon_{j,\pm}|`$, where $`\epsilon_{j,\pm}=\sinh(ix_j+w_{j,\pm}/d)/(d\sinh w_{j,\pm})`$. Uniformly for both signs,

```math
 \epsilon_{j,\pm}=\frac{\sinh(ix_j)}{d\sinh w_0}
                    +O\!\left(\frac1{d^2|w_0|^2}\right),
 \qquad |\epsilon_{j,\pm}|\ll\frac1{d|w_0|}.
```

Indeed the denominator's hyperbolic sine changes by $`O(1/d)`$ and the numerator changes by $`O(|w_0|/d)`$. The leading terms above cancel between the two signs in each cell. The sum over the grid of $`|w_0|^{-2}`$ is $`O(d\log d)`$, by comparison with the reciprocal distance to the two branch points. Consequently both $`|\sum_{j,\pm}\epsilon_{j,\pm}|`$ and $`\sum_{j,\pm}|\epsilon_{j,\pm}|^2`$ are $`O(\log d/d)`$. The Taylor estimate for $`\log|1-\epsilon|`$ proves the claimed discriminant formula.

[Exact discriminant and rational enclosure checks](verify_five_term_trace_discriminant.gp). [First passage at the actual angular dilations](the-pointwise-first-passage-of-the-five-term-prime-trace-family.md).
