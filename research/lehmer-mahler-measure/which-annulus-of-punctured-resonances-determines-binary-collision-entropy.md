# Which annulus of punctured resonances determines binary collision entropy?

Let $`D`$ be the transition matrix of $`v\mapsto xv+B-B'`$ on $`\mathbb F_p`$, with independent fair bits. Delete the physical row and column at zero to get $`K`$. Write $`u_n=D^n(0,0)`$ for the collision probability of two independent binary words, and $`E_n=-\ln u_n`$. Take $`n=\lceil\log_2p\rceil`$ and suppose $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. Count eigenvalues with algebraic multiplicity.

Remove the simple real Perron root $`\rho`$ and retain the multiset $`\mathcal R=\{\lambda\ne\rho:|\lambda|>1/2\}`$ of eigenvalues of $`K`$. Uniformly at every such prime and multiplier,
```math
  |\mathcal R|\le p^{o(1)},\qquad
  -\ln\left(p^{-1}+\left|\sum_{\lambda\in\mathcal R}\lambda^n\right|\right)
       =E_n+o(\ln p).                                                    \tag{1}
```
A uniform power saving on this signed annular moment is therefore equivalent to a uniform power saving for the original collision probability. When $`E_n=o(\ln p)`$, the sum is strictly negative for all sufficiently large $`p`$. Formula (1) allows cancellation between the individual terms. [Original-width collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)

## A finite bound for the discarded spectrum

Put $`r_0=4^{-1}e^{1/n}`$ and $`M_p=\#\{\lambda\in\mathrm{Spec}(K):|\lambda|>r_0\}`$. The radial bulk theorem for the ordinary difference walk, at exponent $`B=1`$, gives $`M_p\le p^{o(1)}`$ on all these marks. Its proof bounds the number above $`4^{-1}e^{\delta}`$ by $`O_\eta(p^\eta/\delta)`$ for $`\delta=1/n`$ and each fixed sufficiently small $`\eta>0`$. One sends $`\eta`$ to zero after taking the upper limit. [Radial bulk estimate and its Jensen proof](the-angular-resonance-count-for-a-single-deleted-affine-state.md#fourier-cycles-and-both-sides-of-the-annulus)

The at most $`p-1`$ eigenvalues of modulus at most $`r_0`$ contribute at most $`p r_0^n=e p4^{-n}\le e/p`$ in absolute value to their $`n`$th moment. There are at most $`M_p`$ in $`r_0<|\lambda|\le1/2`$ and each contributes at most $`2^{-n}\le1/p`$. Thus for $`|w|\le1`$ and large $`p`$,
```math
 \left|\sum_{|\lambda|\le1/2}\frac{\lambda^n}{1-w\lambda}\right|
        \le \frac{2(e+M_p)}{p}.                                         \tag{2}
```

Write $`d_n=\mathrm{Tr}(D^n)-\mathrm{Tr}(K^n)`$. Since $`x^n\ne1`$, each length-$`n`$ digit word fixes exactly one starting point, so $`\mathrm{Tr}(D^n)=1`$. The trace defect counts closed paths hitting the removed site. The paths starting there have total weight $`u_n`$, and the union bound over the $`n`$ cyclic rotations gives $`u_n\le d_n\le n u_n`$. The Perron bound $`1-\rho\le1/p`$ holds for all sufficiently large eligible primes. Consequently
```math
 \left|d_n+\sum_{\lambda\in\mathcal R}\lambda^n\right|
             \le (n+e+M_p)/p.                                            \tag{3}
```
The sum is real by conjugation. For nonnegative $`A,B`$ with $`|A-B|\le L/p`$, the ratio of $`p^{-1}+A`$ to $`p^{-1}+B`$ lies between $`(1+L)^{-1}`$ and $`1+L`$. Apply this to $`d_n`$ and the absolute value of the sum using (3). Since $`u_n\ge1/p`$ and $`d_n\in[u_n,nu_n]`$, the error in (1) is $`O(\ln(2+n+M_p))=o(\ln p)`$. Formula (3) gives the asserted sign when $`E_n=o(\ln p)`$. [Closed-path trace defect and Perron estimate](the-delayed-scattering-intensity-in-an-angular-window.md)

## The same annulus at the physical scattering boundary

For a measurable set of angles $`A`$ of fixed positive relative measure $`a`$, put
```math
  J_n(A)=\frac1a\int_A
        \left|\sum_{\lambda\in\mathcal R}
           \frac{\lambda^n}{1-e^{-i\theta}\lambda}\right|^2
                    \frac{d\theta}{2\pi}.
```
At all the same marks,
```math
                 -\tfrac12\ln\big(p^{-2}+J_n(A)\big)
                   = E_n+o(\ln p),                                      \tag{4}
```
uniformly over sets $`A`$ of that measure. The physical-boundary delayed trace formula with its stationary and Perron contributions subtracted gives the same left side with all non-Perron eigenvalues, to error $`O_a(\ln(2n))`$ from $`E_n`$. Its centered full-matrix remainder at these orders is smaller than every fixed power of $`p^{-1}`$. Dropping the eigenvalues in (2) changes the normalized $`L^2(A)`$ norm by at most $`2(e+M_p)/p`$. The preceding comparison with floor $`p^{-1}`$ applies to the two norms. The quantities $`(p^{-2}+t^2)^{1/2}`$ and $`p^{-1}+t`$ differ by a factor of at most $`\sqrt2`$. This proves (4). The integral selects the scattering observation angles and includes every argument of a resonance in the annulus. A uniform fixed power saving on all eligible marks remains open. [Physical-boundary delayed trace formula, equation (6)](the-delayed-scattering-intensity-in-an-angular-window.md)
