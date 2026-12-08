# Reading binary collisions at finitely many physical scattering angles

Let $`D`$ be the transition matrix for $`y\mapsto xy+B-B'`$ on the prime field, with $`x\ne0`$ and independent fair bits at each step. Delete the row and column at zero to get $`K`$. The return probability $`u_n=D^n(0,0)`$ is the collision probability of two independent binary subset sums on the first $`n`$ powers of $`x`$. With input at the puncture, the scalar Green function and the physical elastic scattering amplitude $`S_{00}`$ obey

```math
 U(z)=\frac{\det(I-zK)}{\det(I-zD)}
     =\sum_{j\ge0}u_jz^j=\frac{1}{1-zS_{00}(z)},\qquad |z|<1.
```

The first identity is the cofactor formula. The last follows by summing successive first returns to the puncture. On the physical unit circle, all the angles used below for imaginary-part measurements avoid the stationary pole at $`z=1`$. [Physical scattering matrix and return channel](what-the-physical-first-return-channel-remembers-at-long-times.md#the-elastic-phase-and-the-delay-at-the-physical-input)

For **every** prime, nonzero multiplier and positive integer $`n`$, put $`\theta_j=(2j+1)\pi/(2n)`$. Then

```math
 \frac{u_n}{2}\le
 J_n=\frac1n\sum_{j=0}^{n-1}(-1)^j\,\mathop{\mathrm{Im}}U(e^{i\theta_j})
 \ \le\ u_n-\frac{u_{3n}}2.                                               \tag{1}
```

In particular the collision entropy differs from $`-\ln J_n`$ by at most $`\ln2`$. This requires only the imaginary part of $`U`$ at $`n`$ physical angles. At $`n=\lceil\log_2p\rceil`$ the required Lehmer estimate is a uniform power saving for $`J_n`$ over $`\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. [Original-width collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md)

## Which frequencies survive the angular sum?

Write $`v_j=u_j-1/p`$. Fourier inversion gives $`v_j=p^{-1}\sum_{h\ne0}\prod_{i<j}f(hx^i)`$, where $`f(h)=\cos^2(\pi h/p)`$. For fixed $`p`$ every nonconstant frequency loses a factor strictly below one at every site, so $`V(z)=\sum_{j\ge0}v_jz^j`$ is analytic through the unit circle and $`U(z)=1/(p(1-z))+V(z)`$. The sequence $`v_j`$ is nonnegative, decreasing and convex. For the last property use invariance of the frequency sum under multiplication by $`x`$ to write

```math
 v_j-2v_{j+1}+v_{j+2}
    =\frac1p\sum_{h\ne0}(1-f(h))
            \left(\prod_{i=1}^j f(hx^i)\right)(1-f(hx^{j+1}))\ge0.
```

On the $`2n`$ roots of minus one, multiplication by $`e^{-in\theta}`$ and averaging kills all Taylor modes except the odd multiples of $`n`$. Each surviving mode gets the alternating sign. Pairing conjugate angles yields precisely the imaginary-part weights in (1). For the stationary term the odd-multiple series with Abel parameter $`0<r<1`$ sums to $`p^{-1}r^n/(1+r^{2n})`$. Thus passage to the unit circle **at each finite prime** gives the exact identity

```math
             J_n=\frac1{2p}+\sum_{\ell\ge0}(-1)^\ell b_\ell,\qquad
             b_\ell=v_{(2\ell+1)n}.                                      \tag{2}
```

The remaining series converges absolutely at each prime. The subsequence $`b_\ell`$ retains convexity and monotonicity. Put $`d_\ell=b_\ell-b_{\ell+1}`$. Then $`d_\ell`$ decreases to zero, and

```math
         2J_n-u_n=\sum_{\ell\ge0}(-1)^\ell d_\ell
                     \in[0,b_0-b_1].
```

This proves (1) without interchanging limits in $`p`$ and $`r`$.

The $`n`$ distinct interior angles are minimal for a real linear combination of imaginary parts that annihilates the first $`n-1`$ sine modes and has unit gain on the $`n`$th. Indeed, $`\sin(k\theta)/\sin\theta`$ is a polynomial of degree $`k-1`$ in $`\cos\theta`$. At fewer than $`n`$ distinct interior angles the annihilation constraints force all weights to vanish by interpolation. The weights in (1) have sum of absolute values one, the minimum allowed by unit gain.

## Increasing the accuracy on the physical circle

Let $`M=kn`$ with $`k\ge8`$ even. Take $`\alpha_j=(2j+1)\pi/M`$, $`0\le j<M`$. With conjugate angles paired this uses $`M/2`$ distinct measurements on the upper semicircle. The estimator

```math
 H_{n,k}=\frac2M\sum_{j=0}^{M-1}\sin(n\alpha_j)\,
                        \mathop{\mathrm{Im}}U(e^{i\alpha_j})
```

has a uniform one-sided error with an absolute constant.

```math
                   0\le H_{n,k}-u_n\le Ck^{-3/2}(u_n-1/p).               \tag{3}
```

To verify it, the sine product on this grid has coefficient one at frequency $`n`$, coefficient $`(-1)^\ell`$ at $`\ell M+n`$ and coefficient $`-(-1)^\ell`$ at $`\ell M-n`$ for $`\ell\ge1`$. For the centered analytic function $`V`$ this gives an absolutely convergent sum. The stationary term gives exactly $`1/p`$ since

```math
   \sin(n\alpha)\cot(\alpha/2)
        =1+\cos(n\alpha)+2\sum_{j=1}^{n-1}\cos(j\alpha).
```

Consequently $`H_{n,k}-u_n=\sum_{\ell\ge1}(-1)^{\ell+1}\Delta_\ell`$, where $`\Delta_\ell=v_{\ell M-n}-v_{\ell M+n}`$. The $`\Delta_\ell`$ decrease to zero by convexity, so the error belongs to $`[0,\Delta_1]`$. Comparing the slopes on $`[M/2,M-n]`$ and $`[M-n,M+n]`$ yields $`\Delta_1\le2nv_{M/2}/(M/2-n)`$. The all-prime repeated-block estimate gives $`v_{sn}\ll s^{-1/2}v_n`$ by Hölder and Cauchy–Davenport. Combining the bounds proves (3). [Repeated-block estimate, equation (2)](which-block-entropy-profiles-can-the-binary-affine-cycle-realize.md#heat-gained-from-one-measured-prime-field-block)

The exponent is attained when all nonzero multipliers are allowed. Take $`x=1`$, $`n=\lceil\log_2p\rceil`$ and even $`k\to\infty`$ with $`kn=o(p)`$. For $`j<p`$, $`u_j=4^{-j}\binom{2j}{j}`$ and $`u_j-u_{j+1}=u_j/(2j+2)`$. For each fixed $`\ell`$, summing this difference across $`[\ell M-n,\ell M+n)`$ and using Stirling gives $`k^{3/2}\Delta_\ell/u_n\to\ell^{-3/2}`$. The same slope argument at $`\ell M`$ bounds that quantity by $`C\ell^{-3/2}`$ uniformly. Since $`v_n/u_n\to1`$, dominated convergence gives

```math
      \lim_{p\to\infty} k^{3/2}\frac{H_{n,k}-u_n}{v_n}
                    =\sum_{\ell\ge1}(-1)^{\ell+1}\ell^{-3/2}>0.
```

At the original binary width and order greater than $`\sqrt p`$, one can recover the **exact integer** $`4^n u_n`$ by rounding. The high-order mixing bound supplies $`T=O(n(\ln(2n))^B)`$ for an absolute $`B`$ such that every nonconstant Fourier product over $`T`$ steps is at most $`1/2`$. Retaining the first $`n`$ factors thus gives $`v_{n+jT}\le2^{-j}v_n`$. Take the smallest even multiple $`M`$ of $`n`$ above $`2n+(2n+3)T`$ with $`M\ge8n`$. Then $`H_{n,k}-u_n\le v_{M-n}\le4^{-n}/8`$. Measuring each imaginary part to absolute error at most $`4^{-n}/8`$ changes $`H_{n,k}`$ by at most $`4^{-n}/4`$ since the weights have absolute sum at most two. The resulting error is below half the spacing $`4^{-n}`$ of the collision probabilities. This uses $`O(n^2(\ln(2n))^B)`$ physical angles. [High-order Fourier contraction](the-delayed-scattering-intensity-in-an-angular-window.md#removing-the-abel-regulator-at-the-physical-boundary)

## The positive Abel sum before the boundary

There is also a real-part measurement. Use the $`n+1`$ angles $`\pi j/n`$, $`0\le j\le n`$, at radius $`0<r<1`$. Let the two endpoint weights be one half in the primed sum. A roots-of-unity average now selects odd multiples with positive signs.

```math
 \frac1n\sum_{j=0}^n{}'(-1)^j\,\mathop{\mathrm{Re}}U(re^{\pi i j/n})
            =\sum_{\ell\ge0}r^{(2\ell+1)n}u_{(2\ell+1)n}.                 \tag{4}
```

For $`r=e^{-1/n}`$ the right side lies between $`e^{-1}u_n`$ and $`e^{-1}u_n/(1-e^{-2})`$. At the physical boundary, subtract $`1/(p(1-z))`$ before sampling. Equivalently extend $`\mathop{\mathrm{Re}}U(e^{i\theta})`$ tangentially to $`\theta=0`$ since its stationary real part is the constant $`1/(2p)`$ at every nonzero angle and the weights sum to zero. The exact boundary value of this centered quadrature is $`\sum_{\ell\ge0}v_{(2\ell+1)n}`$. The imaginary-part measurements in (1) and (3) use ordinary values of the unmodified response at nonzero angles throughout.

At $`n=\lceil\log_2p\rceil`$ and order greater than $`\sqrt p`$, this **positive** boundary sum lies between $`v_n`$ and an absolute constant times $`v_n`$. Indeed at multiples of this width one has $`v_{kn}\ll v_n\exp[-c\sqrt{k}/(\ln(2k))^{3/2}]`$, which is summable in $`k`$. In (3) the same estimate in the secant bound gives an error decaying faster than any fixed inverse power of $`k`$ at those marks. [Relative block decay and the physical real-part grid](how-fast-centered-binary-returns-fall-at-multiples-of-the-original-width.md)

## A positive annular integral for the binary collision probability

There is a second scattering system in which the collision probability itself is the expected mass of an annulus. Put $`n=\lceil\log_2p\rceil`$. Independently at each nonzero frequency $`h`$, install a mirror with probability $`1-f(h)`$. Use **one** mirror assignment for all multipliers. For a multiplier of order at least $`n`$, join the sites in each multiplicative cycle in their cyclic order. For $`1\le m\le n`$, let $`L_m(x)`$ count the starts whose next $`m`$ sites, including the starting site, have no mirror. The sites of an individual run are distinct, so

```math
              \mathbb E L_m(x)=\sum_{h\ne0}\prod_{i\lt m} f(hx^i)
                               =p u_m(x)-1.                               \tag{5}
```

Adjoin the fixed frequency zero as a mirror-free cycle of length one with its two directed loops. On directed edges let a wave continue through an unmarked site and reverse with amplitude $`e^{-1}`$ at a mirror. Multiply every step by $`e^{-\tau}`$, with $`\tau=1/n`$, to obtain the strictly contractive internal matrix $`B_x`$. The extra loss makes every internal resonance observable in a unitary scattering realization. Indeed both defect operators in the Julia unitary dilation of $`B_x`$ are invertible. The exterior transfer matrix contains the resolvent $`(I-zB_x)^{-1}`$ multiplied on the left and right by these invertible operators and by $`z`$. Thus every nonzero reciprocal eigenvalue is a pole of some exterior entry. [Directed-edge scattering and gap determinants](the-scattering-determinant-of-a-reflecting-multiplicative-orbit.md)

With $`\sigma=\tau+1/m`$, each mirror assignment satisfies the identity

```math
 1+L_m(x)=\frac m2\int_0^{2\pi}\ln|\det(I-e^{\sigma+i\theta}B_x)|\,
                                      \frac{d\theta}{2\pi}
       =\frac m2\sum_{\lambda\in\mathrm{Spec}(B_x)}
                                      (\sigma+\ln|\lambda|)_+.             \tag{6}
```

Eigenvalues carry algebraic multiplicity. Before uniform attenuation each gap of $`g`$ steps between consecutive mirrors contributes the factor $`1-e^{-2}z^{2g}`$ and $`(g-m)_+`$ surviving starts. A mirror-free cycle of length $`q`$ contributes $`(1-z^q)^2`$ and $`q`$ starts, including one at frequency zero. After attenuation the evaluation radius compensates by $`e^\tau`$. The circular mean of $`\ln|1-b e^{ik\theta}|`$ is $`\ln^+ b`$, by the Abel limit also at $`b=1`$. This proves (6), including gaps of exactly $`m`$ steps. Only $`e^{-\sigma}<|\lambda|\le e^{-\tau}`$ contributes. Each eigenvalue contributes at most $`1/(2p)`$ to the normalized mass $`(1+L_m(x))/p`$. All weights are nonnegative and (5) shows that their expected sum is exactly $`u_m(x)`$.

The **unweighted** annular count also has an exact expectation. Put $`a_m=e^{-\tau-1/m}`$ and assume $`m+1\le\mathop{\mathrm{ord}}_p(x)`$, so (5) applies through $`m+1`$ by the same distinct-sites argument. Then

```math
 \frac{\mathbb E\,\#\{\lambda:|\lambda|>a_m\}}{2p}
      =u_m+m(u_m-u_{m+1}),\qquad
 \frac{\mathbb E\,\#\{\lambda:|\lambda|=a_m\}}{2p}
      =m(u_{m-1}-2u_m+u_{m+1}).                                         \tag{6a}
```

Indeed each gap with $`g>m`$ supplies $`2g`$ resonances, counted by twice its contribution to $`L_m+m(L_m-L_{m+1})`$. Mirror-free cycles supply both orientations at every site, including the two zero-frequency loops. Each gap with $`g=m`$ supplies $`2m`$ resonances on the boundary, measured by the second difference, with $`L_0=p-1`$. Thus the normalized expected count in the open outer annulus is between $`u_m`$ and $`(m+1)u_m`$. At the binary width, a uniform power saving for this ordinary count is equivalent to a uniform power saving for the collisions.

A single choice of mirrors also has a uniform approximation property at all these orders and all $`m\le n`$. Write $`\mu=\mathbb E L_m(x)`$. With probability tending to one,

```math
         |L_m(x)-\mu|\ \le\ C\big(\sqrt{\mu m\ln p}+m\ln p\big)           \tag{7}
```

simultaneously in $`x,m`$, for an absolute $`C`$. Each indicator shares a mirror variable with at most $`2m-2`$ others. Color this dependency graph in at most $`d=2m-1`$ colors. Within each color the indicators are independent. Applying Hölder to the color classes and the Bernoulli moment generating function within each class gives $`\ln\mathbb E e^{t(L_m-\mu)}\le\mu(e^{dt}-1-dt)/d`$ for real $`t`$. The two Chernoff bounds give (7) with failure probability at most $`2p^{-4}`$ for a fixed pair, on increasing $`C`$. Take the union over at most $`pn`$ pairs. In particular, whenever $`p u_m/(m\ln p)\to\infty`$, this common choice recovers $`u_m`$ with relative error tending to zero from its positive annular mass. Uniformly even at the stationary scale, $`-\ln((1+L_m(x))/p)=-\ln u_m(x)+O(\ln(2+m\ln p))`$, since (7) gives constant-factor comparison above a sufficiently large multiple of $`m\ln p`$ and otherwise bounds both positive counts by a constant times this scale.

The angular quadratures (1)–(4) use the original punctured affine walk. Equations (5)–(7) give an auxiliary reflecting graph whose resonances measure its binary collisions. A proof of the uniform power saving still requires controlling the mass at $`m=n`$ as the multiplier varies.
