# The fair binary collision at one physical scattering frequency

For an odd prime $`p`$ and $`x\in\mathbb F_p^\times`$, let $`D`$ be the transition matrix of $`y\mapsto xy+B-B'`$ with two independent fair bits. Put $`u_n=D^n(0,0)`$, the probability that two independent ordinary binary sums through width $`n`$ agree. At the physical coordinate zero, write the delayed diagonal resolvent as
```math
 U_n(w)=[D^n(I-wD)^{-1}]_{00}.
```
On the open unit disk it sums $`\sum_{j\ge0}u_{n+j}w^j`$. On the unit circle away from one it gives the radial Abel limit. At every prime, every multiplier, and every $`n\ge0`$,
```math
 \frac{u_n}{2}\le\mathrm{Re}\,U_n(w)\le|U_n(w)|
       \le\frac{2u_n}{|1-w|} \qquad(|w|\le1,\ w\ne1).                  \tag{1}
```
Thus a single prescribed frequency away from the stationary pole measures the collision exponent to an additive constant independent of the width, prime and multiplier. At phase $`\pi`$ the real measurement obeys the sharper bounds
```math
 \frac12u_n\le U_n(-1)\le u_n-\tfrac12u_{n+1}\le\frac34u_n .            \tag{2}
```
At the original width $`n=\lceil\log_2p\rceil`$ and order greater than $`\sqrt p`$, a positive power saving for this individual amplitude uniformly in $`p,x`$ is therefore equivalent to the ordinary collision bound needed for Lehmer's conjecture. The trace of the delayed resolvent difference gives a separate measurement on arcs. [Collision criterion](one-prescribed-sign-sequence-detects-all-slow-finite-power-sums.md) · [Angular trace measurement](the-delayed-scattering-intensity-in-an-angular-window.md)

## Convexity in the delay

Put $`c_i(l)=\cos^2(\pi lx^i/p)`$ and average over all $`l\in\mathbb F_p`$. Fourier inversion gives $`u_j=\mathbb E_l\prod_{i=1}^j c_i(l)`$. The nonconstant Fourier cycles are weighted shifts whose weights have modulus strictly below one on every nonzero site. Thus $`v_j=u_j-1/p`$ tends to zero exponentially at each fixed prime and $`v_j\ge0`$. The permutation $`l\mapsto xl`$ preserves the average. With $`\Delta u_j=u_j-u_{j+1}`$, this gives
```math
 \Delta^2v_j=\mathbb E_l(1-c_0(l))(1-c_{j+1}(l))\prod_{i=1}^j c_i(l)\ge0 .
```
The sequence $`v_j`$ decreases. For each $`k\ge1`$ put $`b_k=k\Delta^2v_{n+k-1}`$ and $`T_k(w)=\sum_{j=0}^{k-1}(1-j/k)w^j`$. Summation by parts gives $`\sum_{k\ge1}b_k=v_n`$ and
```math
 U_n(w)=\frac1{p(1-w)}+\sum_{k\ge1}b_kT_k(w).
```
At $`w=e^{i\theta}`$, $`2\mathrm{Re}\,T_k(w)-1=k^{-1}|\sum_{j=0}^{k-1}e^{ij\theta}|^2`$. The harmonic minimum principle gives $`\mathrm{Re}\,T_k\ge1/2`$ throughout the disk. Also $`\mathrm{Re}(1-w)^{-1}\ge1/2`$ there except at one. These inequalities prove the lower bound in (1). Multiplying the delayed series by $`1-w`$ gives $`u_n-\sum_{j\ge1}\Delta u_{n+j-1}w^j`$, with the subtracted coefficients summing to $`v_n`$. This gives its upper bound including the boundary.

At $`w=-1`$, taking two successive differences gives the exact identity
```math
     2U_n(-1)-u_n=\sum_{j\ge0}\Delta^2v_{n+2j}\le\Delta u_n .
```
Each summand is nonnegative. The additional difference digit vanishes with probability $`1/2`$, which gives $`u_{n+1}\ge u_n/2`$ and proves (2).

## Recovering the measurement from the opened graph

Let $`K`$ delete the row and column at zero. Cramer's rule gives $`U_0(w)=\det(I-wK)/\det(I-wD)`$. Hence at phase $`\pi`$ the measured amplitude is
```math
 U_n(-1)=(-1)^n\left[\frac{\det(I+K)}{\det(I+D)}
                         -\sum_{j=0}^{n-1}(-1)^ju_j\right].
```
The prompt coefficients $`u_j`$ are also determined by the Taylor coefficients of the same determinant ratio at zero. At each fixed positive distance from the pole, (1) gives the identical growth exponent for the real part of the scalar channel and for $`u_n`$. The determinant ratio and the prompt terms can individually be much larger than their difference and high absolute precision can be necessary to evaluate the latter numerically.

Both numerical constants in (2) are optimal over all delays even in genuine prime affine walks. Take primes $`p<2^m`$ with $`p/2^m\to1`$, which exist by the prime number theorem, and use $`x=2`$. At $`n=m-1`$ the ordinary forward endpoints are uniform on exactly $`2^n`$ residues. At $`m`$ the forward endpoints are the consecutive integers from zero through $`2^m-1`$ reduced modulo $`p`$. If $`b=2^m-p`$, this gives $`v_m=b(p-b)/(p4^m)=o(1/p)`$. Since $`0\le\sum_{j\ge0}(-1)^jv_{m+j}\le v_m`$ by monotonicity, $`U_m(-1)=(1+o(1))/(2p)`$ and $`U_m(-1)/u_m\to1/2`$. The identity $`U_{m-1}(-1)=u_{m-1}-U_m(-1)`$ then gives $`U_{m-1}(-1)/u_{m-1}\to3/4`$. The upper extremizer uses the preceding width. The short-interval construction also allows order greater than $`\sqrt p`$ in both examples. [High-order primes near powers of two](the-centered-gaussian-and-the-fair-binary-collision-near-a-power-of-two.md)

The pointwise inequalities leave the magnitude of the delayed amplitude at a worst multiplier undetermined. A uniform fixed power saving for $`U_n(-1)`$ remains open.
