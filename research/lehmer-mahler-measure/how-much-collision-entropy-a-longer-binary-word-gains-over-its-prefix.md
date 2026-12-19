# How much collision entropy a longer binary word gains over its prefix

Let $`D\in\mathbb Z[T]`$ be monic of degree $`d\ge1`$ with constant coefficient $`\pm1`$. Write $`u_j(D)`$ for the probability that two independent fair binary polynomials on the first $`j`$ powers are equal in $`\mathbb Z[T]/(D)`$, and $`E_j(D)=-\ln u_j(D)`$. For every $`1\le m\le N`$ put $`r=\min(d,m)`$ and $`t=\lfloor N/m\rfloor`$. Then

```math
 E_N(D)-E_m(D)\ge r\max\left\{0,\frac12\ln\frac{t+1}{2}-\ln1.003\right\}
                 \ge\frac r2\ln\frac Nm-Cr.                            \tag{1}
```

The constant is absolute, and $`D`$ can have repeated factors. The coefficient $`d/2`$ is sharp. At $`D=T^d-1`$, a length $`vd`$ word consists of $`d`$ independent binomial coordinates. Its collision probability is $`[4^{-v}\binom{2v}{v}]^d`$, so for fixed $`m=d`$ and $`N/d\to\infty`$ its entropy gain is $`(d/2)\ln(N/d)+O(d)`$.

At a slow multiplier of high order modulo a prime, (1) also bounds the cost already accumulated in the first $`\lceil E_n\rceil`$ sites. If the Mahler term and the rank term together account for $`(1+o(1))E_n`$, the first return at the **prescribed final site** has the same exponent as ordinary collision. The precise assumptions are given below.

## A moment of one block retains its original entropy

The additive group of $`\mathbb Z[T]/(D)`$ is free of rank $`d`$ with power basis $`1,T,\ldots,T^{d-1}`$. On its character torus with Haar probability write $`\theta_i=\theta(T^i)\in\mathbb R/\mathbb Z`$, $`f(v)=\cos^2(\pi v)`$, and $`F_m(\theta)=\prod_{i=0}^{m-1}f(\theta_i)`$. Fourier inversion gives $`u_m(D)=\int F_m`$. Multiplication by $`T`$ is an integral automorphism. For $`t=\lfloor N/m\rfloor`$, discard the final incomplete block and apply Hölder to the $`t`$ full blocks. Each is a translate in time of the same list and has the same $`t`$th moment, giving $`u_N(D)\le\int F_m^t`$.

The normalized moment estimate for a repeated binary word gives, for $`t\ge2`$,

```math
 \frac{\int F_m^t}{\int F_m}
       \le\left(\frac{1.003}{\sqrt{1+(t-1)/2}}\right)^r.                \tag{2}
```

Indeed the orthogonal projection in that estimate is onto the row space of the remainder map from $`m`$ coefficients to the power basis. This space has dimension $`r`$ since the first $`r`$ columns are distinct basis vectors. Conditioning on the other $`t-1`$ copies bounds the ratio by $`\mathbb E\exp(-\|Q S_{t-1}\|^2/2)`$, where $`Q`$ is this projection and $`S_{t-1}`$ is the sum of their difference vectors. The geometric Brascamp–Lieb bound for that Gaussian expectation uses $`\sum_i\|Qe_i\|^2=r`$ and proves (2) with the stated constant. Alternatively when $`m<d`$ the moment itself is $`[4^{-t}\binom{2t}{t}]^m`$. Combining (2) with Hölder and $`N/m<t+1`$ gives (1), with monotonicity covering $`t=1`$. [Normalized moment estimate and its proof, (8)](scattering-through-a-free-dilation-between-two-binary-words.md#an-upper-bound-from-the-original-word)

## The rank and Mahler contributions at the same prime

Take $`n=\lceil\log_2 p\rceil`$, $`\mathrm{ord}_p(x)>\sqrt p`$, and let $`u_j,E_j`$ now denote the ordinary binary collision probability and its negative logarithm at this same $`x`$. Put $`E=E_n`$ and $`h=E/n`$. For all sufficiently large $`p`$ and sufficiently small $`h`$, use the full monic unit polynomial $`D`$ from the degree-sensitive projected lattice at $`x`$. It satisfies $`H=\ln M(D)\le C h`$, $`d=\deg D\le CE/\ln(2+1/h)`$ and, for all $`j\le n`$,

```math
 0\le E_j(D)-E_j\le C d\epsilon(h),\qquad
             \epsilon(h)=\exp[-c\exp(c'/h)].
```

In particular (1) applies to $`E_N-E_m`$ for every $`1\le m\le N\le n`$ with an additional $`O(d\epsilon(h))`$ loss. For the same $`D`$ the sharp Mahler increment gives $`E_N-E_s\ge(N-s)(H-CH^3)-Cd`$ for $`s\le N`$. [Degree-sensitive transfer and Mahler increment, (1) and (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md)

For $`r=\min(d,m)`$ these estimates give the simultaneous bound

```math
 E_N-E_m\ge (N-m)H+\frac r2\ln\frac Nm
 -C\left[NH^3+d+r\ln(1+NH/r)\right].                                \tag{3}
```

Indeed $`H>0`$ since $`D`$ has a nontorsion marked factor at this order. Take $`s=\min\{N,\max\{m,\lceil r/H\rceil\}\}`$, applying (1) on $`[m,s]`$ and the Mahler increment on $`[s,N]`$. The lost height $`(s-m)H`$ is at most $`r+H`$. If $`s\lt N`$, then $`N/s\le NH/r`$, which pays the missing $`(r/2)\ln(N/s)`$. The $`O(d)`$ already absorbs the transfer error.

Put $`b=\lceil E\rceil`$. Along every sequence of the indicated primes and multipliers with $`h\to0`$, one has $`d=o(E)`$, $`b\le n`$ and eventually $`b\ge d`$. Formula (3) gives

```math
 E_b\le E-nH-\frac d2\ln(n/d)
                  +C\big[Eh+d\ln(2+E/d)\big].                       \tag{4}
```

Here $`nH=O(E)`$, $`bH=O(Eh)`$, $`nH^3=O(Eh^2)`$, $`E_b\le E`$ and $`\ln(b/d)=O(\ln(2+E/d))`$. The displayed error is $`o(E)`$ uniformly as $`h\to0`$.

## An exact-width first return from the early prefix

Let $`f_n`$ be the probability that the difference of the same two fair words, started at zero, first returns to zero at time $`n`$. At the same marks there is an absolute $`c_0>0`$ such that $`G=\min\{d,\lfloor e^{c_0/h}\rfloor\}`$ satisfies $`G/\ln(1/h)\to\infty`$ as $`h\to0`$. Then

```math
 0\le \ln(u_n/f_n)\le C\left[\frac E G\ln(CG/h)
                                   +\sqrt{E(1+E_b)}\right].            \tag{5}
```

For an even stride $`k\ge2`$ let $`b_k`$ be the least number of consecutive powers of $`x^k`$ supporting a nonzero signed relation. The finite excursion splice bounds the left side of (5) by $`C[(E/G)\ln(CG/h)+E/k+k b_k]`$. Also $`-\ln f_n\le CE`$, which gives (5) if $`1+E_b`$ is at least a small fixed fraction of $`E`$. Otherwise take an even $`k`$ comparable to $`\sqrt{E/(1+E_b)}`$, rounding down. On $`l=\lfloor E_b/\ln2\rfloor+1`$ sites of this stride, the last exponent $`k(l-1)`$ is below $`b`$ by $`k E_b/\ln2\lt E`$ when that fraction is small enough. If the $`2^l`$ binary sums were distinct, their collision would be $`2^{-l}`$. Conditioning on the other sites of the $`b`$-word, or using Fourier inversion and discarding their factors, would give $`E_b\ge l\ln2>E_b`$. Thus $`b_k\le l`$, and substitution proves (5). [Exact-time comparison and sparse excursion splice, (3) and (6)](how-late-a-slow-binary-bridge-can-first-return-at-the-same-multiplier.md#when-the-prescribed-time-has-the-original-exponent)

In particular, if $`E=(1+o(1))[nH+(d/2)\ln(n/d)]`$, (4) gives $`E_b=o(E)`$ and (5) gives $`-\ln f_n=(1+o(1))E`$. A fixed relative excess $`\ln(u_n/f_n)\ge\gamma E`$ along a slow sequence instead forces $`E_b\ge c\gamma^2E`$ and $`E-nH-(d/2)\ln(n/d)\ge c'\gamma^2E`$ eventually, with absolute $`c,c'>0`$ for each fixed $`\gamma>0`$. Subadditivity $`E_b\le\lceil b/j\rceil E_j`$ then gives $`E_j\ge c''\gamma^2 j`$ at **every** $`1\le j\le b`$. This identifies the early positive collision rate that would be required at the very same multiplier.
