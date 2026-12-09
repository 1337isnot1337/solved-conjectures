# First arrival times and discounted transmission at Salem reductions

Fix a Salem number $`1\lt\lambda\lt\sqrt2`$ of degree $`d`$, and a root $`x`$ of its minimal polynomial in $`\mathbb F_p`$. At each step send a signal from $`v`$ to $`xv`$ and $`xv+1`$. Write $`L_b`$ for the earliest possible arrival from zero at $`b`$, with $`L_0=0`$. For a uniformly sampled target $`b`$, put $`H=\ln\lambda`$ and $`u=d-2`$. Then

```math
 M_p=\frac{\ln p-u\ln\ln p}{H},\qquad
 \Pr_b\{|L_b-M_p|>k\}\le C_\lambda e^{-c_\lambda k}
 \quad(k\ge0).                                                         \tag{1}
```

Thus the mean earliest arrival is $`M_p+O_\lambda(1)`$ and its variance is bounded uniformly over the primes and roots. Individual random binary trajectories can take longer.

## The distribution of the first signal

A word from zero can be prefixed by zero, so $`\Pr_b\{L_b\le n\}=|S_n(x)|/p`$ for $`n\ge0`$. Let $`m`$ be the least positive integer with $`\lambda^m m^u\ge C p`$, using the finite-correction constant for $`\lambda`$. Then $`m=M_p+O_\lambda(1)`$ and $`\lambda^m m^u\asymp_\lambda p`$. For integers $`0\le k\lt m`$ the native volume bound gives $`\Pr_b\{L_b\le m-k\}\ll_\lambda\lambda^{-k}`$. At $`k=m`$ use $`S_0(x)=\{0\}`$ and $`\lambda^m\ll_\lambda p`$. For $`k>m`$ the event is empty. Above $`m`$ the finite corrections and translation estimate give $`\Pr_b\{L_b>m+jd\}\le(1-1/K)^j`$ for an integer $`K`$ depending only on $`\lambda`$. This proves (1), including the moment bounds by tail summation. [Native volume and finite corrections](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md) · [Translation estimate](the-first-complete-binary-window-at-the-reductions-of-a-small-salem-number.md#amplifying-a-fixed-set-of-corrections).

## An angular integral of the transmission to a single target

For the walk with independent fair bits and $`b\ne0`$, let $`F_b(z)=\sum_{j\ge1}f_{b,j}z^j`$, where $`f_{b,j}`$ is the probability of first hitting $`b`$ at time $`j`$ from zero. This transfer function sums the paths avoiding $`b`$ until their last step. Set $`F_0(z)=1`$. The series is holomorphic on the open unit disk, its first nonzero coefficient occurs at $`L_b`$, and that coefficient is at least $`2^{-L_b}`$. Define

```math
 J_b(r)=\frac{1}{2\pi}\int_{-\pi}^{\pi}\ln|F_b(r e^{i\theta})|\,d\theta,
 \qquad 0\lt r\lt1 .
```

Zeros on the integration circle have integrable logarithms. The analytic function $`F_b(z)/z^{L_b}`$ has modulus at most one since its coefficients are nonnegative and sum to at most one. Its value at zero is at least $`2^{-L_b}`$. The subharmonic mean inequality at zero gives

```math
 L_b\ln r-L_b\ln2\ \le\ J_b(r)\ \le\ L_b\ln r.                         \tag{2}
```

Taking $`r=1/p`$ and averaging over targets yields

```math
 -\frac{1}{p\ln p}\sum_{b\in\mathbb F_p}J_b(1/p)
       =\frac{\ln p-(d-2)\ln\ln p}{\ln\lambda}+O_\lambda(1).            \tag{3}
```

Indeed the difference between the left side and the mean earliest arrival is between zero and $`(\ln2/\ln p)\mathbb E_b L_b=O_\lambda(1)`$. Formula (3) uses first-arrival channels at strong attenuation.

The fraction of targets yet to receive any signal also gives an Abel limit approaching unit attenuation. For $`0\lt r\lt1`$,
```math
 \sum_{n\ge0}r^n\left(1-\frac{|S_n(x)|}{p}\right)
     =\mathbb E_b\frac{1-r^{L_b}}{1-r}
```
by summing over the integers $`0\le n\lt L_b`$. At $`r=e^{-s/\ln p}`$ with fixed $`s>0`$, this equals $`(1-r^{M_p})/(1-r)+O_{\lambda,s}(1)`$ as $`p\to\infty`$. Indeed the derivative in $`y\ge0`$ of $`(1-r^y)/(1-r)`$ has magnitude at most $`|\ln r|/(1-r)`$, and (1) gives $`\mathbb E_b|L_b-M_p|=O_\lambda(1)`$. Division by $`\ln p`$ gives the limit $`(1-e^{-s/H})/s`$.

At $`s=1`$ the complementary observable gives
```math
 \lim_{p,x}\frac1{\ln p}\sum_{n\ge0}e^{-n/\ln p}\frac{|S_n(x)|}{p}
                   =e^{-1/\ln\lambda}.                                 \tag{4}
```
Indeed the sum with $`|S_n(x)|/p`$ replaced by one tends to one after the same normalization. Every individual term in (4), including its normalization, is at most $`1/\ln p`$. The Salem gap is equivalent to a uniform positive lower bound on these limiting sums over fixed Salem numbers below $`\sqrt2`$.

Equivalently, it suffices to give an absolute upper bound for $`\liminf_{p,x}\mathbb E_b L_b/\ln p`$ over the fixed Salem numbers below $`\sqrt2`$. For each such number the limit equals $`1/\ln\lambda`$ by (1). Infinitely many primes admit a root of each minimal polynomial by Schur's theorem on the prime divisors of polynomial values. Salem numbers at least $`\sqrt2`$ are already bounded away from one. The absolute bound as the degree varies, and the general Lehmer conjecture, remain open.
