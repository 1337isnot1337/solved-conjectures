# Waiting times, energies and limit predicates

Throughout, let $d$ be any natural number, including zero. Write $E_d$ for `Space d`, the real Euclidean space with coordinates indexed by $`\mathop{\mathrm{Fin}} d`$. Keep `Steps d`, `Site d` and `position` as given, and write $`P_\omega(j)=\mathop{\mathrm{position}}(\omega,j)`$. All time indices are natural numbers starting at zero. Natural numbers in real formulas are cast to reals.

Integrals without a specified measure use volume on the indicated space. The formulas use total operations. In particular, real division by zero gives zero, the real conversion $`\mathop{\mathrm{toReal}}`$ of an infinite measure value gives zero, and an integral of a nonintegrable function has value zero. No probability assumption is imposed on a measure $\mu$ in these definitions.

## Energy and coordinates

A real number $e$ belongs to `ballEnergies d` if and only if there exists a function $f:E_d\to\mathbb R$ of class $C^1$ on all of $E_d$ whose topological support is contained in the **open** ball $B(0,1)$ and for which
```math
\int_{E_d}f(x)^2\,dx=1,
\qquad
e=\frac{\int_{E_d}\|Df(x)\|^2\,dx}{2d}.
```
The norm is the operator norm of the real Fréchet derivative.

For every $z$ of type `Site d`, `asVector z` is the vector in $E_d$ whose coordinate at each $`i\in\mathop{\mathrm{Fin}} d`$ is $z(i)$ cast to a real, using `WithLp.toLp 2`.

## Containment and waiting times

For every measure $\mu$ on `Steps d` and every $s\in\mathbb N$, `containment μ s` is
```math
\mathop{\mathrm{toReal}}\left((\mu\otimes\mu)
\left\{(v,w):\ \forall i\in\mathbb N,\ i\le s\ \Longrightarrow \exists j\in\mathbb N,\ P_w(i)=P_v(j)\right\}\right).
```
The bound $s$ applies to the second component's index $i$. The first component's index $j$ may depend on $i$ and has no upper bound.

Fix any $\omega$ of type `Steps d`. Each natural-number infimum below is the least member when the set is nonempty and zero when it is empty.

For all $a,j\in\mathbb N$, `waitAt ω a j` is
```math
  W_a(j)=\inf\{k\in\mathbb N: k>0,\ P_\omega(j+k)\notin
  \{P_\omega(i):i\in\mathbb N,\ a\le i\le j\}\}.
```
Both endpoints are included. The set of earlier positions is empty if $a>j$.

For every $a\in\mathbb N$, `discovery ω a` is the sequence $D_a$ given by $D_a(0)=a$ and, for every $k\in\mathbb N$,
```math
  D_a(k+1)=D_a(k)+W_a(D_a(k)).
```

For all $a,n\in\mathbb N$, `gapMax ω a n` is the maximum of $`W_a(D_a(k))`$ over $0\le k<n$, with value zero for $n=0$.

For every $s\in\mathbb N$, `lifetime ω s` is
```math
  s+\inf\{j\in\mathbb N:s\lt W_0(j)\}.
```
The inequality is strict. If there is no such $j$, the value is $s$.

## Limits of absolute moments

For any measure $\mu$ on `Steps d`, any sequence $X_n:\text{Steps }d\to\mathbb R$ indexed by $n\in\mathbb N$, and any $m:\mathbb R\to\mathbb R$, `MomentLimits μ X m` means that both requirements hold.

**1.** For every $n>0$, $X_n$ is measurable.

**2.** For every real $p>0$, the function $\omega\mapsto |X_n(\omega)|^p$ is $\mu$-integrable for every $n>0$, and
```math
   \lim_{n\to\infty}\int |X_n(\omega)|^p\,d\mu(\omega)=m(p).
```

The pointwise requirements on the index exclude zero. All sequence limits here and below are along the natural numbers tending to infinity.

## Gumbel limits

Take any measure $\mu$ on `Steps d`, sequence $Z_n:\text{Steps }d\to\mathbb R$, functions $k:\mathbb N\to\mathbb N$ and $u,B:\mathbb N\to\mathbb R$, and real $\alpha$. For each $n\in\mathbb N$ put
```math
X_n(\omega)=\frac{Z_n(\omega)-k(n)}{u(k(n))},\qquad
m_n=\int Z_n(\omega)\,d\mu(\omega),\qquad
\sigma_n=\sqrt{\int (Z_n(\omega)-m_n)^2\,d\mu(\omega)}.
```
The predicate `GumbelLimits μ Z k u B α` requires all five conditions.

**1.** For every real $x$, $`\mathop{\mathrm{toReal}}(\mu\{\omega:X_n(\omega)\le x\})\to\exp(-\exp(-x))`$.

**2.** The sequence $X$ satisfies `MomentLimits` under $\mu$ with target function
```math
   p\longmapsto\int_{\mathbb R}|x|^p\exp(-x-\exp(-x))\,dx.
```

**3.** $k(n)/B(n)\to 1$.

**4.** $(m_n-k(n))/u(k(n))\to\gamma$, the Euler–Mascheroni constant.

**5.** $\displaystyle\frac{\sigma_n}{B(n)/(\alpha\log n)}\to\frac{\pi}{\sqrt{6}}$.

## Exponential limits

For any measure $\mu$ on `Steps d` and sequence $X_s:\text{Steps }d\to\mathbb R$ indexed by $s\in\mathbb N$, `ExponentialLimits μ X` requires both conditions.

**1.** For every real $x$, as $s\to\infty$,
```math
   \mathop{\mathrm{toReal}}(\mu\{\omega:X_s(\omega)\le x\})
   \to 1-\exp(-\max\{x,0\}).
```

**2.** The sequence $X$ satisfies `MomentLimits` under $\mu$ with target function $p\mapsto\Gamma(p+1)$.

## Mixed mean

For every function $f:\mathbb R\times E_d\to\mathbb R$, `mixedMean d f` is the iterated integral
```math
\int_{(0,\infty)} e^{-t}
\left(\int_{E_d}
f\left(t,\sqrt{t/d}\,z\right)
\frac{\exp(-\|z\|^2/2)}{(\sqrt{2\pi})^d}\,dz\right)dt.
```
The inner integral is over $z$ and the outer integral is over strictly positive $t$. This is the formula for averaging $`f(T,\sqrt{T/d}\,Z)`$ with independent unit exponential $T$ and standard Gaussian $Z$ in $E_d$. The definition itself imposes no regularity or integrability hypothesis on $f$.
