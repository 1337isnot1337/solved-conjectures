# A uniform positive approximation for the fixed boundaries

We prove (9) of [the range theorem](FROM-ZERO.md) using (K1)–(K4) of [the kernel estimates](KERNEL.md). All estimates are uniform in regime (6) of the theorem. In particular $p/c\to\infty$ and $d=p+c$. The integral below is a rescaled version of the one in [the fixed-pattern argument](CONTOUR.md), with the outside anchors held fixed.

For real $q,x>0$ put $T=d x^{p/d}q^{c/d}$ and

```math
 H_q(x)=\frac{p}{2\pi d}\int_{-\pi}^\pi
 G(R(q)e^{i\theta}) ((T/d)e^{i\theta/d})^\ell
 \exp(-T e^{i\theta/d})\,d\theta.
```

This is real by symmetry. For every fixed $q>0$ it gives exactly

```math
 \int_0^\infty x^{pn}H_q(x)\frac{dx}{x}=m_n . \tag{U1}
```

Indeed $dx/x=(d/p)dT/T$, $x^{pn}=(T/d)^{dn}q^{-cn}$. The absolutely convergent gamma integral gives $\Gamma(dn+\ell)e^{-in\theta}$ after including the phase in the prefactor, and Fourier extraction gives (5).

## 1. A positive value near the saddle

For $x\ge N$ choose $`q_*`$ satisfying

```math
 |q_*-x|=O(\sqrt{x\log W(x)}),\qquad
 \mu(q_*)=T/d-\ell/d, \tag{U2}
```

where $T$ on the right is taken at $`q_*`$. Here $\mu$ is the mean from (K4). Such a choice exists. On the interval of radius $C\sqrt{x\log W(x)}$ around $x$ the derivative in $q$ of $T/d=x(q/x)^{c/d}$ is $O(c/d)=o(1)$. By (K4) the continuous difference of the two sides changes sign between the endpoints for a sufficiently large absolute $C$. No measurable selection is needed.

At this radius, put $`V=V(q_*)\asymp x/c`$. Then

```math
 H_{q_*}(x)=
 \frac{p}{d\sqrt{2\pi V}}\,
 G(R(q_*))(T/d)^\ell e^{-T}(1+o(1)). \tag{U3}
```

To check this, divide the integrand by its value at zero, and take $\theta=t/\sqrt V$. The two linear phases cancel by (U2). The remaining exponential from the gamma factor has logarithm $O(T\theta^2/d^2)=O(t^2 c/d)$, which tends to zero for fixed $t$. The characteristic function tends after centering to $e^{-t^2/2}$ by (K1). On $|\theta|\le\pi$ the ratio has modulus at most

```math
 \exp(-V(1-\cos\theta)+T(1-\cos(\theta/d)))\le e^{-t^2/10}
```

for large parameters, using $1-\cos\theta\ge2\theta^2/\pi^2$ and $T/d^2=o(V)$. Dominated convergence along any sequence in (6) proves (U3) uniformly.

Writing $`r=q_*/x`$, the logarithmic change from $x^\ell e^{-px}$ in (U3) is

```math
 x(cr-dr^{c/d}+p)+(\ell c/d)\log r+O(c\log W(x)).
```

The function in parentheses multiplying $x$ vanishes with its derivative at 1, and its second derivative near 1 is $O(c)$. Thus this expression is $O(c\log W(x))$.

## 2. Choosing one density

Put $u_j=\cos(\pi/j)$ for $j>2$ and

```math
 \tau=(u_d/u_c)^{d/p},\qquad
 \Psi_x(q)=c u_c q-d u_d x^{p/d}q^{c/d}.
```

Here $1\lt\tau=1+O(1/c^2)$ and $\Psi_x$ is convex and minimized at $q=\tau x$. The derivative of the integrand with respect to $\log q$ is $c/i$ times its derivative in $\theta$. The two boundary values give

```math
 \partial_q H_q(x)=\frac{cp}{\pi d q}G(-R(q))
 (T/d)^\ell e^{-T u_d}
 \sin(\ell\pi/d-T\sin(\pi/d)). \tag{U4}
```

For $x\ge N$ and $q$ between $`q_*`$ and $\tau x$ we have

```math
 \begin{aligned}
 \Psi_x(q)&\le\Psi_x(q_*)
 \\ &=-px+O(c\log W(x))-c(1-u_c)q_*+(1-u_d)T_*
 \\ &\le -px-\kappa_0 x/c
 \end{aligned} \tag{U5}
```

for an absolute $\kappa_0>0$. In the second line $`T_*`$ uses $`q_*`$, and we used the same second derivative bound as above. For the last line $c(1-u_c)\ge 2/c$, $`(1-u_d)T_*=O(x/d)`$, and (7) absorbs the logarithmic term. By (K2), (U4) and (U5) the cost of the change in radius is at most

```math
 x^\ell W(x)^{O(c)}e^{-px-\kappa_0 x/c},
```

since $q/x$ is between absolute positive constants, and the integral of $dq/q$ is bounded. This is negligible relative to (U3) by (7). Set

```math
 h(x)=
 \begin{cases}
 H_{\tau x}(x)&x\ge N,
 \\ x^{p+2} e^{-p x}&0\lt x\lt N .
 \end{cases}
```

This is positive and satisfies (9)'s first estimate, since $\ell=p+2+c$.

## 3. Relative moment errors

Fix $n\ge2N$. Compare $H_{\tau x}(x)$ with the exact fixed radius $q_n=n/u_c$ of (U1). On the segment from $\tau x$ to $q_n$ one has $\Psi_x(q)\le\Psi_x(q_n)$ and $q\le C(n+x)$, so (U4) and (K2) bound the difference by

```math
 [p(n+x+2)]^{O(c)} x^{p\ell/d}
 \exp(c n-d u_d (n/u_c)^{c/d}x^{p/d}). \tag{U6}
```

Here $(T/d)^\ell=x^{p\ell/d}q^{c\ell/d}$, and integrating $q^{c\ell/d}dq/q$ up to $C(n+x)$ costs at most a power $O(c)$ of $n+x+2$. There is no singularity from a small lower endpoint.

To integrate (U6) against $x^{pn}dx/x$, consider first the term without the polynomial allowance. Its integral is

```math
 I_n=\frac d p e^{cn}
 \frac{\Gamma(dn+\ell)}{d^{dn+\ell}}\,
 u_d^{-dn-\ell}(n/u_c)^{-cn-c\ell/d}.
```

Multiplying by $x^j$ for any integer $0\le j\le C c$ adds the factor

```math
 \frac{\Gamma(dn+\ell+dj/p)}{\Gamma(dn+\ell)}
 (d u_d)^{-dj/p}(n/u_c)^{-cj/p}
 \le [p(n+2)]^{O(c)}.
```

This uses Stirling's inequalities, since $dj/p=O(c)$ and $dn+\ell\ge d$. Rounding the allowance up to an integer power and expanding therefore costs only $[p(n+2)]^{O(c)}$. By (5), (8) and (K3),

```math
 \frac{I_n}{B_n}
 =[p(n+2)]^{O(c)}\left(\frac{u_c^c}{u_d^d}\right)^n .
```

Explicitly, the quotient from (5) is

```math
 \frac{I_n}{m_n}=
 \frac{d}{p}\,\frac{e^{cn} n^{-cn}}{c^{cn} G_n}
 \, u_d^{-\ell}(n/u_c)^{-c\ell/d}
 \left(\frac{u_c^c}{u_d^d}\right)^n .
```

The factorial estimate (K3) and Stirling's formula give the claimed comparison. Since $c\log u_c\le-2/c$ and $-d\log u_d=O(1/d)$, the angular power is at most $e^{-n/c}$ for large parameters.

Finally the change in density below $N$ costs at most $B_n[p(n+2)]^{O(c)} e^{-\kappa_1 p n}$ for an absolute $\kappa_1>0$. In fact (K2) at angle zero and the integral defining $H$ give, for $0\lt x\lt N$,

```math
 |H_{\tau x}(x)|+h(x)
 \le W(N)^{O(c)} x^{p+2} e^{-p x+O(cN)}.
```

We used $(T/d)^\ell=\tau^{c\ell/d}x^\ell$, $T\ge dx$ and $\tau=O(1)$. The mass of $x^{pn+p+2} e^{-px}dx/x$ below $N$ divided by $B_n$ is at most $e^{pN}2^{-p(n+1)-2}$ by multiplying the integrand by $e^{p(N-x)}$. The exponent saving absorbs $O(cN)$ since $n\ge2N$ and $p/c\to\infty$. Combining the bounds proves (9).
