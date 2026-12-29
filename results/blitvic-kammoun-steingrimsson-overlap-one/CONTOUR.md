# A positive approximation to the packing moments

We prove estimate (2) of [the tail theorem](TAIL.md), retaining its notation. Thus $a,b\ge1$, $c\ge3$, $p=a+b$, $d=p+c$ and $M_n=N^1_\pi(n+1)$. Let

```math
 f(t)=t^a/a!,\quad g(t)=(1-t)^b/b!,\quad
 v(t)=(f(t)g(t))^{1/c},\quad
 L=\int_0^1 v(t)\,dt,\quad \ell=d+2.
```

The generating function used below is

```math
 F(z)=\sum_{n\ge0}\frac{M_n z^n}{\Gamma(dn+\ell)}.
```

## 1. The angular bound from the differential equation

For $0\le u\le t\le1$ let $K_z(t,u)$ solve the equation in $t$

```math
 Y^{(c)}=z f(t)g(t)Y,\qquad
 Y^{(j)}(u)=\mathbf{1}_{j=c-1}\quad (0\le j\lt c).
```

Integrating $c$ times gives the Volterra equation with free kernel $K_0(t,u)=(t-u)^{c-1}/(c-1)!$ and integral kernel $z K_0(t,r) f(r)g(r)$. Iteration converges locally uniformly in $z$ by the simplex volume bound. In particular the solution is entire with nonnegative Taylor coefficients. The [ordered integral for the counts](README.md) gives exactly

```math
 F(z)=\int_{0\le u\le t\le 1} f(u)K_z(t,u)g(t)\,du\,dt. \tag{C1}
```

Indeed the two outside anchors give $f(u),g(t)$, and $n$ interior anchors each give $fg$, with $n+1$ gap factors. The number of elements of the poset is $dn+d+1$.

Put $R(q)=(cq/L)^c$ and $\lambda=cq/L$. Uniformly for $q\ge1$ and $|\theta|\le\pi$,

```math
 |F(R(q)e^{i\theta})|\ll (1+q)^C\exp(cq\cos(\theta/c)). \tag{C2}
```

Here and below an exponent $C$ on a polynomial factor may increase. To see this, write $\zeta=\lambda e^{i\theta/c}$ and $V=v+1/\lambda$. Use the vector $Z$ with coordinates $Z_j=Y^{(j)}/(\zeta V)^j$, $0\le j\lt c$. Its equation is

```math
 Z'=\big(\zeta V P+E\big)Z ,
```

where $P$ is the cyclic shift sending $(Z_0,\dots,Z_{c-1})$ to $(Z_1,\dots,Z_{c-1},Z_0)$. The diagonal of $E$ is $-jV'/V$. The remaining error, in the last row and first column, is $\zeta V((v/V)^c-1)$, of magnitude at most $c$. The function $v$ is absolutely continuous and unimodal, hence the integral of $|V'|/V$ is $O(\log(2+q))$. The largest real part of an eigenvalue of the normal matrix $\zeta P$ is $\lambda\cos(\theta/c)$. Differentiating the squared Euclidean norm and integrating gives

```math
 |K_z(t,u)|\ll(1+q)^C
 \exp\left(\lambda\cos(\theta/c)\int_u^t v(r)\,dr\right). \tag{C3}
```

We used $\lambda(V-v)=1$ and the endpoint conversion of the initial data costs at most a polynomial factor. This proves (C2).

We need an estimate without a polynomial loss for the central angle. Fix $0<u_0<t_0<1$ and set $L_0=\int_{u_0}^{t_0}v$. For the part of (C1) with $u\le u_0$ and $t\ge t_0$, the absolute value is at most

```math
 C_0 e^{-\lambda L_0(1-\cos(\theta/c))}F(R(q)) \tag{C4}
```

for large $q$. In fact consider the transfer matrix on $[u_0,t_0]$ in the real-scaled coordinates $Y^{(j)}/(\lambda v)^j$. The coordinates with $\zeta$ in place of $\lambda$ differ just by phases. On this compact interval take $V=v$ in the preceding argument. The error is a bounded real diagonal and the complex transfer entries have magnitudes at most $C_0 e^{\lambda L_0\cos(\theta/c)}$. For real positive $z=R(q)$ the transfer matrix is entrywise at least $e^{-C_1(t_0-u_0)}e^{\lambda L_0 P}$, by comparison with the system whose diagonal is the constant $-C_1$ below all the actual diagonal entries. For instance add $C_1$ times the identity to both systems and compare their nonnegative iterated integrals. Each entry of $e^{\lambda L_0P}$ is asymptotic to $e^{\lambda L_0}/c$ by diagonalizing the cyclic shift. This proves the required entrywise ratio on the middle interval. The transfers to and from the interval, in ordinary derivative coordinates, have Taylor coefficients in $z$ that are nonnegative by iteration of their first-order systems. Thus their absolute values are bounded by the corresponding real transfers. The real diagonal changes of scale are positive, proving (C4). For the excluded part of (C1), (C3) loses at least a fixed positive length in the exponent at $\theta=0$. Its absolute value for every angle is $O((1+q)^C e^{(c-\kappa)q})$ for some $\kappa>0$, using nonnegative coefficients.

## 2. The central limit on the circle

Let $\gamma=(c-1)(a/(a+c)+b/(b+c))/2$. By [He, Theorem 2, (7)](https://worldresearchstate.com/research/papers/WRS-P002432/v/1/paper.pdf#page=4), with $j=n+1$ and $L=\mathrm B(1+a/c,1+b/c)/(a!b!)^{1/c}$,

```math
 [z^{j-1}]F(z)\ \sim\ C_2 (cj)^{-\gamma}\frac{L^{cj}}{(cj+1)!}
 \qquad(C_2>0).
```

Consequently, for some $C_3>0$, with $s=-c-1-\gamma$,

```math
 F(R(q))\sim C_3 q^s e^{cq},\qquad
 \frac{F(R(q)e^{i t/\sqrt q})}{F(R(q))}e^{-i t\sqrt q}
 \ \longrightarrow\ e^{-t^2/(2c)} \tag{C5}
```

for each real $t$. To verify the implication, weight the terms at radius $R(q)$ by their value and normalize. Up to a fixed factor and $R(q)^{-1}e^{cq}$, the unnormalized weights for $j\ge1$ are the Poisson probabilities at $cj$ with parameter $cq$, multiplied by $(cj)^{-\gamma}/(cj+1)$ and a factor tending to one as $j\to\infty$. Outside $|cj-cq|\le q^{2/3}$ the Poisson tail is exponentially small in $q^{1/3}$, and on that window the multiplier is uniformly asymptotic to $(cq)^{-1-\gamma}$. The Poisson law puts mass tending to $1/c$ on the multiples of $c$ and its centered normal limit is unchanged by this conditioning. Both facts follow by inserting the finite roots-of-unity filter in the characteristic function. At frequencies of order $q^{-1/2}$ the nontrivial rotations contribute exponentially little. The shift from $j$ to $j-1$ is negligible on the square-root scale. This yields both assertions.

## 3. Exact integral and a positive diagonal

For real $q,x>0$ use

```math
 T=d x^{p/d}q^{c/d},\qquad
 H_q(x)=\frac{p}{2\pi d}\int_{-\pi}^\pi
 F(R(q)e^{i\theta}) (T e^{i\theta/d})^\ell
 e^{-T e^{i\theta/d}}\,d\theta .
```

This is real by symmetry. For every **fixed** $q>0$ and integer $n\ge0$ one has

```math
 \int_0^\infty x^{pn} H_q(x)\frac{dx}{x}= A_n . \tag{C6}
```

Indeed $dx/x=(d/p)dT/T$, and $x^{pn}=T^{dn}d^{-dn}q^{-cn}$. The gamma integral gives $\Gamma(dn+\ell)e^{-in\theta}$ after accounting for the phase in the prefactor. Fourier extraction gives $M_n R(q)^n d^{-dn}q^{-cn}=A_n$. Absolute integrability follows from $\cos(\pi/d)>0$.

At $q=x$ the phase is stationary at zero. We claim

```math
 H_x(x)\sim C_4 x^{\ell+s-1/2}e^{-px},\qquad C_4>0 . \tag{C7}
```

Divide the integrand by $F(R(x))(dx)^\ell e^{-dx}$, where $dx$ in this expression denotes the product $d\cdot x$. At $\theta=t/\sqrt x$, (C5) and the exponential Taylor expansion give the limit $\exp(-(1/c-1/d)t^2/2)$, since the linear phases cancel.

For domination, choose $[u_0,t_0]$ so large that $L_0/L>c/d$. Near zero the exponent

```math
 -c(L_0/L)(1-\cos(\theta/c))+d(1-\cos(\theta/d))
```

is at most $-\kappa_1\theta^2$ for some $\kappa_1>0$. Bound the middle transfer contribution using (C4). For the excluded part shrink the angle interval to ensure $d(1-\cos(\theta/d))\lt\kappa/2$, and use the exponential loss after (C4). Away from this interval use (C2) and (C5). There is a uniform exponential loss because for $0\lt|\theta|\le\pi$,

```math
 c(1-\cos(\theta/c))>d(1-\cos(\theta/d)).
```

For fixed $\theta$ the function $m(1-\cos(\theta/m))$ decreases strictly for $m\ge3$, by $\cos u+u\sin u>1$ for $0\lt u\le\pi/3$. These estimates justify integration of the Gaussian limit and prove (C7).

## 4. Paying for the moving radius

Formula (C6) is not an identity with $q=x$. To estimate the cost of moving the radius, put

```math
 u_m=\cos(\pi/m),\qquad
 \tau=(u_d/u_c)^{d/p}>1,\qquad
 \sigma=u_c\tau=(u_d^d/u_c^c)^{1/p}=\exp(\alpha/p)>1 .
```

At fixed $x$, $q$ times the derivative of the integrand in $q$ is $c/i$ times its derivative in $\theta$. The two endpoints consequently give

```math
 \partial_q H_q(x)=
 \frac{cp}{\pi d q} F(-R(q)) T^\ell
 e^{-T u_d}\sin(\ell\pi/d-T\sin(\pi/d)).
```

By (C2) and boundedness on compact sets, this has absolute value at most

```math
 C(1+x+q)^{C'} \exp(\Psi_x(q)),
 \qquad
 \Psi_x(q)=c u_c q -d u_d x^{p/d}q^{c/d}. \tag{C8}
```

There is no singularity at zero in this bound since $\ell c/d>1$. The function $\Psi_x$ is convex in $q>0$ and minimized at $q=\tau x$. On $[x,\tau x]$ its largest value is $(cu_c-du_d)x$, strictly below $-px$ by the cosine inequality in Section 3. Thus $H_{\tau x}(x)$ has the same positive asymptotic as (C7). Choose $h(x)=H_{\tau x}(x)$ for all sufficiently large $x$, take $h(x)=x$ near zero and interpolate continuously and positively in between. The alteration on the bounded interval costs $O(C_5^n)$ in the moment of order $pn$ because $H_{\tau x}(x)=O(x^\ell)$ as $x\downarrow0$.

Take $q_n=n/u_c$ in (C6) for $n\ge1$. On the interval joining $q_n$ to $\tau x$, (C8) is bounded using $\Psi_x(q_n)$, irrespective of the order of the two endpoints. Integration in $q$ costs only another polynomial factor. Consequently

```math
 \begin{aligned}
 |e_n| &\ll C_5^n+
 \int_0^\infty x^{pn}(1+x+n)^{C_6}
 \exp\left(cn-d u_d (n/u_c)^{c/d}x^{p/d}\right)\frac{dx}{x}.
 \end{aligned}
```

Without the polynomial factor the integral is exactly

```math
 \frac d p e^{cn}
 \frac{\Gamma(dn)}{(d u_d)^{dn}(n/u_c)^{cn}}
 = n^{O(1)} n^{pn}e^{-pn}(u_c^c/u_d^d)^n .
```

An extra fixed nonnegative integral power $x^j$ costs $O(n^j)$ by the same substitution and the gamma ratio $\Gamma(dn+dj/p)/\Gamma(dn)=O(n^{dj/p})$. Increase $C_6$ to an integer and expand. Since $u_c^c/u_d^d=e^{-\alpha}$, this proves [estimate (2)](TAIL.md). The radius $q_n$ and the radius $\tau x$ serve different purposes. The former gives an exact moment, while the latter permits one density to work for every $n$ up to the controlled error.
