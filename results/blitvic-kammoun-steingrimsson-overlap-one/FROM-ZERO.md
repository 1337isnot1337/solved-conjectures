# Stieltjes positivity from the first occurrence for sufficiently long patterns

This is a range theorem for [Blitvić, Kammoun and Steingrímsson, Part II, Conjecture 10.6](https://arxiv.org/pdf/2611.12829v1#page=44). The gap is between **values** of the first and last letters. All counts are for prescribed occurrences, allowing additional occurrences.

**Theorem.** There is an absolute constant $C$ with the following property. Let $\pi$ be a pattern of length $K$, put $c=|\pi_1-\pi_K|\ge3$ and $p=K-1-c$. If

```math
 p\ge C c^3\log^2(2c), \tag{1}
```

then the original sequence $M_n=N^1_\pi(n+1)$, **starting at $n=0$**, is a Stieltjes moment sequence. In fact the two quadratic forms

```math
 \sum_{i,j\ge0} b_i b_j M_{i+j+s},\qquad s=0,1, \tag{2}
```

are strictly positive on all nonzero finitely supported real vectors.

In particular, for **each fixed gap**, all sufficiently long patterns have the asserted moment property, uniformly in both ranks. The adjacent and gap-two cases are already known. We make no effective numerical cutoff claim. The argument leaves open the joint range of shorter lengths and larger gaps with both ranks internal. [Related partial bounds](TAIL.md) apply there. This theorem does not require the asymptotic of He used for those bounds.

## Reduction to a uniform integral estimate

By complementing letters suppose $\pi_1\lt\pi_K$. Set $a=\pi_1-1$, $b=K-\pi_K$, $d=p+c$, $\ell=d+2$, $f(t)=t^a/a!$, $g(t)=(1-t)^b/b!$ and

```math
 J(y,x)=\frac{(y-x)_+^{c-1}}{(c-1)!}.
```

In the [ordered integral](README.md) for $n+1$ occurrences, fix the outside anchors $u<t$. The remaining $n$ anchors carry weight $f g$. Put

```math
 L_{u,t}=\int_u^t (f g)^{1/c},\qquad
 v(x)=\frac{t-u}{L_{u,t}}\,(f g)^{1/c}(u+(t-u)x).
```

Thus $\int_0^1v=1$ and $v$ is unimodal and absolutely continuous. Moreover $\max v\le1+p/c$. Indeed at a maximum point $x_0$, the value at $(1-r)x_0+ry$, for $y\in[0,1]$, is at least $(1-r)^{p/c}v(x_0)$ by the two affine factors in $f g$. Integrate on the two segments from the maximum to the endpoints.

With $x_0=0,x_{n+1}=1$ now denoting the fixed boundaries, define

```math
 G_n=\frac{1}{J(1,0)}
 \int_{0\lt x_1\lt\cdots\lt x_n\lt1}
 \prod_{k=0}^n J(x_{k+1},x_k)
 \prod_{k=1}^n v(x_k)^c\,dx_1\cdots dx_n,
 \qquad G_0=1. \tag{3}
```

These numbers depend on $u,t$. The affine change on the $n$ interior variables, including the scaling of the gaps, gives

```math
 M_n=\int_{0\lt u\lt t\lt1} f(u)g(t) J(t,u)
 L_{u,t}^{cn}\,\Gamma(dn+\ell) G_n\,du\,dt. \tag{4}
```

One more normalization is convenient. Write

```math
 m_n=d^{-dn-\ell} c^{cn}\,\Gamma(dn+\ell)G_n,
 \qquad B_n=\frac{\Gamma(p(n+1)+2)}{p^{p(n+1)+2}}.
 \tag{5}
```

We will prove strict positivity in (2) for $m_n$. It passes through (4) since each integrand uses a positive common factor and a positive geometric scaling in $n$, and the coefficients of the polynomial are arbitrary. By the Stieltjes criterion for sequences (positive semidefiniteness of both Hankel forms), this proves the theorem. The total mass is $M_0=1$.

## Estimates used

All constants below are absolute, including those implicit in $O(\cdot)$, and may change between appearances. We argue in the regime

```math
 \frac{p}{c^3\log^2(2c)}\to\infty,\qquad
 N=\lceil\sqrt{pc}\rceil .
 \tag{6}
```

Uniform eventual positivity in this regime suffices for (1), since otherwise there would be a sequence of failures with the ratio tending to infinity. We use repeatedly that

```math
 c\log(p(N+2))=o(N/c),\qquad N/c\sim p/N.
 \tag{7}
```

Indeed, writing $p=R c^3\log^2(2c)$, the relevant quotient is $O((1+\log R)/\sqrt R)$ as $R\to\infty$. The estimate $c\log(p(x+2))=o(x/c)$ is uniform for $x\ge N$.

Here are the ingredients.

1. The [fixed-boundary kernel estimate](KERNEL.md) gives

```math
 m_n=B_n [p(n+2)]^{O(c)}\quad(n\ge0). \tag{8}
```

Throughout, such an equality bounds the ratio both above and below, with exponents of either sign.

2. The [contour estimate](UNIFORM.md) gives a positive measurable function $h$ on $x>0$ and an absolute $\kappa>0$ such that

```math
 \begin{aligned}
 h(x)&=x^{p+2}e^{-px}[p(x+2)]^{O(c)},
 \\ e_n&=m_n-\int_0^\infty x^{pn} h(x)\frac{dx}{x},
 & |e_n|&\le B_n[p(n+2)]^{O(c)}e^{-\kappa n/c}\qquad(n\ge2N).
 \end{aligned} \tag{9}
```

3. The [coefficient bound](COEFFICIENTS.md) gives, for $s=0,1$ and any polynomial $P(t)=\sum b_i t^i$,

```math
 \int_0^\infty P(x^p)^2 x^{ps} h(x)\frac{dx}{x}
 \ \ge\ \sum_i w_i B_{2i+s} b_i^2,
 \qquad
 w_i=[p(i+2)]^{-C_0 c} e^{-C_0(i+1)/p}.
 \tag{10}
```

Take the absolute constant $C_0$ sufficiently large that also $m_{2i+s}\ge w_i B_{2i+s}$ for every $i$, by (8).

## Joining the early and late indices

In (2) with $m$ in place of $M$, use the true diagonal terms at $i\lt N$, and on the block $i,j\ge N$ first use the integral in (9). By (10) applied to the high-degree part of the polynomial, this gives at least $\sum_i z_i^2$ with $z_i=b_i\sqrt{w_i B_{2i+s}}$.

For $0\le i\le j$ we have

```math
 \frac{B_{i+j+s}}{\sqrt{B_{2i+s}B_{2j+s}}}
 \le\exp\left(-\frac{p(j-i)^2}{10(j+1)}\right).
 \tag{11}
```

Indeed the second derivative in $r$ of $\log B_r$ is $p^2\sum_{k\ge0}(p(r+1)+2+k)^{-2}\ge p^2/(p(r+1)+2)$ by the series for the trigamma function. On $[2i+s,2j+s]$ this is at least $p/(5(j+1))$. Subtract the corresponding quadratic before applying midpoint convexity.

For the discarded off-diagonal terms $i\lt N$, $j>i$, (8) and (11) bound the coefficient of $z_i z_j$ per ordered pair in absolute value by

```math
 [p(j+2)]^{C_1 c}
 \exp\left(C_1(j+1)/p-\frac{p(j-i)^2}{10(j+1)}\right). \tag{12}
```

For $j\le 2N$ the sum of these bounds is $o(1)$ by (7), even after counting all $O(N^2)$ pairs. For $j>2N$ the negative term in the exponent is at most $-p j/80$, so again the bounds sum to $o(1)$. Finally on $N\le i\le j$ the cost of restoring $e_{i+j+s}$ in (9), in the same units, is at most

```math
 [p(j+2)]^{C_2 c}\exp(C_2(j+1)/p-\kappa j/c).
```

Here we used (11) only to bound the ratio by one. The sum of these bounds is $o(1)$ by (7), since there are at most $j+1$ choices of $i$ and the remaining exponential is at most $e^{-\kappa j/(2c)}$ for large parameters. Symmetry and $2|z_i z_j|\le z_i^2+z_j^2$ show that the full form is at least $(1-o(1))\sum z_i^2$, uniformly in its degree. This proves (2) and the theorem.
