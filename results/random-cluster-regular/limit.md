# The random-cluster limit and the two starred formulas

For a graph $G=(V,E)$ write $n=|V|$, $m=|E|$, and let $k(A)$ count components of $(V,A)$ including isolates. We use

```math
 Z_G(q,w)=\sum_{A\subseteq E}q^{k(A)}w^{|A|}.
```

Fix $d\ge2$ and take any essentially large-girth sequence of simple $d$-regular graphs. This means $n\to\infty$ and, for each fixed $L$, the number of cycles of length at most $L$ is $o(n)$. The graphs may be disconnected.

## The limit

**Theorem.** Suppose $0\lt q\lt2$ and $w\ge0$. Write $c=q-1$ and put

```math
 A(t)=1+w+c t,\quad B(t)=1+(w+c)t,\quad
 J(t)=(1+c t)^2+w(1+c t^2).
```

Let $r$ be the **smallest** solution in $[0,1]$ of

```math
 r=\left(\frac{B(r)}{A(r)}\right)^{d-1}.
 \tag{1}
```

Such a solution exists since $1$ is a solution. Then

```math
 \lim_{n\to\infty} Z_G(q,w)^{1/n}
 =F(r),\qquad
 F(t)=\frac{A(t)^d+c B(t)^d}{J(t)^{d/2}} .
 \tag{2}
```

The value of $r$ is $1$ for $(d-2)w\le q$. Otherwise there is exactly one solution in $(0,1)$ and that is $r$.

**Proof.** For $w=0$ we have $Z_G=q^n$ and (1) has only the solution $1$. Suppose $w\gt0$. Take $p=w/(1+w)$ and $b=1/(1+w)$ in the [component interpolation theorem](pressure.md). Then $D=b A$, $N=b B$, $E=b J$, and $f=B/A$ in its notation. In particular

```math
 Z_G(q,w)=(1+w)^m W_G(1).
```

The interpolation limit extends to $z=1$ for $-1\lt c\lt1$. Indeed

```math
 \left|\log(1+c z^s)-\log(1+c)\right|
 \le \frac{|c|}{1-|c|}s(1-z)
```

by the mean value theorem and $1-z^s\le s(1-z)$. The sum of component orders in every configuration is $n$, so this gives the same bound with $s$ replaced by $1$ for the change in $n^{-1}\log W_G$. It is uniform in the graph.

For $z\lt1$, iteration of $t\mapsto z f(t)^{d-1}$ from zero converges to its unique fixed point $r(z)$. These fixed points increase with $z$ and are bounded above by every fixed point at $z=1$, by monotonicity. Their limit solves (1), hence equals $r$. Since $J(r)\gt0$ and $A(r)^d+c B(r)^d\gt0$, substituting into the interpolation formula and using $m=dn/2$ proves (2).

For the location of $r$, the map $g(t)=f(t)^{d-1}$ has $g(0)\gt0$, $g(1)=1$ and $g'(1)=(d-1)w/(q+w)$. If $c\le0$, $g$ is convex, strictly so unless it is affine. Thus a root below one occurs exactly when $g'(1)\gt1$, and then it is unique by strict convexity. If $c\gt0$, the derivative calculation (4) in the [interpolation proof](pressure.md) shows that $t/g(t)$ increases on the unit interval or has a single maximum before decreasing to one. In the latter case its derivative at one is strictly negative, since the product of the roots of the quadratic in (4) is strictly greater than one for $0\lt c\lt1$. The derivative at one is $1-g'(1)$. This gives the same criterion.

If degree one is included, direct multiplication over disjoint edges gives $\sqrt{q(q+w)}$, again (2) at $r=1$. In degree zero the answer is $q$ since all vertices are isolated.

In particular the lower-temperature branch with $r\lt1$ is selected by the limit $z\uparrow1$. In the other regime substitution gives $F(1)=q(1+w/q)^{d/2}$.

## The fixed-point prediction for $1\lt q\lt2$

[Bencs, Borbényi and Csikvári, Section 4.1, p. 246](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=44) use a solution $R\ge1$ of

```math
 R=\left(\frac{(1+w)R+q-1}{R+q+w-1}\right)^{d-1}.
```

Because the solutions in (1) are positive, $R=1/r$ gives precisely the reciprocal parametrization. On dividing the numerator and the expression inside the denominator's square root in the source by $R$ and $R^2$ respectively, their function $F(R,d,q,w)$ becomes our $F(1/R)$.

For $c\gt0$ and $w\gt0$, direct differentiation gives

```math
 F'(t)=
 \frac{d c w(q+w)\big(B(t)^{d-1}-t A(t)^{d-1}\big)}
      {J(t)^{d/2+1}} .
 \tag{3}
```

Indeed $J=A+c t B$, $J'=2c B$, and $(w+c)A-c B=w(q+w)$. The sign in (3) is the sign of $g(t)-t$, positive before $r$ and negative from $r$ to $1$ when $r\lt1$. The value for $w=0$ is constant in $t$. Consequently **the maximum over the source's fixed points $R\ge1$ is exactly the growth rate in (2)**. No maximization over negative or complex solutions is used.

## Why the printed angular interval fails

There are two separate normalization and domain issues in [the conjecture on p. 247](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=45).

First, the left side is a limit of normalized logarithms, while the right side is a growth factor. At $w=0$ the left side is $\log q$ and the right side is $q$. We therefore also test the exponential-rate interpretation consistent with [Theorem 1.1](https://real.mtak.hu/191052/1/s00220-022-04552-1.pdf#page=3).

Second, the displayed equality between two starred quantities would identify the fixed-point maximum above with the maximum over $0\le\theta\le\pi/2$ of

```math
 \Phi(\theta)=
 \left(\sqrt{1+w/q}\cos\theta+\sqrt{cw/q}\sin\theta\right)^d
 +c\left(\sqrt{1+w/q}\cos\theta-\sqrt{w/(qc)}\sin\theta\right)^d.
```

This equality fails. Take $d=4$, $q=17/16$, $w=1$. At $\theta=\pi/2$ the value is

```math
 \frac{c^2+1/c}{q^2}=\frac{4097}{289}\gt\frac{17}{4}.
```

For **every** 4-regular graph the termwise inequality $q^{k(A)}\le q^n$ gives $Z_G(q,1)^{1/n}\le4q=17/4$. For completeness, start with the complete graph on five vertices and lift any simple 4-regular graph $H$ to the graph with vertices $(v,a)$, where $a$ is a binary vector indexed by the edges of $H$. Across edge $e$ flip just the coordinate $e$. This is again simple and 4-regular. A cycle projects to a closed walk with no immediate reversal. A walk of that kind having length at most the girth of $H$ would have to be a shortest simple cycle of $H$, which cannot lift closed since each of its coordinates flips once. Iterating gives a sequence of girth tending to infinity. Thus even the growth-rate interpretation of the angular formula is false.

The correct restricted angular interval for the maximum is

```math
 0\le\theta\le\arctan\sqrt{\frac{wc}{q+w}} .
 \tag{4}
```

For $w\gt0$ put

```math
 \cos\theta=\sqrt{\frac{q+w}{q}}\frac{1+c t}{\sqrt{J(t)}},
 \qquad
 \sin\theta=\sqrt{\frac{wc}{q}}\frac{1-t}{\sqrt{J(t)}} .
```

These have squared sum one. As $t$ runs from zero to one the tangent decreases continuously from the tangent of the upper endpoint in (4) to zero. Substitution gives exactly $A(t)/\sqrt{J(t)}$ and $B(t)/\sqrt{J(t)}$ for the two bases raised to the $`d`$th power in $\Phi$. Thus $\Phi(\theta)=F(t)$ there, and (3) proves (4). The case $w=0$ follows directly.

The disagreement with the published angular expression is a domain error even after accounting for the missing logarithm. Formula (2) answers the underlying limiting problem for the entire parameter interval, including the supercritical region $(d-2)w\gt q$.
