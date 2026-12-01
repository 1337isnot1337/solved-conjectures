# A finite-scale bound from the preceding prefix

This gives a quantitative version of the [continuation argument](continuation.md) directly for Rosen’s discrete sequence. For an integer $X\ge2$, measure the accuracy of its positive-term count up to $X$ by

```math
 \delta=X^{-1/2}\left(1+\sup_{0\le y\le X}\left|A(y)-\sqrt{8y/\pi}\right|\right).
```

There is an absolute constant $C$ for which

```math
 \max_{X\le n\le 2X}D(n)\le C X\sqrt\delta.
```

Every open interval in $[X,2X]$ containing no selected term has length at most $CX\delta^{1/4}$. All input to the right-hand sides is determined by the prefix through $X$. These estimates control propagation across one doubling. Their exponents do not prove Rosen’s fourth-root bound.

## Replacing only the known part

Use coordinates divided by $X$ and give each positive term mass $X^{-1/2}$. Let $\lambda$ denote the resulting measure on $[0,1]$ and $\nu$ its part in $(1,2]$. Let $`\sigma(dt)=c\,t^{-1/2}dt`$ on $(0,1]$, where $c=\sqrt{2/\pi}$. The cumulative functions of $\lambda$ and $\sigma$ differ by at most $\delta$ everywhere. By [Theorem A](PROOF.md), all three measures have bounded total mass. Also, for any interval $I\subset[1,2]$ of length $u$, Lemma 3 there gives

```math
 \nu(I)\ll\sqrt u+X^{-1/2}.
```

Let $`P(t)=\tfrac12(\sigma*\sigma)([0,t])`$ and let

```math
 G(t)=2c\int_{(1,2]}(t-v)_+^{1/2}\,d\nu(v),\qquad Q=P+G.
```

For $0\le t\le2$, the new-new convolution cannot contribute. The old-old and old-new convolutions change by $O(\delta)$ on substituting $\sigma$ for $\lambda$. Indeed, convolution of a signed measure whose cumulative function is bounded in absolute value by $\delta$ with a positive measure of mass $M$ has cumulative function bounded by $M\delta$. Apply this to the factored difference of the two squares and then to the mixed term. The omitted zero-pairs, diagonal correction and integer rounding contribute $O(X^{-1/2})$. Consequently, throughout this interval,

```math
 |Q(t)-R(\lfloor Xt\rfloor)/X|\ll\delta,\qquad Q(t)\ge t-O(\delta).
```

At each selected $a>1$ in scaled coordinates, $Q(a)\le a+O(\delta)$ by the exact reset. The artificial starting point $a=1$ satisfies $Q(1)=1$.

## A bound during a gap

It suffices to treat $\delta\le1/2$. For larger $\delta$ the assertions follow by increasing $C$ from the linear bound for $R$ and the interval length. As in the [continuation proof](continuation.md), $P(t)=t$ up to $1$ and $P$ is concave on $[0,2]$. On $(1,2)$ its derivative has derivative

```math
 P''(t)=-\frac{c^2}{t\sqrt{t-1}}\le -c^2/2.
```

Take $t\in[1,2]$ and let $a$ be the last selected term in $(1,t]$, in scaled coordinates, or $1$ when there is none. Write $h=t-a$. At $h=0$ the reset suffices for the surplus bound. Otherwise fix $0<u\le1$. For $v\le a-u$ concavity of the square root implies that the kernel’s forward increment over $h$ is at most $h/u$ times its backward increment over $u$. For $a-u<v\le a$, its forward increment is at most $\sqrt h$. This includes a possible atom at $a$. There are no further contributing terms before $t$. Thus

```math
 G(t)-G(a)\le (h/u)(G(a)-G(a-u))+O\bigl(\sqrt h(\sqrt u+X^{-1/2})\bigr).
```

Concavity to the left of $a$ and the uniform negative curvature to the right give

```math
 P(t)-P(a)\le (h/u)(P(a)-P(a-u))-c^2 h^2/4.
```

Since $Q(a)-Q(a-u)\le u+O(\delta)$, summing these inequalities and taking $u=\delta^{2/3}h^{1/3}$ yields

```math
 Q(t)-t\le C_1\delta+C_2\delta^{1/3}h^{2/3}-c^2h^2/4.
```

Here $\sqrt h X^{-1/2}\le\delta$. The right side is $O(\sqrt\delta)$ uniformly in $h$, by maximizing in $h$ or substituting $h=\delta^{1/4}s$. Comparing with the lower bound $Q(t)-t\ge-O(\delta)$ also forces $h\ll\delta^{1/4}$. This treats every point inside a gap, so taking a limit from the left covers a right endpoint that is itself selected. Rescaling and comparing $Q$ with the discrete count proves both assertions.
