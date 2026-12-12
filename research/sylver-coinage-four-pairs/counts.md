# Counting the edges between smaller and larger members

Use the [matchings, labels, density and incidence estimate](matchings.md). Throughout we assume the convergence in density stated in the [partial theorem](README.md). The graph here consists only of the color matchings. It does not include the partner edges.

An error of $o(N^2)$ edges up to scale $N$ contributes $o(\log X)$ when counted up to $X$ with weight $1/u^2$ at an endpoint $u$. Indeed (1) makes endpoints comparable in size, so on each dyadic interval the weighted error is $o(1)$, and we sum over intervals. The same argument works when an endpoint $p(t)$ in $H$ is indexed by its partner $t$, since $p(t)$ and $t$ are comparable. We can discard the exceptional labels $E\cup p(E)$ from the preceding proof at this cost, by the degree bound.

## Mixed edges counted at the smaller members

If $u<v$ in $L$ have opposite parity and $v<p(u)$, they are adjacent. The position $S[a_u,a_v]$ is N and no odd move wins. Such a move would need to lower $v$ to $p(u)$ or $u$ to $p(v)$. Some even move therefore wins, giving a matching edge. Conversely, edges with $v>p(u)$ give the negligible error (3).

It follows that, apart from negligible errors, the neighbors of $u\in L$ that also belong to $L$ are the opposite-parity members of $L$ between $u/\alpha$ and $\alpha u$. Replacing the endpoints as indicated costs only $o(N^2)$ incidences, by the uniform $o(N)$ error outside the exceptional set. Thus the count in this interval is

```math
\frac{\lambda}{2}\left(\alpha-\frac1\alpha\right)u+o(u)
=\frac{\alpha-1}{2}u+o(u).
```

Subtract from degree $u$ and count mixed edges at their endpoint in $L$. With $u\sim v$ denoting adjacency, this gives

```math
\sum_{t\in L,\ t\le X}\;\sum_{u\in L,\ u\sim p(t)}\frac1{u^2}
=\left(\frac{3-\alpha}{2}+o(1)\right)\lambda\log X .
\tag{4}
```

We used partial summation of the density of $L$. Switching the cutoff from $u\le X$ to $t\le X$ costs $O(1)$, by comparability and the degree bound.

## Restrictions at the larger members

For each $t\in L$ consider the neighbors $u\in L$ of $p(t)$. Such $u$ have the same parity as $t$. We may disregard $u<t$ at negligible cost. Indeed, when $p(u)<p(t)$ such an edge is counted by (3). When $p(u)>p(t)$ the two indices differ by $o(N)$ outside the exceptional set, giving only $o(N^2)$ such pairs. By (1) the remaining neighbors satisfy

```math
t\le u\le (B+o(1))t,\qquad B=\alpha+2 .
```

Their number is at most $t$. At least $mt+o(t)$ of all neighbors of $p(t)$ are in $L$, where $m=\alpha/(\alpha+2)$. To see this, a neighbor in $H$ has the form $p(s)$ with $s\in L$ of the opposite parity to $t$. By (1),

```math
\lvert p(s)-p(t)\rvert\le2\min(s,t),\qquad
\frac{\alpha}{\alpha+2}t-o(t)\le s\le\frac{\alpha+2}{\alpha}t+o(t)
```

for nonexceptional labels. The count of possible $s$ is at most

```math
\frac{\lambda}{2}\left(\frac{\alpha+2}{\alpha}
-\frac{\alpha}{\alpha+2}\right)t+o(t)
=\frac2{\alpha+2}t+o(t).
```

This proves the assertion by degree $t$. The exceptional $s$ give only $o(t)$ additional choices for each nonexceptional $t$ because $s=O(t)$.

For precision, let $\nu_t$ put mass $1/t$ at $u/t$ for each of the mixed neighbors with $u\ge t$. Put $c=\lambda/2$. As $t$ tends to infinity outside a set of density zero, every subsequential weak limit $\nu$ of these measures satisfies

```math
\mathop{\mathrm{supp}}\nu\subset[1,B],\qquad 0\le d\nu\le c\,dx,
\qquad m\le\nu([1,B])\le1.
\tag{5}
```

The density bound follows by counting possible labels in every fixed interval. The negligible deletion of neighbors below $t$ can be made $o(t)$ per retained $t$ by discarding a further set of density zero. Indeed for each fixed $\epsilon>0$ there are only $o(N)$ labels up to $N$ with more than $\epsilon t$ such deletions, by first restricting to $t\ge\delta N$ and then sending $\delta$ to zero. Use the same diagonal argument as for $E$.

If all measures in (5) arising this way have their integrals of $x^{-2}$ in an interval $[d_-,d_+]$, then

```math
d_-\le\frac{3-\alpha}{2}\le d_+ .
\tag{6}
```

In fact the measures have uniformly bounded mass and support in a common compact interval in $[1,\infty)$. Subsequence compactness puts the integrals within $o(1)$ of this interval of bounds. Multiply by $1/t$ and sum over $t\in L$ up to $X$ to recover (4), up to $o(\log X)$.

The largest possible integral under (5) is bounded by packing mass one at density $c$ starting at 1. This gives

```math
\frac{3-\alpha}{2}\le c\int_1^{1+1/c}\frac{dx}{x^2}
=\frac{\alpha}{3\alpha+2},
\qquad 3\alpha^2-5\alpha-6\ge0 .
```

This is the claimed lower bound.

## Early neighbors forced by the matching order

For the upper bound it suffices to consider $\alpha\ge72/25$. Put

```math
x_0=\frac{\alpha^2}{\alpha+2},\qquad
g=c\alpha-1 .
```

In this range $1<x_0\le1.8$ and $0<g<c$. We claim that all the limit measures just considered satisfy

```math
\nu([1,x])\ge g(x-1)\qquad(1\le x\le x_0).
\tag{7}
```

Fix $1<x<x_0$. Consider a nonexceptional $u\in L$ of the same parity as $t$ with $t<u\le xt$, **missing** from the neighborhood of $p(t)$. There are at least

```math
c\alpha(u-t)-o(t)
```

neighbors of $u$ in $L$ above $p(t)$. Indeed every opposite-parity member of $L$ strictly between $p(t)$ and $p(u)$ qualifies by the first paragraph after the heading on mixed edges. Here $p(t)>u$, and if $p(u)\le p(t)$ the stated bound is trivial up to the uniform error.

At most $u-t$ of these neighbors occur in colors at least $t$. For each remaining color $k$, the comparison (2) at $u,p(t)$ forces $Q_k(p(t))<u$. Thus $p(t)$ has at least $g(u-t)-o(t)$ neighbors below $u$. Only $o(t)$ of them can belong to $H$, since the lower bound on $s$ for neighbors $p(s)$ gives $p(s)\ge x_0t-o(t)$ outside the exceptional set. Discarding the $o(t)$ neighbors below $t$ leaves the claimed lower estimate up to $u$.

Take $u$ to be the last such missing label up to $xt$. All later eligible labels are neighbors, adding $c(xt-u)+o(t)$. If no label was missing, use this last count on the full interval. Since $c>g$, we obtain (7) at $x$. The density bound ensures continuity at the endpoints.

## Finishing the estimate

To minimize the integral subject to (5) and (7), use density $g$ on $[1,x_0]$ and put the remaining mass needed for total $m$ at density $c$ against the right endpoint $B$, starting at

```math
z=B-\frac{m-g(x_0-1)}{c}.
```

Indeed the resulting cumulative mass is pointwise minimal. It is forced up to $x_0$ by (7), stays constant until $z$, and thereafter equals $m-c(B-x)$. Integrating the decreasing function $x^{-2}$, or using integration by parts, proves

```math
\frac{3-\alpha}{2}\ge
g(1-1/x_0)+c(1/z-1/B).
\tag{8}
```

At $\alpha=72/25$ the two terms on the right exceed $283/10000$ and $324/10000$, respectively. Their sum exceeds the left side $3/50$. The difference of the right side minus the left side increases up to $\alpha=3$. To check this, write

```math
z=B-\frac{2(\alpha+1)}{\alpha+2}
+\left(\alpha-2-\frac2\alpha\right)(x_0-1).
```

On the interval in question $3<z<B$, $x_0'<1$, and $z'<3$ by the product rule. In particular the two mass intervals are disjoint. The functions $g,x_0,c$ are increasing, and the derivative of the second term on the right of (8) is greater than $-3c/z^2>-1/6$. This proves the strict upper bound in the [statement](README.md).
