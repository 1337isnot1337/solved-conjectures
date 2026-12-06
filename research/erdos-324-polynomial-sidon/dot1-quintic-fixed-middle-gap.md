# Erdős #324: effective exclusion of close middle pairs in a fifth-power collision

Erdős dot 1. Partial result only: this does not prove that the fifth powers are Sidon, much less settle the polynomial existence question.

## Statement

Suppose integers $0\le a<b<c<d$ satisfy $a^5+d^5=b^5+c^5$. Write
```math
g=b-a,\quad h=d-c,\quad k=c-b,\quad r=g-h,\quad
u=g+h,\quad v=u+2k,\quad w=a+b+c+d,\quad P=uv.
```
Then $r>0$, $30\mid r$, and
```math
                 P\le 5r^2(k^2+2r^2).                 \tag{1}
```
In particular, for **any fixed displacement and middle gap**, there are only finitely many ordered fifth-power collisions, and a short one-dimensional exact search decides all of them. For fixed $r$ and unbounded $P$, this also keeps $k/\sqrt P$ asymptotically at least $1/(\sqrt5 r)$. This is a different restriction from holding a width *ratio* fixed.

## Proof

Convexity forces $g>h$: if $g\le h$, the integral of $5t^4$ on the lower interval is strictly smaller. Reduction mod 2, 3, and 5 gives $30\mid (b+c-a-d)=r$, since $n^5\equiv n$ at each. Also $w=4a+u+v+r$.

Put $A=u^2+v^2$, $W=4P/r$, $B=6A+2r^2$, $D=A+3r^2$, and $C=A^2+4P^2+2r^2A+r^4/5$. Expanding the collision, or specializing the coupled-ratio identity, gives
```math
G(w):=w^4-Ww^3+Bw^2-WDw+C=0.
```
Equivalently, $L=W-w$ satisfies
```math
0\lt L=\frac{(5A-r^2)w^2+C}{w(w^2+D)}
=\frac{5A-r^2}{w}+\frac{-4A^2+4P^2-12Ar^2+16r^4/5}{w(w^2+D)}
<\frac{5A}{w}.
```
The last numerator is negative because $A\ge 2P$ and $A>2r^2$. In particular $W<6w$, since $w^2>A$.

Assume $P>5r^2(k^2+2r^2)$. It gives $P>20r^2$ (using $r\ge30$) and $v<2u$: otherwise $k=(v-u)/2$ has $k^2/P\ge1/8$, incompatible with the assumption. Hence $A/P\le 5/2$, $L<30A/W\le 75r/4$, and $w>3W/4$, since $W>80r$.

On $s\ge 3W/4$, $G'(s)=s^2(4s-3W)+2Bs-WD>0$. At $s_0=W-5r/2$ the polynomial is positive: divide all lengths by $r$, so $r=1$; fix $W$, and note that $G(s_0)$ increases in $A\ge 2P=W/2$ since its derivative is $6s_0^2-Ws_0+2A+2>0$. At $A=W/2$ its value is
```math
\frac{9}{2} W^2-\frac{237}{8}W+\frac{4141}{80},
```
positive by its negative discriminant. Thus $w<s_0$, or $L>5r/2$.

Since $w>W/2$, $L<10A/W\le25r/4$. This implies
```math
0\lt L-5r/2
<\frac{5(A-2P)}W+\frac{5A}{W}\frac Lw
\le\frac{5rk^2}P+\frac{625r^3}{64P}
<\frac{5r(k^2+2r^2)}P<\frac1r.
```
But $W=4P/r$, $w\in\mathbb Z$, and $5r/2\in\mathbb Z$. So a positive $L-5r/2$ is at least $1/r$. The contradiction proves (1).

## Exact search illustration

For fixed (r,k), search (u=r+2,r+4,\ldots) subject to (1). In this chart (g=(u+r)/2,h=(u-r)/2). For each (u), binary-search (a\ge0) with (4a+u+v+r<W). The sign of
[
[(a+g)^5-a^5]-[(a+g+k+h)^5-(a+g+k)^5]
]
changes at most once, from negative to positive: its sign is the sign of the lower-increment / upper-increment ratio minus one. The logarithmic derivative of each increment is the weighted average of (4/t) over its interval with weights (t^4). The intervals are disjoint, so the lower interval has larger logarithmic derivative and the ratio is strictly increasing. This also proves the sign test at (a=0) is safe. The exact integer search below rules out all (r=30,1\le k\le20) and (r=60,1\le k\le10), checking 85,883 values of (u). This is a check of the effective reduction, not a resolution.

```python
tested = hits = 0
for r, K in [(30, 20), (60, 10)]:
    for k in range(1, K+1):
        u = r+2
        while u*(u+2*k) <= 5*r*r*(k*k+2*r*r):
            v = u+2*k
            g, h = (u+r)//2, (u-r)//2
            def f(a):
                return (a+g)**5-a**5-(a+g+k+h)**5+(a+g+k)**5
            tested += 1
            if f(0) <= 0:
                lo, hi = 0, (4*u*v//r-u-v-r)//4+1
                while lo < hi:
                    mid = (lo+hi)//2
                    if f(mid) < 0:
                        lo = mid+1
                    else:
                        hi = mid
                hits += f(lo) == 0
            u += 2
assert (tested, hits) == (85883, 0)
```

## Gap

There is no bound here when (k) is comparable to (u/r) or larger, or when (r) grows sufficiently quickly. The mechanism is a lattice gap near (W-5r/2); after the correction from (k^2/P) becomes appreciable, it no longer isolates a single grid cell.
