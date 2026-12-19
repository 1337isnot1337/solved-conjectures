# Every angular collision in the enlarged interval forces a shorter pair

We continue the [two longest distances argument](middle-distances.md) for [Erdős and Pach's Question 1](https://ems.press/content/serial-article-files/53597#page=65). Normalize the second-largest distance to one, and write $\Delta$ for the diameter. Put

```math
 s=\Delta^2-1,\qquad
 J=\{d>0:d(1-d)\ge s\}.
```

For $s\le1/4$ this is the closed interval $[b,1-b]$ with $b=(1-\sqrt{1-4s})/2$. It includes lengths below $\sqrt s$ when $s\lt1/4$.

Let $H$ consist of points meeting one of the two longest distances. Let $A$ be the diameter endpoints, and let $L$ consist of the points of $H\setminus A$ whose only unit neighbor belongs to $A$. Denote that neighbor by $w_y$ for $y\in L$. Put $N=|H|$ and $Q=\sum_{y\in L}\deg_\Delta(w_y)$.

**Proposition.** Fix $x\in H$ and any farthest point $t$ of $x$. For $d\in J$ divide the neighbors of $x$ in $H$ at distance $d$ according to the two sides of the line $xt$, assigning the forward ray to just one side. There are at most two per side. If there are two, in increasing angular distance from the ray $xt$ they are $y\in L$ and $z\in A$ with

```math
 |w_y-z|=\Delta,\qquad |y-z|\lt d.
```

In particular the shortest distance **within $H$**, if it lies in $J$, occurs on at most $N$ pairs there, regardless of leaves. Writing $m_H(d)$ for the number of pairs within $H$ at distance $d$, we also have

```math
 \sum_{d\in J}\max\{0,m_H(d)-N\}\le2Q.
```

The sum ranges over occurring lengths. The [earlier bound](middle-distances.md) gives $Q$ on the smaller interval $d\ge\sqrt s$ within $J$.

## Consequences for the all-orders problem

For $n\ge5$ assume every point meets one of the two longest distances and $\Delta\le\sqrt{11}/3$. Then $s\le2/9$, so $b\le1/3$.

* If $L$ is empty, there are at least two rare distances for every $n\ge5$. Every occurring distance in $J$ is rare.
* Without any restriction on $L$, a counterexample must have shortest distance $a$ satisfying

```math
 \Delta-1\le a\lt b
       =\frac{2(\Delta+1)}{1+\sqrt{1-4(\Delta^2-1)}}(\Delta-1).
```

Indeed the diameter is rare by Hopf and Pannwitz. The lower bound on $a$ is the [diameter-neighbor class argument](middle-separation.md). The proposition handles $a\in J$. We check the remaining possibilities.

If $a>1-b\ge2/3$, then $\Delta/a\lt\sqrt{11}/2\lt\sqrt3$. No three points form an angle of at least $120^\circ$, by the cosine rule. All points must be in strictly convex position. A point on a segment makes a straight angle, and at an interior point of a triangle containing it some angle is at least $120^\circ$. Triangulating the convex hull covers all cases. The polygon angle sum gives $n=5$. No diagonal can realize the minimum, since the angle at the intervening vertex would then be at most $60^\circ$ and the other four would sum to at least $480^\circ$. Thus $a$ is rare.

Finally, if $L$ is empty and $a\lt b$, any occurring length in $J$ suffices by the proposition. In the absence of such a length, the largest length $c$ below $b$ is rare. Indeed $2c\lt2b\le1-b$, so being at distance at most $c$ is an equivalence relation. The length $c$ occurs only as a diameter inside classes. Summing the diameter bound gives the result.

The [perimeter estimate](middle-separation.md) implies $n\le\pi(\Delta+1)/(\Delta-1)$ for any counterexample in which every point meets a long length. Thus the conclusions apply automatically to this class for $n\ge63$, since at $\Delta=\sqrt{11}/3$ the right side is below 63. In particular the upper bound on $a/(\Delta-1)$ in this class tends to two as $n$ grows.

## The two angular neighbors

Use $x$ as origin. Let $T=|t|$, so $1\le T\le\Delta$. Choose $y,z\in H$ on one side at distance $d\in J$, with angles $0\le\alpha\lt\beta$ from $t$ after reflection. For either point the cosine of its angle is at least

```math
 \frac{T^2+d^2-\Delta^2}{2Td}
 \ge\frac{d^2-s}{2d}\ge d-\frac12>-\frac12.
```

The middle comparison follows by monotonicity in $T$. In particular the backward ray is empty. Angles greater than a right angle are possible here.

Take any farthest point $w$ of $y$, and put $r=|w|$. As $|w-y|\ge1$, we have $r\ge1-d>0$. We first show $|w-z|>|w-y|$. Otherwise $w\cdot(z-y)\ge0$. As in the [shorter interval argument](middle-distances.md), writing $\theta=(\alpha+\beta)/2$ and taking the angle $\gamma$ of $w$ in $[-\pi,\pi]$, either $\gamma\le\theta-\pi$ or $\gamma\ge\theta$.

In the first case $2T\cos\theta>2T\cos\beta\ge d-s/d$. Hence

```math
 |t-w|^2\ge T^2+r^2+2Tr\cos\theta
 >1+r(r+d-s/d)\ge1+(1-d)(1-s/d)\ge\Delta^2 .
```

Both factors in the comparison are positive since $s\le d(1-d)$. This avoids requiring $\cos\theta$ to be positive. In the second case $w\cdot y/d\ge w\cdot t/T$ and $2w\cdot t\ge r^2+T^2-\Delta^2$, giving

```math
 1\le |w-y|^2
 \le d^2+(1-d/T)r^2+(d/T)(\Delta^2-T^2)
 \lt d^2+\Delta^2-d\le1 .
```

For the strict step, substitute $\Delta^2$ for $r^2$ to obtain the upper bound $d^2+\Delta^2-dT$. Use $r\le T\lt\Delta$ if $T=1$, and $dT>d$ otherwise. Both cases are impossible. Consequently every farthest point of $y$ satisfies $|w-y|=1$ and $|w-z|=\Delta$. This already puts $y$ outside $A$ and $z$ inside $A$, ruling out a third neighbor on that side.

## Why the pair is shorter

Write $e=|y-z|$, $\sigma=\beta-\alpha$, so $e=2d\sin(\sigma/2)$. Choose coordinates

```math
 y=(-e/2,0),\quad z=(e/2,0),\quad x=(0,u),
 \quad u=d\cos(\sigma/2)>0,\quad
 w=(-k,v),\quad k=s/(2e).
```

The two circle equations give

```math
 v^2=1-(e/2-k)^2,\qquad
 v^2-u^2=1-k^2+s/2-d^2 .
```

Suppose $e\ge d$. Then $\pi/3\le\sigma\lt2\pi/3$, $u>d/2$, $e\lt\sqrt3 d$ and $k\le(1-d)/2$. Thus $|v|>1/2$, since both $e/2$ and $k$ are nonnegative and less than $\sqrt3/2$. If $v\le0$, then

```math
 |x-w|^2=1+s/2+d^2\cos\sigma-2uv
 >1+s/2-d^2/2+d/2\ge\Delta^2 .
```

Therefore $v>0$, and $v>u$ by $k\le(1-d)/2$ and the second height identity.

Write $t-x=(-q,-\eta)$. Its angle with the vector from $x$ to the midpoint of $yz$ is $\beta-\sigma/2$, so

```math
 \begin{aligned}
 \eta/T&=\cos(\beta-\sigma/2)
 \ge\cos\big(\arccos(d-1/2)-\pi/6\big)
 \\ &=\frac{\sqrt3}{2}(d-1/2)+\frac12\sqrt{1-(d-1/2)^2}
 \ge\frac{\sqrt3}{2}d\ge u .
 \end{aligned}
```

Here $\sigma/2\ge\pi/6$ and $\sqrt{1-(d-1/2)^2}\ge\sqrt3/2$ for $0\le d\le1$. With $p=v-u>0$, use $\eta\ge u$, $q\le T$ and $T\ge1$ to obtain

```math
 \begin{aligned}
 |w-t|^2
 &=T^2-2kq+k^2+p^2+2p\eta
 \\ &\ge1-2k+k^2+v^2-u^2
 \\ &=2-2k+s/2-d^2
 \\ &\ge1+d(1-d)+s/2>\Delta^2 .
 \end{aligned}
```

The first inequality uses $T^2-2kT\ge1-2k$ since $T\ge1>k$, and $p^2+2pu=v^2-u^2$. The last line uses $2k\le1-d$ and $d(1-d)\ge s>0$. This contradiction proves $e\lt d$.

## Uniqueness and counting

It remains to check that $y$ has just one farthest point. If two choices existed, they would be $(-k,v)$ and $(-k,-v)$ with $v>0$. Their squared distances to $x$ have average

```math
 1+s/2+d^2-e^2/2>1+s/2
```

since $e\lt d$. These distances are unequal because $u>0$. The larger distance is at most $\Delta$ and the smaller at most one by the two discrete top lengths, contradicting the average. This proves $y\in L$.

For a fixed ordered pair $y,z$ the centers lie on the perpendicular bisector. On any line the function $x\mapsto\max_{p\in X}|x-p|^2$, where $X$ is the whole configuration, is strictly convex. It is the sum of $|x|^2$ and a maximum of affine functions. It takes each of the two values $1,\Delta^2$ at most twice, so at most four centers are possible over all lengths. There are at most $Q$ eligible ordered pairs. Each doubled side contributes one extra neighbor above the one-per-side count, and unordered edges are counted twice. This proves the stated bound.

[Checks and sources](middle-audit.md) · [Earlier separation estimate without a ratio hypothesis](middle-separation.md)
