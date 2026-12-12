# The two longest lengths control the middle distances

This note treats [Erdős and Pach, Question 1, printed page 69](https://ems.press/content/serial-article-files/53597#page=65). A positive distance is **rare** in a set of $n$ distinct planar points if it occurs on at most $n$ unordered pairs. The question asks for two such lengths for every $n\ge5$. The diameter is always rare by Hopf and Pannwitz.

## A case valid at every order

**Theorem.** Suppose the second-largest length is at least $5/\sqrt{29}$ times the diameter. Suppose also that each point satisfies at least one of the following conditions.

* It is an endpoint of a diameter.
* It has at least two neighbors at the second-largest length.
* It has a neighbor at the second-largest length which is not an endpoint of a diameter.

Then the answer is yes, for every $n\ge5$. No convexity or genericity assumption is needed.

In fact, after scaling the second-largest length to one and writing the diameter as $\Delta=\sqrt{1+h^2}$, **every** occurring length in $[h,U]$ where $U=(1+\sqrt{1-4h^2})/2$ is rare under these assumptions. The theorem includes the possibility that this interval contains no occurring length.

## A quantitative statement with exceptions

For the proposition allow $0\lt h\le1/2$. Then $[h,U]$ is the interval of $d\ge h$ satisfying $d(1-d)\ge h^2$. For the theorem, $h\le2/5$ ensures that $[h,U]$ contains $[h,2h]$ and $U\ge4/5$. For a point $x$ put $T_x=\max_p |p-x|$. Let $H$ consist of the points with $T_x\ge1$, and let $A$ be the diameter endpoints. Put $N=|H|$. Among $H\setminus A$, let $L$ consist of the points $y$ with just one unit neighbor $w_y$ and with $w_y\in A$. Define

```math
 Q=\sum_{y\in L} \deg_\Delta(w_y),
```

where the degree counts neighbors at distance $\Delta$. Write $m_H(d)$ for the number of unordered pairs in $H$ at distance $d$.

**Proposition.** For each $x\in H$ and $h\le d\le U$, at most two points of $H\setminus L$ are at distance $d$ from $x$. Moreover, summing over distinct occurring lengths in this interval,

```math
 \sum_d\max\{0,m_H(d)-N\}\le Q .
```

In particular if $N=n$ and the interval contains more than $Q$ lengths, there are two rare lengths. In general, if all $k$ occurring lengths in the interval have multiplicity at least $n+1$, at least $k(n-N+1)-Q$ pairs of those lengths must touch the complement of $H$.

### Ordering the neighbors of a point

Fix $x\in H$ as origin. Choose a farthest point $t$ with $T=|t|=T_x$ and use its direction as angle zero. For $|y|=d$ in the interval, the diameter bound gives

```math
 2t\cdot y \ge T^2+d^2-\Delta^2 \ge d^2-h^2 \ge 0.
```

Thus the directions lie in a closed semicircle. Split it into two sides of the ray through $t$, assigning the ray itself to just one side. Suppose $y,z\in H$ at distance $d$ lie on the same side. Reflect if needed and name them so their angles satisfy $0\le\alpha\lt\beta\le\pi/2$.

Take **any** farthest point $w$ from $y$, so $s=|w-y|\ge1$. We claim $|w-z|>s$. Suppose instead that $|w-z|\le s$. Then $w\cdot(z-y)\ge0$. Put $r=|w|$. We have $r\ge s-d\ge1-d>0$. Choose the angle $\gamma$ of $w$ in $[-\pi,\pi]$. Put $\theta=(\alpha+\beta)/2$. Since $z-y$ has direction $\pi/2+\theta$, the inequality $w\cdot(z-y)\ge0$ gives two possibilities.

If $\gamma\le\theta-\pi$, the angle of $-w$ lies between zero and $\theta$. Since $\theta\lt\beta$, the diameter bound for $t,z$ gives

```math
 2T\cos\theta>2T\cos\beta \ge (d^2-h^2)/d\ge0 .
```

It follows that

```math
 \Delta^2\ge |t-w|^2
 \ge T^2+r^2+2Tr\cos\theta
 >1+(1-d)(1-h^2/d)\ge\Delta^2 .
```

The last step uses $d(1-d)\ge h^2$.

If $\gamma\ge\theta$, we have $\gamma\ge\alpha$ and hence $w\cdot y/d\ge w\cdot t/T$. Since $2w\cdot t\ge r^2+T^2-\Delta^2$, we get

```math
 \begin{aligned}
 1\le s^2
 &\le d^2+(1-d/T)r^2+(d/T)(\Delta^2-T^2)
 \\ &\le d^2+\Delta^2-dT
 \le 1+h^2-d(1-d)\le 1 .
 \end{aligned}
```

At least one step is strict. When $T=1$ one has $r\le T\lt\Delta$, and otherwise $T>1$. This proves the claim. There are only two lengths at least one, so necessarily

```math
 |w-y|=1,\qquad |w-z|=\Delta .
```

In particular the inner angular neighbor $y$ belongs to $H\setminus A$ and the outer one $z$ belongs to $A$. No side can contain three neighbors, as its middle member would have to play both roles.

### An ordered pair can account for at most two centers

Translate and rotate so $y=(-e/2,0)$ and $z=(e/2,0)$, where $e=|y-z|$. The angular separation at $x$ is at most $\pi/2$, hence $e\le\sqrt2 d$. Write

```math
 x=(0,u),\quad u^2=d^2-e^2/4,\qquad
 w=(-h^2/(2e),v),\quad v^2=1-\left(\frac{e^2-h^2}{2e}\right)^2 .
```

**The heights $u,v$ have the same strict sign.** If $uv\le0$ and $e\lt h$, then

```math
 |x-w|^2\ge (1+\Delta^2)/2+d^2-e^2/2 >\Delta^2 .
```

If $uv\le0$ and $e\ge h$, then

```math
 |x-w|\ge |u|+|v|
 \ge d/\sqrt2+\sqrt{1-d^2/2}
 \ge h/\sqrt2+\sqrt{1-h^2/2}
 >\sqrt{1+h^2}.
```

Indeed the function in the middle is increasing up to one. The last inequality follows from $\sqrt{1-h^2/2}\ge 1-h^2/2$, $\sqrt{1+h^2}\le1+h^2/2$ and $h\lt1/\sqrt2$. Both cases contradict the diameter.

For a fixed $x,y,z$ this determines $w$ uniquely, since every farthest point of $y$ must satisfy the two circle equations and the sign condition. Thus $y\in L$. This proves the first assertion of the proposition.

Conversely, for fixed $y,z$, the point $w=w_y$ is fixed, so all eligible centers $x$ lie on the same open ray of the perpendicular bisector, even when $d$ varies. Write $m=(y+z)/2$. If $x'$ is another eligible center farther out than $x$, then for any farthest point $t$ of $x$,

```math
 |t-m|^2\le\Delta^2-e^2/4
 \le T^2+|x-m|^2 .
```

The first inequality averages the two squared distances to $y,z$. The second uses $T\ge1$ and $d\ge h$. Expanding gives $(t-x)\cdot(x-m)\le0$. Since $x'-x$ is a positive multiple of $x-m$, we obtain $|x'-t|>T$. Necessarily $T=1$ and $x'\in A$. A third center farther out would force $T_{x'}=1$, a contradiction.

### Counting

For each point and each length fix the two sides as above. Let $b(d)$ count the sides with two neighbors in $H$ at that length, summed over centers in $H$. Then $2m_H(d)\le2N+b(d)$. Each doubled side has an ordered pair $y,z$ with $y\in L$ and $z$ a diameter neighbor of $w_y$. Each such pair accounts for at most two centers across all the lengths, and a center determines the length. Hence $\sum_d b(d)\le2Q$, proving the proposition. The lower bound for pairs touching the complement follows by subtracting $\sum_d m_H(d)\le kN+Q$ from $k(n+1)$.

## Finishing the theorem

The hypotheses say $N=n$ and $L$ is empty. If the interval contains an occurring length we are done.

Otherwise some distance is less than $h$. To see this, if all distances were greater than $U\ge4/5$, their largest to smallest ratio would be less than or equal to $\sqrt{29}/4$. Any five planar points contain an angle of at least $108^\circ$. For a convex pentagon use the angle sum. A point on a side gives a straight angle, and at an interior point of a triangle containing it some angle is at least $120^\circ$. These alternatives cover nonconvex sets by triangulating their hull. The cosine rule at such an angle gives a ratio at least $2\sin(54^\circ)=(1+\sqrt5)/2>\sqrt{29}/4$.

Let $a$ be the largest distance below $h$. The relation of being at distance at most $a$ is transitive, since $2a\lt2h\le U$ and no distance lies in $(a,U]$. It partitions the points into classes. Every pair at distance $a$ is diametral within its class, so the planar diameter bound gives at most $n$ such pairs in total. This completes the proof.

[A necessary small scale without the leaf restriction](middle-separation.md) · [Scope and checks](middle-audit.md) · [Research overview](README.md)
