# A necessary small scale when every point meets a long edge

As in the [angular counting argument](middle-distances.md), normalize the second-largest length to one and write $\Delta=\sqrt{1+h^2}$ for the diameter. Use its notation $H,A,L$. Assume $H$ consists of all $n$ points. Thus every point occurs in a pair of one of the two largest lengths. There is no restriction on the number of unit leaves.

**Theorem.** For every $n\ge5$ a counterexample to the [Erdős–Pach assertion](https://ems.press/content/serial-article-files/53597#page=65) in this class must have minimum separation $a$ satisfying

```math
 \Delta-1\le a\lt 4h^2=4(\Delta^2-1).
```

There is no assumption on the ratio of the two longest distances. In particular the shortest length in such a counterexample must be comparable to the difference of the two longest lengths, since $\Delta\le2$ follows from the triangle inequality through any point outside $A$. If all points belong to $A$ they are in convex position, already covered by [Clemen, Dumitrescu and Liu](https://arxiv.org/abs/2505.04283).

**Consequence.** In this class a counterexample must also satisfy

```math
 n\le \pi(\Delta+1)/(\Delta-1).
```

In particular at order at least 85 its second-largest length is at least $5/\sqrt{29}$ times its diameter, so the [bound on total multiplicity excess](middle-distances.md) applies.

## The lower threshold

Suppose $a\lt\Delta-1$. Let $B=H\setminus A$. A pair at distance $a$ cannot join $A$ to $B$, as the farthest-distance function $x\mapsto T_x$ is 1-Lipschitz.

On $A$, two points separated by $a$ have exactly the same set of diameter neighbors. Indeed, each diameter neighbor of either is at distance greater than one from the other. Partition $A$ into classes by equality of these neighbor sets. There are at least two classes, since the endpoints of a diameter are in different classes. Each class lies on a circle of radius $\Delta$ around any shared diameter neighbor and spans an arc of angle at most $\pi/3$, since all pair distances are at most $\Delta$. To see the arc assertion, unwrap about any point of the class. All angles lie within $\pi/3$ of it in either direction and the two extreme angles must themselves differ by at most $\pi/3$. On this arc each point has at most one later point at chord length $a$. Thus the contribution inside $A$ is at most $|A|-2$.

Every point of $B$ is exposed in its convex hull. For $x\in B$ choose any unit neighbor. The closed unit disk about that neighbor contains all of $B$ by definition of $B$, and its tangent at $x$ exposes $x$. The minimum distance among $b$ points in strictly convex position occurs at most $b+2$ times for $b\ge6$, as recorded by [Brass, Moser and Pach, Section 5.7, p. 222](https://doi.org/10.1007/0-387-29929-7). For $3\le b\le5$ the outerplanar bound $2b-3$ suffices. Two segments of minimum length cannot cross, since two opposite sides of the resulting quadrilateral would have total length strictly less than the sum of the diagonals. Smaller sets are immediate. Thus even when $a$ occurs in $B$ its contribution there is at most $|B|+2$. Adding proves that $a$ is rare.

The same argument gives a bound with arbitrary inactive points. Put $i=n-|H|$ and let $s$ be the number of the diameter-neighbor classes above. Every point of $B$ is still exposed within the set of all non-diameter endpoints. For $a\lt\Delta-1$, [Brass's minimum-distance bound as stated by Pach, p. 10](https://math.nyu.edu/~pach/publications/chap1.pdf#page=10) gives at most $3(|B|+i)-2|B|+4$ shortest pairs there. Including the pairs within $A$ gives at most $n+2i+4-s$ shortest pairs in total. Hence a counterexample in this range requires $s\le2i+3$.

## The perimeter consequence

The points in $A$ are exposed by diameter disks, and the points in $B$ are in convex position as just shown. Their respective diameters are at most $\Delta$ and one. A convex polygon of diameter $D$ has perimeter at most $\pi D$. Indeed its projected boundary traverses the projection interval twice. Integrate the sum of absolute edge projections over directions from zero to $\pi$, obtaining twice the perimeter on one side and at most $2\pi D$ on the other. Thus a set of $m$ vertices in convex position has $ma\le\pi D$ when all distances are at least $a$. For a two-point set count the segment twice. For a singleton, the same numerical bounds with $D=\Delta$ for $A$ and $D=1$ for $B$ hold since $a\le1$. Adding proves $na\le\pi(\Delta+1)$, giving the stated consequence. At $\Delta=\sqrt{29}/5$ the right side of the order bound is below 85, using $\pi\lt22/7$, and it decreases with $\Delta$.

## How close the exceptional pair must be

For this step suppose $h^2\le3/16$. Fix an occurring length $d$ with

```math
 7/20\le d\le7/10,\qquad d\ge h .
```

Then $d(1-d)\ge21/100>h^2$, so the [angular argument](middle-distances.md) applies. We show that any doubled side at a center $x$ has an ordered pair $y\in L$, $z\in A$ with $|y-z|\lt4h^2$. Keep the coordinates of the two-center proof, reflecting across the horizontal axis if necessary so that $u,v>0$. Write

```math
 e=|y-z|,\qquad k=h^2/(2e),\qquad w=(-k,v),\qquad x=(0,u).
```

Suppose $e\ge4h^2$, so $k\le1/8$. The two height equations give

```math
 v^2-u^2=1-d^2-k^2+h^2/2 .
```

As $v\le1$ and $u\le d$, we obtain $p=v-u\ge1-d-k^2\ge b-d>0$, where $b=63/64$.

Write $t-x=(-q,-\eta)$ for the farthest point $t$ used to define the two sides at $x$. The closer angular neighbor is $y$, so $q>0$. By $|t-z|\le\Delta$,

```math
 2u\eta\ge T^2+d^2-\Delta^2+eq\ge d^2-h^2+eq ,
```

where $T=|t-x|\ge1$. Hence

```math
 |w-t|^2
 = T^2+k^2+p^2+2p\eta-2kq
 \ge T^2+k^2+p(p+d-h^2/d)+(pe/d-2k)q .
```

If the final coefficient is nonnegative, the right side is at least

```math
 1+(b-d)(b-h^2/d)
 = 1+h^2 + b(b-d-h^2/d) > \Delta^2 .
```

Indeed $d+h^2/d$ is nondecreasing for $d\ge h$ and is at most $7/10+(3/16)/(7/10)\lt b$.

If the coefficient is negative, use $q\le T$ and $T^2-2kT\ge 1-2k$. Since $e\ge4h^2$ this gives

```math
 |w-t|^2 \ge (1-k)^2+p(p+d+3h^2/d)
 \ge 49/64+(b-d)(b+3h^2/d)>1+h^2.
```

The last inequality follows from $49/64+(b-7/10)b>1$ and $3(b-7/10)>7/10$. Both cases contradict the diameter.

## The upper threshold

Suppose $a\ge4h^2$. The [five-point angle argument](middle-distances.md) gives $\Delta\ge\varphi a$ with $\varphi=(1+\sqrt5)/2$. Thus $4\varphi h^2\le\sqrt{1+h^2}$ and consequently $h^2\lt3/16$. Indeed the inequality fails at $3/16$ and the function $r/\sqrt{1+r}$ increases with $r$.

The separation assumption and $a\le\Delta/\varphi$ now give $a\lt7/10$. For any occurring $d$ between $7/20$ and $7/10$ we have $d\ge h$. This is immediate for $h\le7/20$, and otherwise $d\ge a\ge4h^2>h$. The preceding result excludes every doubled side at $d$, so its multiplicity is at most $n$. If there is no such length, the largest length below $7/20$ is rare by the same clustering argument as before, since the upper endpoint is twice the lower one.

[Sharper window for close long lengths](shorter-pair.md) · [Checks and scope](middle-audit.md) · [Middle distances](middle-distances.md)
