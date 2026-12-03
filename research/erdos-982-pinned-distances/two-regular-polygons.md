# Two concentric regular polygons of arbitrary orders

**Theorem.** Suppose the union of the vertex sets of two concentric regular polygons, each with at least three vertices, is in strictly convex position. Some vertex determines at least half the total number of vertices, rounded down, distinct distances. The orders, radii and relative rotation are arbitrary.

This is a restricted case of [Erdős Problem 982](https://www.erdosproblems.com/982). For context, [Sallerk's note](https://github.com/sallerk/erdos-notes/blob/main/p982/NOTE.md) investigates two staggered rings of equal order. In the proof below the larger order can be any multiple of the smaller one in the case where the relative rotation creates repeated cross distances.

## Reductions by reflection

A single circle suffices when the radii are equal, since any nonzero distance from a point on a circle occurs at most twice. Assume the radii differ. Write $m\le l$ for the two orders and $s=\pi/l$. If some vertex of the smaller polygon misses every reflection axis of the larger polygon, it determines $l$ distinct cross distances. Indeed, the perpendicular bisector of two points of the larger polygon is a reflection axis through the common center. This proves the bound in that case.

We can therefore take every vertex of the smaller polygon to lie on an axis of the larger one. The two polygons cannot have vertices on the same ray from the center. The center lies inside their convex hull, and the nearer of two such vertices would be interior. Thus the smaller polygon uses only the midpoints of angular gaps of the larger polygon. In particular $l=qm$ for an integer $q\ge1$. In angular units of $s$, the larger polygon occupies the even residues modulo $2l$ and the smaller polygon occupies one odd residue class modulo $2q$.

If the outer polygon has even order, the enclosing disk has two antipodal sample vertices, so the [two-cap argument](README.md#geometric-applications) applies.

## Midpoints closer to the center

Consider a full regular outer $l$-gon of odd order and any nonempty selection of the midgap sites at radius $r$ strictly between $R\cos s$ and $R$, where $R$ is its radius. Convexity of the original union forces this strict lower bound at any such site by the chord joining the two adjacent outer vertices. From each selected inner pin, each distance occurs at most twice, even after filling in all the missing inner sites.

To see this, follow one half-turn from the pin in angular steps $s$. The radii alternate between $r$ and $R$. Distances strictly increase at any step from an inner target to an outer one because both the angle and the target radius increase. At a step from an outer target at angle $\beta-s$ to an inner one at $\beta=2js\le\pi-s$, the difference of the squared distances divided by $r^2$ is

```math
1-t^2+2t\cos(\beta-s)-2\cos\beta, \qquad t=R/r .
```

It decreases with $t$ for $t\ge1$. At $t=1/\cos s$ it is $2\tan s\sin\beta-\tan^2s$, which is nonnegative since $\sin\beta\ge\sin s$ and $2\cos s\ge1$. The strict upper bound on $t$ proves the strict increase. Reflection in the radial axis of the pin now proves the multiplicity assertion. This covers the case of equal orders by naming the outer ring first.

## Midpoints farther from the center

There remains a full inner regular $l$-gon of radius one, with the smaller outer polygon at radius $t>1$ and at every $`q`$th midgap, where $q\ge2$. The outer order $m$ is odd by the antipodal reduction. The convexity of the triangle of consecutive angular sites at angles $-2s,0,s$, of radii $1,1,t$ respectively, imposes

```math
 t<\frac{\cos s}{\cos(2s)} .
```

Indeed the chord from angle $-2s$ to angle zero has normal at angle $-s$ and equation $x\cdot (\cos s,-\sin s)=\cos s$. The outer site following that chord must lie on its interior side. This argument only uses the oriented triple, so also applies if another vertex separates the two inner points.

Let $j=(m+1)/2$. Choose $j$ consecutive outer sites and take the angular bisector of their extreme directions. They all lie within $\pi/2-qs/2$ of this bisector. It is an axis direction of the outer polygon. If $q=2$, all its axis directions are odd multiples of $s$, so a nearest inner pin, at distance at most $s$ in angle, misses all these axes. If $q\ge3$, a nonaxis inner pin lies within $2s$ of the bisector. When the bisector is an even multiple of $s$, either neighboring inner vertex works, and when it is an odd multiple, either nearest inner vertex works. Thus the chosen outer sites lie at distinct angular distances $\theta\le\pi/2+s/2$ from this pin. Each $\theta$ is a positive odd multiple of $s$.

For $l\ge12$, the radial displacement is bounded by

```math
 t-1<\frac{3s^2}{2\cos(2s)}\le\sqrt{3}\,s^2\lt s/2.
```

Here $\cos s-\cos(2s)=2\sin(3s/2)\sin(s/2)$. The unit-circle chord $u(\theta)=2\sin(\theta/2)$ grows by more than $s/2$ from $\theta$ to $\theta+s$, because $u'(v)=\cos(v/2)>1/2$ for $0\le v\le\pi/2+3s/2<2\pi/3$. Moving the target radially outward increases its distance, by at most $t-1$. Its distance therefore lies strictly between $u(\theta)$ and $u(\theta+s)$. No inner chord length occurs in that interval, as all inner angles are even multiples of $s$. The $j$ outer sites consequently add $j$ different distances to the $\lfloor l/2\rfloor$ inner distances, as required.

The possible remaining orders with $q\ge2$, odd $m\ge3$ and $l<12$ are $(m,l)=(3,6),(3,9),(5,10)$.

- For $l=6$ take an inner pin seeing outer angles $30,90,150$ degrees. Here $1<t<\sqrt3$. The first distance is less than one and is new. The second lies strictly between $\sqrt2$ and two and can only coincide with an inner chord at $\sqrt3$, when $t=\sqrt2$. Then the third has square $3+\sqrt6>4$, giving the second new distance.
- For $l=9$ take an inner pin seeing outer angles $20$ and $100$ degrees. Here $t<\cos(20^\circ)/\cos(40^\circ)<1.23$. The first distance is between zero and the first inner chord, since $2\sin(10^\circ)+0.23<2\sin(20^\circ)$. The second lies strictly above the chord at $100$ degrees and below the chord at $120$ degrees, whose square is three. Its square is at most $1+1.23^2+2(1.23)\sin(10^\circ)<3$.
- For $l=10$ the $q=2$ choice above gives $\theta\le\pi/2$. Here $t-1<\cos(18^\circ)/\cos(36^\circ)-1<0.18$, whereas the smallest chord increase for $\theta\le\pi/2$ is $2\sin(54^\circ)-\sqrt2>0.20$. The same separation proves the claim.

The elementary numerical inequalities here also follow from the alternating sine and cosine Taylor bounds through degrees seven and eight, using $3.14159<\pi<3.14160$. This completes the two-polygon case. The argument uses a complete regular ring and gives no general reduction of a convex point set to such a ring.
