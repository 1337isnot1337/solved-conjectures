# A convex deformation excludes diameter trees with at most two internal vertices

**Theorem.** Let $`n\ge3`$ distinct points in the plane have all distances at most one. Assign each unordered pair a fixed positive weight. At any local maximum of

```math
L=\sum_{i\lt j}w_{ij}\log |z_i-z_j|,
```

the graph of pairs at distance one cannot be a star or a double star. Here a double star consists of two adjacent centers, each with one or more additional neighbors, all of them leaves. Consequently any tree occurring as the diameter graph of a maximizer in [Erdős 1045](https://www.erdosproblems.com/1045) has graph diameter at least four. The theorem concerns the **entire** graph of tight pairs, not a spanning subtree.

Rescaling by two adds a constant to the objective. For the ordered product in the original question take every weight equal to two.

## A single center

The leaves lie on the unit circle about the center. Their pairwise distances are strictly less than one. Relative to any one leaf their arguments lie strictly between $`-\pi/3`$ and $`\pi/3`$, so the total spread is less than $`2\pi/3`$. The two extremes are also less than one apart, hence the spread is less than $`\pi/3`$. Rotating an extreme outwards a little strictly increases all its distances to other leaves while keeping them below one.

## Two centers

Put the centers at 0 and 1. Write a leaf of 0 as $`X=e^{2ia}`$ and a leaf of 1 as $`Y=1-e^{-2ib}`$. Since the distances to the opposite centers are strictly between zero and one, take $`0\lt |a|,|b|\lt\pi/6`$. Direct expansion gives

```math
|X-Y|^2=1-8\sin a\sin b\cos(a+b).
```

In particular the signs of $`a,b`$ agree for every cross pair, since their distance is less than one. Both groups are nonempty. Reflecting if needed, all angles are positive.

Use a common real parameter $`u`$. Replace each sine on the first side by $`s=e^u\sin a`$ and each sine on the second by $`t=e^{-u}\sin b`$, recovering the angles by the principal arcsine. For small $`|u|`$ all sines remain in $`(0,1/2)`$. Each tight distance stays one by construction. The finitely many other distances stay strictly between zero and one by continuity.

The log distances to the opposite centers are affine in $`u`$ since the distances are $`2s`$ or $`2t`$. For two leaves on one side write their sines as $`rx,ry`$ with $`r=e^{\pm u}`$ and $`x\gt y\gt0`$. Their chord has length

```math
2r\left(x\sqrt{1-r^2y^2}-y\sqrt{1-r^2x^2}\right)
=\frac{2r(x^2-y^2)}{x\sqrt{1-r^2y^2}+y\sqrt{1-r^2x^2}}.
```

The denominator is positive and concave in $`u`$, by composition of the increasing concave square root with $`1-c e^{\pm2u}`$ for $`c\gt0`$. Its logarithm is concave. Thus the log chord is convex.

For a cross pair put $`q=st`$ (constant), $`d=s-t`$, $`h=s+t`$ and

```math
R=\sqrt{(1-s^2)(1-t^2)}=\sqrt{(1-q)^2-d^2}.
```

Then the squared distance is

```math
F=1+8q^2-8qR=(1-4q)^2+8q(1-q-R)\ge (1-4q)^2.
```

Since $`d'=h`$ and $`h'=d`$,

```math
F'=\frac{8qdh}{R},\qquad
F''=8q\left(\frac{h^2+d^2}{R}+\frac{d^2h^2}{R^3}\right).
```

The decisive estimate is $`2|d|\lt 1-4q`$. For $`s\ge t`$ the difference is $`(1-2s)(1+2t)\gt0`$, and the other case interchanges them. Also $`R\gt 3/4`$ and $`q\lt1/4`$. It follows that

```math
\frac{8qd^2}{R}\le \frac23(1-4q)^2\lt F,\qquad
FF''-(F')^2\ge\frac{8qh^2}{R}\left(F-\frac{8qd^2}{R}\right)\gt0.
```

Thus every cross log distance is strictly convex. At least one cross pair exists, so $`L`$ is strictly convex along a two-sided feasible motion. One of the two nearby configurations at $`\pm u`$ has larger objective than at zero. This completes the proof.

## Reach of the argument

The motion scales chords measured from a common spoke in each of two fans. With three or more internal vertices, distinct fans have different reference spokes. Convexity of the distances across nonadjacent fans does not follow from this calculation. In particular this leaves longer caterpillars and the odd-cycle branch of the [original question](README.md) open.
