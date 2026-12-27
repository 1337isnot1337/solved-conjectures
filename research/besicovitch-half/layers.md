# Mass and distance to the complement

Suppose $`X`$ is the support of a nonzero Radon measure in the plane with $`\mu(B(x,r))\ge cr`$ for $`x\in X`$ and $`r>0`$, and $`\mu(E)\le\operatorname{diam} E`$ for all bounded Borel sets. Balls are open.

Let $`5/4<c<2`$. For every nonempty compact relatively open $`A\subset X`$, put $`g(A)=\operatorname{dist}(A,X\setminus A)`$. This is positive and finite, since $`X`$ is closed and unbounded. Then

```math
\frac{\mu(A)}{g(A)}
\ \ge\ c\min\left(3,\frac{3+\sqrt{41-16c}}{4(2-c)}\right).
\tag{1}
```

For instance the right side exceeds four at $`c=1.37`$. In that case for each $`x\in X`$ and $`t>0`$, some finite chain from $`x`$ in steps shorter than $`t`$ ends at distance greater than $`2t`$ from $`x`$. Indeed the class reachable by such chains is both open and closed in $`X`$, with gap at least $`t`$ if bounded. Its diameter then exceeds $`4t`$ by (1).

## Two outer balls

Assume such sets $`A`$ exist, and let $`\beta`$ be the infimum of the ratios in (1) for this measure. For an individual $`A`$, express lengths and masses in units of $`g(A)`$. Write $`M`$ for its mass and $`D`$ for its diameter in these units. Thus $`\beta\le M\le D`$, and every nonempty compact relatively open subset has mass at least $`\beta`$ times its own gap in the scaled space.

Choose a diametral pair $`p,q`$ in $`A`$. Since $`A`$ is nonempty and relatively open it has positive mass. Disjoint balls at $`p,q`$ with radii $`\min(1,D/2)`$ have all their mass on $`A`$. This rules out $`D\le2`$ and shows $`M\ge2c`$. Write

```math
f=M/c-2,\qquad h=D-2-2f .
```

Take a sequence with $`M\to\beta`$. Suppose $`\beta<3c`$. Then $`0\le f<1`$ eventually. If $`h\le0`$ then $`D\le 2+2f`$. Consider the case $`h>0`$.

Each point of $`A`$ is within $`1+f`$ of $`p`$ or $`q`$. Otherwise an additional disjoint ball of radius slightly above $`f`$ and at most one, together with the unit balls about $`p,q`$, gives mass greater than $`M`$. The two closed covering balls are disjoint. Write $`P,Q`$ for the corresponding parts of $`A`$, separated by at least $`h`$. For $`x\in P`$ set $`r(x)=|x-p|-1`$, and for $`x\in Q`$ set $`r(x)=|x-q|-1`$. Let $`a=\max_P r`$ and $`b=\max_Q r`$.

We have $`a+b>f`$ eventually whenever $`h>0`$. Otherwise along a subsequence the distance between the two parts is at least

```math
D-2-a-b\ge M-2-f=(c-1)(2+f)\ge2(c-1)>1/2 .
```

Each has gap in $`X`$ at least $`\min(1,2(c-1))`$ and hence their total mass is bounded away from $`\beta`$ on the high side. This contradicts $`M\to\beta`$.

## The two inner pieces

For $`x,y\in A`$ with $`r(x)+r(y)>f`$ we have

```math
|x-y|\le f.
\tag{2}
```

Indeed both radii are positive and at most $`f`$. If the distance were larger than $`f`$, one could shrink these radii proportionally to have sum greater than $`f`$ and at most the distance. These two balls avoid both outer unit balls since $`r`$ measures distance to the nearer of the outer balls. This gives too much mass on $`A`$.

Define

```math
P'=\{x\in P:r(x)>f-b\},\qquad
Q'=\{y\in Q:r(y)>f-a\}.
```

Both are nonempty since $`a+b>f`$. For any $`x\in P'`$ choose $`y\in Q`$ with $`r(y)=b`$. Then by (2),

```math
r(x)\ge D-2-b-f=f-b+h.
```

Thus $`P'`$ has distance at least $`h`$ from $`P\setminus P'`$, and the same applies to $`Q'`$ and $`Q\setminus Q'`$. The two pieces $`P',Q'`$ are at distance at least $`h`$ from each other and at most $`f`$ by (2) applied to maximizers. In particular $`h\le f<1`$. Both pieces are compact and relatively open in $`X`$, with gaps at least $`h`$. Each has mass at least $`\beta h`$. They also miss the two open unit balls. Therefore

```math
2\beta h\le M-2c=cf .
```

It follows that eventually $`M\le D\le 2+2f+cf/(2\beta)`$, also valid when $`h\le0`$. Write $`z=\beta/c`$. Passing to the limit gives

```math
cz\le 2z-\frac32-\frac1z,\qquad
(2-c)z^2-\frac32z-1\ge0 .
```

Taking the positive root proves (1) when $`\beta<3c`$. The other case is immediate.

The infimum need not be attained for this argument. A lower bound on the ratio alone does not exclude a separated support.
