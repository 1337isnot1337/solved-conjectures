# A sharp inequality from one neighborhood

**Partial theorem for [Erdős problem 1033](https://www.erdosproblems.com/1033), 12 December 2026.** We reduce the global lower bound to finding a vertex whose nonneighbors satisfy a single edge-count inequality. The neighborhood itself can have edges. We need no common-neighbor condition for edges among the nonneighbors. The unrestricted problem in [issue 1361](https://github.com/1337isnot1337/solved-conjectures/issues/1361) remains open here.

Use the [optimized butterfly constant](optimization.md) $`y=1.463877226961\ldots`$. Give each vertex mass $`1/n`$, divide degrees by $`n`$, and let $`d_S(i)`$ be the resulting degree of $`i`$ into $`S`$. Write $`d`$ for full degree. Integrals denote sums with the indicated mass. Thus the integral of the degree is twice the edge count divided by $`n^2`$.

## Theorem

Suppose every triangle has degree sum at most $`y`$. Take a vertex $`v`$ with neighborhood $`A`$, let $`B`$ be the complement of $`A`$ **including** $`v`$, and put
```math
p=d(v),\qquad D=\max_{i\in A}d(i),\qquad t=(y-D)/2 .
```

Assume $`D\ge 1/2`$. If
```math
\int_B d_B\ \le\ \int_B \big(\min(p,t)-d_A\big)_+, \tag{1}
```
then the graph has at most $`n^2/4`$ edges. Here $`s_+=\max(0,s)`$.

For instance, (1) holds if the vertices incident with edges inside $`B`$ have average full degree at most $`\min(p,t)`$. In fact their total internal degree is then at most the sum of $`\min(p,t)-d_A`$ over them. No individual bound on those degrees is necessary.

The inequality is tight in the [four-class limiting example](extremizers.md). Choose $`v`$ in the class of degree about $`0.498222`$. Its neighborhood consists of the maximum and minimum classes. On the remaining two classes the internal degrees are zero and $`t-d_A`$, respectively, and (1) is an equality. The maximum and minimum classes are joined by a positive density of edges, so the neighborhood used here contains edges.

## Deficits

Put $`k=1-p`$, $`z=D-k`$ and
```math
u=\frac{2D+p-y}2,\qquad g=p-t,\qquad
e(i)=D-d(i)\quad(i\in A),\qquad
E=\int_A e,\quad F=\int_B(p-d).
```

For $`j\in B`$ put $`m(j)=p-d_A(j)`$. Then (1) is equivalent to
```math
F\ge \int_B\min(m,g_+).
```
In particular $`F\ge0`$. The desired conclusion is
```math
E+F\ge T,\qquad
T=p(D+k)-1/2=pz-2(p-1/2)^2. \tag{2}
```
This follows immediately if $`z\le0`$. From now on $`z\gt0`$, so $`2u=D+1+z-y\gt0`$. Every edge $`ij`$ inside $`A`$ completes a triangle with $`v`$, hence
```math
e(i)+e(j)\ge2u.
```
A vertex in $`A`$ attaining $`D`$ has neighbors of mass at least $`z`$ in $`A`$, so $`E\ge2uz`$.

If $`g\le0`$, put $`L=y-1-z`$. We have $`p\le L\lt1/2`$ and $`D=1+z-p`$. The mean degree is bounded by
```math
pD+pk-2uz=D(1-D)+p(1-p)+zL .
```
For fixed $`z`$ this last expression increases with $`p`$ up to $`L`$, since both $`p`$ and $`1-D=p-z`$ are below $`1/2`$. At $`p=L`$ it is $`D(1+L-D)`$ with $`2L+D=y`$, hence at most $`(2+y)^2/24\lt1/2`$.

## How missing edges across the cut pay for internal edges

Assume $`g\gt0`$. Let $`V`$ be the subset of $`B`$ where $`m\ge g`$, with mass $`w`$, and put $`J=\int_{B\setminus V}m`$. Then $`F\ge gw+J`$. We claim
```math
E+J\ge p\,c(w), \qquad
c(w)=
\begin{cases}
z & 0\le w\le4(u-z),
\\ u-\dfrac{w^2}{8(w-2(u-z))} & \max(0,4(u-z))\le w\le 4u,
\\ \dfrac{2uz}{w-2(u-z)} & w\ge4u .
\end{cases} \tag{3}
```
Use the first case at $`w=0`$ if $`u=z`$. The other boundaries agree. An interval with negative upper endpoint is empty.

Write $`c=c(w)`$. Equivalently $`c`$ is the largest number with $`0\le c\le\min(z,u)`$ and
```math
(2z+w-2u)c\le 2uz+s(w-4u)+2s^2
\qquad(0\le s\le\min(z,u)). \tag{4}
```
Indeed the minimizing $`s`$ on the right is $`u-w/4`$ clipped to the interval. If it is $`z`$, then $`c=z`$ works even when $`2z+w-2u\le0`$. At an interior minimum the quotient is the middle formula in (3), at most $`u`$ and at most $`z`$ by testing $`s=z`$ when $`z\le u`$. At zero it gives the last formula. For nonnegativity of the middle formula, on its interval the denominator is positive except for the specified removable case. The numerator after clearing it is a concave quadratic in $`w`$ with nonnegative endpoint values.

Define a nondecreasing function $`\phi`$ first on $`[0,u]`$ by
```math
\phi(s)=-\frac{c-s}{z-s}\quad(0\le s\lt c),\qquad
\phi(s)=0\quad(c\le s\le u).
```
Extend it by $`\phi(2u-s)=-\phi(s)`$ on $`[u,2u]`$ and constantly above $`2u`$. Its absolute value is at most one. We have
```math
s+(s-z)\phi(s)-w\phi(s)_+\ge c\qquad(s\ge0). \tag{5}
```
For $`s\le u`$ this is the definition. At the reflected point $`2u-s`$ with $`s\lt c`$, multiply by $`z-s`$ to get exactly (4). On the remaining middle interval $`\phi`$ is zero, and above $`2u`$ the expression increases.

For $`i\in A`$ let $`q(i)=d_A(i)`$ and $`b(i)=k-d_B(i)`$. Then $`q=z-e+b`$. Every internal edge has nonnegative sum of its two $`\phi(e)`$ values, so $`\int_A q\phi(e)\ge0`$. Consequently
```math
\int_A(e-z)\phi(e)\le\int_A b\phi(e)\le w\int_A \phi(e)_+ + J .
```
For the last inequality count the missing pairs separately according to whether their endpoint in $`B`$ belongs to $`V`$. Integrating (5) proves (3).

## The scalar conclusion

We know
```math
 E+F\ \ge\ gw+\max\{p\,c(w),2uz\}. \tag{6}
```

First take $`w\ge4u`$. Put $`x=pz/(w-2(u-z))`$, so $`0\lt x\le p`$. Set $`X=\max(x,z)\le p`$. The right side of (6) is at least
```math
 2uX+g\left(\frac{pz}{X}+2(u-z)\right).
```
The parenthesis is positive since it equals $`w`$ for $`X=x`$ and $`p+2(u-z)=2-y`$ for $`X=z`$. If $`X\le g`$, the expression is at least $`pz+2X(2u-z)\ge T`$, using $`2u-z=D+1-y\gt0`$.

If $`X\gt g`$, use the [sharp scalar bound](optimization.md) with
```math
 a=p-X,\qquad c'=X-g,\qquad R=X/(X-g).
```
Here $`R`$ is the ratio called $`L`$ there. The domain conditions hold because $`a+c'=t\le(y-1/2)/2`$ and $`1+a+2c'-y=X-z\ge0`$. Direct expansion gives
```math
\begin{aligned}
 p(D+k)-2uX-g\left(\frac{pz}{X}+2(u-z)\right)
 &= 2a(1-a)+(1-a)c'
   -\frac{a(X-z)}{R}-2(R-1)^2(c')^2
 \\ &\le 1/2 .
\end{aligned}
```
This proves (2) for $`w\ge4u`$.

It remains to bound $`gw+p\,c(w)`$ for $`0\le w\le4u`$. The first piece of (3) gives at least $`pz`$. On the middle piece the function is concave, since the second derivative of $`c`$ is
```math
-\frac{(u-z)^2}{(w-2(u-z))^3}.
```
For $`u=z`$ the formula is linear by continuity. At its left endpoint we have either $`c=z`$ or $`w=0`$ and $`c=u`$. In the latter case $`p(D+k)-pu=p(2+y-3p)/2\le(2+y)^2/24\lt 1/2`$.

At $`w=4u`$ the previous argument already proves $`gw+p\,c(w)\ge T`$ if $`x\ge z`$. Otherwise $`p\lt 2(u+z)`$, so
```math
4ug+p\,c(4u)-T
=4ug-\frac{p z^2}{u+z}+2(p-1/2)^2
\ge 4ug-2z^2+2(p-1/2)^2 .
```
Write $`\delta=3/2-y`$ and $`b=1/2-p`$. The last expression equals $`(3\delta-b)z+\delta^2+b^2`$. This is positive for $`b\le3\delta`$. For larger $`b`$, use $`z\le p=1/2-b`$ to lower-bound it by
```math
2b^2-(1/2+3\delta)b+3\delta/2+\delta^2.
```
Its discriminant is $`1/4-9\delta+\delta^2\lt0`$ since $`0.036\lt\delta\lt0.037`$. This checks both endpoints and proves the theorem.

## Scope and checks

The proof is an author's argument using the earlier [cut optimization](optimization.md). The [exact calculation checks](check_neighborhood.py) address the scalar identities and boundary cases. No independent review or Lean verification is claimed. Establishing (1) for some eligible vertex in every putative counterexample, or excluding counterexamples in which (1) fails everywhere, is the remaining step in this approach.
