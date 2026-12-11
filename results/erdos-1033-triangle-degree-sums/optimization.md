# The sharp scalar bound

Let $`y`$ be the root between $`1.46387722696`$ and $`1.46387722697`$ of

```math
P(Y)=384Y^7+1744Y^6-832Y^5-86712Y^4+379016Y^3
 -697963Y^2+617212Y-215708.
```

This is the coefficient in [Wouter CvB's Lemma 2](https://woutercvb.github.io/Erdos1033_smalloptimization.pdf#page=2). The endpoint signs are negative and positive, and $`P'`$ is positive throughout this interval. [Exact checks](check.py) use rational arithmetic.

For $`L\ge1`$ and

```math
a,c\ge0,\qquad 1+a+2c\ge y,\qquad a+c\le (y-1/2)/2,
```

the bound from [the cut argument](cut.md) is

```math
Q=Fa+c-Ua^2-Vac-Wc^2\le 1/2, \tag{1}
```

where

```math
U=2+1/L,\quad V=1+2/L,\quad W=2(L-1)^2,\quad F=2+(y-1)/L.
```

Write $`\Delta=4UW-V^2`$. This is strictly increasing for $`L\ge1`$ since both $`(L-1)^2`$ and $`(L-1)^2/L`$ increase while $`V`$ decreases. It is negative at $`3/2`$ and positive at $`1.52`$.

## Large ratios

For $`L\ge1.52`$ the unconstrained maximum, attained at

```math
a=\frac{2WF-V}{\Delta},\qquad
c=\frac{2U-VF}{\Delta},
```

is $`(WF^2+U-VF)/\Delta`$. Thus (1) is equivalent for the unconstrained problem to nonnegativity of

```math
\begin{aligned}
R(L)&=L^2\bigl(\Delta-2(WF^2+U-VF)\bigr)
\\ &=4(L-1)^2\bigl((6-4y)L-(y-1)^2\bigr)-L^2+2yL+4(y-2).
\end{aligned}
```

The discriminant of this cubic is $`4P(y)=0`$. Its leading coefficient is positive, and $`R(1.51)\lt 0\lt R(1.52)`$. Thus its only root of odd multiplicity lies between these two points. This proves (1). Moreover $`R'(1.85053)\lt0\lt R'(1.85055)`$, so there is a double root $`L_0`$ in this latter interval. Indeed a cubic with a simple root followed by a double root has its rightmost stationary point at the double root, and the other multiplicity patterns cannot have these signs.

## Smaller ratios with positive determinant

Suppose $`L\le1.52`$ and $`\Delta\gt0`$. Then $`L\gt 3/2`$. Completing a square gives

```math
4U(1/2-Q)=(2Ua+Vc-F)^2+(2U-F^2)+2(FV-2U)c+\Delta c^2.
```

Here $`L^2(2U-F^2)=(6-4y)L-(y-1)^2`$ is positive already at $`3/2`$ and increasing. Also $`L^2(FV-2U)=-2L^2+(y+1)L+2y-2`$ is decreasing on this interval and positive at $`1.52`$.

## Nonpositive determinant

For $`\Delta\le0`$ some direction has nonnegative second derivative for $`Q`$. Intersect the line in that direction through any feasible point with the compact feasible polygon. Convexity on the segment reduces the upper bound to the boundary. In this case $`1\le L\le1.52`$.

* If $`a=0`$, then $`Q\le c\le(y-1/2)/2\lt1/2`$.
* If $`c=0`$, then $`Q=2a(1-a)-a(1+a-y)/L\lt1/2`$, since equality in the first term would require $`a=1/2`$ and the deduction is then positive.
* If $`1+a+2c=y`$, put $`k=1-a`$. Then $`Q\le k(y+2-3k)/2\le(y+2)^2/24\lt1/2`$.
* On the last side $`a+c=(y-1/2)/2`$, use $`r=L-1`$ and $`\delta=(3/2-y)/2\gt0.018`$. Expanding with $`a=1/2-\delta-c`$ gives

```math
L(1/2-Q)=
r(1+2r+2r^2)c^2+
\bigl(\delta-r(1/2-3\delta)\bigr)c+
\delta(1/2+\delta+2r\delta).
```

For $`r=0`$ this is positive. For $`0\lt r\le0.52`$ the linear coefficient is greater than $`-0.42r`$. Four times the product of the quadratic and constant coefficients is at least

```math
4r^2(2+2\sqrt2)\cdot0.018\cdot0.518\gt (0.42r)^2,
```

using $`1/r+2r\ge2\sqrt2`$. Since $`c\ge0`$ this proves strict positivity.

Thus equality in (1) requires the double root and the displayed unconstrained optimizer. The [structure at equality](extremizers.md) explains how these parameters arise in the graph.
