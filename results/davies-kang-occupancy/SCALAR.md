# The scalar estimate for the comparison of squares

The [bipartite argument](SQUARES.md) uses one triple of coefficients at each vertex. It is important that these coefficients do not depend on the activity or vacancy of a particular neighbor.

**Lemma.** Let $z\ge1$, $0\le p\le1-1/z$, $R>0$ and $h=1+\log z-p/2$. There are $C,D,F\ge0$ depending only on these parameters with

```math
CR+Dh\le 1-\frac1{(1+R)^2},\qquad 2F\le C. \tag{1}
```

For every $y>0$ and $0\lt d\lt1$ satisfying $`(1+y)d\le z`$, put

```math
\ell=\log(1+y),\quad v=\frac z{1+y},\quad
\beta=\frac{y(1-d)}z,\quad \alpha=\frac{yd}z,\quad
t=\frac{1-d}{v},\quad \rho=(1-1/v-p)_+ .
```

Then the same coefficients satisfy

```math
\beta\left(\frac1{(1+t)^2}+\frac d{1+t}\right)
\le C\beta+D\ell+F\alpha\rho. \tag{2}
```

## Two logarithmic estimates

Write $`\psi=\ell/(1-\exp(-\ell))`$. We will use

```math
\psi\ge1,\qquad
4\psi-3(1+\ell)>3/20,\qquad
\psi-\ell+\log\psi\ge1. \tag{3}
```

The first is immediate. For the next, set $s=\ell/2$, so $`\psi=s+s\coth s`$. We have $`(s/\sinh s)^2\ge 1-s^2/3`$. Indeed the series for $`\sinh^2 s=(\cosh(2s)-1)/2`$ starts with $s^2$ and successive coefficients of even powers have ratio at most $1/3$. Compare with the geometric series if $s^2\lt3$. For larger $s$ the inequality is automatic. Therefore $`s\coth s\ge\sqrt{1+2s^2/3}`$, giving

```math
4\psi-3(1+\ell)\ge4\sqrt{1+2s^2/3}-2s-3
\ge\sqrt{10}-3>3/20.
```

The second inequality follows by squaring $`4\sqrt{1+2s^2/3}\ge 2s+\sqrt{10}`$. Finally $`\psi-\ell+\log\psi=s\coth s+\log(s/\sinh s)`$ has limit one at zero and derivative $`1/s-s/\sinh^2 s\ge0`$ with respect to $s$.

Define

```math
J=1+\frac{v-d}{4},\qquad H=4\psi J-3h .
```

Since $d\le v$, we have $J\ge1$. We claim

```math
H>-3/10,\qquad H\ge-3\rho/2,\qquad
H\lt0 \Longrightarrow v>1 \text{ and } d>7/10 . \tag{4}
```

If $v\le1$ then $`h=1+\ell+\log v-p/2\le1+\ell`$, so $H>0$ by (3). For $v\ge1$ put

```math
K=(3+v)\psi-3(1+\ell+\log v),\qquad
H=K+(1-d)\psi+3p/2.
```

The minimum of $K$ over all positive $v$ with $\ell$ fixed occurs at $v=3/\psi$. Thus

```math
K\ge 3(\psi-\ell+\log\psi-\log 3)\ge3(1-\log3)>-3/10.
```

This already gives the first and last claims in (4). For the other claim we show $`K+3(1-1/v)/2\ge0`$. This follows at once if $v\ge5/4$. On $1\le v\le5/4$ the expression is at least

```math
3/20+(v-1)-3\log v+3(1-1/v)/2
```

by (3). This lower bound is decreasing there, by differentiation, and positive at $5/4$ using $`\log(5/4)\lt9/40`$. Both logarithmic comparisons here are elementary. The exponential series through degree five at $11/10$ exceeds three, and that through degree two at $9/40$ exceeds $5/4$. Adding $3p/2$ now proves (4).

## A rational upper bound

Choose the following constants, using only $R$.

| Range | $`\kappa`$ | $F$ |
| --- | --- | --- |
| $`0\lt R\lt1/2`$ | $3/4$ | $1/5$ |
| $`R\ge1/2`$ | $11/16$ | $0$ |

Let $`T=\kappa\beta h/\ell=\kappa t h/\psi`$. We first prove

```math
\beta\left(\frac{1}{(1+t)^2}+\frac{d}{1+t}\right)
\le\frac{2\beta}{(1+T)^2}+F\alpha\rho. \tag{5}
```

Because $`1-d(1+t)=t(v-d)`$ and $`1-2u\le(1+u)^{-2}`$ for $u\ge0$,

```math
\frac{1+d(1+t)}{(1+t)^2}
=\frac{2(1-t(v-d)/2)}{(1+t)^2}
\le\frac{2}{(1+t)^2(1+t(v-d)/4)^2}
\le\frac{2}{(1+tJ)^2}.
```

When $H\ge0$ we have $T\le tJ$ for both values of $\kappa$. Even when $H\lt0$, (4) gives

```math
\frac{3h}{4\psi}\le J+\frac{3}{40\psi}\le\frac{43}{40}J .
```

Since $11/16\lt30/43$, this proves $T\le tJ$ in the entire second range.

It remains to consider $H\lt0$ and $\kappa=3/4$. Now (4) implies

```math
T-tJ\le 3t\rho/(8\psi),\qquad
t\lt3/10,\qquad \beta/\alpha\lt3/7.
```

The derivative of $`2/(1+s)^2`$ on the nonnegative axis has magnitude at most four. Thus the extra term needed in (5) is at most $`3\beta t\rho/(2\psi)\le(27/140)\alpha\rho\le F\alpha\rho`$.

## A tangent independent of the neighbor

For $`f(s)=2s/(1+s)^2`$ put

```math
\tau=\min(1,\kappa R),\qquad
C=\frac{2(1-\tau)}{(1+\tau)^3},\qquad
D=\frac{4\tau^2}{(1+\tau)^3\kappa h}.
```

The function $f$ is concave on $[0,1]$ and decreasing beyond one. Its tangent at $\tau$ has nonnegative slope $C$ and bounds it from above on the whole nonnegative axis. Hence

```math
f(T)\le CT+D\kappa h.
```

Multiply by $`\ell/(\kappa h)`$ and use (5) to obtain (2). In the first range $\tau\lt3/8$, so $`C\ge640/1331>2/5`$. Otherwise $F=0$. Thus $2F\le C$.

Finally, when $\kappa R\le1$,

```math
CR+Dh=\frac{2R}{(1+\kappa R)^2}
\le\frac{R(2+R)}{(1+R)^2}.
```

To check the inequality, subtract $`2(1+R)^2`$ from $`(2+R)(1+\kappa R)^2`$ and divide by $R$. The result is

```math
4\kappa-3+(2\kappa^2+2\kappa-2)R+\kappa^2 R^2.
```

For $\kappa=3/4$ every coefficient is nonnegative. For $\kappa=11/16$ the expression is increasing on the positive axis and equals $29/1024$ at $R=1/2$. When $\kappa R\ge1$, the left side $CR+Dh$ stays constant at $1/(2\kappa)$ and the required right side is increasing. This completes (1) and the lemma.
