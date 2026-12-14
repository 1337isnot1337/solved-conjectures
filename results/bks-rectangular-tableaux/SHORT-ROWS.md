# Tail estimates when the scaled width is at most four

Use [the tail notation](TAILS.md) in this document. Thus $`s=nt\gt8`$, $`0\lt t\le\tau_d`$, $`W=Lt\le4`$, $`Z=dt\le W`$, $`U=W+Z`$ and $`m=(d-1)(L-1)`$. We have $`d\ge3`$ since $`dW=s\gt8`$. Put $`p=mt`$. We will use

```math
 \frac mn\ge\frac{31}{48},\quad t\le U/64,\qquad
 p\ge\max(5.16,8-U,31(63U/64-4)).
```

Indeed $`L\ge32,\ d+L\ge64`$, $`p=s-U+t`$ and $`p=(L-1)(Z-t)`$. Throughout this proof a grid check means an outward enclosure on **whole intervals**, with the formulas given here. Run [the script](check_tail.py) using Python 3.12 and `python-flint==0.9.0`, with assertions enabled.

## Variance and derivatives

Define decreasing bounds

```math
 J(v)=\min(3.29,H(v)),\qquad
 A(v)=(2+0.468e^{-2v})e^{-v},\qquad v=63U/64.
```

Use $`J(0)=3.29`$. From (T1) and (T2), $`A_2/m\le J(v)/p`$ and $`\sum_a R_a/m\le A(v)/p`$. The mean of $`(tb)^2`$ over the remaining hooks is at most $`U^2/3`$. In fact the mean of $`b=i+j`$ is $`(L+d)/2`$ and its variance is at most $`(L^2+d^2)/12`$. The function $`x\mapsto f_2(\sqrt x)`$ is decreasing and convex. Its product $`\prod_{r\ge1}(1+x/(4\pi^2r^2))^{-2}`$ is log-convex. Hence

```math
 E/m\ge f_2(U/\sqrt3)-J(v)/p.
```

The routine `compact_scalar` checks this lower bound exceeds $`0.21`$ everywhere and $`0.45`$ for $`U\le5`$. It divides $`[0,8]`$ into 800 intervals of length $`0.01`$. For the positive term use the upper endpoint. Use the lower endpoint for $`v`$ and take the lower bound for $`p`$ above, minimizing each of its three entries separately on the interval. If $`U\gt5`$ then $`Z\gt1`$ and $`t\le1/7`$ force $`d\ge8`$, giving $`m/n\ge(7/8)(31/32)`$. Thus always $`E\ge180`$.

The derivative bounds for the [tail integral](TAILS.md) follow from

```math
 D_4\le6.2m,\quad A_4\le73/t,\quad D_3\le2m
```

by (T1), $`E\ge0.21m`$ and $`mt\ge5.16`$.

## Required loss

Write $`x=|\theta|/t`$ and $`\Delta=-\log|\phi(\theta)|=\sum_b R_b-\sum_a R_a`$. We will show

```math
 \Delta\ge 7n/1024\quad(x\ge1/2),\qquad
 \Delta\ge20n/1024\quad(x\ge1).
 \tag{S1}
```

These suffice since $`E\le m\le n`$ and $`1/t\le n/8`$. On $`1/2\le x\le1`$ the absolute contribution to (R2) is at most $`0.8\sqrt n\cdot0.5\cdot2.01 e^{-7n/1024}`$. On $`x\ge1`$ use $`|M|\le4/t`$ for a total at most $`4\sqrt{2\pi n}(n/8)^2 e^{-20n/1024}`$. Both decrease from $`n=1024`$, and their sum is below $`0.1`$.

## When xU ≤ π

As in [the outer estimates](OUTER-ARCS.md), the sine and hyperbolic sine product bounds give

```math
 R_b\ge \tfrac12\log\left(1+x^2
      \exp\left(- (0.092x^2+0.084)(tb)^2\right)\right).
```

By convexity in $`(tb)^2`$ we may use $`U^2/3`$ there to lower bound the average. If $`1/2\le x\le1`$, use also $`\sum_a R_a\le x^2 A_2/2`$, giving

```math
 \frac{\Delta}{m}\ge
 \tfrac12\log(1+x^2 R)-\frac{x^2 J(v)}{2p},\qquad
 R=\exp\left(-0.092\min(U^2,\pi^2)/3-0.028U^2\right).
```

The expression is concave in $`x^2`$. The same scalar routine checks that both endpoint values at $`x=1/2,1`$ exceed $`0.015`$ whenever $`U\le2\pi`$, using the upper endpoint in $`R`$. For $`x\ge1`$ each $`R_b`$ is at least its value at $`x=1`$ since $`xtb\le\pi`$. Use (T2) to get

```math
 \frac{\Delta}{m}\ge \tfrac12\log(1+\exp(-0.176U^2/3))-A(v)/p.
```

The program verifies that this exceeds $`0.031`$ for $`U\le\pi`$, again using the upper endpoint in the first term. Both bounds imply (S1).

## When xU ≥ π

If $`U\le1`$, apply the full-hook cosine bound in [the outer estimates](OUTER-ARCS.md). Its proof used only $`L\ge32,\ d\le L`$ and $`(L+d)|\theta|\ge\pi`$. By (O1) and the chord inequality,

```math
 \Delta/n\ge0.367\log\coth(1/2)-\pi^2/48\gt0.07 .
```

Suppose then $`U\ge1`$. Use just the first harmonic in the nonnegative series for $`R_b`$:

```math
 B=\sum_b e^{-tb},\qquad
 T_j=\frac{\sum_{i=1}^j e^{-ti+\mathrm i i\theta}}{\sum_{i=1}^j e^{-ti}},
 \qquad
 \frac{\Delta}{m}\ge
 \frac Bm (1-|T_{L-1}||T_{d-1}|)-\frac{A(v)}p .
 \tag{S2}
```

The factorization follows from $`b=i+j`$. With $`S(u)=\sinh(u/2)/(u/2)`$ continuously extended at zero, geometric summation gives

```math
 \frac Bm=e^{-U/2}\frac{S(W-t)S(Z-t)}{S(t)^2},\qquad
 |T_j|^2=\frac{1+\sin^2(j\theta/2)/\sinh^2(jt/2)}
                  {1+\sin^2(\theta/2)/\sinh^2(t/2)} .
```

For $`|\theta|\ge14/L`$ use $`|T_{d-1}|\le1`$ and

```math
 |T_{L-1}|\le\coth((W-t)/2)\frac{\sinh(t/2)}{\sin(7/L)}\le0.33.
```

Indeed $`W-t\ge31W/32`$, $`S(t)\le1.001`$ and $`\sin(7/L)\ge0.99\cdot7/L`$. The resulting upper bound increases with $`W`$ up to 4 by monotonicity of $`u\coth u`$.

For $`|\theta|\le14/L`$ the denominator of $`|T_j|^2`$ is at least $`1+0.98x^2`$ by $`|\theta|/2\le7/32`$ and $`S(t)\le1.001`$. Put

```math
 C(v)=\max(1/4,\sin(v/2)/(v/2))\quad(0\le v\le2\pi),
 \qquad C(v)=1/4\quad(v\gt2\pi),
```

with value one at zero. Then $`C(v)`$ bounds the absolute sinc ratio for all arguments at least $`v`$ in this convention, using $`|\sin z|/z\le1/(1+\pi)`$ for $`z\ge\pi`$. Thus if $`jt\ge h\ge0`$ and $`x\ge x_*\ge0`$, then

```math
 |T_j|\le\min\left(1,
 \sqrt{\frac{1+x_*^2(C(x_*h)/S(h))^2}{1+0.98x_*^2}}\right).
```

In fact the numerator ratio in the squared formula is at most $`x^2(C(x_*h)/S(h))^2`$ before adding one. The resulting fractional linear bound in $`x^2`$ decreases unless its minimum with one is identically one.

## The two-dimensional check

The routine `compact_grid(32)` covers $`0\le Z\le W\le4,\ U\ge1`$ with closed squares of side $`1/32`$. Denote lower and upper endpoints by minus and plus subscripts. Use $`t_+=U_+/64`$ and $`v_-=63U_-/64`$. Evaluate (S2) as follows.

* In $`B/m`$ use $`U_+,t_+`$ in the exponential and denominator, and $`h_W=\max(0,W_--t_+)`$, $`h_Z=\max(0,Z_--t_+)`$ for the arguments in the numerator.
* Use $`A(v_-)`$ and $`p\ge\max(5.16,8-U_+,32\sqrt{W_-Z_-}-U_+)`$. Here $`s=\sqrt{nWZ}`$.
* Use $`m/n\ge(31/32)(1-\min(1/3,W_+/8,\sqrt{W_+/Z_-}/32))`$, omitting the last term if $`Z_-=0`$. This uses $`s=dW`$ and $`1/d=\sqrt{W/Z}/\sqrt n`$.
* For large angles use the bound $`0.33`$ above. Otherwise take $`x_*=\max(x_0,\pi/U_+)`$ with $`x_0=1/2,1`$ and use the last geometric bounds with $`h_W,h_Z`$.

All 8,015 boxes pass (S1), completing the argument for this range.
