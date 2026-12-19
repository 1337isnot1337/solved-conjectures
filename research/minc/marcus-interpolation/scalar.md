# Scalar comparison

With the notation and domain of the [entropy lemma](entropy.md), for every $r>0$ we have

```math
m\log r+b(m,l)-L_1-L_2\lt g(r).
\tag{1}
```

Here $g$ is defined in the [main proof](README.md). This page gives the analytic reductions and the error bounds for the finite integer check in [scalar.py](scalar.py). Run `python3 scalar.py` with assertions enabled.

## Tails

For fixed $m$, $b$ decreases weakly as $l$ runs from zero to $m/2$, by convexity and symmetry of the terms for $p=m-l$ and $l$. In particular $b(m,l)\le b(m,0)=(-f(m)-f(1-m))/2$. Maximizing over $m$ bounds the left side of (1) by $\log(1+r^2)/2$.

Write $r=x^2/(1+x)$, $B=r/(1+r)$, $D=x-\log(1+x)$ and $F(t)=(t/(1+t))^2\exp(-1/(t(1+t)))$, with $F(0)=0$. Then $g=2BD-2\int_0^x F$.

For $0\lt x\le1/4$, integration gives $D\ge r/2$ and

```math
\frac{2}{r^2}\int_0^x F
\le \frac{2(1+x)^2}{3x}e^{-1/(x(1+x))}\le\frac5{24}.
```

The middle expression increases there by logarithmic differentiation, and $e^{16/5}>20$ by the series through degree five. As $r\le1/20$, we get $g>r^2/2$.

For $x\ge64$, ignoring the exponential gives $\int_0^x F\le x-2\log(1+x)+1-1/(1+x)$. Also $D/(1+r)\lt1$. Therefore $g>2(\log(1+x)-2)>\log(1+x)$ since $\log65>4$. This suffices since $r\lt x$.

## A lower bound on the middle interval

Use $H=128$, mesh $1/H$ and nodes from $1/4$ to $64$. The integral starts at zero. The code uses integers in units of $1/S$ with $S=2^{64}$.

* For $1\le a/b\le2$ sum the terms $2z^j/j$ for odd $j$ from 1 to 49 with $z=(a-b)/(a+b)$, rounding each down. This costs under 26 units including the tail, since $3S/3^{51}\lt1$. Reduce larger ratios by powers of two, allowing 26 units per copy of $\log 2$ and one more for the reduced argument. For reciprocals reverse the bounds and negate.
* For $u=1/(t(1+t))$, use $e^{-u}\le(1+u/2^{30})^{-2^{30}}$, rounding the reciprocal and all 30 squarings upward. The code accumulates twice the composite trapezoidal integral using upper endpoint values at both ends of each segment.
* The absolute error for the unrounded trapezoidal integral is at most $\int|F''|/(8H^2)$ by the linear interpolation remainder kernel $(t-a)(b-t)/2$ on each segment $[a,b]$. We have
  $F'(t)=e^{-1/(t(1+t))}(1+4t+2t^2)/(1+t)^4$.
  This is the product of an increasing and a decreasing factor in $[0,1]$, hence its total variation is at most two. The allowance for twice the integral is $1/(2H^2)$.
* The second derivative in $x$ of $g(r)-m\log r$ is at most 42. Indeed $0\le B',D',D''\le1$, and $B''=2(1-3x^2-x^3)/(1+x+x^2)^3$ gives $B''D\le2$. Thus $g''\le10$ as a function of $x$ since $F'\ge0$. The remaining term contributes at most $2/x^2\le32$. Subtract $42/(8H^2)$ from the minimum nodal lower bound to cover the gaps by linear interpolation.

At each node the lower bound before the last subtraction has form $a-bm$ with $b$ increasing in node order. In `lower_lines` the middle of three successive lines can be discarded when its intersection with the first occurs at or after its intersection with the third. The code compares by cross multiplication. The surviving intersections are ordered, so the minimizing position advances monotonically. The minimum of the lines is concave in $m$, hence the chords of the rounded-down values with the interpolation allowance give lower bounds throughout.

## Entropy rectangles

Use $N=2048$. For $i/N\le m\le(i+1)/N$ it suffices to cover

```math
\max(0,(i/N-1/4)/2,i/N-1/2)\le l\le(i+1)/(2N)
```

by $d_0\le1/4$ and $p\le1/2$. Round outwards to multiples of $1/N$ and subdivide in $l$ as needed. In each rectangle use the lower endpoint of $l$ in $b$, by monotonicity at feasible points. For this fixed endpoint all positive multiples of $f$ in $6b$ lie below their chords. For $-f$ on $[a/N,(a+1)/N]$ the excess over the chord is at most $1/(8Na)$ for $a>0$ by the second derivative. At zero the exact excess maximum is $1/(eN)\lt3/(8N)$. Apply these allowances with weights 5 and 4. Thus `value` bounds six times the excess of $b$ over the middle-interval lower bound for $g-m\log r$ in scaled units.

In `penalty` take lower bounds for $p$, $3p-m=2m-3l$ and $d_0=m-2l$ at the smallest $m$ and largest $l$, clipping below at zero. Take the largest $l$ in the negative term of $6L_1$. Bound $b_0$ above by using the smallest $m$ and the lower bound on $d_0$. This works in $6L_2$ because $h_s(q)-s\le0$. The argument $q=l/(3(1-m+l))$ increases weakly in both variables, so use the two lower endpoints. Both $h_s$ values are rounded down. Including the choice $s=0$ allows zero as a lower bound for each loss. The final integer comparison is strict. A failing rectangle is bisected or raises an assertion at the last scale.

The run checks 8,160 intervals in $x$ and accepts 4,569 rectangles in $(m,l)$. Together with the tails this proves (1).
