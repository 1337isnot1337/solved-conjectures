# One exceptional vertex in a singleton tournament

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** Suppose all present letters occur once. If deleting one vertex of the tournament leaves a transitive tournament, the tournamented major-index polynomial is symmetric and unimodal. The exceptional vertex may have any pattern of wins and losses. In particular the strongly connected component containing it can be arbitrarily large.

As in [Bressoud and Goulden, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14), score a descent when the later letter beats the earlier letter in the two-letter word. On singletons, reversing orders shows that the same polynomial $`F`$ counts **forward** arcs. This is the convention used below. We use [an exact finite certificate](check_apex.py) and analytic bounds with explicit constants. See the [source and check record](apex-sources.md).

## The central bonds

For $`s+1`$ vertices put $`D=s(s+1)/2`$. Write $`F_j`$ for the coefficient of degree $`j`$, and $`\Delta f(j)=f(j)-f(j-1)`$ for the backward difference of a sequence extended by zero. Reversal gives $`F_j=F_{D-j}`$. We prove $`\Delta F(j)\ge0`$ for $`1\le j\le D/2`$ by induction on the order, starting with one vertex.

Grouping orders by first vertex gives

```math
 F=\sum_i q^{d_i} F_{-i},
```

where $`d_i`$ is its outdegree. Each child is in the same class and is symmetric about $`(D-s)/2`$. Thus every summand has the required sign at $`2j-1\le D-s`$, including equality by symmetry. We have only to treat

```math
 D-s\lt 2j-1,\qquad 2j\le D,\qquad d=D-2j+1\in[1,s).
```

Here and below a polynomial and its sequence of coefficients are denoted by the same letter when convenient.

## The effect of the exceptional vertex

Number the ordinary vertices from zero so that a larger label beats a smaller one. Let $`U`$ be the ordinary vertices beaten by the exceptional vertex, $`u=|U|`$. Reversing all arcs preserves the polynomial, so relabeling allows $`u\le s/2`$. Write

```math
 M_b=\prod_{i=1}^b(1+q+\cdots+q^{i-1}),\qquad W_k=M_k M_{s-k}.
```

The first is the inversion enumerator of the transitive order by successive insertions. Fix the set $`S`$ of $`k`$ labels preceding the exceptional vertex. There are $`c(S)`$ forward arcs from $`S`$ to its ordinary complement. The polynomial for these orders is

```math
 q^{c(S)+X(S)} W_k,\qquad X(S)=u+k-2|S\cap U|.
```

The within-side orders are free. Ignoring the exceptional vertex therefore gives $`\sum_{|S|=k}q^{c(S)}W_k=M_s`$ for each $`k`$.

At the specified bond use the linear operation

```math
 H_d f(y)=\Delta f(y)-\Delta f(y+d).
```

It gives $`H_d F(j)=2\Delta F(j)`$. Complementary sets $`S`$ and $`S^c`$ give reflected summands by reversing orders. Their contributions to $`H_d F(j)`$ coincide. We can sum over $`0\le k\le s/2`$ with weight two, except for weight one when $`2k=s`$.

Choose $`e_k`$ to be the nearest integer to $`u+k-2ku/s`$, rounding halves up. Let $`L_k`$ bound $`\max_y|\Delta H_d W_k(y)|`$. Translate $`H_d W_k`$ by the integer shift $`e_k`$ in place of $`X(S)`$, paying at most $`L_k|X(S)-e_k|`$ for this replacement. Summation over $`S`$ bounds the contribution of size $`k`$ below by

```math
 H_d M_s(j-e_k)-L_k B_k,\qquad
 B_k=\sum_a \binom ua\binom{s-u}{k-a}|u+k-2a-e_k|.
 \tag{1}
```

Crucially, the distribution of $`X`$ is sufficient here. We have made no independence assumption between $`X(S)`$ and the cross count $`c(S)`$. Telescoping gives the useful bound $`L_k=d\max_y|\Delta^3 W_k(y)|`$. Using the third difference is possible because we first paired the bond and its reflection.

## The finite certificate

The [checker](check_apex.py) uses the following two calculations.

- For $`0\le s\le16`$ it evaluates the first-vertex recurrence on every binary string encoding $`U`$. An ordinary vertex $`i`$ has outdegree $`i+1-\mathbf{1}_{i\in U}`$ and deletion removes its bit. The exceptional vertex contributes $`q^u M_s`$. The code evaluates at $`q=2^{56}\gt 17!`$, so the digits are the exact coefficients without carries. It checks all first-half differences.
- For $`17\le s\le127`$ it checks strict positivity of the weighted sum of (1) throughout the central range, for every $`0\le u\le s/2`$. Through $`s=20`$ it uses the exact maximum $`|\Delta H_d W_k|`$ and from $`s=21`$ the telescoping bound. The step from $`W_k`$ to $`W_{k+1}`$ multiplies by $`(1-q^{k+1})/(1-q^{s-k})`$. All operations use integers.

## Bounds for all remaining orders

Suppose $`s\ge128`$. Normalize $`M_s,W_k`$ by their values at one and denote the mass functions by $`p,w_k`$, respectively. Put $`\mu=s(s-1)/4`$. We will prove

```math
\begin{aligned}
 2p(y)-p(y-1)-p(y+1) &\ge 35s^{-9/2}
   &&\text{if } |y-\mu|\le s,
 \\ \max_y|\Delta^3 w_k(y)| &\le s^{-6}(826 A(k/s)+50),
   && A(x)=(x^3+(1-x)^3)^{-2}.
\end{aligned}
\tag{2}
```

Here is how these bounds give the desired signs. The first term of (1), divided by $`s!`$, is a sum of $`d`$ central second differences with the sign as in (2), at the integers from $`j-e_k`$ to $`j+d-1-e_k`$. They lie within $`s`$ of $`\mu`$ by the bond bounds and $`0\le e_k\le s`$. For a uniform $`k`$-set, the count in $`U`$ is hypergeometric. Thus

```math
 \frac{B_k}{\binom sk}\le
 \left(\frac{4k(s-k)u(s-u)}{s^2(s-1)}+\frac14\right)^{1/2}
 \le 0.51\sqrt s.
```

The first step is Cauchy–Schwarz with the variance and rounding error. Also the average of $`A(k/s)`$ over $`k=0,\ldots,s`$ is at most seven. Indeed $`A`$ increases up to its maximum 16 and then decreases. Comparing the two sides with the integral, leaving aside one maximal sample, gives a sum at most

```math
 16+s\int_0^1 A(x)\,dx
 =16+s\left(2+\frac{8\pi}{3\sqrt3}\right)
 \le 7(s+1).
```

For an odd $`s`$ the two maximal samples are equal and the intervening interval dominates either one. Since $`W_k(1)\binom sk=s!`$ and the bounds are symmetric in $`k,s-k`$, the weighted sum of (1) divided by $`(s+1)!`$ is at least

```math
 d s^{-9/2}\left(35-\frac{0.51(826\cdot 7+50)}s\right)>0.
```

This proves the theorem subject to (2).

## Fourier estimates

Write $`\Psi_b`$ for the centered characteristic function of the probability law from $`M_b`$. Its factors are

```math
 f_i(t)=\frac{\sin(it/2)}{i\sin(t/2)},\qquad 1\le i\le b.
```

The index $`i`$ here is an integer. On $`0\le t\le 2\pi/b`$ the product is nonnegative and bounded by $`\exp(-v_b t^2/2)`$, where

```math
 v_b=\sum_{i=1}^b(i^2-1)/12=b(2b^2+3b-5)/72.
```

Indeed in Euler's product for $`\sin x/x`$, dividing the factors for $`it/2`$ by the corresponding factors for $`t/2`$ and using $`1-z\le e^{-z}`$ gives this bound. Equivalently all the higher even terms in the logarithmic expansion of the quotient have nonpositive coefficients. Take $`\Psi_0=1`$. For the product $`\Psi_k\Psi_{s-k}`$ the exponent uses $`v_k+v_{s-k}\ge(k^3+(s-k)^3)/36`$, since $`3(k^2+(s-k)^2)\ge 5s`$.

For $`b\ge64`$ and $`2\pi/b\le t\le\pi`$, we have $`\sin(t/2)\ge\sin(\pi/b)\ge3/b`$. Bound $`|f_i(t)|`$ by the smaller of one and $`b/(3i)`$. Comparing a right sum with its integral gives

```math
 |\Psi_b(t)|\le
 \exp\left(-b\int_{1/3}^1\log(3x)\,dx\right)
 \le \exp(-0.43b).
 \tag{3}
```

Set $`b=\max(k,s-k)`$. By Fourier inversion each difference contributes a factor of absolute value $`2\sin(t/2)`$ on the positive half, and we use evenness of the absolute value for the negative half. Thus with $`V=(k^3+(s-k)^3)/36`$,

```math
 \max_y|\Delta^3 w_k(y)|
 \le \pi^{-1}\int_0^\infty t^3 e^{-Vt^2/2}\,dt+8e^{-0.215s}
 =\frac{2}{\pi V^2}+8e^{-0.215s}.
```

This gives the second bound of (2), since $`8s^6 e^{-0.215s}\lt50`$ at 128 and decreases thereafter.

For the first bound let $`a=s^{3/2}/6`$. On $`0\le t\le4/a`$ every $`x=it/2`$, $`1\le i\le s`$, lies in $`[0,1.1]`$. Euler's product and $`-\log(1-z)\le z+z^2/(2(1-z))`$ give

```math
 -\log\frac{\sin x}{x}
 \le\left(1+\frac{x^2}{2(\pi^2-x^2)}\right)\frac{x^2}{6}
 \le 1.07\,x^2/6.
```

Dropping the denominators $`\sin(t/2)/(t/2)`$ in the product of sinc ratios now gives $`\Psi_s(t)\ge e^{-1.09a^2t^2/2}`$, since $`1.07(1+3/(2s)+1/(2s^2))\le1.09`$. On this interval $`4\sin^2(t/2)\ge0.999t^2`$. It lies inside $`[0,2\pi/s]`$, where $`0\le\Psi_s(t)\le e^{-a^2t^2/2}`$.

The centered negative second difference is

```math
 \pi^{-1}\int_0^\pi 4\sin^2(t/2)\,\Psi_s(t)\cos((y-\mu)t)\,dt .
```

Up to $`2\pi/s`$ write the cosine as $`1-(1-\cos)`$. For the positive term keep only the interval up to $`4/a`$. In the subtraction use $`1-\cos((y-\mu)t)\le s^2t^2/2`$. Apply (3) to the remaining tail. Substituting $`z=at`$ gives the lower bound

```math
 \frac{1}{\pi a^3}\left(
 0.999\int_0^4 z^2 e^{-1.09 z^2/2}\,dz
 -\frac{18}{s}\int_0^\infty z^4 e^{-z^2/2}\,dz
 \right)-4e^{-0.43s}.
```

The first integral is at least $`\sqrt{\pi/2}(1.09^{-3/2}-0.002)`$ by bounding the omitted tail by $`(4+1/4)e^{-8}`$ via integration by parts. The second equals $`3\sqrt{\pi/2}`$. This gives more than $`35s^{-9/2}`$ at $`s=128`$, and after multiplication by $`s^{9/2}`$ the stated lower estimate is increasing. This finishes (2).
