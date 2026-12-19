# Area and arclength stability at odd orders above 64

We prove quantitative necessary conditions for every maximizer of the
planar distance product of diameter two. These estimates use the
[weighted circle inequalities](weighted-circle.md). They are a partial
result on [Erdős 1045](https://www.erdosproblems.com/1045). They do not
by themselves force a regular polygon.

## The estimates

Suppose $`n\ge65`$ is odd. Let $`K`$ be any inclusion-maximal diameter-two
completion of the points of a maximizing configuration. Its perimeter
is $`2\pi`$. Parametrize the boundary counterclockwise by arclength and
let $`t_i`$ be the successive arclengths of the vertices. Put

```math
h=\pi/n,\qquad p=1-1/n,\qquad
a=\frac{n\log n-\sum_{i\ne j}\log|e^{it_i}-e^{it_j}|}{n^2}.
```

Use the center at which the first harmonic of the support function
$`1+f`$ vanishes. Write $`d\sigma`$ for normalized angular measure.
Then

```math
a\lt 0.4h^2,\qquad
X=\int (f'^2-3f^2)\,d\sigma\lt 2.2h^2.
\tag{1}
```

In particular

```math
1-\frac{\mathop{\mathrm{area}}(K)}{\pi}
\lt \frac{44}{15}h^2,\qquad
\int f'^2\,d\sigma\lt 3.3h^2,
\qquad
\max_i(t_{i+1}-t_i)\lt 7.63h .
\tag{2}
```

The first two conclusions follow from the support area formula and
the absence in $`f`$ of frequencies of absolute value below three. Indeed
$`\int f^2\,d\sigma\le X/6`$.
For the last bound put $`r_i=(t_{i+1}-t_i)/(2h)`$.
By [equation (3) and its proof](thousand.md), the index mean of
$`(r_i-1)^2`$ is at most $`2na`$, using the factor $`n-1`$ in the
[original line identity](transport.md). Thus $`r_i\le1+n\sqrt{2a}`$.
This estimate on the gaps concerns arclength along the completion.

## 1. The curve and its radial moment

Existence and constant width of $`K`$, the location of the vertices
on its boundary and the support identities follow from
[Sections 1 and 2 of the area proof](large-orders.md).
The function $`f`$ changes sign under a half-turn. It has Lipschitz
first derivative. Set $`H=1+f`$ and $`v_0=f+f''`$, so $`|v_0|\le1`$.
Write $`Z(t)`$ for the position on the curve in arclength coordinates.
The arclength map $`t=t(\phi)`$ from outer normal angle satisfies

```math
Z(t(\phi))=(H(\phi)+i f'(\phi))e^{i\phi},\qquad
t'(\phi)=1+v_0(\phi).
```

The map is nondecreasing, of degree one. The derivative integrates
to $`2\pi`$ in a period. Use $`g=|Z|^2`$ and
$`\bar g=\int g(t)\,dt/(2\pi)`$. We claim that

```math
\bar g=1-X,\qquad
\int |g'|^2\,d\sigma\le6X,\qquad
g''\le \alpha=1+\sqrt{2X/3}
\tag{3}
```

with the last inequality in distributions in arclength. Also
$`0\le X\le 1/9`$. We use the same symbol $`\sigma`$ for the normalized
measure in either coordinate.

For the first identity integrate $`(H^2+f'^2)(1+v_0)`$ in normal angle.
The product of $`v_0`$ with $`f^2+f'^2`$ integrates to zero by the
half-turn symmetry. The remaining cross term is
$`2\int f(f+f'')\,d\sigma`$. Next $`g'(t(\phi))=2 f'(\phi)`$ for
almost every $`\phi`$ with respect to $`dt`$, by differentiation of
the position or by the unit tangent $`i e^{i\phi}`$. Thus the derivative
integral is $`4\int f'^2(1+v_0)\,d\sigma=4\int f'^2\,d\sigma\le6X`$.

For the last assertion, integration by parts against a smooth test
function gives the measure identity

```math
g''=2\,dt-2t_*(H\,d\phi).
```

Indeed differentiating $`2 f'`$ in normal angle gives
$`2f''=2t'-2H`$. This accounts for the intervals of constant arclength
at corners. Since $`t'\le2`$ we have $`t_*d\phi\ge dt/2`$.
Cauchy–Schwarz gives $`\|f\|_\infty^2\le 2X/3`$ using

```math
2\sum_{j\ge1}\frac1{(2j+1)^2-3}
\le \frac43\cdot2\sum_{j\ge1}\frac1{(2j+1)^2-1}=\frac23 .
```

Finally $`9(k^2-3)\le(k^2-1)^2`$ for $`|k|\ge3`$. Hence Parseval gives
$`9X\le\int v_0^2\,d\sigma\le1`$. This completes (3).

## 2. Using the maximal product

Apply the notation of the [circle comparison](weighted-circle.md) with
these $`t_i`$. The regular odd polygon of diameter two has circumradius
$`R=\sec(h/2)`$ and ordered product $`n^n R^{n(n-1)}`$. This comparison
is where odd parity enters. Consequently

```math
2a+p h^2/4
\le 2a+2p\log R
\le B(Z)-p
\le -S X-\int P g'\,d\sigma .
\tag{4}
```

For the middle inequality use $`2\log r\le r^2-1`$ on the ratios of
chord lengths to the circle chords. The last inequality uses
$`|Z'|=1`$ and (3) with the comparison (1) of that note, where
$`P`$ is the mean-zero primitive of $`p\mu-(S+W)\sigma`$.

The same comparison of products gives $`a\le0.175`$. Indeed each
ratio is at most $`\min(s,2)/(2\sin(s/2))`$, with $`0\lt s\le\pi`$
the shorter boundary length. This function increases up to $`s=2`$
and decreases thereafter, so $`a\le p\log(1/\sin 1)\lt0.175`$.
Moreover [the separation theorem](separation.md) gives
$`(t_{i+j}-t_i)/(2hj)\ge1/51`$. For $`1\le j<n`$, at least $`j`$
points are within that forward arclength of the starting vertex,
so the length is at least $`j/(8(n-1))`$. For $`j\ge n`$ complete
periods already give a ratio of at least $`1/2`$. All hypotheses of
the circle bounds are satisfied.

## 3. Keeping the variation inside the gaps

For $`0\lt\lambda\le0.2`$ write $`d=p-\lambda\alpha>0`$.
If $`S\ge\lambda\alpha`$, we have

```math
\int |P+\lambda g'|^2\,d\sigma
\ge \frac{h^2}{3}\left(d^2-50a\right).
\tag{5}
```

To prove this, put $`c=S+W-\lambda\alpha\ge0`$. Within each mesh
interval this is a constant $`c_i`$. By (3) the distributional derivative
of $`P+\lambda g'`$ there is at most $`-c_i`$. Its variance under the
uniform probability measure on that interval is at least
$`c_i^2 (2hr_i)^2/12`$. Indeed the variance is half the mean squared
difference of two independent copies, and the absolute differences
are at least those from a linear function of slope $`-c_i`$ almost
everywhere. The squared norm on the left of (5) is therefore at least
$`h^2\langle r_i^3c_i^2\rangle/3`$, where brackets denote index means.

We have $`\langle r_i c_i\rangle=d`$ and $`\langle r_i\rangle=1`$.
For every $`r>0`$ and $`c\ge0`$,

```math
r^2 c^2+2d^2/r\ge3d^{4/3}c^{2/3}
\ge d^2+2dc-(c-d)^2.
```

The first inequality is arithmetic–geometric mean. The second reduces
to $`x^2(x-1)^2(x^2+2x+3)\ge0`$ with $`x=(c/d)^{1/3}`$.
Multiply by $`r_i`$ and average. We obtain

```math
\langle r_i^3 c_i^2\rangle
\ge d^2-\int \left(W-\int W\,d\sigma\right)^2d\sigma .
```

Now use (13) of the circle comparison to prove (5).

## 4. Reducing to scalar inequalities

Put $`u=|m_1|^2`$ in the notation of the circle note and

```math
L=\sqrt{0.36a+h^2/3}+0.45a+0.036h .
```

By (7) and (9) of that note,

```math
S\ge 0.495-1.4a-2.5u,\qquad
\int P^2\,d\sigma\le L^2-0.32u .
```

Multiply (4) by $`2\lambda`$ and complete a square with
$`P+\lambda g'`$. Use $`\int g'^2\,d\sigma\le6X`$ and
$`5\lambda X\le1/9\lt0.32`$. This eliminates the terms in $`u`$,
giving the necessary condition

```math
4\lambda a+\frac{\lambda p h^2}{2}
 +2\lambda(0.495-1.4a-3\lambda)X
 +\int|P+\lambda g'|^2d\sigma
\le L^2 .
\tag{6}
```

### First bounds

Use $`p\ge63/64`$ and $`h\lt0.0491`$. First $`a\lt0.03`$.
Otherwise set $`\lambda=0.2`$ and drop the integral. On each
interval $`l\le a\le r`$ in the following table, divide (6) by
$`a`$ and use $`X\le 1/9`$. The indicated lower and upper bounds
contradict each other.

| $`l`$ | $`r`$ | Lower bound on left | Upper bound on right |
| --- | --- | --- | --- |
| 0.03 | 0.06 | 0.582 | 0.552 |
| 0.06 | 0.175 | 0.660 | 0.651 |

The bounds come from $`0.8-0.4(0.105/l+1.4)/9`$ and the square of

```math
\sqrt{0.36+0.0491^2/(3l)}+0.45\sqrt r+0.036(0.0491)/\sqrt l .
```

Next, $`a\lt3h^2`$. Otherwise put $`z=h/\sqrt a\le1/\sqrt3`$. Use
$`\lambda=0.15`$, for which the coefficient of $`X`$ is positive.
Discard that term and the integral, and divide by $`a`$. This requires

```math
0.6+0.075(63/64)z^2
\le \left(\sqrt{0.36+z^2/3}+0.45\sqrt{0.03}+0.036z\right)^2.
```

The right side minus the left is increasing for $`z\ge0`$, by expansion,
and is negative even at $`z=0.578`$.

### Last bounds

We now have $`S>\lambda\alpha`$ throughout the range of $`\lambda`$
used here, by $`u\le a/p^2`$ and $`a\le3(0.0491)^2`$. So (5)
applies. Write $`y=a/h^2`$, $`b=X/h^2`$ and $`H_*=0.0491`$.
Given upper bounds $`y\le Y`$ and $`\alpha\le A_*`$, (6) divided by
$`h^2`$ requires

```math
\begin{aligned}
&\left(4\lambda-50H_*^2/3\right)y+\lambda(63/64)/2
+(63/64-\lambda A_*)^2/3
\\ &\qquad
+2\lambda(0.495-1.4Y H_*^2-3\lambda)b
\le \left(\sqrt{0.36y+1/3}+0.45H_* y+0.036\right)^2 .
\end{aligned}
\tag{7}
```

Each row gives a strict consequence of (7).

| $`Y`$ | $`A_*`$ | $`\lambda`$ | Consequence |
| --- | --- | --- | --- |
| 3 | 1.273 | 0.16 | $`y\lt0.65`$ |
| 3 | 1.273 | 0.125 | $`b\lt3.4`$ |
| 0.65 | 1.074 | 0.163 | $`y\lt0.4`$ |
| 0.65 | 1.074 | 0.115 | $`b\lt2.2`$ |

Indeed the coefficients of $`y,b`$ on the left are positive. For the
rows bounding $`y`$ take $`b=0`$ and test the interval from the excluded
value up to $`Y`$. For the rows bounding $`b`$ take the excluded value of
$`b`$ and test $`0\le y\le Y`$. Subdivide into intervals of length at
most $`1/1000`$, using the left endpoint on the left and the right
endpoint on the right. In every interval the left side exceeds the
right. The [rational verification](check_localization.py) implements this
comparison by isolating the square root and squaring with the sign
checked. The first value of $`A_*`$ uses $`X\le1/9`$, and the second
uses $`X\le3.4H_*^2`$. The last two rows prove (1).
