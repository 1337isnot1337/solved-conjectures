# A chain inequality for the excess of a chord

This is a partial result toward [Erdős problem 1045](https://www.erdosproblems.com/1045).
The angles of the points need not be uniform for the chain inequality.
Uniformity enters the product corollary in the cyclic averaging step.

## Normalization

For positive radii $`a,b`$ and angle $`2h`$ between their rays with $`0\lt h<\pi/2`$,
the chord length $`d`$ satisfies

```math
\frac{d}{2\sin h}
=\sqrt{\left(\frac{a+b}{2}\right)^2+
        \left(\frac{a-b}{2\tan h}\right)^2}
=\frac{a+b}{2}+\frac{F_{\tan h}(a,b)}{2\tan h},
```

where

```math
F_s(x,y)=\sqrt{(x-y)^2+s^2(x+y)^2}-s(x+y),\qquad s>0.
```

We call the last term in the chord formula the excess.
For $`h=\pi/2`$ it is zero. For fixed positive endpoints, $`F_s`$ is nonnegative,
decreasing in $`s`$, and strictly decreasing unless the endpoints coincide.
This follows also by rationalizing the difference.

## The chain inequality

Let $`s_0,\ldots,s_{k-1}>0`$, $`S=\sum_i s_i`$, and let
$`r_0=a,\ldots,r_k=b`$ be positive. Suppose, after reversing the chain and
the weights together if needed, that

```math
1\le\frac ab\le\frac75,\qquad
\frac{a-b}{2bS}\le\frac7{10}.
```

Then

```math
F_S(a,b)\le \sum_{i=0}^{k-1} F_{s_i}(r_i,r_{i+1}).
```

There is **no condition on the intermediate radii**.

### Proof

For $`a=b`$ the result follows from nonnegativity. Otherwise put
$`L=(a-b)/S`$ and $`c_i=a-L\sum_{j\lt i}s_j`$. Write $`J(r)`$ for the sum on
the right. Each term is convex as the difference of a norm of a linear
map and a linear form. We first show that all the internal partial
derivatives of $`J`$ at $`c`$ are nonnegative.

Set $`q_i=L/(c_i+c_{i+1})`$. For an internal index $`i`$, let $`p=q_{i-1}`$,
$`q=q_i`$. Then

```math
0\lt p\le q\le\frac7{10},\qquad
\frac pq\ge\frac ba\ge\frac57,\qquad
q-p=(s_{i-1}+s_i)pq.
```

Let $`U(t)=t/\sqrt{1+t^2}`$ and $`V(t)=1-1/\sqrt{1+t^2}`$. Differentiating gives

```math
\partial_i J(c)=U(q)-U(p)-s_{i-1} V(p)-s_i V(q).
```

Since $`U'`$ decreases on the positive half-line and $`V`$ increases, this is
at least

```math
(s_{i-1}+s_i)\left(\frac{pq}{(1+q^2)^{3/2}}-V(q)\right).
```

It suffices that $`p/q\ge (1+q^2)/(1+\sqrt{1+q^2})`$.
The fraction on the right increases in $`q`$ and at $`7/10`$ it is below
$`5/7`$, since $`\sqrt{149/100}>6/5`$ and $`149/220<5/7`$.

For $`x,y>0`$, direct differentiation gives

```math
\partial_x\partial_y F_s(x,y)
=-\frac{4s^2xy}{((x-y)^2+s^2(x+y)^2)^{3/2}}\le 0.
```

Integrating on a rectangle and summing over the edges gives the
lattice inequality for coordinatewise minimum and maximum,

```math
J(r\wedge c)+J(r\vee c)\le J(r)+J(c).
```

Convexity and the partial derivative signs give $`J(r\vee c)\ge J(c)`$
because the endpoints are unchanged. Thus $`J(r)\ge J(r\wedge c)`$.

Write $`v=r\wedge c`$ and
$`T=\sum_i s_i(v_i+v_{i+1})`$. Then $`T\le S(a+b)`$ by the trapezoid
identity for the linear interpolation $`c`$ in cumulative $`s`$.
The Euclidean triangle inequality, applied to the vectors
$`(v_i-v_{i+1},s_i(v_i+v_{i+1}))`$, now gives

```math
J(v)\ge \sqrt{(a-b)^2+T^2}-T
\ge \sqrt{(a-b)^2+S^2(a+b)^2}-S(a+b).
```

This proves the assertion.

## Passage to chords

Suppose the consecutive positive angular gaps on a chain are $`2h_i`$
with $`H=\sum_i h_i<\pi/2`$. Put $`s_i=\tan h_i`$. Call the excess of the
individual sides $`E_i`$ and that of the endpoint chord $`E`$. If the
endpoint hypotheses hold then

```math
E\le \frac{1}{\tan H}\sum_i \tan h_i\, E_i.
```

Indeed, $`\tan H\ge \sum_i\tan h_i`$ by the addition formula, so the
chain inequality applies after decreasing $`F`$ by increasing its subscript
from $`S`$ to $`\tan H`$. The weights sum to less than one on every chain
of at least two sides. The diameter-angle case $`H=\pi/2`$ has $`E=0`$.

## Why the endpoint hypotheses hold in the diameter problem

Place any planar set of diameter two in an inclusion-maximal set $`K`$
of diameter two. This follows from the chain-union property and Zorn's
lemma. Taking the closure or the convex hull preserves the diameter, so
$`K`$ is compact and convex. Every point of its boundary has a partner in
$`K`$ at distance two. Indeed, if the maximum of its distances to $`K`$ were
less than two, a whole neighborhood could be added. Every original
diameter endpoint is on this boundary. In a maximizer every point is
such an endpoint, by [Cambie et al., Lemma 6 and Proposition 7](https://arxiv.org/pdf/2603.07088).

Use the center of a smallest enclosing disk of $`K`$ as origin, and write
$`R`$ for its radius. We have $`1\le R\le 2/\sqrt3`$. To recall the planar
Jung bound, the disk center is in the convex hull of the contact points,
since strict separation would allow a small shift decreasing the radius.
At most three contacts suffice. Either two are opposite or two have angular
separation between $`2\pi/3`$ and $`\pi`$, so their distance is at least
$`\sqrt3 R`$. Maximality includes the entire disk of radius $`2-R`$ in $`K`$.
Consequently its radial function $`r`$ has

```math
2-R\le r\le R,\qquad
\frac{\max r}{\min r}\le \frac{1}{\sqrt3-1}<\frac75.
```

In fact $`\log r`$ is $`1/\sqrt3`$-Lipschitz in angle. The radial function
is Lipschitz because its reciprocal is the gauge of $`K`$ on the unit circle,
and the gauge is subadditive and bounded on that circle. At any angle of
differentiability take the point $`z`$ of radius $`r`$ and a diameter partner $`w`$.
The disk of radius two centered at $`w`$ contains $`K`$, so its unit normal
$`\nu=(z-w)/2`$ is orthogonal to the boundary derivative there. Its radial
component is

```math
\nu\cdot\frac zr=\frac{r^2+4-|w|^2}{4r}
\ge\frac{r^2+4-R^2}{4r}\ge\frac1R\ge\frac{\sqrt3}{2}.
```

The middle estimate uses $`r\le R`$ and $`R^2\le 2`$. Orthogonality now
bounds the absolute logarithmic derivative by $`1/\sqrt3`$ almost everywhere,
and integration proves the claim.

For a chain as above, let $`t=a/b>1`$. We have
$`2S\ge 2H\ge\sqrt3\log t`$ and hence

```math
\frac{a-b}{2bS}
\le\frac{t-1}{\sqrt3\log t}
\le\frac{t+1}{2\sqrt3}\le\frac{6}{5\sqrt3}<\frac7{10}.
```

The second inequality follows by differentiating
$`\log t-2(t-1)/(t+1)`$ on $`[1,\infty)`$. Equal endpoint radii need no
estimate. This proves the weighted chain comparison for **all** arcs of
angular length at most $`\pi`$ between boundary points in this normalization.

## Sharp corollary on equally spaced rays

Let $`n\ge3`$ points of positive radii $`r_i`$ have arguments
$`\theta_0+2\pi i/n`$ about a common origin, numbered cyclically. Assume the
endpoint hypotheses for each chain of $`k`$ steps with $`1\lt k\lt n/2`$, using
$`s_i=\tan(\pi/n)`$. This includes the boundary points just considered if
their rays about the indicated center are equally spaced.

Write $`P`$ for the length of the polygonal tour, $`h=\pi/n`$, and
$`\bar r`$ for the mean radius. If $`\bar E`$ is the mean side excess, then
for $`1\le k\lt n/2`$ we have

```math
\frac1n\sum_i\frac{|z_{i+k}-z_i|}{2\sin(kh)}
\le \bar r+\frac{k\tan h}{\tan(kh)}\,\bar E
\le \bar r+\bar E=\frac{P}{2n\sin h}.
```

Indeed, the means of the endpoint averages are all $`\bar r`$, and each
edge is used exactly $`k`$ times in summing the chain estimate. For even $`n`$
and $`k=n/2`$ the left side is $`\bar r`$. For larger steps reverse the direction.
The geometric mean is at most the arithmetic mean in each class. Using
$`\prod_{k=1}^{n-1}2\sin(k\pi/n)=n`$, from the derivative of $`X^n-1`$ at one,
we get

```math
\prod_{i\ne j}|z_i-z_j|
\le n^n\left(\frac{P}{2n\sin(\pi/n)}\right)^{n(n-1)}.
```

For $`n\ge4`$, the coefficient of $`\bar E`$ is strictly less than one at
$`k=2`$ (zero for $`n=4`$). Thus equality forces equal radii. For $`n=3`$,
equality in the side product forces an equilateral triangle. Conversely
the regular polygon attains equality.

For boundary points in the diameter setting the cyclic tour is the convex
polygon boundary. By [Reinhardt's inequality, also proved in Hu, Lemma 2.1](https://github.com/Rogerhu12/Erdos1045/blob/278303faeaad3d74b9e6eac8a82e2fe51e390a28/paper/Erdos1045.pdf),
$`P\le 4n\sin(\pi/(2n))`$. Thus when $`n`$ is odd the bound becomes exactly
the regular polygon value $`n^n\sec(\pi/(2n))^{n(n-1)}`$.

The argument does not imply that the rays of an arbitrary maximizer
are equally spaced. That is the unresolved step in using this corollary.
