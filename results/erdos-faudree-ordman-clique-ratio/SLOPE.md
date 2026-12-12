# A slope-two penalty on every clique

The [matching inequality](MATCHED.md) can be strengthened. Under
the same hypotheses, put $`p_{ij}=(y_{ij})_+`$ and
$`N_{ij}=(-y_{ij})_+`$. Then

```math
 x^TNx\ge\sum_{i,j}x_i x_j
 \max\{p_{ij},\ 2p_{ij}-(2-\sqrt2)\}. \tag{1}
```

The high-score line still has the optimal value $`\sqrt2`$ at one.
Its slope drops from $`1+8(\sqrt2-1)^2`$ to two. This proof uses
three kinds of random lists and a [short rational check](slope.py)
of scalar inequalities. The [six-cover argument](SIX.md) does not
need this strengthening.

## Matching and residual masses

Use the notation and random lists of [the matching proof](MATCHED.md),
with a different edge weight. Set

```math
 c=\sqrt2-1,\qquad k=c^2,\qquad r_0=1-k=2c,\qquad
 V_{ij}=(2y_{ij}-1-k)_+ .
```

Thus (1) asks for $`x^TCx\ge x^TVx/2`$ with $`C=-Y`$.
The positive-weight graph is again triangle-free. As before the
empty matching case follows by long lists. Otherwise choose a
maximum weight fractional matching with capacities $x$, scale to
total amount one, sample an edge $e$ in proportion to its amount,
write $b_e$ for the vector of its endpoints, and put
$`z=\mathbb E b_e,\ r=x-z`$. For $`e=ij`$ write $`s_e=2y_{ij}-1`$,
so its weight is $`s_e-k`$.

The same three exchanges give

```math
 r^TVr=0,\qquad z^TVz\le 2\mathbb E(s_e-k),\qquad
 \sum_S d_S\le s_e-k\le r_0 .
```

Here $S$ ranges over the at most two nonempty groups of residual
neighbors of the endpoints of $e$, and $d_S$ is the mean incident
weight under the normalized restriction $u_S$ of $r$ to the group.
Write $a_S$ for its mass. The three-position constraint now gives
$`u_S^TCu_S\ge k+d_S`$, by averaging the bound on pairs of neighbors.
Also $`b_e^TVr=\sum_S a_Sd_S`$.

Put $`M=r^TCr\ge0`$, $`\delta_e=b_e^TCr`$ and, for independent
matching edges $e,f$,

```math
 P_{ef}=b_e^TCb_f-(s_e+s_f)/2\ge0.
```

Nonnegativity follows from long lists for $M$ and the four positions
for $P_{ef}$. It suffices to show

```math
 \mathbb E P_{ef}+2\mathbb E\delta_e+M
 \ \ge\ \mathbb E\sum_S a_S d_S-k . \tag{2}
```

Indeed adding $`\mathbb E s_e`$ gives $`x^TCx`$ on the left, and
at least $`x^TVx/2`$ on the right.

## Choosing the scales separately

Use $`g(a)=a-\{a\}(1-\{a\})`$ with braces denoting fractional part.
For fixed $e$ put
$`R_e(t)=\sum_S g(ta_S)u_S^TCu_S`$.
The random list with mean $tr$ from the matching proof has expected
internal $C$ sum $`(t^2 M-R_e(t))/2`$ over unordered positions.

Take three positive scales $t,v,w$ that may depend on $e$ but not on
$f$. Append the list with scale $t$ to $e$, the list with scale $v$
to $e,f$, and take the list with scale $w$ by itself. Use the groups
of $e$ in all three lists. The score bound gives, respectively,

```math
 \begin{aligned}
 2\delta_e+tM &\ge [R_e(t)-(1-s_e)]/t,
 \\ P_{ef}/v+\delta_e+\delta_f+vM/2 &\ge R_e(v)/(2v),
 \\ M &\ge [R_e(w)-2]/w^2 .
 \end{aligned}
```

Set

```math
 \mu=0.355,\qquad \nu=(1-\mu)/2=0.3225,\qquad
 v\ge 2\nu,\qquad \gamma=1-\mu t-\nu v\ge0 .
```

Weight the three inequalities by $`\mu,2\nu,\gamma`$ and average.
Since $`2\nu/v\le1`$ and $`P_{ef}\ge0`$, the left side of (2)
dominates the resulting right side. We may also use $`M\ge0`$
in place of the third inequality. Define

```math
 h(b)=\mu\,g(tb)/t+\nu\,g(vb)/v+\gamma\,g(wb)/w^2,\qquad
 D=2\gamma/w^2,\qquad E=\mu/t .
```

If only $`M\ge0`$ is used, omit the last term in $h$ and set $D=0$.
Convex combinations of these triples $`(h,D,E)`$ are allowed separately
for each $e$. Using $`u_S^TCu_S\ge k+d_S`$ and
$`1-s_e\le r_0-\sum_S d_S`$, it therefore suffices to have

```math
 k-D-E\left(r_0-\sum_S d_S\right)+
 \sum_S \left((k+d_S)h(a_S)-a_S d_S\right)\ge0. \tag{3}
```

Take $A$ to be the largest $a_S$, or zero for no groups.
The expression in (3) is affine on the simplex
$`d_S\ge0,\ \sum_S d_S\le r_0`$. Check its vertices. At zero, at
all weight on a largest group, and at all weight on a second group
of mass $b$, respectively, it is enough that

```math
 \begin{aligned}
 k h(A)+k-D &\ge r_0 E,
 \\ h(A)+k-D &\ge r_0 A,
 \\ k h(A)+h(b)+k-D &\ge r_0 b\qquad(0\le b\le A).
 \end{aligned} \tag{4}
```

Here we used nonnegativity of $h$ to discard unneeded terms.
Only the first inequality is needed when there are no groups.

## Scalar bounds

All finite decimals below are rational. Put $`l=\mu+\nu=0.6775`$.

* For $`A\le1/2`$ take $`t=2,\ v=(1-2\mu)/\nu`$.
  For $`1/2\le A\le l`$ take $`t=v=1/l`$.
  Both choices have $`\gamma=0`$ and give $`h(b)=b^2`$ for
  $`0\le b\le A`$. The first inequality of (4) follows from
  $`k\ge r_0\mu/2`$ and $`5k/4\ge r_0\mu l`$, respectively.
  The others follow from $`b^2+k-r_0b=(b-c)^2`$.
* For $`l\le A\le0.94`$ take $`t=v=1/A`$ and use only $`M\ge0`$.
  Then $`h(b)=l b^2/A`$ for $`0\le b\le A`$.
  The differences in (4) are bounded below, respectively, by
  $`k+(kl-r_0\mu)A`$, $`k+(l-r_0)A`$ and
  $`k+(kl-k/l)A`$ by completing the square. All are positive
  even at $A=0.94$, where these decreasing bounds are smallest.
* For $`A\ge4`$ take $`t=4/5,\ v=2/3,\ w=3/2`$.
  Then $`D=167/375,\ E=71/160`$ and
  $`g(y)\ge y-1/4`$ gives $`h(b)\ge1.0115 b-6901/24000`$.
  Substitute this in (4), using $`1.0115\gt r_0`$.
  The worst lower bounds occur at $A=4$ and, in the third inequality,
  $b=0$. All three are positive even using $`k=0.17157`$ and
  $`r_0=0.82843`$ as outward bounds.

### The interval from 0.94 to 4

The table in [slope.py](slope.py) specifies convex combinations of
normalized scales $`(u,V,W)=(tA,vA,wA)`$ on ten closed intervals.
For an interval with endpoints $a_0,a_1$, the inequalities
$`V\ge2\nu a_1`$ and $`\mu u+\nu V\le a_0`$ ensure admissibility.
Write $`b=yA`$ and divide (4) by $A$. With
$`e'=A-\mu u-\nu V`$ the terms for each choice become

```math
 \frac{h(yA)}{A}
 =\frac{\mu g(uy)}u+\frac{\nu g(Vy)}V+\frac{e'g(Wy)}{W^2},
 \qquad \frac{D}{A}=\frac{2e'}{W^2},\qquad \frac{E}{A}=\frac\mu u .
```

Use $`0.17157\lt k`$ and $`r_0\lt0.82843`$.
Replace $`1/A`$ in the term $`k/A`$ by its positive lower tangent
$`2/m-A/m^2`$ at the interval midpoint $m$. For fixed $y$ the
resulting inequalities are affine in $A$, so both endpoints suffice.
At each endpoint, partition $`[0,1]`$ wherever any argument of $g$
is integral. On each piece, $`g(hy)=(hy-n)^2+n`$ when
$`n\le hy\le n+1`$. The third difference in (4) is therefore a
quadratic with positive leading coefficient. The checker minimizes
it at its vertex clipped to the piece. The first two differences
are checked directly.

Running `python3 results/erdos-faudree-ordman-clique-ratio/slope.py`
from the repository root verifies these ten intervals and 158 endpoint
quadratics with rational arithmetic. This completes (4) and hence (1).

The result is local to one clique of the unbounded profile program.
See [four covers](FOUR-GRAM.md) and [five covers](FIVE.md) for
applications accounting for overlap. Written work by Cinna Davis and GPT-6.3 Astra on
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
