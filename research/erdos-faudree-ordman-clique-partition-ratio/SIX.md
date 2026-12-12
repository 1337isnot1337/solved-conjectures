# Excluding six covering cliques

For the [Erdős–Faudree–Ordman ratio problem](RATIO-SOURCES.md), the
limiting edge clique partition number divided by the squared order
is at most $`857/8000\lt6/56`$ when six cliques cover all the edges.
In particular a graph sequence with minimum cover number six cannot
attain the lower example's limiting ratio. Together with the
[small covers](SIMPLEX-CERTIFICATES.md), [seven and eight](PACKING.md)
and [nine onward](COVER-ENERGY.md), this leaves **four and five** for
the unrestricted question.

The proof uses two allocations. First we use the
[matching inequality](MATCHED.md) on cliques. We allocate the
remaining negative scores by bounding a sum at each type and label.
This second step treats pairs of neighbors with a large intersection
separately. It uses part of the diagonal slack to cover those pairs.
The [integer checker](six.py) is part of the proof.

## The target inequality

Use the [unbounded profile reduction](REDUCTION.md) with types the
nonempty subsets of six labels, positive masses $x_i$ of sum one on
the active types, and dual matrix $Y$. Missing edges have score zero.
Write $`a_i=|i|`$, $`N_{ij}=(-y_{ij})_+`$, $`p_{ij}=(y_{ij})_+`$
and $`h_i=N_{ii}`$. Write $`K=0.4285`$ and
$`f(p)=\max(p,1.414-2.38(1-p))`$. All decimals are exact.
We will show

```math
 x^TNx\ \ge\ \sum_{i,j} x_i x_j
 \left[p_{ij}-K\min(2p_{ij},1)\right]. \tag{1}
```

Then the [capped score inequality](HIGH-SCORE-STABILITY.md#a-capped-score-inequality)
gives $`x^TYx/2\le K/4=857/8000`$. We work with ordered pairs
throughout, including the diagonal.

## First allocation

Use the nonnegative vectors with label and triple coordinates from
[the packing bound](PACKING.md#data-and-exact-checks). For type size
$a$, the squared norms in the two parts, and the unused fraction, are
$`U_a,V_a,H_a=1-U_a-V_a`$, respectively. These are the values in
`six.py` divided by 1000. Specifically, spread $U_a$ equally on the
$a$ labels, and $V_a$ equally on the triples meeting the type in
exactly two labels. Each coordinate has clique support. For sizes
$a,b$ and intersection size $d$, the inner product is

```math
 g_{ij}=d\sqrt{\frac{U_a U_b}{ab}}+
 \left(\binom d2(6-a-b+d)+d(a-d)(b-d)\right)
 \sqrt{\frac{V_a V_b}{\binom a2\binom b2(6-a)(6-b)}} ,
```

omitting the second term with zero denominator. In particular
$`g_{ii}=1-H_{a_i}`$. Apply the matching inequality with masses
multiplied by the respective coordinate and sum. Its charge at $p$
is at least $f(p)$ because $`\sqrt2\gt1.414`$ and
$`1+8(\sqrt2-1)^2\lt2.38`$. Thus

```math
 \sum_{i,j}g_{ij}x_i x_j N_{ij}\ge
 \sum_{i,j}g_{ij}x_i x_j f(p_{ij}). \tag{2}
```

For the remaining cost use

```math
 A_{jk}=\frac{1-g_{jk}}{\sqrt{H_{a_j}H_{a_k}}},\qquad
 L_{ij}=\begin{cases}1,&a_i=1,\\ a_j/6,&a_i\ge2.\end{cases}
```

All $H_a$ are positive and $`A_{jj}=1`$.
For each distinct adjacent $i,j$, use the lower bounds $G$ on $g_{ij}$
and $B$ on $`\sqrt{2 H_{a_i} H_{a_j} L_{ij}L_{ji}}`$ from the checker,
described below. Both bounds are symmetric in $i,j$.
In particular $`G\ge1-2K`$ so (2) suffices in (1) for $`p\le1/2`$.
At $`p=(1+s)/2`$ for $`0\le s\le1`$ define the demand

```math
 R_{ij}(s)=\frac{(p-G f(p)-K)_+}{B}. \tag{3}
```

Set the demand to zero for smaller scores and on the diagonal.
The checker establishes that each demand is nondecreasing, vanishes
for $`s\le0.04`$ and satisfies

```math
 2R_{ij}(s)^2\le s(1+s). \tag{4}
```

Indeed it checks the endpoints $`0,0.4,1`$ and the zero at $0.04$.
Before taking the positive part the demand is affine on either side
of $0.4$. Its value at zero is nonpositive, and the positive parts
at the three endpoints are nondecreasing. This proves monotonicity.
The bound follows from convexity of the positive part on each segment
and concavity of $`\sqrt{s(1+s)}`$.

## Second allocation

On each edge with positive demand $`R=R_{ij}(s)`$ we will give
positive numbers $`b_{j|i},b_{i|j}`$ with
$`b_{j|i}b_{i|j}=2R^2`$. The needed local condition is as follows.
For every center $i$ and label, take $J$ to be the neighbors with
positive demand containing that label. For every nonnegative vector
$u$ supported on $J$ we require

```math
 \sum_{j,k\in J} A_{jk}N_{jk}u_j u_k\ge
 \left(\sum_{j\in J}\sqrt{b_{j|i}}u_j\right)^2 . \tag{5}
```

Here $J$ is a clique and every member meets $i$.
We first show why (5) suffices. Put $`z_j=\sqrt{H_{a_j}}x_j`$,
$`n_j=\sum_k A_{jk}N_{jk}z_k`$. A positive demand implies
$`h_j\ge s\gt0`$ by the profile on $i,j,j$, so $`n_j\gt0`$ there.
In (5) take $`u_j=z_j\sqrt{b_{j|i}}/n_j`$ on $J$.
Symmetry and $`2vw\le v^2+w^2`$ applied to the ratios $`u_j/z_j`$
give

```math
 \left(\sum_{j\in J}\frac{z_j b_{j|i}}{n_j}\right)^2
 \le\sum_{j\in J} n_j u_j^2/z_j
 =\sum_{j\in J}\frac{z_j b_{j|i}}{n_j}.
```

Thus the sum is at most one. For singleton $i$ use its unique label,
and otherwise average over the six labels. We obtain
$`\sum_j L_{ij}z_j b_{j|i}/n_j\le1`$ over positive demands.
Multiply by $z_i n_i$ and sum. Pair the two directions by the
arithmetic-geometric mean inequality to get

```math
 \sum_{i,j}(1-g_{ij})x_i x_j N_{ij}=\sum_i z_i n_i
 \ge\sum_{i,j}x_i x_j \sqrt{2H_{a_i}H_{a_j} L_{ij}L_{ji}}\, R_{ij}.
```

This proves (1) by (2) and (3), provided we prove (5).

## Choosing the directed quantities

Fix $i$ with $`h=h_i`$. Use $`s=2p_{ij}-1`$ on a positive demand
edge. The profiles $i,i,j$, $i,j,j$ and $i,i,j,j$ give
$`h,h_j\ge s`$ and $`h+h_j\ge1+2s`$. Put

```math
 H=\min(h,1+s),\qquad J'=\min(h_j,1+s).
```

These two numbers lie in $`[s,1+s]`$ with sum at least $`1+2s`$,
so $`H J'\ge s(1+s)\ge2R^2`$.
Use the factor $`\tau=0.985`$ if $`a_i=2,a_j\ge3`$, its reciprocal
in the reverse case, and one otherwise. Put

```math
 \alpha=\tau R\sqrt{2/H},\qquad
 b_{j|i}=\min\left(J',\max\left(\frac{2R^2}{H},\alpha\sqrt{J'}\right)\right).
 \tag{6}
```

The two unclipped values have product $`2R^2`$ and the two clipping
intervals are taken to each other by $`v\mapsto2R^2/v`$.
Thus the product stays $`2R^2`$ and $`b_{j|i}\le h_j`$.

Abbreviate $`b_j=b_{j|i}`$ and $`w_j=h_j-b_j\ge0`$ for this center.
For neighbors $j,k$ in a common label set use $s,t$ for their respective
edge parameters and $`m=(s+t)/2`$. Profiles $i,j,k$ and $i,i,j,k$ give

```math
 N_{jk}\ge n(h):=\max(m,1+2m-h).
```

For distinct $j,k$ the checker provides symmetric numbers
$`0\le D_{jk}\le2/3`$ such that

```math
 \sqrt{b_j b_k}\le A_{jk}n(h)+D_{jk}\sqrt{w_j w_k}. \tag{7}
```

It also verifies on each possible label set a positive vector $v$
with $`Dv\le v`$ for the matrix with these off-diagonal entries and
zero diagonal. The vector may be restricted to any subset because
$D$ is nonnegative. As before, apply $`2ab\le a^2+b^2`$ to the ratios
$`u_j\sqrt{w_j}/v_j`$ and sum with weights $`D_{jk}v_j v_k`$.
The total error from the last term in (7) is at most
$`\sum_j w_j u_j^2`$, precisely the spare diagonal in (5).
It remains to justify the finite checks of (7).

## Reducing (7) to two parameters

Consider one neighbor $j$ and abbreviate $`A=1+s`$ in this paragraph.
Define

```math
 L_j=\max(1,\tau^2)\frac{2R^2}{H},\qquad
 B_j=\alpha\sqrt A,\qquad
 Z_j=\max(0,\min(A-B_j,3B_j/2)).
```

For (7) it suffices to check each of the two substitutions

```math
 (b_j,w_j)=(L_j,0),\qquad (b_j,w_j)=(B_j,Z_j), \tag{8}
```

independently at $j,k$. To see this, if $`b_j\le L_j`$ the first
substitution is stronger. Otherwise (6) forces
$`b_j=\alpha\sqrt{J'}`$ because $`b_j\gt\alpha^2`$.
Write $`x=\sqrt{b_j}/\alpha`$ and $`X=\sqrt{B_j}/\alpha`$.
Then $`1\lt x\le X`$ and
$`\sqrt{w_j}\ge\alpha x\sqrt{x^2-1}`$.
The function

```math
 \frac{x-1}{x\sqrt{x^2-1}}
```

increases up to $`\phi=(1+\sqrt5)/2`$ and then decreases, by
differentiation. If $`X\le\phi`$ its value at $X$ bounds that at $x$.
If $`X\ge\phi`$, its maximum is at most
$`(X-1)/(X\sqrt{3/2})`$, since $`\phi^2-1=\phi\gt3/2`$.
In either case

```math
 \sqrt{w_j}\ge\frac{x-1}{X-1}\sqrt{Z_j}.
```

Indeed $`\sqrt{A-B_j}=\alpha X\sqrt{X^2-1}`$ in this case.
Hence a convex combination of the two points (8) **in square root
coordinates**, with weight $`(x-1)/(X-1)`$ on the second, has first
coordinate at least $`\sqrt{b_j}`$ and second at most $`\sqrt{w_j}`$.
Since (7) is affine in either pair of square root coordinates with the
other held fixed, the substitutions suffice.

### Eliminating the center penalty

We only need to test (8) at $`h=1+m`$. Here are details, including
the case of unequal scores. Assume $`s\ge t`$ by exchange. At the
left endpoint $`h=s`$, the two possible first entries in (8) are at
most $`T^2(1+s)`$ for $j$ and $`T^2(1+t)\sqrt{t/s}`$ for $k$, where
$`T=1/0.985`$. This follows from (4). Their geometric mean is at most
$`T^2(1+t)`$ since $`(1+s)/(1+t)\le\sqrt{s/t}`$ for
$`0\lt t\le s\le1`$. The checker verifies $`A_{jk}\ge T^2`$ and
$`n(s)=1+t`$, so (7) holds there.

Each of $`L_j,B_j`$ and their square roots is a nonnegative convex
nonincreasing function of $h$, being a negative power of $h$ times
a constant until it becomes constant. The same holds at $k$.
Products of nonnegative convex nonincreasing functions are convex
and nonincreasing. If either substitution is the first one, compare
their square root product with $`A_{jk}n(h)`$, which is affine up
to $`1+m`$ and constant afterwards. The two endpoints suffice.

For two second substitutions, when $`B_j\ge1+s`$ we have
$`L_j\ge\alpha^2\ge B_j`$ and can use the first substitution.
Likewise for $k$. On the remaining closed interval where both
$`B_j\le1+s`$ and $`B_k\le1+t`$, the positive part of

```math
 \sqrt{B_j B_k}-D_{jk}\sqrt{Z_j Z_k}
```

is convex and nonincreasing. Indeed take the maximum over the four
choices of which branch gives each minimum in $Z$. With both
complements $`1+s-B_j,1+t-B_k`$ the subtracted geometric mean is
concave and nondecreasing, by concavity and monotonicity of the
geometric mean. With both multiples $`3B/2`$ we get the nonnegative
factor $`1-3D_{jk}/2`$ times the original square root product.
The mixed positive part is, up to exchange,

```math
 \sqrt{B_j}\left(\sqrt{B_k}-D_{jk}\sqrt{3(1+t-B_k)/2}\right)_+ ,
```

again a product of nonnegative convex nonincreasing functions.
The left endpoint of this interval is either $s$ or a transition
already covered by a first substitution. Comparing with the same
affine then constant bound proves the reduction.

## Exact certificate

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/six.py`
from the repository root. The checker uses integer arithmetic with
scale $`Q=10^8`$. In `params` it rounds each square root in the
inner product down to a multiple of $`1/Q`$ before multiplying by
the corresponding count. This gives $G$, and adding those counts
divided by $Q$ gives an upper bound. It uses the latter and an upper
bound on the denominator to round $`A_{jk}`$ down. For $B$ in (3)
it rounds the square root of $`H_{a_i}H_{a_j}L_{ij}L_{ji}`$ down,
multiplies by 1.414 and rounds down again. The demand uses these
fixed rational coefficients throughout the continuous interval.
The code distinguishes its exact numerator from an upper rounding.

At $`h=1+m`$ we have $`H=1+\min(s,m)`$ in (8).
The routine `bounds` encloses both substitutions on each closed
rectangle in $`[0.04,1]^2`$. It uses the largest demand and smallest
$H$ for $L_j$. For $B_j$ it uses that $`(1+s)/(1+\min(s,m))`$
increases weakly with $s$ and decreases weakly with $t$.
A lower bound for $B_j$ is 1.414 times the factor $`\tau`$ times the
smallest demand. These bounds give a lower bound for $Z_j$.
The same computation with exchanged axes treats $k$. The
routine `box` compares the three products involving a first
substitution by squaring, then bounds the required coefficient in
the fourth case by rounding up to a thousandth.

A preliminary sample guides subdivision only. Every accepted
coefficient covers the entire rectangle, and subdivision covers
both axes including all endpoints. A zero lower bound on a necessary
divisor forces subdivision or failure. The checker takes the maximum
certified coefficient for each comparison. Permuting labels, we may
take the center to consist of the first $a$ labels and use one label
inside it or one outside it. Only the inside case is needed for
singletons. For each such set the checker includes every possible
neighbor with positive demand at score one, and tests the vector
inequality by integer multiplication. This accounts for all
subsets of active neighbors by monotonicity.

The check covers 50 ordered overlap patterns, 174 distinct
comparisons and 10 center and label cases. It is a finite part of
the proof for [issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990)
by Cinna Davis and GPT-6.3 Astra. No independent review or Lean
verification is claimed.
