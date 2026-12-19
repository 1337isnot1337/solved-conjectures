# The bound with five covering cliques

**Theorem.** For the unbounded [profile dual](REDUCTION.md) on the
nonempty subsets of five labels, every mass distribution $x$ and
feasible score matrix $Y$ satisfy

```math
 x^T Y x /2 \le 5/56 .
```

We use [the full-type reduction](FIVE-STAR.md) followed by two
allocations of negative scores. In the second, each type has its
own probability distribution on cliques in its neighborhood.
The only remaining demands at scores up to 0.501 are between triples.
We treat these separately, including arbitrarily small scores.

Throughout, decimal constants denote rationals. The finite checks in
[five.py](five.py) are part of the proof.

## First allocation

Suppose otherwise, and maximize the objective on the simplex for this
fixed $Y$. Restrict to the active types, those of positive mass.
Write $`a_i=|i|`$, $`p_{ij}=(y_{ij})_+`$, $`N_{ij}=(-y_{ij})_+`$,
$`h_i=\min(2,N_{ii})`$ and

```math
 K=5/14,\qquad \psi(p)=\min(2p,1),\qquad f(p)=\max(p,2p-0.5858).
```

Rows on disjoint types have zero score at one another.
The [capped score inequality](HIGH-SCORE-STABILITY.md#a-capped-score-inequality)
bounds the sum of $`x_i x_j \psi(p_{ij})`$ over **ordered** pairs
by $`1/2`$. It therefore suffices to prove

```math
 x^T N x\ \ge\ \sum_{i,j} x_i x_j\big(p_{ij}-K\psi(p_{ij})\big). \tag{1}
```

Use label and triple coordinates as in [the star reduction](FIVE-STAR.md).
The vector for the full type is now the five-entry vector supplied by
that proposition, zero on triple coordinates. For sizes one through
four the squared norms spent on labels and triples are respectively

```math
 U=(1,0.596,0.621,0.827),\qquad V=(0,0.074,0.103,0.070).
```

Split each amount equally among its eligible coordinates. A label is
eligible if contained in the type, a triple if it meets the type in
exactly two labels. Let $`g_{ij}`$ be the inner products, computed
by the formula in the star reduction with $`V_a V_b`$ in the numerator
of the second square root. For the full type use just its label entries.

Each coordinate has clique support. Apply [the slope inequality](SLOPE.md)
with masses multiplied by the entries of that coordinate, and add.
As $`2-\sqrt2\lt0.5858`$ we obtain

```math
 \sum_{i,j} g_{ij}x_i x_j N_{ij}
 \ge \sum_{i,j}g_{ij}x_i x_j f(p_{ij}). \tag{2}
```

Whenever $`1.4142\,g_{ij}\ge9/14`$, we have
$`g_{ij} f(p)\ge p-K\psi(p)`$ throughout $`[0,1]`$ by the monotonicity
in [the five-entry allocation](FIVE-STAR.md#allocating-the-five-entries).
The same inequality at actual scores holds on all full-type to
singleton arms. By the guaranteed bounds 0.835 on two entries and
0.410 on one, all other full-type edges meet the numerical test.
Among all remaining pairs the only possible deficits are at
intersection size one and size pairs

```math
 (2,2),\quad(2,3),\quad(2,4),\quad(3,3) . \tag{3}
```

Call these the retained edges. All statements about degrees and
neighborhoods below refer to them.

## Prices and demands

Work on the middle sizes two through four. Put $`H_a=1-U_a-V_a`$
and
```math
 A_{jk}=\frac{1-g_{jk}}{\sqrt{H_{a_j}H_{a_k}}},\qquad
 L_{ij}=\begin{cases}
 0.4 &(a_i,a_j)=(2,2),
 \\ 0.6 &(a_i,a_j)=(2,3),
 \\ 0.5 &(a_i,a_j)=(3,2),
 \\ 1 &\text{otherwise}.
 \end{cases}
```

In particular $`A_{jj}=1`$. For each center $i$, these prices
$`L_{ij}`$ are the inclusion probabilities in random cliques of
neighbors $j$.

* Size two. With probability 0.8 choose a uniformly random label
  of the center and take all neighbors containing it and both
  possible size-four neighbors. The latter contain every label
  outside the center. With probability 0.2 take all neighbors of
  size at least three.
* Size three. Pick one of the two outside labels uniformly and
  take all neighbors containing it.
* Size four. Take all neighbors. They all contain the one outside
  label.

Intersect the indicated sets with the active types.
For a retained edge of score $p$ use a symmetric demand $R$
satisfying

```math
 p-K\psi(p)-g_{ij} f(p)
 \ \le\ R\sqrt{H_{a_i}H_{a_j}L_{ij}L_{ji}}. \tag{4}
```

For $`p\le P_0=0.501`$ use zero except on triple-triple edges,
where $`R=cp`$ with $`c=0.042`$. We call positive demands in this
range low. For $`p\gt P_0`$ the demand is high. Write $`s=2p-1`$
and linearly interpolate the entries in this table in $s$.

| Sizes | $`s=0.002`$ | $`s=0.1716`$ | $`s=1`$ |
| --- | ---: | ---: | ---: |
| 2,2 or 2,4 | 0 | 0.358 | 1.414 |
| 2,3 | 0 | 0.358 | 1.4121 |
| 3,3 | 0.0211 | 0.244 | 0.917 |

The checker verifies (3) and (4). Only $`p=0,0.5,0.501,0.5858,1`$
are needed by affinity between consecutive points and the nonnegative
jump at 0.501. For high demands it also verifies
$`R^2\le s(1+s)`$ at the three nodes. This holds between them by
concavity of $`\sqrt{s(1+s)}`$.

## The local condition that suffices

For every positive demand choose directed values $`b_{j\mid i}`$ and
$`b_{i\mid j}`$ of product $`R^2`$. We will prove, for each center $i$
and each of its indicated cliques $J$ restricted to positive demands,
that all nonnegative $u$ on $J$ satisfy

```math
 \sum_{j,k\in J} A_{jk}N_{jk}u_j u_k\ge
 \left(\sum_{j\in J}\sqrt{b_{j\mid i}}u_j\right)^2. \tag{5}
```

To see sufficiency, put $`z_j=x_j\sqrt{H_{a_j}}`$ and
$`n_j=\sum_k A_{jk}N_{jk}z_k`$ on the middle sizes.
Any positive demand has positive penalties at its ends, as proved
below, so $`n_j\gt0`$ there. In (5) set
$`u_j=z_j\sqrt{b_{j\mid i}}/n_j`$. Apply $`2vw\le v^2+w^2`$ to
$`u_j/z_j,u_k/z_k`$ on the left. The resulting upper bound is
$`\sum_{j\in J} n_j u_j^2/z_j`$, exactly the sum being squared
on the right. This sum is thus at most one. Taking expectations,
multiplying by $`z_i n_i`$ and summing gives

```math
 \sum_i z_i n_i
 \ \ge\ \sum_{i,j} L_{ij} b_{j\mid i} z_i z_j\, n_i/n_j
 \ \ge\ \sum_{i,j} z_i z_j R_{ij}\sqrt{L_{ij}L_{ji}} ,
```

where both right-hand sums are over ordered positive demands.
The last step pairs opposite directions by the arithmetic-geometric
mean inequality. The left side uses at most the remaining
$`\sum (1-g_{ij})x_i x_j N_{ij}`$ since $`g_{ij}\le1`$ also on
the other sizes. This proves (1) from (2) and (4).

## Directed values

Fix center $i$. Abbreviate $`h=h_i`$, $`k=h_j`$ for a particular
neighbor $j$, and $`b_j=b_{j\mid i}`$.
For any positive score $p$ we have $`hk\ge p^2`$.
Indeed on the two types, long lists of independent samples imply
the quadratic with diagonal penalties $`N_{ii},N_{jj}`$ and reward
$p$ is nonpositive on nonnegative masses, giving the product bound
before capping. Also one copy of the first type and a Poisson number
of the other with mean $u$ give $`up-u^2N_{jj}/2\le1`$ for all
$`u\ge0`$, hence $`N_{jj}\ge p^2/2`$, and conversely on exchanging
the types. This justifies capping at two.

For a high demand use

```math
 H=\min(h,1+s),\qquad J'=\min(k,1+s),\qquad b_j=R\sqrt{J'/H}.
```

From the profiles with multiplicities $`(2,1),(1,2),(2,2),(1,3),(3,1)`$,

```math
 H,J'\ge\max(s,p-1/3),\qquad H+J'\ge1+2s,\qquad HJ'\ge s(1+s).
```

Indeed each uncapped penalty is at least $s$, so reducing either
to $`1+s`$ preserves the sum bound. Thus $`b_j\le J'\le k`$.

For a low demand let $`\beta=0.3`$ and take

```math
 b_j=\begin{cases}
 cp\, k/h &h,k\ge1/6,
 \\ c^2p^2/(\beta h) & h\ge1/6,\ k\lt1/6,
 \\ \beta k & h\lt1/6,\ k\ge1/6,
 \\ cp\sqrt{k/h} & h,k\lt1/6 .
 \end{cases}
```

These choices give opposite products $`R^2`$ in every case.
In the low case $`b_j/k\le\beta`$ by the product bound and
$`p\le P_0`$. If $`h\ge1/6`$ then
$`b_j/k\le\max(6cP_0,c^2/\beta)\le0.127`$.

## Diagonal slack

Write $`w_j=h_j-b_j\ge0`$. For two distinct neighbors $j,l$ in a
chosen clique we will show

```math
 \sqrt{b_j b_l}\le A_{jl}N_{jl}+D_{jl}\sqrt{w_j w_l}. \tag{6}
```

Only the following coefficients are needed. Use zero on the diagonal.

* For center sizes two and four all demands are high. Use
  $`D=0.080`$ if the checked lower bound for $`A_{jl}`$ is at least
  1.930, and $`D=0.200`$ otherwise. In the latter case the bound
  is at least 1.530.
* For size three and $`h\ge1/6`$ use the following table. Each row
  gives the unordered sizes of the two neighbors, a lower bound
  on $`A_{jl}`$ and the coefficient.

| Neighbor sizes | Lower bound | $`D`$ |
| --- | ---: | ---: |
| 2,2 | 2.050 | 0.025 |
| 2,3 | 1.530 | 0.265 |
| 3,3 | 1.930 | 0.150 |

The checker verifies these bounds and $`Dv\le v`$ on each listed
clique. Use the all-ones vector except for center size three, where
the entries on doubletons are 0.85 and those on triples are one.
Restriction to any subset preserves the inequality. Thus the total
contribution of the error terms in (6) after multiplication by
$`u_j u_l`$ is at most $`\sum_j w_j u_j^2`$, by applying
$`2ab\le a^2+b^2`$ to $`u_j\sqrt{w_j}/v_j,u_l\sqrt{w_l}/v_l`$
with weights $`D_{jl}v_j v_l`$. As $`A_{jj}=1`$ and
$`N_{jj}\ge h_j`$, this proves (5).

If $`h\lt1/6`$ all demands are low since $`p\le h+1/3`$.
At most three neighbors are triples. Taking
$`D=\beta/(1-\beta)=3/7`$ gives (6) directly and row sums at most
$`6/7`$. When $`h\ge1/6`$, two low demands satisfy (6) since
$`0.127/(1-0.127)\lt0.150`$. We next prove (6) in the other cases.

## Two high demands

Write $s,t$ for the two parameters, $`m=(s+t)/2`$.
With one and two center copies the profiles give

```math
 N_{jl}\ge n(h)=\max(m,1+2m-h).
```

Clipping the center penalty at two does not affect this bound.
Use the larger first row of the demand table for any size pair
other than 3,3, which can only make (6) harder. For the neighbor
with parameter $s$, put

```math
 L=R^2/H,\qquad B=R\sqrt{(1+s)/H},\qquad
 Z=\min(1+s-B,3B/2).
```

This $L$ is a scalar in the comparison and is distinct from the
prices $`L_{ij}`$. By the [two substitutions for six covers](SIX.md#reducing-7-to-two-parameters)
it suffices to replace $`(b_j,w_j)`$ independently by
$`(L,0)`$ or $`(B,Z)`$. Indeed $`\alpha=R/\sqrt H`$,
$`b_j=\alpha\sqrt{J'}`$, $`L=\alpha^2`$ and $`B=\alpha\sqrt{1+s}`$,
so the same proof in square-root coordinates applies.

There is an optional improvement for small $R$. Write
$`M=p-1/3`$ with $`p=(1+s)/2`$. If $`R\le M`$ we may instead use

```math
 Z=\sqrt{(1+s)M}-B .
```

For $`R\gt0`$ this follows from $`H,J'\ge M`$ and

```math
 w_j/b_j\ge\sqrt{HJ'}/R-1\ge Z/B .
```

In fact the second substitution alone then suffices, by scaling
in the square-root coordinates from zero to $`(\sqrt B,\sqrt Z)`$.
Zero demand needs no comparison.

For fixed $s,t$, let $`h_0=1+m`$ and
$`h_*=\max(s,t,(1+s)/2-1/3,(1+t)/2-1/3)`$. We only have to
check the substitutions at $`h=h_0`$. First, at $`h=h_*`$ we
can discard all slack terms. Each $`L\le B\le 1+s`$ by
$`R^2\le s(1+s)`$ and $`H\ge s`$. If $`h_*=\max(s,t)`$ then
$`n(h_*)=1+\min(s,t)`$ and the geometric mean of the two upper
bounds is at most $`\sqrt2\, n(h_*)`$. Otherwise $`h_*\le1/3`$
and this geometric mean is at most $`1+m\le1.5\,n(h_*)`$.

Choose the slack formula at $`h_0`$ separately for each neighbor
and keep it fixed as $h$ varies. As in the six-cover argument the
positive part of the square-root product less its slack term is
convex nonincreasing in $h$. Here are the details to include the
optional improvement. Both $L,B$ and their square roots are convex
nonincreasing. For two second substitutions take the maximum over
the branches of each minimum defining $Z$. A branch of the form
$`\text{constant}-B`$ is nonnegative, concave and nondecreasing.
Two such branches give a concave nondecreasing geometric mean.
Two branches $`3B/2`$ give the nonnegative factor $`1-3D/2`$
on the original product. With one of each, the expression is

```math
 \sqrt{B_j}\big(\sqrt{B_l}-D\sqrt{3(\text{constant}-B_l)/2}\big)_+ ,
```

a product of nonnegative convex nonincreasing functions. The
optional branch is permitted throughout since its condition uses
only $s$. Comparison with $`A_{jl} n(h)`$, affine up to $`h_0`$
and constant thereafter, proves the reduction.

The first five rectangle checks in `five.py` certify (6) at
$`h_0`$ on the entire parameter square $`[0.002,1]^2`$.
For each rectangle take the largest $R$ and smallest $H$ for
an upper bound on $L$. For $B$ use that
$`(1+s)/(1+\min(s,m))`$ is nondecreasing in $s$ and nonincreasing
in $t$, and that $`B\ge R`$. These bounds give a lower bound on
either admissible $Z$. The cost term uses the smallest $m$.

## One high and one low demand

This case occurs only at a size-three center with $`h\ge1/6`$.
Let $q$ be the high score to $j$, $p$ the low score to $l$,
$`k=h_l`$, $`n=N_{jl}`$ and $`a=1.53\le A_{jl}`$.
On the high edge use its own row of the table, with $`s=2q-1`$,
$`H=\min(h,2q)`$ and $`J'=\min(h_j,2q)`$. Set

```math
 M=\max(2q-1,q-1/3),\qquad
 B_*=\min(h,2q)\max(M,4q-1-h),\qquad
 E=\frac{R}{\sqrt{B_*}-R}.
```

Then $`HJ'\ge B_*`$ by the same profiles used for the directed
values. The checker verifies positivity of the denominator below.
Consequently

```math
 b_j/w_j \le E,\qquad b_j\le2q.
```

Here $`D=0.265`$ for a high edge to a doubleton and $`D=0.150`$
for a high edge to a triple.

### Small penalty at the low end

Suppose $`k\lt1/6`$. Put
$`e=\min(2(1-q),(1-2q+h)/2)`$. Then

```math
 p\le n+\sqrt{k e}.
```

Indeed take one center, one $j$ and a Poisson number of copies of
$l$ with mean $u$. The expected score bound implies
$`q+u(p-n)-ku^2/2\le1`$, giving the first option by optimizing
over $u$. With two centers it gives
$`2q-h+u(2p-n)-ku^2/2\le1`$ when the center penalty was not
capped. This proves the second option. If it was capped, the first
option is already the smaller one.

Now $`b_l=c^2p^2/(\beta h)`$, $`w_l\ge k(1-c^2/\beta)`$.
The term from $n$ in $`\sqrt{b_j b_l}`$ costs at most $`a n`$
since $`c\sqrt{b_j/(\beta h)}\le c\sqrt{12/\beta}\lt a`$.
For the other term it suffices to verify

```math
 E c^2 e\le D^2 h(\beta-c^2). \tag{7}
```

### Other penalties at the low end

Suppose $`k\ge1/6`$. Then $`b_l=cpk/h`$ and
$`w_l\ge k(h-cP_0)/h`$. We have

```math
 n\ge\max(0,p+q-1,2p+2q-1-h),
```

again by one and two center copies. Put $`v=a\sqrt{h/(4q)}`$.
Since $`k b_j\le4q`$, subtracting $`a n`$ from
$`\sqrt{b_j b_l}`$ leaves at most

```math
 \sqrt{\frac{k b_j}{h}}\left(\sqrt{cp}-v n\right)_+.
```

For $`u\ge0,V\gt0`$ the squared maximum of
$`\sqrt{cp}-V(p-u)_+`$ over all $`p\ge0`$ is

```math
 T(u,V^2)=
 \begin{cases}
 cu & 4uV^2\ge c,
 \\ (c+4uV^2)^2/(16V^2) &4uV^2\lt c .
 \end{cases}
```

This follows by checking $`p=u`$ and the stationary point
$`c/(4V^2)`$ when it is at least $u$. Thus it suffices to verify

```math
 E\min\left(T(1-q,v^2),T((1-2q+h)/2,4v^2)\right)
 \le D^2(h-cP_0). \tag{8}
```

### Rectangle bounds

The last two rectangle checks verify (7) and (8) for both high-edge
sizes on $`P_0\le q\le1`$ and $`M\le h\le2`$. On each rectangle
intersect the $h$ interval with $`h\ge M(q_{\min})`$.
Use the largest $R$, the largest first arguments and smallest
second arguments of $T$, the largest $e$ and the smallest remaining
$h$. Monotonicity of $T$ follows from the maximum defining it.
For the lower bound on $`B_*`$ take the smallest $q$ since both
nonnegative factors are nondecreasing. We may clip the $h$ interval at
$`2q`$ without affecting $`B_*`$, as $`2q-1\le M`$.
On this interval $`B_*`$ is a concave quadratic up to
$`4q-1-M`$ and increasing linear thereafter. Check the endpoints
and the join clipped to that interval.

This establishes (6) in all cases and concludes the proof of (1)
and the theorem.

## Reproduction

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/five.py`
from the repository root. No third-party packages are needed for
this checker. All subdivision, square-root bounds and acceptance
tests use integers. The scale is $`Q=3\cdot10^9`$.
The geometric checks round square roots down before multiplying by
counts, adding one unit per occurrence for an upper bound. Lower
bounds on $A$ use upper bounds on both the inner product and the
denominator. In the rectangles, `reward` rounds interpolation up,
so subtracting one unit gives a lower bound. `maximum` rounds $T$
up. The lower bound for $`\sqrt{B_*}-R`$ rounds the square root
down. A rectangle is accepted only when the entire rectangle passes
the indicated inequalities or is outside the domain.

The check verifies six neighbor cliques up to the choice of center,
then covers the five high-pair systems by 1,081, 721, 1,901, 103 and
50 accepted rectangles and the mixed systems by 8,294 and 94.

Written work by Cinna Davis and GPT-6.3 Astra on
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
