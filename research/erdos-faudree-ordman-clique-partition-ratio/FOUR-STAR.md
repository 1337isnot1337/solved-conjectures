# Eliminating the four-arm obstruction

We work with the four-label [profile dual](REDUCTION.md). Let $x$
be a mass distribution maximizing $`x^TYx`$ for a fixed feasible $Y$.
Call a type active when it has positive mass. Set $`t=1/7`$.

**Theorem.** Suppose the full type $U$ and all four singletons are
active and the four scores joining them are at least 0.527.
Then $`x^TYx\le t`$, even if every other type is active as well.

Together with the [four-cover alternative](FOUR-GRAM.md), this forces
a square with all scores above 0.527 in any maximizing four-cover
counterexample. At least one arm of the full-type star must be absent
or below 0.527. The square and the unrestricted five-cover problem
are separate questions.

Here is the proof. Suppose $`x^TYx=t'\gt t`$. Varying the masses between
two active types in the maximizing distribution gives
$`(Yx)_i=t'`$ on every active type. We will use this identity with
test vectors supported on the five star types. The
[checker](four_star.py) verifies finite inequalities in the proof.

## A weighted form of the capped score argument

Write $`p_{ij}=(y_{ij})_+`$, $`\psi(p)=\min(2p,1)`$ and
$`f(p)=\max(p,2p-0.5858)`$. Use nonnegative vectors of norm at most
one whose coordinates have clique support. Let $`g_{ij}`$ be
nonnegative lower bounds on their inner products. As in the
[four-cover alternative](FOUR-GRAM.md), the
[slope-two inequality](SLOPE.md) gives

```math
 x^TYx\le \sum_{i,j} x_i x_j\big(p_{ij}-g_{ij} f(p_{ij})\big).
```

Indeed $`2-\sqrt2\lt 0.5858`$. This step uses the original scores.
For the stationary equations we can round scores **up** by setting
$`W_{ij}=\max(y_{ij},-10)`$. All profile inequalities with at most
five positions still hold for $W$. If a score changed, it alone
offsets all the remaining pairs, each of score at most one.

Take a nonnegative test vector $z$ supported on active types and
a scalar $`\theta\ge0`$, not both zero. Put

```math
 r_i=t(\theta+\|z\|_1)-(Wz)_i,\qquad
 H(u,v)=\tfrac12(\sqrt u+\sqrt v)^2 .
```

It suffices that $`r_i\ge0`$ on active types and, for every positive
score $`p=p_{ij}`$, that

```math
 \theta\big(p-g_{ij} f(p)\big)\le H(r_i,r_j)\psi(p). \tag{1}
```

To see this, for arbitrary nonnegative $r$ we have

```math
 \sum_{i,j} H(r_i,r_j)\psi(p_{ij})x_ix_j\le\sum_i r_i x_i. \tag{2}
```

Maximize the left side minus the right side over the simplex, with
minimum support among maximizers. For two support types with zero
score cap the expression is affine along mass transfer, so the
support is a positive clique. Its sum of caps over unordered pairs
is at most two by the all-distinct profile inequality. As in the
[capped score argument](HIGH-SCORE-STABILITY.md#a-capped-score-inequality),
the caps are a convex combination of indicators of at most two edges.
For each such indicator the same minimum-support argument leaves at
most one edge. On an edge with masses $`a+b=1`$, the difference of
right and left sides is $`(a\sqrt{r_i}-b\sqrt{r_j})^2`$. This proves
(2). Thus (1) gives

```math
 \theta t'\le\sum_i r_i x_i
 \le \theta t+(t-t')\|z\|_1,
```

which is impossible. In particular, when $`\theta=0`$ we only need
a nonzero test vector with $`Wz\le t\|z\|_1`$ on the active types.

## The range with a large sum of arm scores

Put $`h=-W_{UU}`$, $`p_i=W_{Ui}`$ for singleton $i$,
$`P=\sum_i p_i`$ over singletons and $`A=\min(1,(1+h)/2)`$.
The repeated-center constraint gives $`p_i\le A`$.
First assume

```math
 h\le1.1,\qquad P\ge 3/4+3A. \tag{3}
```

Every $`p_i\ge3/4`$, so $`h\ge1/2`$. Write
$`d_i=\min(2,-W_{ii})`$. The star restriction with these leaf
penalties satisfies the two-type constraints up through size twelve.
Indeed if a penalty was reduced, one may set that penalty to two
and the center penalty to $`2p_i-1`$. This suffices by linearity
in $p_i$ and substitution of $`3/4,1`$ at the endpoints for all
positive occupancies of sum at most twelve. Otherwise the arm
retains its original scores. Hence

```math
 2\ge d_i\ge4p_i-1-h\ge0.9 .
```

Choose $m$ and the test vector by

```math
 7m=1+\sum_i (p_i-m)/d_i,\qquad z_U=1,\qquad z_i=(p_i-m)/d_i
```

on the leaves, and zero elsewhere. We check $`0\lt m\lt\min_i p_i`$
below. In the modified star matrix all leaf rows against $z$ equal
$m$. The [clique-star theorem](CLIQUE-STARS.md) for the size-twelve
constraints bounds the quadratic on $z$ by $`t\|z\|_1^2=m\|z\|_1`$.
As $`z_U=1`$, the center row is at most $m$. Returning to $W$ can
only lower the leaf rows.

For any other active type $J$ of size two or three, write $`y=W_{UJ}`$
and treat $J$ as the set of its incident leaves. The single-edge
constraint and the profiles containing $J$, a leaf $i$ in $J$ and
one or two centers give

```math
 (Wz)_J\le y+\sum_{i\in J} z_i\min(1,1-p_i-y,1-2p_i+h-2y). \tag{4}
```

We detail the small rational check of this bound. Split $`[0.5,1.1]`$
for $h$ into intervals $`[l,H]`$ of length $`1/20`$, and $`[0.75,1]`$
for the minimum arm score into intervals $`[b,B]`$ of length $`1/40`$.
Discard $`b\gt(1+H)/2`$. Put $`a=\min(1,(1+l)/2)`$ and

```math
 R_1=b,\qquad R_{k+1}=\max(b,a+(3/4-B)/k)\quad(1\le k\le3).
```

In increasing order the four arm scores dominate these bounds.
Indeed the smallest is at most $B$, and after removing that arm
the next $k$ have sum at least $`3/4+kA-B`$ by (3). Write

```math
 D_i=4R_i-1-H,\qquad
 m_0=\frac{1+(3/4+3a)/2}{9},\qquad
 M=\frac{1+\sum_i R_i/D_i}{7+\sum_i 1/D_i}.
```

The checker confirms $`0\lt m_0\le M\lt b`$, $`4M\le1+H`$ and
$`D_i\gt0`$. Then $`m_0\le m\le M`$. For the lower bound substitute
$m_0$ in the defining equation and use $`d_i\le2`$. For the upper
bound substitute $M$ and use $`d_i\ge4p_i-1-H`$ and the fact that
$`(p-M)/(4p-1-H)`$ is nonincreasing in $p$. Thus the $i$-th smallest
incident score in any $J$ has test weight in

```math
 [(R_i-M)/2,\ (R_i-m_0)/D_i] .
```

Use $R_i$ in place of that score in (4), $H$ for $h$, and the worse
endpoint of the weight interval for each term. The result is at
most $m_0$ on $`[-10,1]`$. The checker tests both ends and all
intersections and zeros of the three affine functions inside each
minimum. Between successive points the bound is affine. This proves
(4) gives at most $m$ and finishes (3) with $`\theta=0`$.

## Remaining ranges

The table `BOXES` in [four_star.py](four_star.py) gives intervals for
$h,P$ in thousandths, then integers $`a,b,c,d`$ specifying

```math
 z_U=a,\qquad z_i=b\ \text{on each leaf},\qquad \theta=c+d.
```

All other entries of $z$ vanish. For intervals ending at $`h\le1.1`$
we can use $`2P-3h\le4.5`$ by the complement of (3). Coverage of
$`[0,10]\times[2.108,4]`$ outside (3) is checked by cutting at all
table endpoints. The bounds $`P\le2+2h`$ and $`3P\le4+12h`$ follow
from the profiles with two and three centers and a leaf.

### Inner products

Use the four label coordinates and four triple coordinates from
[the packing construction](PACKING.md#data-and-exact-checks).
A type of size $j$ has equal entries $L_j$ on its labels and
equal entries on triples meeting it in exactly two labels. Use

```math
 (L_1,L_2,L_3,L_4)=(1,0.51627,s,1/2).
```

Spread the rest of the squared norm uniformly on the eligible
triples, two for each doubleton and three for each triple.
These coordinates have clique support. For $`s=0.5135,0.531`$
respectively, a doubleton and a triple with one common label have
inner product at least 0.52014 and 0.49317, since it is

```math
 L_2 s + 2\sqrt{(1-2L_2^2)(1-3s^2)/6}.
```

For two common labels the analogous expression has coefficients
two and one in place of one and two, and is at least 0.64. Two
different triples have inner product $`2/3`$, intersecting distinct
doubletons have inner product $`1/2`$, and the other bounds in
`PAIRS` follow directly from the label coordinates. Combine the two
vector systems in disjoint coordinates with multipliers
$`\sqrt{c/\theta},\sqrt{d/\theta}`$ when $`\theta\gt0`$. Round
the resulting lower bounds down to multiples of $`10^{-8}`$.

### Exact linear checks

There are four unary and nine intersecting unordered pair cases up
to permuting the labels. For a pair the checker requires $`y_{ij}\ge0`$
and uses the star and that pair of types. In these small systems it
imposes all nonpositive diagonals, the interval and star inequalities
just specified, and every clique profile of sizes two to four and
every star profile of size five. The variables here are entries of
$W$. Unary checks give $`r_i\ge0`$.

For each pair write $`g=g_{ij}`$. After dividing (1) by the positive
cap, the left side for $`p\le1/2`$ becomes $`\theta(1-g)/2`$.
This range is empty for a star arm. For $`p\ge1/2`$ the left side
is $`\theta w`$ with

```math
 w=\min((1-g)p,(1-2g)p+0.5858g).
```

The checker allows any $w$ below both lines and checks both score
ranges even without restricting $p$ to the respective half interval.
To lower bound $`H(r_i,r_j)`$ use the chords of the square root.
For consecutive numbers $u,v$ in

```math
 0,\ 0.43,\ 0.58,\ 0.71,\ 0.80,\ 0.89,\ 0.95,\ 0.98,\ 1
```

test the right side $`\alpha r_i+\beta r_j`$ with

```math
 \alpha=\tfrac12+1/(u+v),\qquad
 \beta=\tfrac12+uv/(u+v),
```

and its reversal. If $`u^2 r_j\le r_i\le v^2 r_j`$ the displayed
linear expression is at most $`H(r_i,r_j)`$ by the chord inequality.
Some orientation and interval always apply, including when a row
bound is zero.

For each desired linear inequality $`q^T X\le B`$ under $`A X\le b`$,
HiGHS proposes multipliers. The checker rounds these to nonnegative
rationals $`\lambda`$ and requires by integer arithmetic that

```math
 \lambda^T b+10\|q^T-\lambda^T A\|_1\le B.
```

This proves the inequality since the actual entries of $W$ and the
required value of $w$ have absolute value at most ten. No optimality
or floating-point tolerance of the solver is assumed.

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/four_star.py`
with `highspy==1.16.1` and NumPy (tested with 2.5.5). The checker
covers 84 regions in (3) and 4,416 linear inequalities in 16
rectangles for the remaining range. This proves the theorem.

Written work by Cinna Davis and GPT-6.3 Astra on
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
