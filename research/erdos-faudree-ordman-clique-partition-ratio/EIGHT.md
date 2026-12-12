# Eight covering cliques cannot improve the ratio

For graphs on $n$ vertices whose edges can be covered by eight cliques,

```math
 \limsup_{n\to\infty}\frac{\mathrm{cp}(G)}{n^2}\ \lt\ \frac17 .
```

The statement concerns the maximum over such graphs at each order.
It excludes minimum cover number eight as an extremizer of the
[Erdős–Faudree–Ordman ratio](RATIO-SOURCES.md). The
[earlier bound](COVER-ENERGY.md) already excludes larger cover numbers.
The sharp ratio still requires an argument for four through seven.

## Setup

Use the [type reduction and fractional-to-integral transfer](REDUCTION.md).
The nonempty types $i$ are subsets of eight labels. Two types, including
two copies of one type, are adjacent when their intersection is nonempty.
Write $a_i$ for the size of type $i$ and $x_i$ for its nonnegative mass,
with total mass one. Isolated vertices need not be included.
Let $Y$ be any feasible unbounded profile dual, filled by zeros on
nonadjacent pairs. All scores are at most one, and the diagonal is
nonpositive. Retain the notation

```math
 N_{ij}=(-y_{ij})_+,\qquad W_{ij}=(2y_{ij}-1)_+ .
```

Define

```math
 E=\sum_{i\lt j}x_i x_j W_{ij},\qquad
 O=\sum_{i\lt j}x_i x_j N_{ij},\qquad
 A=\tfrac12 x^TNx .
```

The high graph has edges with $`W_{ij}\gt0`$ and is triangle-free by the
three-position constraint. Its edge mass is at most $1/4$, so $`E\le1/4`$.
The [capped score inequality](HIGH-SCORE-STABILITY.md#a-capped-score-inequality)
gives

```math
 \tfrac12 x^TYx\le\tfrac18+E/2-A .
```

Suppose this objective is at least $1/7$. Then

```math
 A\le E/2-1/56. \tag{1}
```

We will use two different lower bounds for the penalties. The first
forces near equality in the high graph's edge-mass bound and makes
the off-diagonal penalties scarce. The second uses this information
in neighborhoods of the high graph.

## Averaging the sharp local bound

Use one coordinate for every label and one for every triple of labels.
Assign a nonnegative unit vector $v_i$ to each type of size $a$.
Let $p_a$ be given in order by

```math
 (p_1,\ldots,p_8)=\frac1{10000}
 (10000,6660,5293,4838,5900,6700,7500,10000).
```

For the labels in $i$ set each coordinate to $`\sqrt{p_a/a}`$.
For triples having **exactly two** elements in $i$ set each coordinate
to $`\sqrt{(1-p_a)/(\binom a2(8-a))}`$.
When there are no such triples the second rule is empty.
Set all other coordinates to zero. Each coordinate is supported on a
clique, since two pairs in the same triple meet.

For distinct adjacent types of sizes $a,b$ with intersection of size $d$,
write $`g_{ij}=\langle v_i,v_j\rangle`$ and $`k_{ij}=(ab/32)^{1/4}`$.
There are $`c=\binom d2(8-a-b+d)+d(a-d)(b-d)`$ common triple coordinates,
by choosing two or one points from the intersection. Thus

```math
 g_{ij}=d\sqrt{\frac{p_a p_b}{ab}}+
 c\sqrt{\frac{(1-p_a)(1-p_b)}{\binom a2\binom b2(8-a)(8-b)}} ,
```

omitting the second summand when $c=0$.
The [rational check](eight.py) gives for all 62 triples of parameters

```math
 g_0=0.30195\le g_{ij}\le0.83,\qquad
 k_{ij}\ge0.728-9(g_{ij}-g_0). \tag{2}
```

Use the [local inequality](ENERGY.md) with weights $`x_i(v_i)_s`$
on the supporting clique of each coordinate $s$, then sum over $s$
and divide by two. The diagonal terms of $N$ retain coefficient one.
With $`U=\sum_{i\lt j}x_ix_j W_{ij}(g_{ij}-g_0)`$ we obtain

```math
 A-0.17 O\ \ge\ \sqrt2(g_0 E+U).
```

Since $`\sqrt2 g_0\gt0.427`$, (1) now implies

```math
 0.17 O+\sqrt2 U\le \sigma(E)=0.073E-1/56 .
 \tag{3}
```

In particular $`E\ge E_0=1/(56\cdot0.073)\gt0.2446`$.
Let $D$ be the maximum mass of a neighborhood in the high graph.
Such a neighborhood is independent, so the sum of the weighted
degrees over its complement, weighted by vertex masses, counts
every edge at least once. Consequently $`E\le D(1-D)`$ and
$`D\lt0.574`$. Also

```math
 2A+2O\le 1/4-1/28+2\sigma(1/4)/0.17\lt0.219 . \tag{4}
```

## Weighting the neighborhoods

Put $`h_i=N_{ii}`$ and $`\ell_i=\sqrt{a_i/8}`$.
For any nonnegative vector $z$,

```math
 \left(\sum_i\ell_i z_i\right)^2
 \le \sum_{i,j:\ i\cap j\ne\varnothing} z_i z_j . \tag{5}
```

Indeed let $e_i$ be the unit vector equally supported on the labels
of $i$. The left side is the squared projection of $`\sum_i z_i e_i`$
onto the constant unit vector. Its full squared norm is bounded by
the right side because all dot products are at most one and disjoint
supports are orthogonal.

For a high edge $ij$ put $`h_{i|j}=\min(h_i,2W_{ij})`$.
The profiles with two copies of one type and one of the other give
$`h_i,h_j\ge W_{ij}`$.
Two copies of each give $`h_i+h_j\ge 1+2W_{ij}\ge3W_{ij}`$.
Thus

```math
 h_{i|j}h_{j|i}\ge2W_{ij}^2 .
```

Indeed after capping, both terms are in $`[W_{ij},2W_{ij}]`$ and
their sum is at least $`3W_{ij}`$.

For each $j$ let $J_j$ be its neighborhood in the high graph and put

```math
 C_j=\sum_{i\in J_j} x_i\ell_i\sqrt{h_{i|j}} .
```

On each high edge the arithmetic-geometric mean inequality gives

```math
 \ell_i\sqrt{h_{i|j}}+\ell_j\sqrt{h_{j|i}}
 \ge2k_{ij}\sqrt{W_{ij}}\ge2k_{ij}W_{ij}.
```

After summing, (2) and (3) yield

```math
 \sum_j x_j C_j\ge 2(0.728E-9U)
 \ge 2(0.728E-9\sigma(E)/\sqrt2)
 \ge 2\cdot0.728 E_0\gt0.356 .
 \tag{6}
```

The last affine function of $E$ has positive slope.

In the other direction, apply (5) to $`z_i=x_i\sqrt{h_{i|j}}`$
on $J_j$, zero elsewhere. Its diagonal terms are bounded by
$`x_i^2 h_i`$. For distinct adjacent $i,k$ in $J_j$,
the triangle with $j$ shows
$`N_{ik}\ge (W_{ij}+W_{kj})/2`$.
The cap in the definition of $`h_{i|j}`$ therefore gives

```math
 \sqrt{h_{i|j}h_{k|j}}
 \le 2\sqrt{W_{ij}W_{kj}}\le2N_{ik}.
```

A fixed type or pair occurs in neighborhoods whose total mass is
at most $D$. Using (4), we conclude that

```math
 \left(\sum_j x_j C_j\right)^2
 \le\sum_j x_j C_j^2
 \le D\left(\sum_i x_i^2 h_i+4O\right)
 =D(2A+2O)\lt 0.574\cdot0.219\lt0.356^2 .
```

This contradicts (6). The contradiction has a uniform numerical margin.
A sequence of objectives approaching $1/7$ from below would satisfy
(1) with a vanishing additive error. All quantities in (1)–(6) are
bounded along such a sequence, so passage to a convergent subsequence
gives the same contradiction. This also proves the asserted strict
eight-cover bound independently of the values at other cover numbers.

## Verification and scope

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/eight.py`
from the repository root. It verifies (2) and the scalar comparisons
using integers and rational arithmetic. It uses no floating-point
optimization. The local inequality, selection of cliques and global
estimates are written arguments. The rational parameters were selected
by numerical optimization. This research checkpoint for
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990)
has no independent review or Lean verification.
