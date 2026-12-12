# A packing bound for seven and eight covering cliques

In the [Erdős–Faudree–Ordman ratio problem](RATIO-SOURCES.md),
**seven covering cliques cannot attain a limiting ratio of one
fifty-sixth**. Together with the [smaller cases](SIMPLEX-CERTIFICATES.md)
and the [exclusion from nine onward](COVER-ENERGY.md), this leaves
minimum cover numbers four, five and six. The argument below also gives
a second and stronger estimate for [eight covers](EIGHT.md).

## The inequality to prove

Use the [profile reduction](REDUCTION.md) with $q$ covering cliques.
The types are the nonempty subsets of $q$ labels. Two types are adjacent
when they intersect. Write $a_i$ for the size of type $i$. Let $x$ be
any vector of positive masses of total one on the active types and let
$Y$ be an unbounded profile dual, with zero entries on nonedges. Put

```math
 N_{ij}=(-y_{ij})_+,\qquad W_{ij}=(2y_{ij}-1)_+,\qquad
 A=\tfrac12 x^TNx,\qquad E=\tfrac12 x^TWx .
```

We prove

```math
 A\ge\sqrt2\,\tau E,\qquad
 (q,\tau)\in\{(7,0.354),(8,0.32)\}. \tag{1}
```

The [capped score bound](HIGH-SCORE-STABILITY.md#a-capped-score-inequality)
gives $`F=x^TYx/2\le1/8+E/2-A`$ and $`E\le1/4`$.
For eight covers this yields $`F\le(1-0.32\sqrt2)/4\lt1/7`$.
For seven covers we have $`0.354\sqrt2\gt1/2`$.
The [cover-multiplicity inequality](COVER-MULTIPLICITY.md)
gives $`F\le6A`$ at seven. Therefore

```math
 F\le1/8-\left(1-\frac{1}{2\sqrt2\,\tau}\right)A
 \le 1/8-\left(1-\frac{1}{2\sqrt2\,\tau}\right)F/6
```

and hence $F$ is uniformly below $1/8$. This proves the claimed exclusions.

## Combining the two sources of penalties

We use nonnegative vectors $v_i$ such that the support of each coordinate
is a clique. Write $`g_{ij}=\langle v_i,v_j\rangle`$.
We also use nonnegative directed prices $`L_{ab}`$ depending on two
type sizes. Let $H_a$ be the largest sum $`\sum_{b\in B} L_{ab}`$
over **multisets** $B$ of at most $a$ positive sizes with sum at most $q$.
The needed conditions are

```math
 g_{ii}+H_{a_i}\le1,\qquad
 g_{ik}+2H_{a_i}\le1\quad(i\ne k,\ i\cap k\ne\varnothing),
 \tag{2}
```

and for distinct adjacent $i,j$,

```math
 g_{ij}+\sqrt{L_{a_i a_j}L_{a_j a_i}}\ge\tau. \tag{3}
```

We give the data after proving sufficiency.

First apply the [sharp local inequality](ENERGY.md) to the mass vector
$`(x_i(v_i)_s)_i`$ for each coordinate $s$ and sum. It gives

```math
 \sum_{i,j} g_{ij}x_i x_j N_{ij}
 \ \ge\ \sqrt2\sum_{i,j}g_{ij}x_i x_j W_{ij}. \tag{4}
```

For the remaining cost, put $`h_i=N_{ii}`$ and
$`m_i=\sum_{k\ne i}N_{ik}x_k`$. By (2) the part of $2A$
outside the left side of (4) is at least

```math
 \sum_i x_i(h_i x_i+2m_i)H_{a_i}. \tag{5}
```

We use (5) to pay for the square root in (3).

### Disjoint neighbors

Fix $i$ and consider its high neighbors $j$, those for which
$`w_j=W_{ij}\gt0`$. Give each such $j$ an independent exponential
clock of rate $`x_j\sqrt{w_j}`$. Select $j$ if it rings before all
other high neighbors of $i$ whose types meet $j$.
The selected types are disjoint, so there are at most $a_i$ of them,
as each meets $i$. Their sizes sum to at most $q$.

If two distinct high neighbors $j,k$ meet, the triangle constraint on
$i,j,k$ gives $`N_{jk}\ge (w_j+w_k)/2\ge\sqrt{w_jw_k}`$.
The probability of selecting $j$ is the ratio of its rate to the sum
of the rates in its closed neighborhood, by integrating the density
of its first ringing time against the survival probabilities of the
other clocks. After multiplying numerator and denominator by
$`\sqrt{w_j}`$ we see that this probability is at least

```math
 r_{ij}=\frac{x_j W_{ij}}{x_j W_{ij}+m_j}.
```

Consequently $`\sum_{j:W_{ij}\gt0}L_{a_i a_j}r_{ij}\le H_{a_i}`$
by taking expectations. Set $`r_{ij}=0`$ on all other pairs.
Thus (5) is at least

```math
 \sum_{i,j} x_i(h_i x_i+2m_i)L_{a_i a_j} r_{ij}. \tag{6}
```

### Pairing the two directions

For $`w=W_{ij}\gt0`$, the three- and four-position constraints on
the two types give $`h_i,h_j\ge w`$ and $`h_i+h_j\ge1+2w\ge3w`$.
In particular $`\min(h_i,2w)\min(h_j,2w)\ge2w^2`$.
Hence

```math
 \frac{h_i x_i+2m_i}{w x_i+m_i}
 \cdot
 \frac{h_j x_j+2m_j}{w x_j+m_j}
 \ \ge\ \min(h_i/w,2)\min(h_j/w,2)\ge2 .
```

Apply the arithmetic-geometric mean inequality to the two directions
of this pair in (6). Their sum is at least

```math
 2\sqrt2\,x_i x_j w \sqrt{L_{a_i a_j}L_{a_j a_i}} .
```

Combining with (4) and using (3) gives (1), since $W$ has zero diagonal.

## Data and exact checks

The [integer tables](packing.py) specify $u_a,v_a'$ and $L_{ab}$ in
thousandths. For a type of size $a$, spread squared norm $u_a$ equally
on its $a$ labels, and squared norm $v_a'$ equally on the
$`\binom a2(q-a)`$ triples meeting it in exactly two labels. All
coordinates are nonnegative and all other coordinates are zero. When
there are no such triples $`v_a'=0`$.
Two pairs within a triple meet, so these supports are cliques.

The diagonal inner product is $`u_a+v_a'`$.
For types of sizes $a,b$ sharing $d$ labels, counting the common coordinates
as in the [eight-cover argument](EIGHT.md) gives

```math
 g_{ij}=d\sqrt{\frac{u_a u_b}{ab}}+
 \left(\binom d2(q-a-b+d)+d(a-d)(b-d)\right)
 \sqrt{\frac{v_a' v_b'}{\binom a2\binom b2(q-a)(q-b)}} ,
```

where an absent triple term is omitted. Thus only the sizes and the
overlap enter (2) and (3).

Run `python3 research/erdos-faudree-ordman-clique-partition-ratio/packing.py`
at the repository root. The verifier enumerates every nondecreasing
list defining $H_a$ and every possible ordered overlap for distinct
adjacent types. It encloses each square root by integer square root
after rational scaling. Each lower endpoint in thousandths has error
less than $`10^{-8}`$. The check of (2) uses the upper endpoints,
and (3) uses the lower endpoints. The numerical optimization used to
choose the tables is unnecessary for verification.

This is a written argument with a finite rational certificate for
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No Lean verification or independent review is claimed.
