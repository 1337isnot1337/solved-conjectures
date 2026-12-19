# A four-cycle inequality and the nine-cover exclusion

This is partial progress on [Erdős–Faudree–Ordman's ratio problem](https://github.com/1337isnot1337/solved-conjectures/issues/990).
See the [source check](RATIO-SOURCES.md) and the [profile reduction](REDUCTION.md).
The result below applies to every feasible dual, with arbitrary
overlap among the covering cliques. In particular it excludes nine
and ten covers without hypotheses on the high-score graph. The [earlier exclusions](COVER-MASS.md) and the present
argument leave cover numbers four through eight.

## A weighted rectangle inequality

Let $`u,v`$ be probability vectors on finite sets $`I,J`$. Write
$`W`$ for an $`I\times J`$ array in $`[0,1]`$ and $`A,B`$ for symmetric
entrywise nonnegative arrays on $`I^2,J^2`$, respectively. Suppose
that whenever the four entries on a rectangle are positive,

```math
 W_{ij}+W_{ij'}+W_{i'j}+W_{i'j'}
 \le 2(1+A_{ii'}+B_{jj'}).
```

Repeated rows or columns are allowed. Then

```math
 2u^T Wv\le 1+u^TAu+v^TBv. \qquad (1)
```

The condition on the four entries is essential in the proof. A
rectangle with only three positive entries need not satisfy the
premise.

**Proof.** If the conclusion fails, maximize
$`2u^TWv-u^TAu-v^TBv`$ on the two probability simplices and restrict to
the positive supports. The first derivatives on each simplex give

```math
 Wv-Au=r\mathbf 1,\qquad W^Tu-Bv=s\mathbf 1,\qquad r+s>1.
```

Consequently every row has positive support of $`v`$-mass at least
$`r`$, and every column has positive support of $`u`$-mass at least
$`s`$. Both numbers are positive since each is at most one.

There exists a coupling $`\pi`$ of $`u,v`$ positive precisely on the
support of $`W`$, with $`\pi_{ij}=a_i b_j`$ there. Here are details
to justify this scaling. Every nonempty proper row subset $`D`$ whose
neighbors omit a column has $`u(D)\le 1-s\lt r\le v(N(D))`$. If it
sees all columns, the strict inequality of the two masses is immediate.
The full row set sees all columns. The weighted Hall inequalities
therefore hold strictly for nonempty proper subsets. Put a sufficiently
small common positive amount on each allowed entry. The residual row
and column sums are positive, still have equal totals, and satisfy all
Hall inequalities by finiteness. A flow with those margins exists by
max-flow min-cut, using row and column capacities equal to these sums
and unbounded capacity on allowed entries. This gives a fully supported
coupling. A maximum-entropy coupling on the same allowed entries must
also be positive there, since mixing a small amount of the fully
supported one into a boundary candidate has infinite positive right
derivative for the entropy. At an interior maximizer the gradient of
$`-\sum\pi_{ij}\log\pi_{ij}`$ is orthogonal to all perturbations with
zero margins. It is thus a row potential plus a column potential,
which gives the factorization after exponentiating.

Draw two independent pairs $`(i,j),(i',j')`$ from $`\pi`$. The two
cross entries $`W_{ij'},W_{i'j}`$ have expected sum $`2u^TWv`$.
If either is zero their sum is at most one. On the event that both
are positive, the probability weight $`\pi_{ij}\pi_{i'j'}`$ is unchanged
by exchanging the two columns, by the factorization. On that event
we can therefore replace the cross sum in expectation by half the
sum of all four entries. Its bound is $`1+A_{ii'}+B_{jj'}`$, which
also bounds the cross sum on the complementary event. Taking
expectations gives (1), a contradiction.

## Applying (1) to paths through a single covering clique

Take any feasible profile dual $`Y`$, with absent entries filled by zero,
and active type masses $`x_i>0`$ summing to one. Define

```math
 n_{ij}=(-y_{ij})_+,\quad w_{ij}=(2y_{ij}-1)_+,\quad
 n_i=\sum_j n_{ij}x_j,\quad d_i=\sum_j w_{ij}x_j,\quad
 z_i=x_i/n_i .
```

Set $`z_i=0`$ when $`n_i=0`$. In that case $`d_i=0`$, since the
profile with two copies of $`i`$ and one of $`j`$ gives
$`n_{ii}\ge w_{ij}`$ for every high pair. Only pairs with score
above one half have positive $`w`$.

Fix a covering clique $`S`$ and arbitrary endpoint types $`l,m`$.
We will prove

```math
 \sum_{i,j\in S} w_{li}z_i w_{ij}z_j w_{jm}\le \tfrac12. \qquad (2)
```

Take $`I=\{i\in S:w_{li}>0\}`$ and put $`e_i=w_{li}`$,
$`\alpha_i=z_i e_i`$, $`U=\sum_{i\in I}\alpha_i`$.
Similarly take $`J=\{j\in S:w_{jm}>0\}`$ and use $`f_j=w_{jm}`$,
$`\beta_j=z_j f_j`$, $`V=\sum_{j\in J}\beta_j`$. We can assume
both totals are positive. The profile on $`l,i,i'`$ gives

```math
 A_{ii'}=n_{ii'}-(e_i+e_{i'})/2\ge0\qquad(i,i'\in I).
```

Define $`B_{jj'}=n_{jj'}-(f_j+f_{j'})/2`$ on $`J`$ in the same
way. Now take $`W=w|_{I\times J}`$. If four cross entries are
positive, their original scores sum to at most
$`1+n_{ii'}+n_{jj'}`$ by the four-vertex profile inside $`S`$. Thus
the sum of the four $`w`$ entries is at most
$`2(n_{ii'}+n_{jj'}-1)\le2(1+A_{ii'}+B_{jj'})`$. This verifies
the premise of (1), including repeats.

For any real vector $`h`$,

```math
 \sum_{i,i'} n_{ii'}x_i x_{i'}h_i h_{i'}
 \le\sum_i x_i n_i h_i^2
```

by the arithmetic-geometric mean inequality on each pair. Use
$`h_i=e_i/n_i`$ on $`I`$ and zero elsewhere. This gives

```math
 0\le \alpha^T A\alpha
 \le (1-U)\sum_{i\in I}z_i e_i^2 .
```

In particular $`U\le1`$, and $`\alpha^T A\alpha\le(1-U)U`$
since $`e_i\le1`$. The analogous assertions hold for $`V,\beta,B`$.
Apply (1) to $`u=\alpha/U,v=\beta/V`$ to obtain

```math
 2\alpha^T W\beta
 \le UV+V(1-U)+U(1-V)
 =1-(1-U)(1-V)\le1,
```

proving (2). The endpoints need not belong to the covering clique.

## Summing and eliminating the degree weights

Let $`q`$ be the number of covering cliques. Put
$`E=\sum_{i,j}x_i x_j w_{ij}/2`$, $`N=\sum_i x_i n_i/2`$.
Average (2) over independent endpoints of law $`x`$ and sum over
the covering cliques. Every positive middle edge is counted at
least once, so

```math
 T=\sum_{i,j} w_{ij} z_i d_i z_j d_j\le q/2 .
```

When the graph of positive $`w`$ is bipartite, every contributing
three-edge path has endpoints on opposite sides. The probability
of this is at most one half, so $`T\le q/4`$ in that case.

On ordered pairs with $`w_{ij}>0`$, the geometric mean of

```math
 w_{ij}z_i d_i z_j d_j,\qquad
 w_{ij}x_i x_j n_i/d_i,\qquad
 w_{ij}x_i x_j n_j/d_j
```

is $`w_{ij}x_i x_j`$. Each of the last two arrays sums to at most
$`2N`$. Hölder's inequality proves
$`(2E)^3\le T(2N)^2`$. Hence

```math
 N\ge 2E^{3/2}/\sqrt q,
 \qquad N\ge 2\sqrt{2/q}\,E^{3/2}\quad\text{in the bipartite case}.
```

Finally the [capped score inequality](HIGH-SCORE-STABILITY.md) gives
$`P\le1/8+E/2`$ for the positive contribution to the objective, by
$`2(y_{ij})_+=\min(2(y_{ij})_+,1)+w_{ij}`$. Writing $`F=P-N`$,
we get the unrestricted bound

```math
 F\le \frac18+\frac E2-\frac{2E^{3/2}}{\sqrt q}
 \le \frac18+\frac q{216}.
```

The last maximum over $`E\ge0`$ occurs at $`E=q/36`$.
For ten covers this is $`37/216\lt10/56`$. With bipartite
high-score graph the same maximization gives
$`F\le1/8+q/432`$, already less than $`9/56`$ at nine covers.

## Overlap of the two endpoint neighborhoods

There is a further gain without any bipartiteness assumption. For a
fixed label $`S`$ and endpoints $`l,m`$, put

```math
 D_{lm}=\sum_{i\in S}z_iw_{li}w_{im}.
```

This lies in $`[0,1]`$ by $`U\le1`$. A type in $`I\cap J`$ cannot
participate in a positive middle edge in (2). Indeed the graph of
positive $`w`$ is triangle-free by the three-vertex constraint, and
each of $`I,J`$ is an independent set in that graph. Delete their
intersection from both sets. Their new totals $`U',V'`$ are each at
most $`1-D_{lm}`$ since the weights $`w`$ are at most one.

The same proof of (2) applies to these smaller sets. Write $`T_{lm}`$
for its left side, which is unchanged by the deletions. Combining that
proof with the trivial upper bound $`U'V'`$ gives

```math
 T_{lm}\le\min\{(1-D_{lm}^2)/2,(1-D_{lm})^2\}
 \le \tfrac23(1-D_{lm}).
```

For the last step use the first bound up to $`D_{lm}=1/3`$ and the
second thereafter.

Now average over independent endpoints of law $`x`$, still for this
one label. Write $`T_S`$ for the average of $`T_{lm}`$. The mean of
$`D_{lm}`$ is $`\sum_{i\in S}z_i d_i^2`$. It is at least $`T_S`$.
In fact, put $`b_i=z_i d_i`$ on $`S`$ and zero elsewhere. Then

```math
 T_S=\sum_{i,j}w_{ij}b_i b_j
 \le\sum_{i,j}(y_{ij})_+b_i b_j
 \le\sum_{i,j}n_{ij}b_i b_j
 \le\sum_{i\in S}z_i d_i^2 .
```

The middle inequality uses nonpositivity of $`b^TYb`$ on a clique,
obtained by approximating large multiples of $`b`$ by integer profiles
and dividing by the square of the scale. The last one is the
arithmetic-geometric mean bound above with $`h_i=b_i/x_i`$.

Consequently $`T_S\le 2(1-T_S)/3`$, or $`T_S\le2/5`$. Summing now
gives $`T\le2q/5`$. The same Hölder calculation yields

```math
 N\ge \sqrt{5/q}\,E^{3/2},
 \qquad
 F\le\frac18+\frac E2-\sqrt{5/q}\,E^{3/2}
 \le\frac18+\frac q{270}.
```

The maximum is at $`E=q/45`$. This excludes **nine** covering cliques
unconditionally, since $`19/120\lt9/56`$. The eight-cover value of
the bound is still above $`8/56`$.

No assumption of a complete bipartite high-score graph, constant
positive scores, or stationarity of the original dual was used. The
first-derivative argument was confined to the separate inequality (1).
This is a written research argument without independent review or
Lean verification. It does not determine the sharp ratio.
