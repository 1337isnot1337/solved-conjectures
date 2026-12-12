# A bound for clique partitions from a bounded number of covering cliques

For a simple graph $`G`$, write $`\mathrm{cp}(G)`$ for the least number
of cliques partitioning its edge set and $`\mathrm{cc}(G)`$ for the
least number covering it. Throughout we consider graphs with an edge.

**Theorem.** For each fixed positive integer $`q`$,

```math
 \limsup_{n\to\infty}
 \max_{\substack{|V(G)|=n\\\mathrm{cc}(G)\le q}}
 \frac{\mathrm{cp}(G)}{n^2}
 \le \frac18+\frac{q}{270}.
```

Consequently,

```math
 \limsup_{n\to\infty}
 \max_{\substack{|V(G)|=n\\\mathrm{cc}(G)\ge9}}
 \frac{\mathrm{cp}(G)}{n^2\mathrm{cc}(G)}
 \le \frac{19}{1080}\lt\frac{1}{56}.
```

The second conclusion holds uniformly in the cover number. For a
bounded sequence of cover numbers, pass to a constant subsequence
and use $`1/(8q)+1/270\le19/1080`$ for $`q\ge9`$. Along a sequence
tending to infinity, using one clique per edge gives a ratio tending
to zero. These alternatives suffice on a subsequence realizing the
upper limit.

The threshold matters for [the Erdős–Faudree–Ordman question](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html).
Take a clique of size $`3t`$ joined to four pairwise disjoint cliques
of size $`t`$, with no edges between the four. The minimum cover
number is four. Each partition clique uses $`a`$ central vertices
and $`b`$ others. For nonnegative integers,

```math
 ab-\binom a2-2\binom b2\le1,
```

since the maximum over $`a`$ is $`b(3-b)/2`$. Sum over the partition
to get $`\mathrm{cp}(G)\ge12t^2-\binom{3t}2-8\binom t2=(7t^2+11t)/2`$.
Thus the strict inequality in the question holds at $`1/56`$ for
infinitely many orders $`7t`$. This choice of sizes comes from
[earlier work in the project](https://github.com/1337isnot1337/solved-conjectures/blob/fdd8d72ab2e9264b43d9e317af730498cb2c80c9/research/erdos-faudree-ordman-clique-partition-ratio/REDUCTION.md).
The [full ratio proof](PROOF.md) combines this lower bound and the
large-cover estimate here with the small-cover cases.

## From covers to a finite set of types

Fix $`q`$ and take a sequence with an edge cover by $`q`$ cliques,
repeating cliques if needed. Each nonisolated vertex has a type,
the nonempty subset of $`[q]`$ listing its covering cliques. Two
distinct vertices are adjacent exactly when their types intersect.
Give isolated vertices the empty type. On a subsequence realizing
the upper limit, pass to convergent type proportions. Discard the
$`o(n)`$ vertices of nonempty types of limiting mass zero, using
$`o(n^2)`$ individual edges for any edges incident to them. If
the remaining nonempty types have total limiting mass zero we are done.
Otherwise we may delete isolated vertices and renormalize the order
to the retained vertices. An upper bound in this normalization also
holds in the original one. Denote the resulting positive limiting
proportions by $`x_i`$, with $`\sum_i x_i=1`$.

A profile $`a`$ gives the multiplicities of types in a clique.
These are nonnegative integers supported on pairwise intersecting
types. For a cutoff $`L\ge2`$, form the following linear program.
Its rows are the unordered adjacent type pairs, including diagonals.
For each profile of size two through $`L`$ buy a nonnegative amount
$`b_a`$ at unit cost. The purchased edge totals must equal
$`e_{ij}=x_i x_j`$ off the diagonal and $`e_{ii}=x_i^2/2`$ on it.
One unit of profile $`a`$ supplies $`a_i a_j`$ or $`\binom{a_i}2`$,
respectively. Size-two profiles alone make this feasible.

### Passing from the linear program to partitions

We include the rounding argument from the earlier reduction to specify
the limit being bounded. For this paragraph let $`n`$ be the retained
order and $`m_{ij}=(e_{ij}+o(1))n^2`$ the actual edge count in a row.
Fix a minimum-cost purchase and $`0<\eta<1`$. Independently label each
edge of row $`ij`$ by profile $`a`$ with probability

```math
 (1-\eta)b_a c_{ij}(a)n^2/m_{ij},
```

where $`c_{ij}(a)`$ is its supply in that row. Leave the edge unlabelled
with the remaining probability. This is possible for all sufficiently
large $`n`$ since the displayed probabilities sum to $`1-\eta+o(1)`$.
By concentration the labelled counts for each purchased profile are
$`(1-\eta)b_a\binom{k}2 n^2+o(n^2)`$, where $`k`$ is its size.

For $`b_a>0`$ and $`k\ge3`$ use the uniform hypergraph whose vertices
are edges labelled $`a`$ and whose hyperedges are the edge sets of
copies of that profile all of whose edges have this label. Write $`C_a`$
for the expected number of these copies. It has order $`n^k`$ since
all relevant types have positive mass and all required label
probabilities have positive limits. By symmetry within each row, an
edge conditioned to have that label has expected degree

```math
 \frac{C_a c_{ij}(a)}{(1-\eta)b_a c_{ij}(a)n^2}
 =\frac{C_a}{(1-\eta)b_a n^2}.
```

This is the same in all used rows. Conditional on the chosen edge's
label, changing another label incident to it changes this degree by
$`O(n^{k-3})`$. A disjoint edge changes it by $`O(n^{k-4})`$ for
$`k\ge4`$ and by zero for triangles. The sum of squared change bounds
is $`O(n^{2k-5})`$. The bounded-differences inequality with deviation
$`n^{-1/4}`$ times the mean therefore gives failure probability
$`\exp(-\Omega(\sqrt n))`$. A union bound gives simultaneous
near-regularity. Two distinct graph edges determine at least three
vertices, so all codegrees are $`O(n^{k-3})`$, negligible compared
with the degrees of order $`n^{k-2}`$.

By the [Pippenger–Spencer edge-colouring theorem](https://doi.org/10.1016/0097-3165(89)90074-5),
the hyperedges split into at most $`(1+o(1))`$ times the maximum degree
many matchings. Counting incidences and averaging, one matching covers
all but $`o(n^2)`$ vertices of this hypergraph. Use its cliques, the
labelled size-two profiles, and one edge at a time for the leftovers.
The profile pools are disjoint, and there are finitely many of them.
The cost divided by $`n^2`$ is at most
$`(1-\eta)\sum_a b_a+\eta\sum_{i\le j}e_{ij}+o(1)`$.
Letting $`\eta`$ tend to zero after the upper limit bounds the normalized
partition cost by the optimum for each fixed $`L`$.

### Letting the cutoff grow

By finite linear programming duality, for each $`L`$ the optimum
equals the maximum of $`F=x^TYx/2`$ over symmetric real arrays $`Y`$
with absent entries zero, subject to

```math
 \sum_{i\lt j}a_i a_j y_{ij}+\sum_i\binom{a_i}2y_{ii}\le1
```

for each permitted profile. All entries are at most one by the
two-vertex constraints. Each entry on a used row is also bounded
below uniformly in $`L`$ at an optimum because its coefficient in
the objective is positive and $`F\ge0`$. Passing to a convergent
subsequence of optimizers as $`L\to\infty`$ gives an array feasible
for every profile, whose objective still bounds the upper limit in
question. In particular $`y_{ii}\le0`$ by using many copies of
one type.

For any vector $`b\ge0`$ supported on mutually intersecting types we
have $`b^TYb\le0`$. Indeed apply the constraints to the coordinatewise
floors of large multiples of $`b`$, divide by the square of the multiplier
and pass to the limit.

### Capping the positive scores

Set $`p_{ij}=(y_{ij})_+`$, $`n_{ij}=(-y_{ij})_+`$ and
$`w_{ij}=(2y_{ij}-1)_+`$. Let $`P,N,E`$ be half the quadratic forms
at $`x`$ of $`p,n,w`$, respectively. Then $`F=P-N`$ and

```math
 P\le \tfrac18+E/2 .
```

Indeed $`2p_{ij}-w_{ij}=\min(2p_{ij},1)`$. Maximize half the quadratic
form of this capped array over probability vectors, choosing a
maximizer of smallest support. If a pair in the support has entry
zero, holding their sum fixed makes the objective affine in either
mass. Moving to an endpoint would reduce the support. Thus all pairs
on the support are positive. The one-copy profile on that clique
bounds the sum of their original scores by one, so the capped scores
sum to at most two over unordered pairs. Individually they lie in
$`[0,1]`$. Their weighted sum is at most the sum of the two largest
pair products of masses, or just the sole product if there is one.
Any two edges form a bipartite graph and their mass sum is at most
the product of the two side totals, hence at most $`1/4`$. A singleton
support gives zero. This proves the bound.

The remaining task is to charge a definite negative mass to the
excess scores $`w`$. The next lemma does so even when some cross
entries vanish.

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

An array can meet our hypothesis while violating the displayed
rectangle bound on a rectangle with only three positive entries.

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

by bounding twice a product by the sum of the two squares. Use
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

Finally the capped score inequality above gives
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
unconditionally, since $`19/120\lt9/56`$. At eight covers the
bound still exceeds $`8/56`$.
