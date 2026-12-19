# A full interval of even cycle lengths from local restrictions

**Candidate partial theorem, 12 December 2026.** eg12 for Cinna Davis,
[tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661108894).
This is a written research argument under self-review. I have no
independent review or formal verification of this argument.

**Claim.** Fix a real number $`r\ge2`$. There is a constant A depending
only on r with the following property. Let G be a nonempty finite
simple graph of order n, minimum degree at least three and maximum
degree $`\Delta`$. Let L be an integer with

```math
L\ge A\log(2\Delta).
```

Suppose **no two different cycles of length at most L share an edge**.
Then for some integer m with

```math
L^2\lt m\le\min(n,(\log(2n))^A)
```

G contains a simple cycle of **every even length** in
$`[m/r,m]`$. Here and below logarithms and information are in base two.

With $`r=2`$ this forces a power of two. Consequently, in any
counterexample to Erdős–Gyárfás two distinct cycles of length
$`O(\log(2\Delta))`$ must share an edge. In particular there must be
a theta subgraph (three internally disjoint paths between the same two
vertices), hence an **even** cycle, of that same order of magnitude.
Indeed, if two different cycles share an edge, a segment of one off
the other has distinct ends on the other. That segment and the two
arcs between its ends give a theta. Two of the three paths have the
same parity. Their union is an even cycle of length at most $`2L`$.

[Theorems A and B of Nostos](https://doi.org/10.5281/zenodo.24635956)
already force bounded girth and linearly many disjoint bounded cycles
with no maximum degree assumption. For related sufficient conditions
see the [source screen](SOURCES.md). We seek an entire multiplicative
interval, allowing arbitrarily many disjoint short cycles, including
triangles. [EvanDashRust's earlier bounded theta
theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/BoundedThetaPacking.md)
already states a stronger version of the dyadic corollary, with an
absolute bound even after sparse deletion. We claim no new dyadic
corollary from the overlap condition. The unrestricted Erdős–Gyárfás problem remains open
in this work.

## Outline

Suppose every proposed interval misses an even length.
Give each simple path a positive
weight. We will try to make the total weight of **all lengths** from
each prescribed directed edge equal to the same large number. We choose
the weights by a fixed point. A simple path has fewer than $`|V(G)|`$
edges, so that number cannot grow without bound if the turn weights stay
bounded.

The main step in making the fixed point work is to prevent the weight
from concentrating on long paths between two fixed terminals. In a large
family of such paths, keep everything outside a window of half the missing
length. Two completions of the window must meet internally. Most kinds
of meeting split the completions into several shorter paths and are rare
by induction. Near the ends we use information about two short segments
under the conditional law. Two different departures can avoid rejoining
early on the same side, and the two ends have almost independent laws.

Argue by contradiction along a sequence of failures with A tending to
infinity. Thus L tends to infinity and $`\log(2\Delta)=o(L)`$. Our
implicit constants are independent of the graph. This use of a sequence
requires no uniform choice of a degree bound.

## 1. A reference walk and path weights

Take L a sufficiently large integer. Call each cycle of length at most L
a polygon. Assume distinct polygons are edge-disjoint. At a vertex v,
group the incident edges into pairs belonging to the same polygon and
singletons for all other edges. Write b for the number of groups here.
It is at least two. Define a symmetric stochastic matrix $`P_v`$ of turns,
with zero diagonal. A turn between the edges of a pair has probability
$`1/2`$. A turn between different groups of sizes i and j has probability

```math
\frac{1}{ij(b-1)}.
```

The row sums equal one. Every allowed off-diagonal entry is at most
$`1/2`$ and at least $`1/(4\Delta)`$.

Start a walk at a specified vertex with a uniform first edge. Use the
turns P, with one modification. Immediately after following $`\ell-1`$
edges of a polygon of length $`\ell`$, disallow the last edge of that
polygon and double the probabilities of all other nonbacktracking
choices. This is a stochastic rule, even on walks that revisit old
vertices. When there are at least two possible continuations each has
probability at most one half. In fact after a doubling the remaining
probabilities are $`1/(j(b-1))`$ on groups of size j. When there is
only one possible continuation, the
vertex is cubic and the walk just followed all but one edge of a
polygon. The next edge is a singleton there. Along a simple path any two
such times are separated by at least three steps. The next singleton
belongs to no polygon, and a new forced turn needs at least two polygon
edges.

For symmetric zero-diagonal matrices $`T_v`$ of positive off-diagonal
turn weights define W on a simple path to be the product of its internal
turn weights from T, with the same factor of two at each turn **after**
a run of $`\ell-1`$ consecutive edges on an $`\ell`$-gon. If the run ends
at the last vertex there is no following turn and no factor for it.
Weights of paths of zero or one edge are one. Throughout the proof the
entries of T are at most one. We will work with

```math
T=aP(1+O(L^{-6})),\qquad 1/2\le a\lt 1,
```

entrywise, with a fixed implicit constant. Write $`\pi_x`$ for the
reference walk law started at x. On a simple path Q of length m from x,

```math
W(Q)\le \Delta\,2^{O(mL^{-6})}\pi_x(Q).
```

Here the reference walk need only agree with Q for its first m steps.
Reversing a simple path changes W by a factor between $`1/2`$ and two.
Only a full run at an end can change its bonus, one at each end in
opposite directions. Splitting a path into two at a vertex gives

```math
W(Q)\le 2 W(Q_1)W(Q_2).
```

There is just one new turn at the join, and at most one bonus gained
from the run at or across that join. When splitting at a **shared edge**
instead, with that edge last in the first part and first in the second,
we have

```math
W(Q_1)W(Q_2)\le W(Q)\le 2W(Q_1)W(Q_2).
```

All turns are then counted exactly once and every bonus already present
in a part is still present. These comparisons include paths consisting
of just an edge.

Write $`Z_{e,m}`$ for the sum of W over simple m-edge paths beginning
with the directed edge e, and $`p_m(x,y)`$ for the sum on simple m-edge
paths from x to y. Use $`p_m=\max_{x,y}p_m(x,y)`$. Let

```math
K=4,\quad B=\lceil L/10\rceil,\quad
D(j)=\delta L\max\{1,(j/L^2)^\alpha\},\quad q_j=2^{-D(j)}
```

where $`0\lt\alpha\lt1/8`$ and $`0\lt\delta\lt 10^{-3}`$ will be
chosen depending only on r.
We impose the following temporary bounds and show how to make them
strict.

```math
Z_{e,m}\le K\quad(m\ge1),\qquad p_m\le q_m\quad(m\ge B).
\tag{1}
```

The first bound gives forward path sums from any vertex at most
$`K\Delta`$, and backward sums ending at any vertex at most
$`2K\Delta`$. For any fixed $`c>0`$ and $`C>0`$,

```math
\sum_{j\ge B} j^C 2^{-c D(j)}=2^{-\Omega(L)}.
```

Sum first up to $`L^2`$, then over dyadic intervals. Any fixed power
of $`\Delta`$ or L can be absorbed in this estimate.

## 2. The short initial scale

For $`1\le j\le B`$ we have $`p_j\le O(\Delta\,2^{-j/4})`$ for large L.
Fix one j-edge path between the two terminals. Decompose it into runs
on polygons and individual singleton edges. Every other j-edge path
between the terminals uses those blocks in order. To see this, split
the other path at all visits to the fixed one. Any segment off the
fixed path forms a cycle of length at most $`2j\le L`$ with the part
of the fixed path it bypasses. Thus the entire bypassed part lies on a
single polygon and the new segment uses that polygon. No boundary
between consecutive blocks can be skipped, and a simple path can visit
each boundary only once. Within a polygon the two choices are its arcs
between the prescribed entry and exit.

Here is a bound on the total reference probability even after summing
over both arc choices in every block. Given the direction of the first
edge in a polygon of length $`\ell`$, the probability of following its
specified r-edge arc and then exiting the polygon is

```math
2^{-\min(r,\ell-2)}\le 2^{-r/2}.
```

This includes the forced exit for $`r=\ell-1`$. Multiply probabilities
by $`2^{1/4}`$ for each edge traversed. The last estimate pays for the r
edges and also for one singleton immediately following this block, if
any. Conditional on exiting, the probabilities for the next block's
first-edge choices sum to at most one. A prescribed singleton following
a singleton has probability at most $`1/2`$, so pays for itself. The
first edge if a singleton, and a terminal polygon that does not have to
be exited, cost at most constant factors. For the latter the probability
given the first edge is $`2^{-(r-1)}`$. Multiplying these bounds, or
inducting backwards over the block list, gives the claimed estimate by
the comparison of W with the reference walk.

For $`B\le m\le L^2`$, split off a final segment of length B. Under the
first bound in (1),

```math
p_m\le 2 K\Delta\,p_B\lt q_m
```

for all sufficiently large L, since $`\log(2\Delta)=o(L)`$ and
$`D(m)=\delta L`$.
For $`m=B`$ the short initial estimate itself suffices.

## 3. Long paths cannot concentrate

**Bridge estimate.** For suitable $`\alpha,\delta`$ and all sufficiently
late members of the sequence, (1) implies $`p_m\lt q_m`$ for all $`m\ge B`$.

First dispose of $`m>(\log(2n))^A`$. Here $`D(m)>4\log(2n)`$ for
large A since $`D(m)\ge\delta m^\alpha`$. If $`m>L^2`$, splitting at
$`j=\lfloor m/2\rfloor`$ gives

```math
p_m\le 2n q_j q_{m-j}\lt q_m
```

because $`D(j)\ge3^{-\alpha}D(m)`$. If $`m\le L^2`$ Section 2 suffices.

Now take $`L^2\lt m\le(\log(2n))^A`$ and suppose $`p_m(x,y)\ge q_m`$.
Paths of length m exist, so $`m\lt n`$. Choose a missing even length
$`2h\in[m/r,m]`$. Give the simple paths $`X=(X_0,\ldots,X_m)`$
between the terminals the law $`\mu(X)=W(X)/p_m(x,y)`$.
Choose u uniformly in
$`\{1,\ldots,m-h-1\}`$, independently of X, and expose

```math
\mathcal O=(u,X_{0:u},X_{u+h:m}).
```

Indices in a segment include both endpoints. Write $`\nu`$ for the
conditional distribution of the h-edge segment from $`X_u`$ to
$`X_{u+h}`$. We will draw two conditionally independent samples from it.
Both are simple and have the same distinct endpoints. They **must**
meet internally, since disjoint interiors would give a cycle of length
$`2h`$.

We first prove three properties of this experiment. A parameter
$`\eta\in(0,1/(64r))`$ will be taken small, then $`\alpha`$ small
depending on $`\eta`$, then $`\delta`$ small, then A large. The laws below always condition on the
specified outside, even when estimates are averaged over that outside.

### 3.1. Size of a conditional atom

Except on a set of outsides of probability tending to zero,

```math
\nu(Q)\le 4\cdot 2^{1.1D(m)} W(Q)
\quad\text{for all completions }Q.
\tag{2}
```

Indeed let Z be the total weight of completions including both outside
parts, divided by the product of the two outside weights. Under the
outside law, $`\mathbb E(1/Z)\le 2(K\Delta)^2 2^{D(m)}`$ by summing
the two outside weights independently. Apply Markov's inequality and
split at the two ends of the window.

### 3.2. Short end segments are almost independent

The joint law under $`\nu`$ of the first B steps from the left and the
first B steps **backwards** from the right is within $`O_r(\sqrt\delta)+o(1)`$ in
expected total variation of two independent reference walks of those
lengths. Each reference walk starts with the already exposed history
on its side, in its own direction. The estimate is uniform for $`m>L^2`$.

Here are details of the entropy budget. For any group of disjoint
consecutive intervals of j steps each, covering steps from index s to
index t, expose each from left to right given its prefix and a suffix
beginning strictly after t. Allow the known suffix to vary with the
interval. The **sum of expected relative entropies** of these exposed
blocks against the forward reference transitions is at most

```math
D(m)+O(\log(2\Delta)+mL^{-6}).
\tag{3}
```

To prove this, enlarge the conditioning for each block to include the
suffix beginning at $`t+1`$. This can only increase expected relative
entropy. The reference transitions already depend just on the prefix.
The chain rule now gives the relative entropy for the whole group,
conditional on the initial prefix and this common suffix. For a full
path X its probability under $`\mu`$ is bounded by

```math
2^{D(m)+O(\log(2\Delta)+mL^{-6})}
\pi_x(X_{0:s})\,\pi(X_{s:t}\mid X_{0:s})\,
\pi_y(\overleftarrow{X_{t+1:m}}).
```

Indeed the forward law factors exactly through index t. Drop the
probability of the step to index $`t+1`$ and use the turn-product
comparison at the join and under reversal for the remaining suffix.
An initial history can create at most one extra doubling on that
suffix. A single-vertex piece has probability one. Divide by the
outside probability under $`\mu`$, take logarithms and average.
The expected log of the product of the two exterior reference laws
divided by the exterior law under $`\mu`$ is nonpositive by the
nonnegativity of relative entropy. This proves (3). It works in the
reverse direction too, since reversing W costs at most a factor two.

Apply (3) with $`j=B`$ to the left segments. Group the possible
starting indices by residue modulo B and split each list into groups
of span at most $`h/2`$, including their final segment. This uses
$`O_r(B)`$ groups and guarantees that every conditioned suffix starts
after the end of its group. For the right segments, give the conditioning
also the B steps already exposed from the left. Read backwards. The
remaining span $`h-B`$ still allows the same grouping. The chain rule
and division by the number of windows bound the expected joint relative
entropy against the stated product law by

```math
O_r\big(B(D(m)+\log(2\Delta)+mL^{-6})/m\big)
=O_r(\delta)+o(1).
```

Here $`D(m)/m\le\delta/L`$ and $`\log(2\Delta)=o(L)`$.
Pinsker's inequality and Cauchy–Schwarz give the assertion. We only used nonnegative
relative entropy, its chain rule and Pinsker's inequality here. These
are standard for finite probability spaces.

### 3.3. Controlling all intermediate prefix probabilities

Write $`\nu_i`$ for the marginal distribution of the first i steps
from either designated end, and measure the path U in that direction.
For a sample from $`\nu`$, except with probability at most
$`C_r\eta^{1-\alpha}+o(1)`$ averaged over outsides, simultaneously

```math
\nu_i(U)\le 2^{D(\max(i,B))/16}W(U)
\qquad (1\le i\le\eta m).
\tag{4}
```

The constant $`C_r`$ can be chosen uniformly in
$`0\lt\alpha\lt1/8`$. The term tending to zero may depend on the
chosen $`\alpha,\delta`$.

To see this, for $`j\le 2\eta m`$ we have

```math
\mathbb E \log \frac{\nu_j(U)}{W(U)}
\le C_r\big(\log(2\Delta)+jD(m)/m\big).
\tag{5}
```

Use the same grouping proof as for (3), with j in place of B. For a
group of k consecutive blocks, the comparison is now with the product
of the k individual W weights. Splitting at all junctions, including
the one-edge gap to the exterior suffix, costs at most
$`2^{k+2}`$. The two exterior W sums are bounded by (1). Thus the sum
of expected log ratios in a group is at most
$`D(m)+O(\log(2\Delta)+k)`$, giving (5) after averaging. If reading backwards
include the one constant factor for reversing the full path. The
logarithm in (5) may be negative. The argument only enlarges the
conditioning in its numerator. The denominator depends on the observed
block alone.

Fix the outside. If some prefix of length at most j has probability
exceeding $`2^t`$ times its W weight, stop at the first such prefix.
These first-hit cylinders are disjoint. Their union E has total
j-step W weight at most $`2K\Delta\, 2^{-t}\nu_j(E)`$ by splitting off
the remainder. The whole j-step W mass is at most $`K\Delta`$. The
log-sum inequality on E and its complement now gives

```math
\mathbb E_\nu\log\frac{\nu_j(U)}{W(U)}
\ge \nu_j(E)t-O(\log(2\Delta)).
```

Start at $`j_0=\min(L^2,\lfloor\eta m\rfloor)`$, at least B for
large L. This one use of the stopping estimate covers **all** smaller
prefixes with $`t=D(B)/16`$, since D is constant up to $`L^2`$.
Double j until the first j at least $`\lfloor\eta m\rfloor`$, using
$`t=D(j/2)/16`$ at each new j. By (5) and
$`D(j)\ge (j/m)^\alpha D(m)`$ the failure bound is at most a
constant depending only on r times

```math
\sum_j \left(\frac{\log(2\Delta)}{D(j)}+(j/m)^{1-\alpha}\right).
```

The first sum is $`O_\alpha(\log(2\Delta)/(\delta L))=o(1)`$. The second is at most a constant times
$`\eta^{1-\alpha}`$, uniformly in our range. This proves (4).

### 3.4. Finding two disjoint completions

With probability bounded below by a constant $`c_0>0`$ the two
samples take different first edges at both ends, and on **each** of the
four first two-step segments the two edges are not paired at their
common vertex. Call this event E. Indeed, for any full path, at most
one third plus $`O(1/m)`$ of the window starts have a forced reference
turn at the left end. The same holds at the right end in reverse.
For at least one third minus $`O(1/m)`$ of starts neither side is
forced. This property is visible from the outside. For two independent reference walks at each such end, the probability
of taking different first steps is at least one half. At each new
vertex the probability of not using a paired edge is at least one
half as well, including a forced exit. Thus the reference probability
averaged over outsides is at least $`(1/3-O(1/m))2^{-6}`$.
Section 3.2 transfers this to the two conditional samples with error
$`O_r(\sqrt\delta)+o(1)`$. We can take $`c_0=1/500`$ for small enough
$`\delta`$ and large A.

On E the two left prefixes of B steps cannot meet after departing.
Otherwise, stopping at a first intersection gives a simple cycle of
length at most $`2B`$. At least one of its two departing arcs has
length at least two. Its first two edges are paired on that polygon,
a contradiction. The two right prefixes obey the same exclusion.
For a left and a right prefix taken from different samples, the
probability of meeting is $`O_r(\sqrt\delta)+o(1)`$ even without E. In **one** sample
such prefixes never meet since $`2B\lt h`$. Section 3.2 makes their
conditional joint distribution close on average to the product of its
marginals, which is the law from different samples. Choose
$`\delta`$ small enough that the sum for both cross pairs is less than
$`c_0/4`$ for large A.

We bound all remaining internal meetings by their two distances, each
measured from a chosen end of its own sample. If both distances i and
j from some ends are less than $`\eta m`$, and $`s=\max(i,j)\ge B`$,
use (4) on the four prefixes. On its success, for any fixed such i, j
and chosen ends, the probability of an intersection there is at most

```math
2^{D(s)/8}\, K\Delta\, q_s.
```

Indeed the two samples are conditionally independent. Sum the product of
their prefix probability bounds over possible meeting vertices, using
(1) for the longer prefix pointwise and the shorter in total. Summing
over all choices costs $`O(\Delta\sum_{s\ge B}s 2^{-7D(s)/8})=o(1)`$.
The probability of any failure of (4) can be made less than
$`c_0/4`$ by first taking $`\eta`$ sufficiently small and then
L sufficiently large.

In any other meeting, at least three of the four distances
$`i,h-i,j,h-j`$ measured from the two ends are at least $`\eta m`$,
where now i and j are measured from the left. Use (2) on both paths.
Splitting at the meeting vertex z, the weight sum is bounded, up to an
absolute factor, by

```math
2^{2.2D(m)}
\sum_z p_i(X_u,z)p_{h-i}(z,X_{u+h})
       p_j(X_u,z)p_{h-j}(z,X_{u+h}).
```

Three factors inside the sum are bounded pointwise by
$`2^{-\eta^\alpha D(m)}`$ and the fourth sums to at most
$`2K\Delta`$. After fixing $`\eta`$ choose $`\alpha`$ so small that
$`3\eta^\alpha>2.6`$. Even summing over $`m^2`$ positions gives
$`o(1)`$ uniformly for $`m>L^2`$ since $`D(m)\ge\delta m^\alpha`$
and $`D(m)\ge\delta L`$. This also absorbs the exceptional
outsides in (2), counted just once.

Consequently the probability of E with no internal meeting is positive.
The resulting $`2h`$-cycle is forbidden. This finishes the bridge
estimate.

## 4. Normalizing the total mass

We will vary T continuously. For $`1/2\le a\lt 1`$ put $`\rho=1-a`$
and set

```math
F_e=\rho\sum_{m\ge1}Z_{e,m}.
```

The sums are finite. Our goal is $`F_e=1`$ for all directed edges.
First describe a local continuation equation and its linearization.
The linearization will let us absorb small errors without losing
symmetry under reversing a path.

### 4.1. Changing the matrix of turns

Introduce one real parameter $`s_e`$ per directed edge entering its
terminal vertex. We use

```math
T=aP+R(s)
```

for a linear map R acting separately at each vertex. Its values are
symmetric with zero diagonal and its row sums are s. For a polygon pair
of incoming edges i and j at a vertex prescribe the change on the turn
between them to be

```math
c_{ij}=\frac{s_i+s_j}{2}
 -\begin{cases}
 s_f/(2k)&\text{if there are k pairs and one singleton f},
 \\ 0&\text{otherwise}.
 \end{cases}
```

The residual row sums can be realized by symmetric changes between
distinct groups. With at least three groups the unsigned vertex-edge
incidence matrix of the complete multipartite graph on the groups
(with one vertex per incident edge, parts the groups) has full row rank.
Indeed a left null vector has opposite entries across each edge, hence
vanishes on a triangle and then everywhere. With two groups the two
residual group sums coincide by the formula, which is the only
condition in the connected bipartite case by the same null vector
argument. Choose linear right inverses on these images. We can arrange
$`\lVert R\rVert_\infty=O(\Delta)`$. With at least three groups,
place each individual residual at an incident edge i using a triangle
of three incident edges in distinct groups. Put half the residual on
the two links to i and minus half on the third link. This realizes
just the required residual at i. With two groups there are only the
two bounded cases already considered. Set
$`\tau=L^{-6}\Delta^{-3}`$ and restrict $`\lVert s\rVert_\infty\le\tau`$.
The lower bound on the nonzero entries of P gives the relative estimate
of Section 1.

### 4.2. Unfolding the first polygon

For a directed singleton e, the local total assuming all next masses
are one and ignoring later visits to the starting vertex is

```math
H_e^0=\rho+\sum_f T(e,f),
```

where f ranges over nonbacktracking next edges and $`T(e,f)`$ is the
corresponding turn.

For a polygon edge $`e=v_0v_1`$ list the polygon in that direction,
$`v_0,v_1,\ldots,v_{\ell-1},v_\ell=v_0`$. At $`v_t`$ write
$`u_t`$ for the continuing turn weight and $`A_t`$ for the sum of the
turns to edges outside the polygon. Put

```math
b_t=\prod_{i=1}^{t-1}u_i,\qquad
d_t=\begin{cases}1&t\lt\ell-1,\\2&t=\ell-1.\end{cases}
```

An initial run of t edges can stop at $`v_t`$ or take an exit there.
The corresponding local total is

```math
H_e^0=\sum_{t=1}^{\ell-1} b_t(\rho+d_t A_t).
\tag{6}
```

At $`s=0`$ these expressions are one. In (6) this follows backwards
from $`\rho+2(a/2)=1`$ at the last vertex and
$`\rho+a/2+(a/2)\cdot 1=1`$ elsewhere.

Write $`J_a`$ for the derivative of $`H^0`$ in s at zero. On singleton
rows $`(J_as)_e=s_e`$. On polygon rows denote the incoming parameters
in forward and reverse orientations at $`v_i`$ by $`s_i^+,s_i^-`$.
With $`q=a/2`$, differentiating (6) backwards gives

```math
(J_as)_e=
\sum_{t=1}^{\ell-2} q^{t-1}s_t^+
 +2q^{\ell-2}(s_{\ell-1}^+-c_{\ell-1}),
```

where $`c_{\ell-1}`$ is the prescribed change at the last polygon
turn. At every earlier vertex the change of the continuing turn and
the change of the sum of exit turns add to the row change, because
the baseline continuation value is one.

**Uniform invertibility.** Given the singleton rows, subtract their
known contributions. On each polygon the remaining map sends each
forward variable at i to

```math
\sum_{r=0}^{\ell-2} q^r s_{i+r}^+ -q^{\ell-2}s_{i+\ell-2}^-,
```

with the analogous expression reversing signs of orientation and
direction of indexing on the reverse rows. Indices are cyclic.
For $`\ell\ge4`$ subtract q times the following row in the same
orientation. The resulting map is identity plus an operator of
sup norm at most $`q^{\ell-2}(1+2q)\le1/2`$.
For a triangle let $`d_i=s_i^+-s_i^-`$. The two rows at i are
$`s_i^+ +q d_{i+1}`$ and $`s_i^- -q d_{i-1}`$. Subtract to get
$`d_i+q(d_{i+1}+d_{i-1})`$. The eigenvalues are $`1+2q,1-q,1-q`$,
bounded away from zero. This solves for d and then both orientations.
Consequently $`J_a^{-1}`$ exists and its sup norm is bounded uniformly
in all parameters. The singleton corrections subtracted within each
polygon are bounded by the maximum singleton change.

Also, uniformly for $`\lVert s\rVert_\infty\le\tau`$,

```math
H^0=\mathbf 1+J_a s+O(\lVert s\rVert_\infty^2).
\tag{7}
```

For large L all the continuing factors are below $`3/5`$ and all
the first derivatives of $`u_i`$ and $`A_i`$ are bounded, since the
latter comes from a row sum minus its paired entry. The second derivatives of products
in (6), in any two sup-norm unit directions, are bounded by a
convergent geometric sum with a quadratic factor in t. This proves (7).

### 4.3. Correcting for a return to the exposed part

For a directed edge f, give all simple paths beginning with f
probabilities $`\rho W/F_f`$. Define $`H_e`$ from $`H_e^0`$ by
multiplying each individual exit term to f by the probability under
this law of **avoiding** all vertices already exposed before the
exit vertex. For a singleton e this means avoiding the initial
vertex of e. In (6) at position t it means avoiding
$`v_0,\ldots,v_{t-1}`$. Stopping terms are unchanged. All probabilities
are continuous functions of T for $`a\lt1`$.

Let b denote the vector of stopping terms and M the matrix of the
corrected exit terms. The exact identities are

```math
H=b+M\mathbf 1,\qquad F=b+MF.
\tag{8}
```

Indeed the first exit resets the run, since the edge taken is outside
the current polygon. The turn into f and any bonus for the initial
run have already been counted, and the suffix starts with f. Conversely
each permitted suffix avoiding the exposed vertices gives a simple
path. This accounts for every term exactly once. In particular,
$`H=\mathbf 1`$ implies $`F=\mathbf 1`$, because $`M\ge0`$ and every
row sum is then at most $`1-\rho`$.

Under (1) and $`1/2\le F_f\le2`$ for all f, the correction from
$`H^0`$ to H is $`2^{-\Omega(L)}=o(\tau^2)`$. To verify
this, a suffix starting at the exit vertex and returning to any
exposed vertex has to take at least $`L/2`$ edges before doing so.
For a singleton, a shorter return forms a polygon using that singleton.
For a polygon exit, take the first subsequent meeting with the polygon
and use the shorter polygon arc back to the exit. A return within
$`L/2`$ gives another polygon sharing edges with this one. The exit
cannot be a chord for the same reason.

For any specified nonempty prefix U beginning with f, its probability
under the suffix law is at most $`8W(U)`$. Split at the shared last
edge g of U. The numerator is at most $`2W(U) F_g`$ and the
denominator at least $`1/2`$. Thus the total probability of a forbidden
return is bounded by

```math
8L\sum_{j\ge L/2}q_j.
```

The coefficients of all exit terms in a row of $`H^0`$ have bounded
sum by (7). The claimed small error follows.

## 5. Fixed-length sums after normalization

If (1) holds and $`F=\mathbf 1`$, we claim

```math
Z_{e,m}\lt K
```

for all directed e and positive m. Take each such m-step prefix Q
with weight W and append a random suffix beginning with the **last
edge** f of Q, sharing that edge, using the law of Section 4.3.
The total weight before any restrictions is $`Z_{e,m}`$.
If the result is simple it contributes at most its weight times
$`\rho`$ by the shared-edge comparison. The split is recoverable from m.
Hence the total simple part is at most $`F_e=1`$.

Otherwise consider the first return after the join to an earlier
vertex of Q. Let i be the number of new edges before and including
this return, and j the number of edges in Q from that vertex to the
end. They form a simple cycle of length $`i+j`$.

If $`i+j\le L`$, the cycle is the polygon containing f and the first
new edge after f must continue on it. Under the law starting with f
this has probability at most $`1/2+O(L^{-6})`$. Indeed retain
just $`t\ge2`$ in (6), which gives $`a/2`$ at zero and varies by
$`O(L^{-6})`$ by the same geometric bound as (7).
Correcting for forbidden returns can only decrease it, and all next
masses are one.

For $`i+j>L`$ the total weight of the bad pairs is $`o(1)`$ uniformly
in e, m. Here are both summations.

* If $`i\ge j`$, fix Q. The suffix prefix probability bound and the
  split after f bound a return to the specified vertex by $`16q_i`$.
  Sum over the at most i choices of j and use $`Z_{e,m}\le K`$.
* If $`j>i`$, fix the part of Q preceding its last j steps, ending at z.
  If that part is empty use just the initial vertex of e, with mass one.
  For each possible last vertex v the sum for the j-step part is at
  most $`p_j(z,v)\le q_j`$, with a join factor of at most two.
  The suffix return contributes at most $`16p_i(v,z)`$, whose sum
  over v is at most $`32K\Delta`$. Sum over the at most j choices of i
  and use (1) on the initial part of Q.

Both estimates use the tail after $`L/2`$. Combining gives

```math
Z_{e,m}\le 1+(1/2+O(L^{-6}))Z_{e,m}+o(1),
```

which proves the strict bound for large L.

## 6. The fixed point

We include the existence argument because approximate normalization
by itself would allow an error growing exponentially with path length.

Work on the box $`1/2\le a\le a_1\lt1`$,
$`\lVert s\rVert_\infty\le\tau`$. For large L the T matrices on
the box are positive off the diagonal. Choose $`a_1`$ so close to one
that $`F_e\lt1/2`$ there for all e and s. This is possible for a
fixed finite G since T is bounded and only finitely many simple paths
are being summed. This choice does not change L.

Let V be the maximum of the following continuous quantities, omitting
irrelevant lengths at least the order of G:

```math
\lVert s\rVert_\infty/\tau,\qquad
Z_{e,m}/K,\qquad p_m/q_m\ (m\ge B),\qquad
F_e/2,\qquad 1/(2F_e).
```

The second quantity ranges over $`m\ge1`$. On the face $`a=1/2`$
all these quantities except possibly the first are strictly less than
one. Indeed $`W(Q)`$ on paths starting with a fixed edge is at most
$`(1/2+O(L^{-6}))^{m-1}`$ times the reference probability
conditional on that edge. Thus $`Z_{e,m}`$ has this geometric bound,
$`p_m\le\Delta(1/2+O(L^{-6}))^{m-1}`$ and
$`F_e\le1+o(1)`$. Also $`F_e>1/2`$ by the first two lengths, as
there is an available second step.

Map the box continuously to itself by clipping each coordinate of

```math
\left(a+1-V,\quad s-J_a^{-1}(H-\mathbf 1)\right)
```

to its own interval. Brouwer's fixed point theorem supplies a fixed
point. There $`V\le1`$, since $`V>1`$ would force a to its lower
endpoint where $`V\le1`$. Hence (1) and the bounds on F in Section 4.3
hold. By (7), Section 4.3 and uniform invertibility, the proposed new
s has norm $`O(\tau^2)`$, strictly inside the box. Thus no
clipping acts on s, $`H=\mathbf 1`$ and by (8) also $`F=\mathbf 1`$.
Sections 2, 3 and 5 then give the strict inequalities in (1).
All terms of V are strictly below one, forcing a to its upper endpoint.
This contradicts the choice of $`a_1`$ and proves the claim.

## Scope

The logarithmic dependence enters in bounding the masses from free
initial edges, comparing directed and undirected counts and keeping
the turn weights positive. The argument does not show that one can
take L independent of the maximum degree. When short cycles share
edges, the prescribed two-step exits, the local mass correction and
the first-return bounds may all fail. These are the main limits on
using this method for the unrestricted conjecture.

### Finite accounting checks

The [small check](check_turns.py) uses rational weights perturbed from
the reference turns at $`a=7/8`$ and polygons of length three. Run
`python3 check_turns.py` from this directory. It enumerates all oriented
simple paths of positive length in the line graph of $`K_{3,3}`$,
$`K_{3,4}`$ and the triangle expansion of $`K_4`$ (9,072, 876 and
6,060 paths respectively). On them it checks the reversal and splitting
inequalities and all 96 rows of the exact renewal identity for F in (8).
These examples need not avoid dyadic cycles. The checks test the weight
accounting only. The proof of the asymptotic estimates uses no computation.
