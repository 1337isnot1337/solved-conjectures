# A subquadratic exponent for the Ramsey coefficient of degenerate graphs

**Partial result on [Sudakov's conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1610).**
This is a written proof with [finite checks and an author audit](REVIEW.md).
There is no Lean formalization. The proof has had no independent review.
The [conjecture of Sudakov, §4](https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf#page=7)
asks for a coefficient exponential in $`O(d)`$. It remains open.

**Theorem.** For every positive integer $`d`$ and every $`d`$-degenerate
graph $`H`$ on $`n\ge1`$ vertices,

```math
r(H,H)\le n\,2^{O(d^{3/2}(\log(2d))^2)}.
```

Here $`r(H,H)`$ is the least size of a complete graph for which every
red–blue edge colouring contains a monochromatic copy of $`H`$.
We work with finite simple graphs, and every nonempty subgraph of $`H`$ has minimum degree at most $`d`$. By deleting
a vertex of degree at most $`d`$ repeatedly and reversing the deletion
order, we obtain an order with at most $`d`$ earlier neighbours at each
vertex. It follows that any subgraph on $`a`$ vertices has at most
$`da`$ edges. Fix a proper colouring $`c`$ of $`H`$ with
$`q=d+1`$ colours, obtainable by greedy colouring in this order.

[Lee](https://arxiv.org/abs/1505.04773) proved the existence of a linear
coefficient for fixed degeneracy. [Chen and Lin, v1, Theorem 1.4](https://arxiv.org/pdf/2612.04043v1#page=3)
give $`2^{O(d\chi(H))}`$, at most $`2^{O(d^2)}`$, using the clique
method of [Draganić and Sudakov](https://arxiv.org/abs/2612.02430) and
Lee's embedding argument. The estimate here improves the general
exponent for large chromatic number. The earlier bound remains better
for small chromatic number.

[Two further estimates](LAYERS.md) use the order or the maximum degree
in the exponent. In particular the Ramsey number is $`n^{1+o(1)}`$
when $`d\log^3(2d)=o(\log n)`$. This gives part of
[Conlon–Fox–Sudakov Conjecture 2.16](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf#page=19).

The [ordered partition theorem](BATCHES.md) replaces the chromatic factor by a multiple colouring parameter on just the edges between parts, provided each vertex has bounded degree into its own and earlier parts combined. In particular it proves the logarithmic order in Conlon–Fox–Sudakov Conjecture 2.16 for bounded fractional chromatic number. [Proof checks](BATCH-CHECKS.md).

[Reusing the bound at clique separators](SEPARATORS.md) allows arbitrarily deep joins of pieces from the ordered partition theorem along old cliques. The exponent depends on the largest local position budget and separator size. This covers the nested cones obstructing the earlier argument. The extension admits some additional steps with arbitrary earlier neighbours but encounters a new obstruction with pairs of ancestors. [Checks and sources](SEPARATOR-CHECKS.md).

[Choosing unrelated ancestors in a tree of graphs](ANCESTORS.md) gives the exponential bound for that paired-ancestor example and a more general family. It allows arbitrary parent sets at the edges of a rooted tree, with a cost given by the largest sum on one branch. [Audit and finite checks](ANCESTOR-CHECKS.md).

## Strategy

Peel off vertices of degree at most $`2^T`$ one layer at a time, with
$`T`$ of order $`d^{3/2}\log d`$. After $`O(d^2/T)`$
layers, only an exponentially small core remains. A host that is dense
between all sufficiently large pairs of sets in both colours allows an
embedding of each layer. We first set up common neighbourhoods from
the deeper layers into the shallower ones by dependent random choice
in both colours. The working set shrinks by a factor at most
$`2^{O((d^3/T)\log d)}`$ in each such restriction.
We group about $`\log d`$ layers at a time. This lets us find a
fresh host with the density property whenever the working set becomes
too small for the old property to apply. The number of remaining
target vertices drops faster than the host size does. We end either
with a near-complete multipartite host for the remaining target or
with a core small enough to use the clique method.

The difficulty is that the core embedding might leave some vertices
with very few candidates. Even an exponentially small fraction of
$`n`$ can be arbitrarily large. We set aside a reserve in the core host.
A weight propagated along edges measures how much choice a vertex
might lose from unusually constrained neighbours. We move vertices of
large weight into the reserve, closing successive weight levels under
a degree condition. This controls the number of earlier neighbours and
the number of used reserve vertices at the same time.

We use binary logarithms and take $`d`$ sufficiently large throughout.
Increasing the absolute constant gives the theorem for smaller $`d`$
by monotonicity in degeneracy.

## Parameters

Fix

```math
\begin{gathered}
A=10^{16},\qquad \xi=2^{-A d^2},\qquad M=\xi^{-300},\qquad D=12d,
\\ s=64d,\qquad p=d^{-8},\qquad
T=\left\lceil A d^{3/2}\log(2d)\right\rceil ,
\\ L=\lceil 1000 A d^2/T\rceil,\qquad
b=\lceil 10^7 A d^3/T\rceil,\qquad
\epsilon=2^{-10T},\qquad g=\lceil10^7\log(2d)\rceil.
\end{gathered}
```

In particular $`T=o(d^2)`$ and $`d\log d=o(T)`$ with $`A`$ fixed.
We will use the following bound on the loss within one group.

```math
g(2+2b\log(2/p))\le T.
```

Indeed, the ratio of the left side to $`T`$ tends to
$`16\cdot10^{14}/A<1`$.

## 1. A host with both colours available

A set $`S`$ will be called bi-dense in a colour if any two disjoint
subsets of size at least $`\epsilon |S|`$ have edge density at least
$`p`$ in that colour.

We use the sparse-cut recursion of [Conlon, Fox and Sudakov, Lemma 2.1](https://people.math.ethz.ch/~sudakovb/two-ramsey-problems.pdf),
in a form that retains a set bi-dense in both colours. Compare also
[Fox and Sudakov, §3](https://people.math.ethz.ch/~sudakovb/2remarks-burr-erdos.pdf).
Here are the details. Put $`h=\lceil\log q\rceil`$ and let $`m_0\ge1`$ be real.
On a host set of size at least $`(2/\epsilon)^{a+b'}m_0`$,
$`0\le a,b'\le h`$, we can find one of the following.

* A set of size at least $`m_0`$ bi-dense in both colours.
* A family of $`2^a`$ disjoint sets of size at least $`m_0`$ each,
  with red density at least $`1-4\cdot2^h p`$ between every pair.
* The analogous blue family of $`2^{b'}`$ sets.

Induct on $`a+b'`$. A zero parameter gives an immediate one-set family.
If the first outcome fails, suppose by symmetry there is a cut
$`X,Y`$ of the required relative sizes with blue density below $`p`$.
Keep the half or more of $`X`$ having blue degree at most $`2p|Y|`$
into $`Y`$. Apply induction there with $`a-1,b'`$. We are done
unless we get the smaller red family. For each of its sets $`Z`$,
discard from $`Y`$ all vertices with blue degree into $`Z`$ above
$`4\cdot2^h p |Z|`$. This removes at most $`|Y|/(2\cdot2^h)`$
per set. Apply the same induction to the remaining half or more of
$`Y`$. Two smaller red families combine as required.

We will use $`a=b'=h`$. In either family outcome take $`q`$ of
the sets. In each discard every vertex missing more than a
$`1/(32D)`$ fraction of some other set in the given graph colour.
The fraction discarded is at most $`128D q2^h p<1/2`$ per set.
We obtain disjoint $`A_1,\ldots,A_q`$, each of size at least
$`m_0/2`$, with each vertex adjacent in the family colour to all
but a $`1/(16D)`$ fraction of every other set.

## 2. Preparing the layers in both colours

Start with an arbitrary two-colouring on a set $`S`$ with
$`N=|S|=2^{100Th}n`$. We prepare at most

```math
L_*=\min\{L,\lceil 2\log(2n)/T\rceil\}
```

layers, in consecutive groups of $`g`$, possibly fewer in the last
group. At the start of a group let $`u`$ be the number of layers
already prepared. Apply Section 1 in the current working set
$`W`$, initially $`S`$, with $`m_0=(\epsilon/2)^{2h}|W|`$.
If we obtain the family outcome, stop and put $`U=W`$. We call
this the **family case**. Otherwise let $`S'`$ be the new set
bi-dense in both colours, and start the group with it.

For each layer $`j`$ of the group, split the currently available
set (initially $`S'`$, subsequently $`U_{j-1}`$) as equally
as possible into $`B_j`$ and a working set. In the latter
retain a subset $`U_j`$ by two successive restrictions, one per
colour. We arrange that for each colour and $`0\le r\le D`$,

```math
\#\{y\in U_j^r:|\Gamma(y;B_j)|<2^{-T}|B_j|\}
\le \xi^{5000000d} N^r . \tag{1}
```

Here and below $`\Gamma(y;B)`$ denotes the vertices in $`B`$ adjacent
in the colour under consideration to every entry of $`y`$.
Tuples can have repetitions. The empty tuple has all of $`B`$ as
common neighbours.

In a restriction, take $`b`$ independent uniform vertices of $`B_j`$,
and keep their common neighbours in the current working set $`Y`$.
By convexity and bi-density the expected size retained is at least
$`p^b|Y|`$. With probability at least $`p^b/2`$ we retain at least
$`(p/2)^b|Y|`$. Each offending tuple survives with probability at
most $`2^{-Tb}`$. The probability of any violation of (1) is at most
$`(D+1)2^{-Tb}\xi^{-5000000d}<p^b/2`$ by Markov's inequality.
A further restriction preserves (1) for the first colour.
The loss bound in the parameters, allowing a factor four per split,
gives $`|B_j|,|U_j|\ge 2^{-T}|S'|`$ within the group, as well
as this lower bound for the intermediate working sets. This
verifies the size condition for bi-density on $`S'`$ at every
restriction. Continue with the last $`U_j`$ as the next $`W`$.
If we prepare all $`L_*`$ layers put $`U=U_{L_*}`$.

**Size accounting.** A group costs a factor of at most $`2^{25Th}`$,
including the extraction, restrictions and even the factor two in
the family case, since $`2h(10T+1)+T+1\le25Th`$. Thus all sets
$`S',B_j,U_j`$ or cleaned family sets produced during a group
starting at $`u`$ have size at least

```math
N2^{-25Th(u/g+1)}
\ge \max\{\xi N,\ 2^{50Th}n2^{-uT/4}\}. \tag{S}
```

Indeed $`25h/g<1/4`$ and
$`25Th(L/g+1)/(Ad^2)\to 25000/10^7<1`$.
As $`u<L_*`$ the second lower bound exceeds $`2^{50Th}/2`$.
These estimates apply inductively from the first group and ensure
that the splits and size assumptions used above are legitimate.

Write $`m=|U|\ge\xi N`$ and let $`J`$ be the number of layers
prepared. Each $`U_j`$ contains $`U`$ and every $`B_i`$ with
$`i>j`$. The $`B_i`$ and $`U`$ are pairwise disjoint.

## 3. Preparing the target

In any induced subgraph, close a set by repeatedly adjoining vertices
with at least $`4d`$ neighbours in the set until there are none left.
A starting set of size $`u`$ grows to size at most $`2u`$.
Indeed, if it reaches size $`v`$ then $`4d(v-u)\le dv`$ by counting
the edges that justified the additions.

In each of $`J`$ successive rounds form the closure, in the remaining
graph, of all vertices of current degree above $`2^T`$. Remove the
vertices outside that closure as the layer of the current round.
Each step leaves at most a $`4d/2^T`$ fraction by the edge and
closure bounds. Each layer induces maximum degree at most $`2^T`$,
and each vertex in it has **fewer than $`4d`$ neighbours in the
union of the deeper layers** by closure.

Take the leftover vertices and all vertices of original degree
above $`M`$, then close their union in the original graph.
The resulting core $`C`$ satisfies

```math
|C|\le2n\left((4d/2^T)^J+2d/M\right)
\le 2n\,2^{-JT/2}+4dn/M.
```

If we prepared all $`L_*`$ layers, then $`|C|\le \xi^{298}n`$.
Indeed when $`J=L`$ use $`LT\ge 1000Ad^2`$. When
$`J=\lceil2\log(2n)/T\rceil`$, the number remaining before
adding high-degree vertices and taking the last closure is at
most $`n2^{-JT/2}<1`$, so only the term $`4dn/M`$ is needed.

In the family case (S) with $`u=J`$ gives
$`|C|<\min_i |A_i|/16`$. For the first term compare with
$`2^{50Th}n2^{-JT/4}`$, and for the second use $`\xi N`$.

Every vertex outside $`C`$ has fewer than $`4d`$ neighbours in
$`C`$ and at most $`M`$ neighbours in all. It still has a layer.

## 4. The core and the reserve

When $`C`$ is nonempty we will have a graph colour, sets
$`A_i\subseteq U`$, and a distribution of embeddings of $`C`$
and reserve sets $`R_i\subseteq A_i`$ disjoint from the embedding.
Write $`A_{-i}=\bigcup_{\ell\ne i} A_\ell`$.

An image of a vertex of proper colour $`i`$ belongs to $`A_i`$.
Put $`\theta=\xi^2m`$, and define
$`w_i(y)`$ to be zero if $`|\Gamma(y;A_i)|\ge\theta`$ and
$`\theta/|\Gamma(y;A_i)|`$ otherwise. For all $`r\le D`$,

```math
\sum_{y\in A_{-i}^r} w_i(y)^{2s}
 \le \xi^{9000000d} m^r ,
\qquad
|\Gamma(y;R_i)|\ge |\Gamma(y;A_i)|/(4q)
\quad (y\in A_{-i}^r). \tag{2}
```

For any ordered tuple $`X`$ of images of $`r\le4d`$ distinct
specified vertices in $`C`$ and nonnegative function $`f`$ on $`U^r`$,

```math
\mathbb E f(X)\le \xi^{-100d}
\left(m^{-r}\sum_{x\in U^r}f(x)^2\right)^{1/2}. \tag{3}
```

If all $`L_*`$ layers were prepared and $`C`$ is nonempty, use
the [core lemma](CORE.md) in $`U`$, with the fixed proper colouring.
Indeed $`m\ge\xi n`$ and $`1\le |C|\le\xi^{298}n`$ give
$`m\ge\xi^{-198}`$ and $`|C|\le\xi^{198}m`$.

In the family case take the graph colour and sets of Section 1.
Every tuple in $`A_{-i}^r`$ has at least $`15|A_i|/16`$ common
neighbours in $`A_i`$ for $`r\le D`$. Thus $`w_i`$ vanishes
there by $`|A_i|\ge\xi N`$. Set aside half of each $`A_i`$,
rounded up, as $`R_i`$. The same estimate on non-neighbours
implies (2). Use a degeneracy order of $`H[C]`$, placing each
vertex of proper colour $`i`$ uniformly among unused candidates
in $`A_i\setminus R_i`$. At least $`|A_i|/4`$ choices remain by
the bound on $`|C|`$. For any specified distinct vertices each
image tuple has probability at most $`(4/(\xi m))^r`$ by
successive conditioning in placement order. This gives (3)
by comparison with the uniform mean and Cauchy–Schwarz.

If $`C`$ is empty, choose either graph colour, put $`A_i=R_i=\varnothing`$
and take every $`w_i`$ to be zero. We will see that no reserve is
needed in this case.

## 5. Controlling all later choices with one score per vertex

Fix a vertex $`v`$ outside $`C`$ of proper colour $`i`$ and layer
$`j`$. For a tuple $`y`$ of length at most $`D`$ in $`S`$, let
$`F_v(y)`$ be the sum of two nonnegative terms.

* On tuples with entries in $`A_{-i}`$ take $`w_i(y)^s`$, and use
  zero elsewhere.
* On tuples with entries in $`U_j`$ take the indicator of
  $`|\Gamma(y;B_j)|<2^{-T}|B_j|`$, and use zero elsewhere.

The first term controls possible relocation into the reserve. The
second controls arrival at the intended layer. For each $`r\le D`$,
(1) and (2) give

```math
N^{-r}\sum_{y\in S^r}F_v(y)^2\le \xi^{4900000d}.
```

For a prefix $`x`$ of length $`r\le D`$ put

```math
P_v(x)=\sum_{\ell=0}^{D-r}N^{-\ell}
             \sum_{z\in S^\ell} F_v(x,z).
```

Two facts will be useful. First $`P_v(x)\ge F_v(x)`$, and for
$`r<D`$ we have $`\sum_{u\in S}P_v(x,u)\le N P_v(x)`$.
Second, by Cauchy–Schwarz and averaging over the completions,

```math
m^{-r}\sum_{x\in U^r} P_v(x)^2
\le (D+1)^2 (N/m)^r\xi^{4900000d}
\le \xi^{4800000d}.
```

Use (3) with the list $`x_v`$ of core neighbour images of $`v`$.
There is a choice of core embedding and reserves such that, putting
$`a_v=P_v(x_v)`$,

```math
\sum_{v\notin C} a_v\le n\xi^{2000000d}. \tag{4}
```

In the empty-core case each $`a_v`$ individually is at most
$`(D+1)\xi^{5000000d}`$ by (1).

## 6. Reserving space for vertices with few choices

Set $`\delta=\xi^4`$ and $`P=8M/\delta`$. On the graph outside
$`C`$ put

```math
z_v=\left(2a_v(2MP)^D\right)^{1/(s-D)},
\qquad
\lambda_v=\max\left(1,\max_u z_u(2M)^{-\mathrm{dist}(u,v)}\right),
```

using distances in that graph and contribution zero from other
components. Thus $`\lambda_u\le 2M\lambda_v`$ for adjacent vertices.
For any set $`J`$ of at most $`D`$ neighbours outside $`C`$,

```math
a_v \prod_{u\in J}(P\lambda_u)
\le a_v(2MP)^D\lambda_v^D
\le \lambda_v^s/2. \tag{5}
```

Call $`v`$ exceptional if $`\lambda_v>1`$. In the empty-core case
there are no exceptional vertices, by the individual bound following
(4). In general, a fixed $`u`$ reaches at most $`M^r`$ vertices
at distance $`r`$. Only sources with $`z_u>1`$ can account for an
exceptional weight. Hence

```math
\sum_{\lambda_v>1}\lambda_v
\le 2\sum_{z_u>1}z_u
\le 4(2MP)^D\sum_{u}a_u
\le n\xi^{1000000d}<\delta N/16 . \tag{6}
```

The middle inequality uses $`s-D\ge1`$. For the last estimate
$`(2MP)^D=(16\xi^{-604})^{12d}\le \xi^{-8000d}`$ for large $`d`$.

In the graph outside $`C`$, take the exceptional vertices in
nonincreasing order of weight. Close each successive prefix with the
same $`4d`$ rule as in Section 3. The closures are nested. Let
$`E`$ be their final union. Order $`E`$ by the first prefix that
captures a vertex, and within each new block use a degeneracy
order. Then each vertex in $`E`$ has fewer than $`4d`$ neighbours
in the preceding closure and at most $`d`$ earlier in its own block.
Each vertex outside $`C\cup E`$ has fewer than $`4d`$ neighbours
in $`E`$.

For $`v\in E`$ the prefix first capturing it contains at most
$`\lambda_v^{-1}\sum_{\lambda_u>1}\lambda_u`$ vertices. Indeed,
an exceptional vertex must be captured by its own turn at the
latest, and for a nonexceptional vertex the assertion is immediate.
The closure size bound and (6) show that the total number of earlier
vertices in $`E`$ is less than $`\delta N/(8\lambda_v)`$.

## 7. Completing the embedding

For $`v`$ outside the core, maintain the list of images of its earlier
neighbours, starting with $`x_v`$. For now, whenever placing $`u`$
and appending its image to the list $`x`$ of a still unembedded
neighbour $`v`$, require

```math
P_v(x,\text{image of }u)\le P\lambda_u P_v(x).
\tag{7}
```

We use this rule only when the list after appending has length at
most $`D`$. If $`P_v(x)=0`$ the condition is automatic. Otherwise
the averaging inequality in Section 5 excludes at most
$`N/(P\lambda_u)`$ choices per neighbour. Over at most $`M`$
neighbours this costs at most $`\delta N/(8\lambda_u)`$ choices.
By (5), any list grown under (7) has score at most
$`\lambda_v^s/2`$.

**Reserve step.** Embed $`E`$ in its specified order, enforcing (7)
for all unembedded neighbours. Including the core, each list uses
fewer than $`4d+4d+d<D`$ entries by the closure bounds. At the turn
of $`u\in E`$ of proper colour $`i`$, its list $`x`$ has entries in
$`A_{-i}`$, since we map every vertex of $`E`$ to the reserve of
its own colour. We have $`w_i(x)^s\le P_u(x)\le\lambda_u^s/2`$.
Consequently by (2) there are at least

```math
\frac{\theta}{4q\lambda_u}\ge\frac{\delta N}{\lambda_u}
```

candidates in $`R_i`$, using $`m/N\ge\xi`$ and $`4q\xi\le1`$.
The reserves avoid the core images. Earlier vertices of $`E`$ and
condition (7) together use less than half this lower bound.
This completes the reserve step.

**Ordinary layers.** Now embed the remaining layers in the order
$`J,J-1,\ldots,1`$, using $`B_j`$ for layer $`j`$ and a degeneracy
order within each layer. Apply (7) only to neighbours in strictly
later stages, that is, those of smaller layer index. At the start
of layer $`j`$ a vertex $`v`$ there has fewer than $`4d`$ core
neighbours, fewer than $`4d`$ reserve neighbours and fewer than
$`4d`$ neighbours already placed in deeper ordinary layers by Section 3. Thus the list
of earlier images has length at most $`D`$ and was built under (7) after the core. Its
entries all lie in $`U_j`$. Since $`\lambda_v=1`$, its score is
at most $`1/2`$. The indicator in Section 5 therefore vanishes.
The candidate set in $`B_j`$ has size at least $`2^{-T}|B_j|`$.

For edges inside the layer, require each placement to leave at
least a $`p/2`$ fraction of the current candidates of every
unembedded neighbour in the layer. Write $`S'`$ for the bi-dense
set of the group containing layer $`j`$, $`u`$ for the layer
count before that group, and $`N'=|S'|`$. Throughout, every
vertex awaiting placement in this layer has at least

```math
(p/2)^d 2^{-T}|B_j|\ge 2^{-3T}N'
```

candidates. For each such candidate set $`Z`$, fewer than
$`4\epsilon N'`$ vertices of $`S'`$ have degree below $`p|Z|/2`$
into $`Z`$. Otherwise select $`\lceil\epsilon N'\rceil`$ of those
vertices and remove them from $`Z`$. The two disjoint sets then
contradict bi-density since more than half of $`Z`$ remains.
Thus the internal conditions cost at most
$`4\cdot2^T\epsilon N'`$ choices by the maximum degree within
the layer. By (S) the cost $`\delta N/8`$ of (7) is at most
$`\xi^3 N'/8`$. Only used images from the present layer can
occupy the candidates. Their number is at most
$`n(4d/2^T)^u\le n2^{-uT/2}\le 2^{-50Th}N'`$ by (S) and
Section 3. These three costs sum to less than $`2^{-3T}N'`$.
We can make every placement. The resulting injection preserves
all edges in the chosen graph colour, proving the theorem.
