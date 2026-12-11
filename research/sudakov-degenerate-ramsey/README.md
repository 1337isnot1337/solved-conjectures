# A subquadratic exponent for the Ramsey coefficient of degenerate graphs

**Research candidate for [#1610](https://github.com/1337isnot1337/solved-conjectures/issues/1610).**
The [conjecture of Sudakov, §4](https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf#page=7)
asks for a coefficient exponential in $`O(d)`$. It remains open.

**Theorem.** For every positive integer $`d`$ and every $`d`$-degenerate
graph $`H`$ on $`n\ge1`$ vertices,

```math
r(H,H)\le n\,2^{O(d^{5/3}(\log(2d))^{4/3})}.
```

Here every nonempty subgraph has minimum degree at most $`d`$. By deleting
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

## Strategy

Peel off vertices of degree at most $`2^T`$ one layer at a time, with
$`T`$ of order $`d^{5/3}(\log d)^{1/3}`$. After $`O(d^2/T)`$
layers, only an exponentially small core remains. A host that is dense
between all sufficiently large pairs of sets in both colours allows an
embedding of each layer. We first set up common neighbourhoods from
the deeper layers into the shallower ones by dependent random choice
in both colours. The cost per layer is $`O((d^3/T)\log d)`$ bits.
Only then do we choose a colour by applying the clique method to the
small core.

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
A=10^{16},\qquad \xi=2^{-A d^2},\qquad M=\xi^{-200},\qquad D=12d,
\\ s=64d,\qquad p=d^{-8},\qquad
T=\left\lceil A d^{5/3}(\log(2d))^{1/3}\right\rceil ,
\\ L=\lceil 1000 A d^2/T\rceil,\qquad
b=\lceil 10^7 A d^3/T\rceil,\qquad
\epsilon=2^{-10T}.
\end{gathered}
```

In particular $`T=o(d^2)`$ and $`d\log d=o(T)`$ with $`A`$ fixed.
The following bound accounts for all the reservoir losses,

```math
L(2+2b\log(2/p))\le T.
```

Indeed the ratio of the left side to $`T`$ tends to
$`16\cdot10^{10}/A<1`$.

## 1. A host with both colours available

A set $`S`$ will be called bi-dense in a colour if any two disjoint
subsets of size at least $`\epsilon |S|`$ have edge density at least
$`p`$ in that colour.

We use the sparse-cut recursion of [Conlon, Fox and Sudakov, Lemma 2.1](https://people.math.ethz.ch/~sudakovb/two-ramsey-problems.pdf),
in a form that retains a set bi-dense in both colours. Compare also
[Fox and Sudakov, §3](https://people.math.ethz.ch/~sudakovb/2remarks-burr-erdos.pdf).
Here are the details. Put $`h=\lceil\log q\rceil`$ and $`m_0=2^{8T}n`$.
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

Start with $`a=b'=h`$. From either monochromatic family take $`q`$
sets. In each set discard every vertex missing more than a
$`1/(4d)`$ fraction of some other set in the given colour. At most
a $`16d q2^h p<1/2`$ fraction is discarded per set. In a degeneracy
order we can embed $`H`$ by mapping each vertex to the set of its
proper colour. Earlier neighbours exclude at most a quarter of the
original set and there are fewer than $`n`$ used vertices.

Thus it suffices to treat a set $`S`$ bi-dense in both colours,
$`N=|S|\ge2^{8T}n`$. The starting size was $`n2^{O(T\log d)}`$.

## 2. Preparing the layers in both colours

Start with $`U_0=S`$. For $`j=1,\ldots,L`$, split $`U_{j-1}`$
as equally as possible into $`B_j`$ and a working set. In the latter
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
gives $`|B_j|, |U_j|\ge 2^{-T}N`$ throughout. This verifies the
size condition for every application of bi-density. Put $`U=U_L`$,
$`m=|U|`$. Each $`U_j`$ contains $`U`$ and every $`B_i`$
with $`i>j`$.

## 3. Preparing the target

In any induced subgraph, close a set by repeatedly adjoining vertices
with at least $`4d`$ neighbours in the set until there are none left.
A starting set of size $`u`$ grows to size at most $`2u`$.
Indeed, if it reaches size $`v`$ then $`4d(v-u)\le dv`$ by counting
the edges that justified the additions.

In each of $`L`$ successive rounds form the closure, in the remaining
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
|C|\le2n\left((4d/2^T)^L+2d/M\right)\le \xi^{198}n .
```

Every vertex outside $`C`$ has fewer than $`4d`$ neighbours in
$`C`$ and at most $`M`$ neighbours in all. It still has a layer.

## 4. The core and the reserve

If $`C`$ is nonempty, then $`m\ge n\ge\xi^{-198}`$. We apply the
[core lemma](CORE.md) to $`H[C]`$ in $`U`$, with the fixed proper
colouring. It chooses a graph colour, sets $`A_i\subseteq U`$,
and a distribution of embeddings of $`C`$ and reserve sets
$`R_i\subseteq A_i`$ disjoint from the embedding. Write
$`A_{-i}=\bigcup_{\ell\ne i} A_\ell`$.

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
$`(2MP)^D=(16\xi^{-404})^{12d}\le \xi^{-5000d}`$ for large $`d`$.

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

candidates in $`R_i`$, using $`m/N\ge2^{-T}`$ and $`T=o(d^2)`$.
The reserves avoid the core images. Earlier vertices of $`E`$ and
condition (7) together use less than half this lower bound.
This completes the reserve step.

**Ordinary layers.** Now embed the remaining layers in the order
$`L,L-1,\ldots,1`$, using $`B_j`$ for layer $`j`$ and a degeneracy
order within each layer. Apply (7) only to neighbours in strictly
later stages, that is, those of smaller layer index. At the start
of layer $`j`$ a vertex $`v`$ there has fewer than $`4d`$ core
and $`4d`$ reserve neighbours, and fewer than $`4d`$ neighbours already placed in deeper
ordinary layers by Section 3. Thus the list of earlier images has
length at most $`D`$ and was built under (7) after the core. Its
entries all lie in $`U_j`$. Since $`\lambda_v=1`$, its score is
at most $`1/2`$. The indicator in Section 5 therefore vanishes.
The candidate set in $`B_j`$ has size at least $`2^{-T}|B_j|`$.

For edges inside the layer, require each placement to leave at
least a $`p/2`$ fraction of the current candidates of every
unembedded neighbour in the layer. Thus throughout, every vertex
awaiting placement in this layer has at least

```math
(p/2)^d 2^{-T}|B_j|\ge 2^{-3T}N
```

candidates. For each such candidate set $`Z`$, fewer than
$`4\epsilon N`$ vertices of $`S`$ have degree below $`p|Z|/2`$
into $`Z`$. Otherwise select $`\lceil\epsilon N\rceil`$ of those
vertices and remove them from $`Z`$. The two disjoint sets then
contradict bi-density since more than half of $`Z`$ remains.
Thus the internal conditions cost at most
$`4\cdot2^T\epsilon N`$ choices by the maximum degree within
the layer. This, the $`\delta N/8`$ choices lost to (7) and the
at most $`n`$ used images sum to less than $`2^{-3T}N`$. We can
make every placement. The resulting injection preserves all edges
in the chosen graph colour, proving the theorem.
