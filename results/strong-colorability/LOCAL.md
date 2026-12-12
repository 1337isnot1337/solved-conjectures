# Bounded-radius partial independent transversals

[Research issue 1770](https://github.com/1337isnot1337/solved-conjectures/issues/1770).
This is an intermediate result for strong colorability. A partial independent
transversal (PIT) is an independent set containing at most one vertex per
part. An independent transversal (IT) must meet every part.

## Sampling statement

Fix $`\epsilon,\delta>0`$, with $`\delta\lt1`$. For all sufficiently
large $b$, suppose a finite graph of maximum degree $d$ has parts of
sizes $b_i$ with $`b=\min_i b_i\ge(2+\epsilon)d`$. Discard edges inside parts. Adjoin the
cliques on the parts for the purpose of measuring distances only.
There are integers $s,R,M$ depending only on $\epsilon,\delta$ and
$M$ distributions on PITs with these properties.

1. Under each distribution, the decision at a vertex uses independent
   random inputs within distance $R$ of it. Deterministic parameters
   may depend on the entire input graph.
2. In each distribution the chance that any specified $\ell$ distinct
   vertices are all chosen is at most $`(s/b)^\ell`$.
3. Averaged equally over the $M$ distributions, each vertex has
   probability **exactly** $`(1-\delta)/b_i`$ of being selected in its
   part $V_i$.

The distinction between a fixed distribution and the mixture matters.
One can schedule equally many independent samples of each type. A
single shared random choice of type need not have bounded dependence.
The theorem gives no bound on the computational effort to obtain the
deterministic parameters.

The proof combines the domination method for independent transversals,
the weight reduction of [Aharoni, Berger and Ziv](https://doi.org/10.1007/s00493-007-2086-y)
and [Graf, Harris and Haxell](https://arxiv.org/abs/1907.00033),
and a finite-dimensional fixed point. For the related problem of a
spread **full** IT with uniform marginals, see
[Peng and Wu](https://doi.org/10.5281/zenodo.25035559), especially their
section on the order restriction. The point here is to use bounded-radius
rules even on graphs of unbounded order by allowing a small loss in
coverage.

## A simultaneous search

For the moment the part size is at most a **fixed** $s$, the degree at
most $D$, and $s\ge2D$. Let $n$ be an upper bound on the number of
parts. Designate some vertices active. A part is active if it has any
active vertices. The neighbor relation in this proof always refers to
the graph without the part cliques.

Fix an integer $h\ge1$ and $\xi>0$. We give a bounded-radius process
on the active vertices producing a PIT $T$ and sets of centers
$`X_1,\ldots,X_h`$ with the following properties.

* The centers are all distinct, independent, and outside $T$.
  The sets of leaves $`Y(x)=N(x)\cap T`$ are disjoint as $x$ ranges
  over all centers. They may be empty. Write
  $`Y_i=\bigcup_{x\in X_i}Y(x)`$.
* A center in $X_i$ is in a part unrepresented in $T$ or in the part
  of a leaf at a strictly earlier level.

Start with everything empty. The following are improvement moves.

1. For an active vertex $x$ in an unrepresented part or the part of
   a leaf at level strictly less than $i$, test the prefix through
   level $i$. If $x$ is not a center in this prefix and has no
   neighbor among its centers or leaves, add it at level $i$.
   First delete its possible later occurrence and all later centers
   adjacent to it or sharing a leaf with it. Recursively delete
   later centers whose part is no longer represented by an earlier
   leaf and is represented in $T$. All deletions are strictly after
   level $i$. The new center is outside $T$, since a representative
   in its part would be an earlier leaf and hence adjacent to an
   earlier center.
2. For any center $x$ with no leaves, put $x$ in $T$, removing the old
   representative of its part if there was one. Delete all centers
   in this part and recursively delete centers that lose their earlier
   leaf as above. There is no conflict with other centers, since the
   old centers were independent. If the removed representative was at
   level $j$, every center deleted was strictly after $j$.

These operations preserve the two stated properties. In the second
move with an old representative, the center of its star is retained
even when its leaf set becomes empty. This is why empty stars are
allowed. Each move strictly increases the lexicographic vector
```math
 (|T|,|X_1|,-|Y_1|,\ldots,|X_h|,-|Y_h|).
```
For the first move the first increase is in $`|X_i|`$.
For the second it is in $`|T|`$ or $`-|Y_j|`$.

For fixed $s,D,h$ each move is local and has bounded size. Each step of
the recursive deletion follows a center to a leaf to its part and
strictly increases the level. Thus a radius such as $4h+10$ covers
the inspection and edit, including its incident constraints. One
vertex anchors at most $h+1$ moves. Encode the vector by a single
integer in decreasing positional weights, with base larger than twice
the maximum possible absolute change of one coordinate in one move,
plus two. Even with signed coordinates every improvement raises this
integer by at least one, and its total range is at most $Cn$ for a
constant $C=C(s,D,h)$.

In parallel rounds give each enabled move an independent continuous
priority, performing it only if largest among enabled moves with
anchors within $2(4h+10)+2$ of its anchor, including ties of location.
The selected changes have disjoint inspection neighborhoods, so
preserve the properties and their gains add. Each enabled move has
conditional probability at least $1/C'$ of being performed for a
constant $C'$ depending only on $s,D,h$, since the degree including
the part cliques is bounded. Inspect the state just before a uniformly
random round among the first $`\lceil CC'/\xi\rceil`$. The number $a$
of enabled moves there satisfies $`\mathbb E a\le\xi n`$ by summing
the expected gains. The round number is one finite shared choice.

Independently pick a uniform prefix length $j$ in $`[h]`$. Let $X,Y$
consist of the centers and leaves of this prefix, and put $Z=X+Y$,
using $+$ for disjoint union. Call a leaf good if every active vertex
in its part has a neighbor in $Z$. Let $m$ count the active parts
unrepresented by $T$. Then
```math
 |X|\le |Y|+a,\qquad
 m\le D|Z|+a,\qquad
 \#\{\text{leaves in }Y\text{ not good}\}\le |Y_j|+a .
```
Indeed each empty center enables the second move. Any undominated
active vertex in an unrepresented part or a part represented by an
earlier leaf enables the first move at level $j$ unless it is already
a center there or earlier, in which case it is empty. This bounds the
number of such vertices by $a$. And
$`\mathbb E |Y_j|\le n/h`$ by disjointness.

## Integer weights

For nonnegative integer weights $w$ bounded by a fixed $K$, we claim
that for every $\zeta>0$ a bounded-radius process with finitely many
equally likely shared choices gives a PIT $I$ with
```math
 \mathbb E w(I)\ge w(V)/s-\zeta n .                         \qquad (1)
```
All selected vertices can be required to have positive weight by
discarding zeros at the end. All bounds depend only on $s,D,K,\zeta$.

At a stage activate only the positive maxima within their parts.
Run the simultaneous search. With $Z$ as above put
$`f(v)=|N(v)\cap Z|`$, and replace $w$ by
$`w'(v)=\max(0,w(v)-f(v))`$. The total loss in weight is at most
$`D(2|Y|+a)`$. It is at least $`|Y|`$ since every leaf has positive
weight and exactly one neighbor in $Z$.

Here is how to reverse this step on any PIT $I'$ of positive $w'$-weight
vertices. Each good leaf $y$ maximizes $w'$ within its part and has
$`w'(y)=w(y)-1`$. This holds because every old maximum lost at least
one and the weights are integers. Insert every absent good leaf without
a neighbor in the current PIT, removing its former part representative
if necessary. The insertions work simultaneously since the leaves are
independent and in different parts. No inserted leaf is later removed
in this step. Stop just before a uniformly chosen round of this
operation among the first $J$ rounds. At most $n/J$ good leaves in
expectation are then absent and unblocked, since in all $J$ rounds
at most $n$ leaves would be inserted.

Call the resulting PIT $I$. Its $w'$-weight has not decreased. Every
member has $`w(v)=w'(v)+f(v)`$ and positive $w$-weight, including
any newly inserted leaf of zero $w'$-weight. Every present good leaf
gives an incidence from $I$ to its center and every absent blocked
good leaf gives one from a member of $I$ to that leaf. All these
ordered incidences are distinct. Subtracting the target weight and
using $s\ge2D$, the reversal therefore gives
```math
 \mathbb E[w(I)-w(V)/s]
 \ge \mathbb E[w'(I')-w'(V)/s]
       -n(2\xi+1/h+1/J).                                    \qquad (2)
```
Indeed the uncovered good leaves cost at most $n/J$ on average,
the other missing contributions cost at most $`\mathbb E(|Y_j|+a)`$,
and the weight loss divided by $s$ is at most $`|Y|+a/2`$.

Run $L$ successive forward stages. Across all these stages
$`\sum |Y|\le sKn`$ deterministically. Select a stage uniformly from
these $L$ and use its search PIT $T$ at the **old** weights as the
terminal choice. Its weight is at least $`w(V)/s-Km`$ at that stage.
By the bounds on $m$, the expected loss is at most
```math
 Kn\left(2DsK/L+(D+1)\xi\right).
```
Undo all preceding stages in reverse order. Equation (2) costs at
most $`Ln(2\xi+1/h+1/J)`$ in total, since the terminal time is
independent of the searches. First take $L$ large, then $h,J$ large
and $\xi$ small, to get (1). This uses a bounded number of local
rounds, with finitely many uniform shared choices. All constants can
use the degree limit $`D=\lfloor s/2\rfloor`$.

## Arbitrary weights

For fixed $s$ and $\alpha>0$, replace the additive loss in (1) by the
multiplicative bound
```math
 \mathbb E w(I)\ge (1-\alpha)w(V)/s                         \qquad (3)
```
for any nonnegative real weights. Remove zeros. In the graph including
the part cliques, discard the lower endpoint of each edge whose
positive weights differ by a factor exceeding $B>1$. This costs at most
$`(s+D)w(V)/B`$ by charging the larger endpoints. Classify a remaining
vertex of weight $w$ by $`\lfloor\log_B w\rfloor`$. Adjacent classes
differ by at most one. Discard all classes in one uniformly chosen
residue modulo $p$, at expected cost at most $w(V)/p$.

Different surviving runs of $p-1$ consecutive classes have no edges
between them, even within a part. Work in each run separately and
in parallel. Divide all weights there by the lower endpoint of its
bottom class and round down after multiplying by an integer $A$.
Positive rounded weights lie in $`[A,\lceil AB^p\rceil]`$.
With $n$ the number of parts used in that run, the sum before
rounding is at least $An$ and the rounding loss is at most $sn$.
Take $\zeta=1$ in (1). Relative to the target divided by $s$, the
two errors cost at most $2s/A$. Selecting $B,p,A$ sufficiently large
gives (3). The same finite shared choices are used in all runs.
Only the class of the individual vertex is needed to determine its
scale. All decisions use bounded-radius information and are measurable
in the weights.

## Sparsification and a fixed point

Take $`0\lt\alpha\lt\delta/5`$. Choose an even constant $s$ sufficiently
large depending only on $\epsilon,\alpha$. Sample an $s$-set independently
and uniformly from each part, of size $b_i\ge s$. Delete any sampled vertex
with more than $s/2$ neighbors in the sample. Conditional on inclusion,
the expected number of sampled neighbors is at most $`s/(2+\epsilon)`$.
Its variance is at most $s$, by independence between parts and
nonpositive covariance of sampling without replacement within a part.
Chebyshev's inequality makes the conditional deletion probability
at most $\alpha$. Apply (3) to the resulting graph. This is still
a bounded-radius construction on the input, with bounds independent
of $b$ and the graph order. For any deterministic nonnegative weights,
```math
 \mathbb E w(I)\ge(1-\alpha)^2\sum_i w(V_i)/b_i.                       \qquad (4)
```
Joint inclusion of any distinct vertices is bounded by the probability
that all were sampled, at most $`(s/b)^\ell`$.

Assume the vertex set is nonempty and vary $w$ on the probability
simplex. Put $`b_* = \max_i b_i`$. Before running the weighted rule add independent uniform
noise in $`[0,\alpha/(b_*|V|)]`$ at each vertex. Call the resulting
selection probabilities $p_v(w)$, including the average over the
finite shared choices. They are continuous, since translates of the
uniform box have densities continuous in the translation in $L^1$.
The total added weight is at most $`\alpha/b_*`$, so (4) implies
$`\sum_v w_v p_v(w)\ge(1-3\alpha)\sum_i w(V_i)/b_i`$.

Set $`c_v=(1-\delta)/b_i`$ on $V_i$, $`z_v(w)=\max(0,c_v-p_v(w))`$.
Apply Brouwer's fixed point theorem to the continuous simplex map
```math
 w\longmapsto\frac{w+z(w)}{1+\sum_v z_v(w)}.
```
At a fixed point a positive sum of deficits would make $w$ supported
on vertices with $`p_v(w)\lt c_v`$, contradicting the weighted inequality.
Fix such a deterministic weight vector with all $`p_v(w)\ge c_v`$.
Independently thin each selected vertex with retention probability
$`c_v/p_v(w)`$. This preserves the PIT and joint inclusion properties
and gives the exact marginal in the statement.

All the shared choices can be sampled in advance, even if some are
unused. Enumerating their finite product gives the $M$ distributions
with repetitions. For each fixed product value only independent local
inputs remain random. This completes the proof.
