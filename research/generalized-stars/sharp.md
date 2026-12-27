# The exact vertex degree threshold near the block size

Fix $`3\le s\le r\lt k`$ and put $`c=k-r`$. We count the $`r`$-cliques in
a simple $`s`$-uniform hypergraph of maximum vertex degree at most $`D`$.
Each clique is an $`r`$-set all of whose $`s`$-subsets are edges.
Write $`n=ak+b`$, $`0\le b\lt k`$, and set
```math
 R(n)=a\binom kr+\binom br,\qquad
 D_*=\binom{k-1}{s-1}+\binom{r-2}{s-2}.
```
Assume
```math
 k\gt s^2c,\qquad k-2\ge(c^2+3c+1)(s-2).
 \tag{1}
```
In particular this holds for every fixed $`s,c`$ with $`c\ge1`$ when $`k`$
is sufficiently large.

**The maximum equals $`R(n)`$ for every $`n`$ if and only if**
```math
 \binom{k-1}{s-1}\le D\lt D_*.
 \tag{2}
```
In this interval a host satisfying the degree cap is optimal precisely
when it contains all $`s`$-sets inside the full parts of some partition
into $`a`$ parts of size $`k`$ and one remainder of size $`b`$. The remainder
must also contain all its $`s`$-sets if $`b\ge r`$. Further edges are
allowed subject to the degree cap.

For example, take triple systems and $`k=12,r=11`$. The exact range
is $`55\le D\le63`$. The [support implication](ranks.md) already fails at
$`62`$. Two $`11`$-cliques sharing nine points have maximum vertex degree
$`2\binom{10}2-\binom82=62`$ in the union of their triple shadows, and their
common points see twelve other points. The proof below shows why a
component on thirteen points cannot be optimal in this range.

At $`s=3,r=4,k=5`$ the conditions (1) fail. A [separate intersection
argument](four.md) still gives the exact interval (2), here $`D=6`$ or
$`D=7`$. At seven a [second construction](four.md#equality-at-cap-seven)
can also attain the rounded count. At $`s=3,r=4,k=6`$ a
[six-vertex deletion argument](eleven.md) gives the exact interval
$`D=10`$ or $`D=11`$, including [all optimizers at ten](ten.md).

The second summand of $`D_*`$ is the extra cost of a new member after
all $`(r-1)`$-sets on $`k-1`$ points in the colex shadow count. Compare
[Kirsch and Radcliffe, Theorem 21 and Corollary 22](https://arxiv.org/pdf/2207.02336v2#page=7).
Their [Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19)
asks about the binomial cap at the lower endpoint in (2) when a
Steiner system is unavailable. In the vertex case this means $`k`$ does
not divide $`n`$. Our proof uses the [shadow estimate](ranks.md) one
point above the desired support bound, then shows that equality
recovers the smaller bound. This is a partial answer for vertex
degrees and a result on [the link restriction](blocks.md) used in the
generalized-star construction.

## One extra point

Put $`N=k+1`$, $`\ell=c+1=N-r`$, $`t=k-1`$, $`m=r-1`$, $`u=s-1`$ and
$`h=2m-N=t-2c-2`$. Under (1),
```math
 3\ell\lt N,\qquad (\ell+2)^2\lt 4r,\qquad
 D_*+\binom hu\le 2\binom mu.
 \tag{3}
```
For the first two inequalities, use $`k\ge c^2+3c+3`$, which also gives
$`h\ge0`$. For the last one, write $`C(x)=\binom xu`$ and
$`B=\binom{t-2}{u-2}`$. Compare the $`c`$ increments in $`C(t)-C(m)`$
with those in $`C(m-1)-C(h+1)`$. Their arguments differ by $`c+1`$,
and each second difference is at most $`B`$. The cost of the shift is
at most $`c(c+1)B`$. By Pascal's identity,
```math
 C(h+1)-C(h)=\binom h{u-1}
 \ge \binom{t-1}{u-1}-(2c+1)B\ge c(c+1)B,
```
using $`\binom{t-1}{u-1}=(t-1)B/(u-1)`$ and (1). This proves
$`C(t)-C(m)\le C(m-1)-C(h)`$, as required. See
[StarBeyondWidth.lean](StarBeyondWidth.lean).

In the range (2), forcing support at most $`k-1`$ at every vertex
[requires](ranks.md#sharpness-for-forcing-support) $`D\lt D_0`$
on orders $`n\ge k+1`$, where $`D_0=2C(m)-C(h+1)`$.
Here $`D_*`$ exceeds $`D_0`$ by exactly
$`[C(t)-C(m)]-[C(m-1)-C(h+1)]`$. For $`u\ge2`$ the increment
$`\binom x{u-1}`$ increases strictly once positive. Each of the $`c`$
increments in the first bracket is positive and exceeds its counterpart
in the second, which has argument $`x-c-1`$.

By (2), (3) and the [support criterion](StarHostRank.lean) with
parameter $`k`$, all $`r`$-cliques through a vertex use at most $`N`$
points including that vertex. Any two intersecting cliques thus
meet in at least $`2r-N=N-2\ell\gt\ell`$ vertices. Since this exceeds
half their size, two cliques meeting a third intersect one another.
The components of the intersection graph of cliques are therefore
[pairwise intersecting families](StarBeyondOverlap.lean).

We now show that each component uses at most $`N`$ points. Otherwise fix a member $`A`$
and take an inclusion-minimal list $`B_1,\ldots,B_q`$ in the component
whose union contains more than $`\ell`$ points outside $`A`$. Here
$`q\ge2`$ since each member contributes at most $`\ell`$ such points.
Each $`B_i`$ contains a [private point](StarBeyondPrivate.lean) outside
$`A`$ belonging to none of the other listed members. Deleting $`B_j`$
for $`j\ne i`$ leaves at most $`\ell`$ outside points, including all
of $`B_i\setminus A`$ and at least $`q-2`$ further private points. Hence
```math
 |A\setminus B_i|=|B_i\setminus A|\le\ell-q+2.
```
Since $`q(\ell-q+2)\le(\ell+2)^2/4\lt r`$, some vertex of $`A`$ belongs
to every listed member. Their union together with $`A`$ uses more
than $`N`$ points, contradicting the bound through that vertex.
See [StarBeyondSize.lean](StarBeyondSize.lean).

## Why an extra point loses cliques

Consider a component on exactly $`N`$ points. For every point $`x`$ in
it, some $`s`$-subset of the component missing from the host
[avoids](StarBeyondMissing.lean) $`x`$. Otherwise the other $`k`$ points
would form a complete host. Choose an $`r`$-clique through $`x`$ and
another vertex $`y`$ in that clique. At $`y`$ we would count
$`\binom{k-1}{s-1}`$ edges avoiding $`x`$ and at least
$`\binom{r-2}{s-2}`$ through $`x`$, contrary to (2).

Fix one missing $`s`$-set $`T`$ and, for each $`x\in T`$, a missing
$`s`$-set $`T_x`$ avoiding $`x`$. Each clique must omit some $`x\in T`$
and then another point in $`T_x`$. This [counts](StarBeyondHit.lean)
at most
```math
 s^2\binom{N-2}r
 =\frac{s^2c}{k}\binom kr\lt \binom kr
```
cliques in the component. Its contribution is strictly smaller than
that of a complete $`k`$-set, even leaving one point unused.

Replace every component on $`N`$ vertices by all $`r`$-sets on $`k`$
of its vertices. The resulting family has support at most $`k-1`$ at
each point since distinct components use disjoint vertex sets.
The [rounded bound](rounded.md) gives at most $`R(n)`$ members.
Any replacement strictly increased the count, so equality requires
the original family to satisfy the smaller support cap.
See [StarBeyond.lean](StarBeyond.lean).

## Equality and the endpoints

The [all-remainder classification](residues.md) now gives the
partition in the statement. Every $`s`$-set in a part of size at least
$`r`$ extends to an $`r`$-set there. Conversely the stated parts supply
$`R(n)`$ cliques. The host consisting of their $`s`$-subsets is admissible
by the lower bound in (2), proving attainment.

Both ends of (2) are necessary if the formula is to hold for every
$`n`$. At $`n=k`$, attaining $`\binom kr`$ forces every $`s`$-set into the
host. At $`n=k+1`$, start with a complete $`k`$-set and choose $`r-1`$
of its points. Add all $`s`$-sets on these points together with the
new point to [complete an extra clique](StarBeyondUpper.lean).
Each chosen old point now has degree $`D_*`$. The new point has
degree $`\binom{r-1}{s-1}\le D_*`$, and the remaining points retain
their original degrees. There are at least $`\binom kr+1`$ cliques,
exceeding $`R(k+1)`$.

## Verification

In [StarBeyondVertex.lean](StarBeyondVertex.lean) the parameter `j`
is the uniformity minus one. The theorem `beyond_vertex_range_of_width`
gives the equivalence under (1), `beyond_vertex_isGreatest` gives
attainment and optimality on any finite vertex set and `beyond_vertex_iff`
classifies equality. The latter two use $`k\gt s^2c`$, the two size
inequalities in (3) and the support criterion at the given cap.

The [verification script](verify_suffix.sh) checks the expanded
degree interval, the equality criterion and the eleven-clique example.
On thirteen vertices the support bound can fail at cap 62, the
maximum is twelve at cap 63 and a host has more than twelve cliques
at cap 64. See the [reproduction command](suffix-entropy.md#lean-verification).
