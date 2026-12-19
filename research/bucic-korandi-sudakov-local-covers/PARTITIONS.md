# Random partitions for local transversal covers

**Partial result.** Let $`r\lt k`$ and $`x=r/\log k\to\infty`$. Then

```math
 h_r(k,r) \ \ge\ hp_r(k)\ \ge\ hi_r(k)
 \ =\ \Omega\!\left(\frac{r^2}{\log k}\log\log x\right).
```

Here $`h_r(k,r)`$ is the largest transversal number of an $`r`$-uniform
hypergraph in which any at most $`k`$ edges have a cover of size at most
$`r`$. A cover meets every edge being covered. A transversal number
minimizes cover size with no restriction on where vertices may be taken.
In $`hp_r(k)`$ the hypergraph must also be $`r`$-partite, with one point
from each part in every edge, and local covers must take one point
from each part. For $`hi_r(k)`$ the local covers must in addition be
edges and can be fixed so they pairwise intersect.

This improves the order of the lower bound in part of the range asked
about by [Bucić, Korándi and Sudakov, Section 7](https://people.math.ethz.ch/~sudakovb/covering-by-monochromatic-trees.pdf#page=28)
and [Bradač and Bucić, Question 5.1](https://arxiv.org/abs/2109.02569).
The upper bound for the first parameter from Corollary 5.5 of the
former is $`O(r^2\log x/\log k)`$ here. We do not determine the order
throughout the middle range. At or near the endpoints use the other
bounds in those papers as well. See [sources and checks](CHECKS.md).
All logarithms are natural.

The construction proceeds in reverse. First generate many potential
local covers. Build an edge from one class of each of several partitions
so as to hit almost all the covers, even with a prescribed positive
fraction of the vertices forbidden. That last feature prevents a small
global transversal. To enforce the one-per-part condition we put an
extra vertex into the matching problem for each partition.

## 1. Partitions that tolerate deletions

Let $`y`$ be a sufficiently large integer,
$`d=\lfloor\sqrt{\log y}\rfloor`$, $`L=\lceil\log y\rceil`$ and
$`M=dy`$. There are $`8y`$ labelled partitions of a set $`W`$ of $`M`$
points into $`y`$ labelled classes of size $`d`$ with the following property.

> After deletion of at most $`y^2/128`$ classes, one may choose at most
> one surviving class per partition so that the classes chosen together
> miss at most $`2y`$ points of $`W`$.

To prove this, take the partitions independently and uniformly. We
require two properties.

* Each pair of distinct points occurs in at most $`L`$ common classes.
* After any allowed deletion, fewer than $`y`$ points lie in fewer than
  $`4y`$ remaining classes each.

For the first property the chance for a given pair in one partition
is $`(d-1)/(M-1)\le 1/y`$. The probability of a violation for some
pair is at most $`M^2(8e/L)^L=o(1)`$, by choosing $`L`$ of the partitions.

For the second property fix a set of deleted labels, with $`b_i`$ from
partition $`i`$. Fix $`y`$ points and let $`H`$ count their incidences with
deleted classes. In partition $`i`$ the chance that any specified $`j`$
of these points all lie in deleted classes is at most $`(b_i/y)^j`$ by
sampling without replacement. Expanding the product of one plus each
incidence indicator gives

```math
 \mathbb E 2^H\le\prod_i(1+b_i/y)^y
 \le\exp\!\left(\sum_i b_i\right)\le\exp(y^2/128).
```

Thus the probability that $`H\ge4y^2`$ is at most
$`2^{-4y^2}\exp(y^2/128)`$. There are at most $`(ed)^y`$ choices of the
points. The number of choices of deleted labels is at most
$`(1+y^2)(1024e)^{y^2/128}`$, by the binomial bound on subsets of
$`8y^2`$ labels. The product with our probability tends to zero.
If the second property fails there are $`y`$ points with $`H\gt4y^2`$.
This proves simultaneous existence of the two properties.

Fix such partitions and now allow an arbitrary deletion as above. Omit
from $`W`$ the fewer than $`y`$ low-degree points, leaving $`U`$. At each
point of $`U`$ retain exactly $`4y`$ incidences with surviving classes,
arbitrarily. These choices trim incidences, even if other points in
the same class keep theirs. Make a hypergraph on $`U`$ and an extra
vertex for each partition. For each surviving class take its retained
points plus its partition vertex as a labelled edge. Its rank is at
most $`d+1`$. The extra vertices have degrees at most $`y`$. Pair
codegrees between points are at most $`L`$ and those involving a
partition vertex are at most one.

The [matching lemma](MATCHING.md) applies. It leaves $`o(|U|/d)`$,
hence at most $`y`$, points of $`U`$ uncovered. The original classes of
its edges cover at least the matched points and there is at most one
class from each partition. Including omitted points in the count gives
the asserted $`2y`$ bound.

## 2. Independent blocks and global covers

Take positive integers $`y,q`$ with $`y`$ sufficiently large and

```math
 8yq+1\le r,\qquad k(2/d)^{q/2}\lt1 .
```

Use $`q`$ separate blocks of $`8y`$ parts each. For each block use the
partitions of Section 1 on a separate copy of $`W`$. In each part put
$`y`$ ordinary vertices, one per class of its corresponding partition.
Each point of $`W`$ specifies one such vertex per part of the block,
by membership in its classes. Select a uniform independent point in
each copy of $`W`$. The designated vertices, together with a fixed
vertex in each of the $`r-8yq`$ additional parts, give a random
transversal $`C`$. All possible $`C`$ meet one another because there is
at least one additional part.

Put $`t=\lfloor qy^2/256\rfloor`$. Supply each of the $`r`$ parts with
$`t+1`$ more vertices, called fillers, disjoint from all the ones used
in $`C`$. Let the edges consist of

1. all possible $`C`$, and
2. every set $`E`$ taking one vertex per part that satisfies
   $`\Pr(C\cap E=\varnothing)\le(2/d)^{q/2}`$.

In particular every edge has this probability bound. By the union
bound any $`k`$ or fewer edges have a common cover of the form $`C`$.
Choosing any such cover for each request meets the intersecting
requirement.

To see that the global transversal number exceeds $`t`$, forbid an
arbitrary set of at most $`t`$ vertices. At least half the blocks each
have at most $`y^2/128`$ forbidden ordinary vertices. In each of these
blocks delete their classes, use Section 1 and put the chosen ordinary
vertices into $`E`$. Fill every unoccupied part with an unforbidden
filler. Missing $`E`$ entails missing the chosen classes in every
used block. This has probability at most $`(2/d)^{q/2}`$ by independence.
So $`E`$ is an edge disjoint from the prescribed set. In particular
the extra common vertex of the local covers does not give a global
cover, and forbidding entire parts' ordinary vertices was allowed.

## 3. Choice of parameters

Take

```math
 q=\left\lceil\frac{12\log k}{\log\log x}\right\rceil ,
 \qquad y=\left\lfloor\frac{r-1}{8q}\right\rfloor .
```

Since $`k\gt r`$ and $`x\to\infty`$, we have
$`q\sim12\log k/\log\log x`$ and
$`y\sim x\log\log x/96\to\infty`$. Thus
$`\log(d/2)\sim\tfrac12\log\log x`$, so eventually
$`(q/2)\log(d/2)\gt\log k`$. Both required inequalities hold, and

```math
 t+1\ge qy^2/256
 =\Omega\!\left(\frac{r^2\log\log x}{\log k}\right).
```

This proves the stated bound, even under the strongest of the three
local covering conditions.

## 4. Consequence for random graphs

For each sufficiently large pair in this regime, **fix** $`r,k`$
before letting the number $n$ of graph vertices tend to infinity.
Let $`tc_r(G)`$ be the maximum over all $r$-edge-colourings of the
minimum number of monochromatic trees needed to cover the vertices.
By [Bradač and Bucić, Lemma 3.4](https://arxiv.org/abs/2109.02569)
there is $`c(r,k)\gt0`$ such that for

```math
 p\lt c(r,k)(\log n/n)^{1/(k+1)}
```

we have, with probability tending to one,

```math
 tc_r(G(n,p))\ge hi_r(k)\ge
 c_0\frac{r^2\log\log(r/\log k)}{\log k}
```

for an absolute $`c_0\gt0`$. The first inequality is exactly the
cited transfer. We make no uniform assertion on its probability or
on $`c(r,k)`$ as the number of colours varies.
