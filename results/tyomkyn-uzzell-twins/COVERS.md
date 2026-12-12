# A simultaneous bound for minimal covers

This is the counting step of the [twin threshold proof](PROOF.md).
The [construction](CONSTRUCTIONS.md) explains the change at four parts.
The two- and three-part arguments develop the earlier
[research handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1514#issuecomment-7635825934).

## 1. The set systems

We work in the following setting. There are $`r\ge2`$ parts and a finite
graph on an outside set $`Z`$. For each part $`i`$ there is a nonempty
family of subsets of $`Z`$ called profiles. Say a part **sees** a set
if one of its profiles contains the set. Let $`Z_i`$ be the union of
its profiles. A vertex of $`Z_i`$ is available in part $`i`$.

Assume that every clique of $`a`$ outside vertices, $`1\le a\le r`$,
is seen in at most $`r-a`$ parts. In particular each outside vertex
is unavailable in at least one part. For $`z\in Z`$ put

```math
 b_z=r-1-|\{i:z\in Z_i\}|,\qquad B=\sum_{z\in Z} b_z .
```

In part $`i`$ let $`\mathcal H_i`$ be the family of inclusion-minimal
cliques in $`Z_i`$ of size at most $`r`$ that are not seen in that part.
These hyperedges have size at least two. A cover meets every hyperedge.
Write

```math
 W(\mathcal H;q)=\sum_{C}q^{|C|},
```

summing over inclusion-minimal covers, and take

```math
 q=q_r=
 \begin{cases}
 1/2 & r=2,
 \\1/\sqrt6 & r=3,
 \\1/(r-1)& r\ge4.
 \end{cases}
```

**Lemma.** Under just these assumptions,

```math
                    \prod_{i=1}^r W(\mathcal H_i;q)\le q^{-B}. \tag{1}
```

The partwise bounds will pay for each other. For example, a large
hyperedge may allow many different choices of one missed vertex. Its
proper subsets have to be seen here. This puts restrictions on the
choices in the other parts.

## 2. Cover operations

We use the following elementary upper bounds, including when some
hyperedges are given tags to distinguish their origin.

* Taking a vertex into a cover deletes all hyperedges it meets and
  costs a factor $`q`$. Omitting a vertex from a cover erases it from
  each hyperedge and costs a factor one. Remove the tested vertex from
  the ground set in either case.
* The sum over both branches bounds the current weight. In each branch
  every remaining member of an original minimal cover still has a
  private hyperedge, one meeting the cover only there. Such an edge
  survives the operations. Thus the remaining cover is minimal.
  Reconstructions can overcount, which is harmless for the upper bound.
* In particular we may branch on a hyperedge of size $`a`$ by taking
  one of its vertices in each branch, at total cost $`aq`$ times the
  largest remaining bound. A family containing the empty edge has
  weight zero. A family with no edges has weight one.

Throughout, keep even redundant edges when tracking a tagged
subfamily. The minimum size of a cover of the tagged edges decreases
by at most one when taking a vertex, since adding it back hits all
deleted edges. Omitting a vertex cannot decrease this minimum.
Branches with an empty edge may be discarded.

For $`r=2`$ branching on pairs gives $`W\le1`$, proving (1).

## 3. The first marks

Suppose $`r\ge3`$. Initially branch only on pairs, in any part with
an uncovered pair. In a branch take one endpoint. We apply this to
the product, keeping both branches with a factor $`q`$ each, and
stop when no pair is left anywhere. At a leaf let $`P_i`$ be the
vertices taken in part $`i`$, and put $`p=\sum_i |P_i|`$. This leaf
has factor $`q^p`$. Every $`P_i`$ hits all original pairs of that part.
Only deletions of whole hyperedges have been used so far.

Give each still available vertex $`z\in Z_i\setminus P_i`$ in part $`i`$
the following number of primary marks, allowing multiplicity,

```math
                  b_z+|\{j\ne i:z\in P_j\}|.
```

Let $`m_i`$ be the total in that part. Then

```math
                 \sum_i m_i\le (r-2)(B+p).               \tag{2}
```

Indeed, a vertex with $`b_z>0`$ was available in at most $`r-2`$ parts.
Each pair choice can also mark at most $`r-2`$ other parts.

Every remaining hyperedge of size $`r`$ has a primary mark. Otherwise
each of its vertices is unavailable in exactly one of the $`r-1`$
other parts. Two vertices share that unavailable part. They form a
pair seen here by minimality. The clique bound forces the pair to be
unseen in a second part, where both are available. Thus they form a
forbidden pair in that part. A pair choice there marks one of them
here, a contradiction.

## 4. Three parts and at least five parts

For $`r=3`$ put $`s=\sqrt{3/2}`$. A family of rank at most three in
which every triple is marked has

```math
                         W\le s^{m-\tau},               \tag{3}
```

where $`m`$ counts marks and $`\tau`$ is the minimum cover size of
the edges of size at most two. To see this, first branch on any edge
of size one or two. Its factor is at most $`2q`$ and the cover number
drops by at most one, so $`2qs=1`$ suffices. In a nonempty family of
triples take a marked vertex of one triple and test it. Taking it
removes at least one mark. Omitting it removes at least one mark and
leaves a pair, so the new $`\tau`$ is at least one. All triples still
of size three retain a mark. Induction closes by
$`q/s+1/s^2=1`$, starting with an edgeless family.

At a leaf of the initial pair tree this gives a product at most
$`s^{B+p}`$ by (2). Including the factor $`q^p`$ and summing over
leaves gives at most $`s^B`$, since $`qs=1/2`$ and the sum of
$`2^{-p}`$ over leaves of a finite binary tree is one. This proves
(1) since $`s\le q^{-1}`$.

For $`r\ge5`$ the simpler estimate $`W\le (1+q)^m`$ suffices.
Branch on any edge of size below $`r`$ at cost at most one.
If only full-size edges remain, test a marked vertex of one of them.
Both branches consume at least one mark and the combined factor is
$`1+q`$. Induction applies as each surviving edge of size $`r`$ retains
a mark. Now

```math
                 2q(1+q)^{r-2}\le1 .                    \tag{4}
```

At $`r=5`$ the left side is $`125/128`$, and at $`r=6`$ it is
$`2592/3125`$. For $`r\ge7`$ it is below $`2\exp(1)/(r-1)\lt1`$.
By (2) the product including the leaf factor is at most

```math
 (1+q)^{(r-2)B}\big(q(1+q)^{r-2}\big)^p\le q^{-B}2^{-p}.
```

Summing proves (1) in this range.

## 5. Four parts need a second count

When $`r=4`$ the left side of (4) is $`32/27`$. We obtain the needed
saving by using the triples that remain after the pair choices.
Set

```math
             q=1/3,\qquad t=\sqrt{3/2},\qquad u=\sqrt t .
```

In each part $`j`$ tag all remaining triples containing a primary mark.
Let $`R_j`$ be a minimum cover of those triples and let
$`\tau_j=|R_j|`$. Give each vertex in $`R_j`$ one secondary mark in
each other part where it remains available. If $`l_i`$ counts the
secondary marks in part $`i`$, then

```math
                         \sum_i l_i\le 2\sum_j\tau_j.     \tag{5}
```

**Every remaining four-edge has at least two marks in total.**
Fix such an edge $`T`$ in part $`i`$. Every triple inside it is seen
in $`i`$, hence unseen in any other part $`j`$. We claim every such
triple meets

```math
                      (Z\setminus Z_j)\cup P_j\cup R_j.   \tag{6}
```

If the triple avoids the first two sets, it was available in $`j`$
and contains no forbidden pair there. Thus it is a remaining minimal
forbidden triple there. To see that it has a primary mark, we need
only consider the case where each of its vertices is unavailable in
exactly one part. That part is neither $`i`$ nor $`j`$. Two vertices
share an unavailable part. Their pair is seen in both $`i`$ and $`j`$,
so it is forbidden in the fourth part, where both are available.
A pair choice there marked this triple in $`j`$. Thus $`R_j`$ meets
it, proving (6).

It follows that (6) includes at least two vertices of $`T`$ for each
of the three other parts. The resulting six or more incidences
include exactly four first unavailabilities, one per vertex of $`T`$.
Every other incidence contributes a primary or secondary mark to
$`T`$ in part $`i`$. Recall also that $`T`$ has a primary mark by
Section 3.

## 6. The four-part branching estimate

The remaining weight in a part with $`m`$ primary marks, $`l`$
secondary marks and minimum tagged cover size $`\tau`$ satisfies

```math
                      W\le t^{m-\tau}u^l .                 \tag{7}
```

We prove this by induction on the number of remaining vertices.
A primary mark removed during a branch reduces the comparison bound
by a factor $`t`$, and a secondary mark by a factor $`u`$. We may
discard marks on vertices that no longer occur. A decrease of one
in $`\tau`$ increases the bound by a factor $`t`$. The invariants are
that every tagged edge of size three carries a primary mark and every
edge of size four carries at least one primary and at least two marks
in total. An edge retaining its full size retains its marks.

**First dispose of tagged edges.** While there is a tagged edge of
size at most two, branch on it with ratio at most $`2qt\lt1`$ to the
comparison bound. Otherwise choose a tagged triple if any remain.
Test a primary-marked vertex in it. Taking it costs $`q`$. On
omitting it, immediately hit the remaining pair in at most two ways
of cost $`q`$ each. Along each branch one primary mark is consumed
and the tagged cover size drops by at most one. Thus $`3q=1`$
suffices for this step. This argument uses the tags even on
edges that have shrunk. It does not require a marked vertex of a
triple to belong to the fixed minimum cover in Section 5.

Once the tags have gone, branch on any edge of size at most three at
cost at most one. It remains to treat a nonempty family of distinct
four-edges. Duplicate edges can now simply be discarded.

* **A primary and any further mark on one vertex.** Test that vertex.
  The branches cost
  $`q+1`$ in total and consume marks worth at least $`tu`$, which is
  greater than $`4/3`$.
* **Primary marks on two vertices of one edge.** Test the first.
  If omitted, test the second. If both are omitted, hit the remaining
  pair. The ratio is at most
  $`q/t+(q+2q)/t^2\lt1`$.

Several secondary marks at a vertex without a primary mark cause no
problem. In the remaining case every edge has a unique primary-marked vertex
and at least one **different** secondary-marked vertex. Take such an
edge and write $`x`$ for its primary-marked vertex.

* **The vertex occurs in just one edge.** Test a secondary-marked
  vertex of the edge first. If omitted, hit the remaining triple.
  Every branch deletes the edge, so the mark at $`x`$ can also be
  discarded in every branch. The ratio is at most $`4q/(tu)\lt1`$.
* **The vertex occurs in at least two edges.** Test $`x`$. Taking
  it costs $`q`$. On omitting it two distinct triples remain from
  those two edges. Each has a secondary mark. If the triples are
  disjoint, in each one test a secondary-marked vertex first and
  hit the remaining pair if necessary. These operations consume
  two secondary marks and cost at most $`(3q)^2/u^2=u^{-2}`$ in
  ratio, before accounting for the primary mark.

  If the triples intersect, test a common vertex. Taking it costs
  $`q`$, and omitting it leaves two distinct pairs. Two disjoint
  pairs cost at most $`4q^2=4/9`$. For intersecting pairs take their
  common point or else both other points, at total cost at most
  $`q+q^2=4/9`$. Thus the intersecting-triple case costs at most
  $`q+4/9`$, even ignoring any secondary marks.

  In either case we can pay for the whole step from the primary mark,
  since

```math
                 q+\max\{u^{-2},q+4/9\}\lt t.
```

Each branch ends on a smaller instance satisfying the stated
invariants. This proves (7). The numerical comparisons can also be
checked with the rational bounds $`1.224\lt t\lt1.225`$ and
$`1.106\lt u\lt1.107`$, by squaring.

Finally (2), (5), (7) and $`u^2=t`$ bound the product at each leaf
of the initial pair tree, including its factor, by

```math
     q^p\,t^{\sum_i m_i-\sum_i\tau_i}u^{\sum_i l_i}
        \le q^p t^{2(B+p)}
        \le q^{-B}2^{-p}.
```

Here $`qt^2=1/2`$. Summation over the leaves proves (1) for four
parts, completing the lemma.
