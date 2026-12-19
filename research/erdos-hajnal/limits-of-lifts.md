# How often can one two-labeled lift force the forbidden graph?

**Method analysis for [ProofAtlas 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture)
and [issue 332](https://github.com/1337isnot1337/solved-conjectures/issues/332).**
The [tree proof](branching-trees.md) forces a particular forbidden graph
in every two-labeled lift of a carefully chosen index graph. Could one
use this step for a general induction on the order of the forbidden
graph? We give the method every smaller graph as a starting point and
allow unrestricted substitution. Even then, the proportion of labeled
graphs covered by this step is exponentially small. The estimate below
includes the first two logarithmic corrections to its exponent.

This is a limitation of a sufficient condition. It gives no counterexample
to the Erdős–Hajnal conjecture, to wonderfulness, or to the existence of
other mixed-block proofs. In particular, an index graph with its own
Erdős–Hajnal theorem independent of smaller graphs can lie outside the
class studied here.

## Statement

Fix $h\ge 3$. Let $\mathcal S_h$ be generated from **all** graphs on
fewer than $h$ vertices by substitution, complementation and taking
induced subgraphs, with no bound on the order of an intermediate graph.
Substitution into an index graph replaces its vertices by disjoint graphs,
joining two parts completely or leaving them anticomplete according to
the index graph. These operations preserve the Erdős–Hajnal property by
[Alon, Pach and Solymosi](https://doi.org/10.1007/s004930100016) and
the definitions. Thus under the inductive hypothesis every member of
$\mathcal S_h$ would be available.

Use [Huang, Zhou and Zhou, Definition 3.3](https://arxiv.org/abs/2611.01963).
A lift of $Q$ has an apex adjacent just to the vertices $z_i$, and a
second vertex $b_i$ for each index $i$. For $i\ne j$, the pairs
$z_i z_j,z_i b_j$ have exactly the adjacency of $ij$ in $Q$, while
$b_i b_j$ may be an edge only if $ij$ is an edge. Each $z_i b_i$ is
optional. Write $B(Q)$ for the legal choice where **all** optional
edges are absent. The index size in the following theorem is unrestricted.

Take $H$ uniformly among the labeled graphs on $h$ vertices.
Set $L=\log_2 h$. Let $P_h$ be the probability that for some
$Q\in\mathcal S_h$, **every** lift of $Q$ contains an induced $H$.

**Theorem 1.** As $h$ tends to infinity,

```math
\log_2 P_h=-h+\tfrac12 L^2-L\log_2 L+O(L).
```

The same estimate holds if one allows either $H$ or its complement as
the target, or even if one only requires $B(Q)$ to contain the target.

**Theorem 2.** Allow the specific operation $Q\mapsto B(Q)$ repeatedly,
interspersed with the three free operations defining $\mathcal S_h$.
Count the maximum number of $B$ operations along any branch of the
construction, with the original smaller graphs at depth zero.
Let $d(H)$ be the minimum such depth producing $H$. With probability
tending to one,

```math
d(H)=(1+o(1))\frac{h}{4\log_2 h}.
```

For every $H$, $d(H)\le (2+o(1))h/\log_2 h$.
The upper bounds here only construct $H$ using the specified choice of
optional edges. The lower bound applies in particular to any proposed
construction required to succeed for every choice, since it must survive
this one.

## Tracing an induced copy

A nontrivial module of an $h$-vertex graph is a set of between $2$ and
$h-1$ vertices such that each outside vertex is complete or anticomplete
to the set. Call a graph having such a module decomposable. An operation
on a set $S$ that replaces all adjacencies inside $S$ by one common bit
will be called an overwrite. It leaves the cut and the outside unchanged.

**Lemma.** For every $h$-vertex graph $H$, $d(H)$ is exactly the minimum
number of overwrites needed to obtain $H$ from some decomposable graph
on the same vertex set.

**Proof.** Any decomposable graph on $h$ vertices is a substitution of
two smaller graphs, by contracting the module and then restoring it.
To erase the edges inside $S$ in any graph $Q$, take $b_i$ for indices
in $S$ and $z_i$ elsewhere in $B(Q)$, omitting the apex. Complement
before and after to set the edges to one. This proves one inequality.

For the converse, $B(Q)$ can itself be made by replacing each index of
$Q$ with a stable pair $z_i,b_i$, adding a universal vertex by substitution
into an edge, and erasing all pairs inside the set consisting of this
new vertex and all $b_i$. Replace every $B$ operation by this expression.
Trace the chosen $h$ vertices back through the construction. At an
overwrite record the overwrite restricted to the chosen vertices.
At complementation record complementation. At a substitution, if the
vertices meet more than one part and meet some part at least twice,
the induced graph at this stage is decomposable. Stop there. If all
vertices are in one part, continue in that part. If all are in distinct
parts, continue in the index graph. Restrictions to induced subgraphs
just specify the vertices to trace. The trace must stop since the
starting graphs have fewer than $h$ vertices.

Thus one branch gives a decomposable graph followed by complements
and at most the stated depth in overwrites. Move complements to the
start by reversing the bit of every overwrite they cross. The complement
of a decomposable graph is decomposable. This proves the lemma.

## Proof of Theorem 1

**Lower bound.** Fix a vertex $v$ and take $k=\lfloor L\rfloor$.
The probability that its nonneighbors other than itself are exactly
$k$ vertices inducing a stable set is

```math
2^{-(h-1)}\binom{h-1}{k}2^{-\binom{k}{2}}.
```

On this event take $Q=H-v$. Use the apex for $v$, the $b$ labels for
its nonneighbors, and the $z$ labels for its neighbors. This always
induces $H$ since no edge is needed between two $b$ labels. This is
the independent-nonneighbor observation in the [earlier note](README.md).
Taking logarithms, $\log_2\binom{h-1}{k}=kL-k\log_2 k+O(k)$,
which gives the lower bound.

**Upper bound.** By the lemma it suffices to count graphs obtainable
by at most one overwrite. This also covers a complemented target.
Allow the empty set for no change. Fix a candidate original module
$M$ of size $m$, a set $S$ of size $k$, and the overwrite bit.
Inside $S$ all final pairs have this bit, at probability cost
$`2^{-\binom k2}`$. The original cut of $M$ had only one free bit
per outside vertex. Of its $m(h-m)$ pairs, only
$`a=|S\cap M|\,|S\setminus M|`$ were overwritten. On the remaining
cut pairs there are at most $2^{h-m}$ possibilities, independently
of the pairs already tested. Thus the probability for fixed choices
is at most

```math
2^{-\binom k2-(m-1)(h-m)+a}.
```

For $m=2$ or $h-1$, we have $a\le 2k$ and there are at most $h^2+h$
modules to try. For $3\le m\le h-2$ use $a\le k^2/4$ and

```math
\sum_{m=3}^{h-2}\binom hm 2^{-(m-1)(h-m)}
\le 2^{-2h+O(L)}.
```

Indeed the two end terms have this bound separately and in the interior
the product in the exponent is at least $3(h-4)$. Summing over $k$,
the interior range including the two end terms of this last sum
therefore costs at most $`2^{-2h+O(L^2)}`$, since
$`\binom hk 2^{-\binom k2+k^2/4}\le 2^{k(L+1/2)-k^2/4}`$.

For the two extreme module sizes it remains to bound

```math
\sum_{k=0}^h \binom hk 2^{-\binom k2+2k}.
```

For $k\ge1$ the logarithm of the summand is at most
$kL-k^2/2-k\log_2 k+Ck$ for an absolute constant $C$.
For $L/2\le k\le 2L$, replace $\log_2 k$ by the lower bound
$\log_2 L-1$ and maximize the quadratic. This gives
$L^2/2-L\log_2 L+O(L)$. Below $L/2$ the first two terms sum to at
most $3L^2/8$, and above $2L$ even $k(L+C)-k^2/2$ is at most $2CL$
for large $L$. Summing at most $h+1$ terms adds just $O(L)$ to the
logarithm. Including the choices of module and bit proves Theorem 1.

## Proof of Theorem 2

**Lower bound.** Suppose $t$ overwrites suffice, starting from a graph
with nontrivial module $M$. Let $U$ be the union of their sets.
Partition $U$ by the **last** operation touching each vertex.
Each part is a clique or stable set in the final graph, even when the
operations alternate bits and overlap arbitrarily. Both endpoints of
a pair in the part were last touched together. Hence

```math
|U|\le t\max(\alpha(H),\omega(H)).
```

We use three events holding with probability tending to one.

1. The maximum on the right is at most $2L+O(1)$, by the first
   moment bound $2\binom hr 2^{-\binom r2}$ at $r=\lceil 2L+2\rceil$.
2. Every vertex has degree $h/2+O(h^{2/3})$. For every pair of vertices,
   the number of other vertices distinguishing them by adjacency is
   also $h/2+O(h^{2/3})$. Both counts are binomial with parameter
   $1/2$ on $h-1$ or $h-2$ trials. Apply a Chernoff bound and a union bound.
3. For $s=\lceil 4L\rceil$ there are no disjoint sets $A,C$ of size
   $s$ such that each vertex of $C$ is complete or anticomplete to $A$.
   The probability is bounded by $`h^{2s}2^{-s(s-1)}`$.

If both $M$ and its complement have size at least $s$, fewer than $s$
vertices in each side can be outside $U$. Indeed edges incident with
any untouched vertex retain their original values. With $s$ untouched
vertices inside $M$, use them as $A$ and any $s$ outside as $C$.
With $s$ untouched outside, use those as $C$ and any $s$ inside as
$A$. Either case contradicts event 3.

If $|M|<s$, fix two of its vertices. Every outside vertex distinguishing
them must belong to $U$, so $|U|\ge h/2-O(h^{2/3})-s$.
If $h-|M|<s$, fix an outside vertex. It was complete or anticomplete
to $M$. All vertices of $M$ now having the opposite adjacency to
it must belong to $U$. The same lower bound follows from event 2.
This proves the claimed lower bound for $t$ in every case.

**Upper bound.** Fix one vertex $v$ and let $D$ be its nonneighbors
other than itself. Start with $v$ universal and the rest as in $H$.
This is decomposable. For each color class of a proper coloring of
$H[D]$, erase all edges inside the class together with $v$. Only the
desired incidences change. Conditional on $D$, its induced graph is
a uniform random graph on $|D|$ vertices and $|D|=(1+o(1))h/2$ with
high probability. The [chromatic number theorem of Bollobás](https://doi.org/10.1007/BF02122551)
gives $`(1+o(1))|D|/(2\log_2|D|)`$ colors with high probability,
as required.

For a worst-case bound, start $v$ universal or isolated, whichever
requires fewer changes from that starting graph to $H$. The set of
endpoints to correct has size at most $h/2$. Partition it into cliques
and stable sets of $H$. Each part takes at most two overwrites. Set the
part together with $v$ to the desired bit, then restore the part's own
bit if necessary. For large $h$, while at least $h/L^2$ vertices
remain, the elementary Ramsey bound $R(k,k)\le 4^{k-1}$ allows a
homogeneous part of size $k=\lfloor L/2-\log_2 L\rfloor$. Finish with
singletons. This uses at most $2(h/(2k)+h/L^2)$ operations.

## Interpretation and related work

The two-label construction is used here only as an induced-graph test
inside a mixed-block proof. An intermediate lift need not have the
Erdős–Hajnal property just because its index graph has that property.
The depth calculation gives no such closure rule.

For comparison, [On the Threshold-Width of Graphs](https://jgaa.info/index.php/jgaa/article/download/paper225/2739)
uses independent sets to permit edge additions to reach a specified
class. Our calculation traces substitutions down a single branch,
allows both complete and empty overwrites, and measures reachability
from graphs with a nontrivial module. The arguments are written research
results with no independent review, Lean verification or priority claim.
