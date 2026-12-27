# The exact degree range for four-cliques in triples

A four-clique in a simple triple system consists of four vertices with
all four triples present. Suppose each vertex lies in at most $`D`$ host triples,
where $`D`$ is a nonnegative integer. For $`n=5a+b`$ with $`0\le b\lt5`$, put
```math
 R(n)=5a+\binom b4.
```
**The maximum number of four-cliques equals $`R(n)`$ for every order
$`n`$ if and only if $`D=6`$ or $`D=7`$.** At cap six the optimizers
consist of $`a`$ disjoint complete five-sets and a complete four-set if
$`b=4`$. For $`b\lt4`$ any triples on the $`b`$ remaining vertices are
allowed. At cap seven a [second construction](#equality-at-cap-seven)
can also attain the maximum.

At the binomial cap $`6=\binom42`$ this treats the case $`s=3,t=4,r=5,i=1`$
of [Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19)
when five does not divide $`n`$. The [general width conditions](sharp.md)
are too strong for this block size. Even at cap six the [support
criterion](ranks.md) fails. Take the triples on two four-sets meeting
in a pair. Each common vertex belongs to six triples and sees five
other points in its incident four-cliques. We use the intersections
of three or four cliques through a vertex.

## Removing five vertices

Let $`E`$ be any subfamily of the four-cliques. The degree in $`E`$
counts cliques through a vertex, while the host degree counts triples.
Call a five-set closed if every clique in $`E`$ meeting it lies inside it.
Deleting one removes at most $`5=R(n)-R(n-5)`$ cliques.
We can therefore delete closed five-sets until none remain.

Fix three distinct cliques $`F,G,K`$ in $`E`$ through $`x`$. Each contains
three host triples through $`x`$. Two such lists overlap in at most
one triple, and only if their cliques share three vertices. At
cap seven, [inclusion-exclusion](StarFourLocal.lean) on the nine
occurrences forces at least two pairs of cliques to share a triple.
The shared triples for two such pairs lie in the same four-set, so
they have at least two vertices in common. These vertices belong to
all three cliques.
See [the intersection lemmas](StarSevenOverlap.lean).

At cap six, all three pairs must share triples and no triple is
common to all three cliques. The common intersection has size two,
so $`|F\cup G\cup K|=12-9+2=5`$. Every pair already covers this
five-set, hence every vertex in it belongs to at least two of the
cliques. Any further clique meeting the five-set, together with two
of the original cliques through that meeting point, must again use
only five vertices. This proves [closure at cap six](StarFourLocal.lean).

At cap seven, suppose four distinct cliques pass through $`x`$.
Take any three $`F,G,K`$ and a second common point $`y`$. If their union
$`U`$ has at least six vertices, the triples $`\{x,y,z\}`$ for
$`z\in U\setminus\{x,y\}`$ use at least four of the seven places
at $`x`$. The only triples through $`x`$ avoiding $`y`$ are therefore
$`F\setminus\{y\},G\setminus\{y\},K\setminus\{y\}`$. A fourth clique
through both $`x`$ and $`y`$ would require a fourth such triple. A fourth
through $`x`$ alone would have to contain all three, hence all of
$`U\setminus\{y\}`$, which is [too large](StarSevenTight.lean).

Thus every three of the four cover only five vertices, and every
two already cover those five. Each vertex in this set lies in at
least three of the four cliques. A clique crossing the set would
give a fourth through the meeting point. Apply the conclusion to
the crossing clique and two of the old ones through that point to
obtain a contradiction. This gives [closure at cap seven](StarSevenBlock.lean).

## Counting after the deletions

On fewer than five vertices the bound just counts all four-sets.
Otherwise write $`n=5a+b`$ for the remaining order and $`m=|E|`$
for the remaining clique count. At cap six every remaining vertex
has clique degree at most two. Thus $`4m\le2n\lt4R(n)`$, since
$`b\le4\lt5a`$. At equality in the original bound the residual order
is therefore below five, and each deleted five-set contained all
five of its four-sets. Every vertex of such a block already has
host degree six. This leaves exactly the choices stated above.
The [Lean proof](StarFour.lean) recovers the support bound at
equality and applies the [all-remainder criterion](residues.md).

At cap seven every remaining vertex has clique degree at most three.
We show [the degrees cannot all be three](StarSevenCubic.lean).
Otherwise choose a vertex $`x`$ and its three cliques $`F,G,K`$.
Every point of their common intersection $`Y`$ has all its incident
cliques among these three. All other cliques avoid $`Y`$. Since
$`|Y|\ge2`$, a clique among the three meets any outside clique in at
most two vertices.

Now take $`v\in F\setminus G`$. Its three incident cliques include $`F`$
and either one or two cliques outside $`\{F,G,K\}`$. In either case
at most one pair can share a triple, a contradiction.

Consequently $`4m\lt3n`$. For $`a\ge1`$,
```math
 3n-4R(n)=3b-5a-4\binom b4\le4.
```
Thus $`m\lt R(n)+1`$, giving the [required bound](StarSevenBound.lean).
The strict inequality matters at $`n=8`$, where it rules out six cliques.

## Attainment, sharpness and a different optimizer

Complete five-sets and a complete remainder attain the count at
both caps. At order five all five cliques require every triple,
forcing degree at least six. At order six take a complete five-set
and complete a four-clique on three of its vertices and the
new vertex. This [adds two triples at each chosen old vertex](StarBeyondUpper.lean),
so cap eight permits at least six cliques instead of $`R(6)=5`$.

At cap seven take two disjoint triples $`P,Q`$ as cores and three further
vertices. For each further vertex $`v`$ include the triples on
$`P\cup\{v\}`$ and on $`Q\cup\{v\}`$. The six core vertices have
degree seven and the other three have degree six. The six displayed
cliques attain $`R(9)=6`$. Each $`v`$ sees six other vertices in its
incident cliques. A complete five-set is impossible since no triple
meets both cores or contains two of the further vertices.

Lean verifies the [cap-six equality criterion](StarFour.lean) in
`triple_four_iff` and the [exact degree range](StarSeven.lean) in
`triple_four_degree_range`.
The [nine-vertex witness](StarSevenExample.lean) verifies equality
and failure of the support bound. Run the
[Lean verifier](suffix-entropy.md#lean-verification) to reproduce
the checks.

## Equality at cap seven

The following classification is a written corollary. Among hosts
satisfying the degree cap, equality holds precisely when the host
contains all the triples of one of the following constructions.

* Use the complete five-sets and, when $`b=4`$, the complete four-set.
* If $`b=4`$ and $`a\ge1`$, replace one five-set and the four-set by
  the nine-vertex construction above.

Indeed, both constructions provide $`R(n)`$ cliques. Conversely, take
$`E`$ to be all the four-cliques of an optimizer and perform the closed
five-set deletions. Each deleted block must contain all five of its
four-sets, and equality must persist in the remaining family.
If fewer than five points remain, this gives the first construction.

Suppose the remaining order is at least five. Again let $`n=5a+b`$
and $`m=R(n)`$ refer to this remainder. Since $`4m\lt3n`$ we have
$`5a\lt3b-4\binom b4`$, leaving only $`n=7,8,9`$. For a vertex of
clique degree three, call its three incident cliques a group. They
share a common set $`Y`$ of size two or three. Every vertex of $`Y`$
has clique degree three, so every clique outside the group avoids
$`Y`$. As before, a vertex of clique degree three cannot belong to
both a clique of this group and an outside clique. Consequently
any two groups coincide or are disjoint as families of cliques.

If $`h`$ vertices have clique degree three and there are $`q`$ distinct
groups, then counting incidences gives the first inequality below.
Each group accounts for at most three of these vertices, and the
groups use disjoint sets of cliques. Hence
```math
 4m\le2n+h,\qquad h\le3q,\qquad 3q\le m.
```
For $`n=7,8`$ we have $`m=5`$, so $`q\le1`$ and $`4m\le2n+3\le19`$,
a contradiction. For $`n=9`$ we have $`m=6`$, forcing $`h=6`$ and
$`q=2`$. Each group has a common triple, and neither group can use
any point of the other common triple. Each must therefore complete
its three cliques with the same three remaining points. This is
exactly the second construction.
