# Four-cliques in triples of maximum vertex degree ten

Let $`H`$ be a simple triple system on $`n=6a+b`$ vertices, where
$`0\le b\lt6`$. Every vertex belongs to at most ten triples.
A four-clique is a four-set all of whose triples belong to $`H`$.

**Theorem.** The maximum number of four-cliques is
```math
 R(n)=15a+\binom b4.
```
Every optimizer consists of $`a`$ disjoint complete six-sets and a
triple system on the remaining $`b`$ vertices. This last part is
arbitrary if $`b\le3`$ and complete if $`b\ge4`$. No triple meets
two parts.

This treats the case $`s=3,t=4,r=6,i=1`$ of
[Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19).
The [finite reduction](vertex.md) leaves four test orders
$`14,21,28,23`$, with maxima $`30,45,61,50`$ respectively.
As in the [five-vertex case](four.md), we look for a small set to
delete. Here a clique can cross the set. We bound the cost of such
cliques by counting pairs of triples. The same count of four-cliques
also holds with [one more triple per vertex](eleven.md). At that
degree the [equality cases](equality-eleven.md) allow six additional
ten-point families of cliques and extra triples across blocks.

## Finding six vertices

Write $`d(x)`$ for the number of four-cliques through $`x`$. Suppose
$`d(x)\ge7`$. Remove $`x`$ from its cliques and let $`G`$ be the graph
of all pairs in the resulting triples, on their union. It has at least
seven triangles and at most ten edges, since every edge extends with
$`x`$ to a host triple. It has minimum degree at least two.

We use three elementary triangle bounds. On at most five edges there
are at most two triangles, since three distinct triangles together use
at least six edges. On at most six edges there are at most four
triangles, since a single edge lies in at most two triangles and we
can delete it. On at most eight edges there are at most five triangles.
Indeed, discard edges in no triangle and ignore isolated vertices.
On at most four vertices the bound holds. Otherwise a vertex of minimum
degree has degree two or three. Deleting it leaves at most six or five
edges respectively, giving at most $`1+4`$ or $`3+2`$ triangles in all.

If $`G`$ had at least six vertices, its minimum degree would be two or
three. Deleting a vertex of degree two leaves at most eight edges, for
at most $`1+5`$ triangles in all. If the minimum degree is three,
deleting such a vertex leaves a graph with at least five vertices,
at most seven edges and minimum degree at least two. Its average
degree is below three. Deleting a degree-two vertex therefore
leaves at most five edges. In total there are
at most $`3+1+2`$ triangles. Both cases contradict the seven triangles.

Thus $`G`$ has exactly five vertices and at least nine edges. Adjoin
$`x`$ to obtain a six-set $`C`$. The edges of $`G`$ supply at least
nine host triples through $`x`$ in $`C`$, and the cliques supply at
least seven more avoiding $`x`$. At most four triples of $`C`$ are
missing.

## Counting cliques that meet the six-set

For any six-set $`C`$ let $`h`$ be its number of missing triples, and
$`h_v`$ the number of those containing $`v\in C`$. Each missing triple
rules out three four-sets in $`C`$. Two distinct missing triples rule
out at most one common four-set. Hence there are at most
$`15-3h+\binom h2`$ internal cliques.

At $`v\in C`$ there are $`10-h_v`$ internal host triples and therefore
at most $`h_v`$ host triples that leave $`C`$. Count unordered pairs
of distinct triples leaving $`C`$ through the same marked vertex
$`v\in C`$. There are at most
```math
 \sum_{v\in C}\binom{h_v}2\le 2\binom h2
```
such marked pairs, since two distinct missing triples intersect in
at most two vertices.

Each crossing clique uses at least three marked pairs. With three
vertices in $`C`$, each of them marks a pair of triples containing
the outside vertex. With one or two vertices in $`C`$, fix one of
them. All three clique triples through it leave $`C`$, giving three
pairs there. The union of any two distinct triples in a four-clique
determines the clique, so different cliques never use the same
marked pair.

Consequently the number of cliques meeting $`C`$ is at most
```math
 15-3h+\binom h2+\left\lfloor\frac{2\binom h2}{3}\right\rfloor.
```
For $`h=0,1,2,3,4`$ this gives $`15,12,10,11,13`$, respectively.

## Removing blocks and equality

Whenever a vertex belongs to at least seven cliques, delete the
six-set found above. This loses at most $`15=R(n)-R(n-6)`$ cliques,
with equality only on a complete six-set.

Repeat until all clique degrees are at most six. If the remaining
order $`n=6a+b`$ is at least six, the remaining
clique count $`m`$ satisfies $`4m\le6n`$. But
```math
 4R(n)-6n=24a+4\binom b4-6b\ge4
```
for $`a\ge1`$ and $`0\le b\lt6`$. Thus the bound is strict unless
fewer than six vertices remain. In that case there are at most
$`\binom b4`$ cliques, with equality only if every four-set is a clique,
forcing all triples when $`b\ge4`$. Each deleted complete six-set
uses all ten host triples at each of its vertices, so no host triple
can join it to another part. Conversely all hosts in the statement
attain the bound.

## Lean verification

The [support lemma](StarTenTriangles.lean) obtains the bounds for
five and eight edges from the [colex comparison](StarKKShadow.lean).
The [six-set lemma](StarTenDense.lean) applies it to the link of a
vertex in any subfamily of the four-cliques. The
[internal count](StarTenInternal.lean), [crossing count](StarTenCrossing.lean)
and [pair bound](StarTenPairs.lean) give the [deletion step](StarTenPeel.lean).

At equality [the induction](StarTen.lean) gives at most five other
vertices in each vertex link of the clique family. This lets us use
the [all-remainder equality criterion](residues.md).
The [verifier](verify_suffix.sh) checks `triple_ten_isGreatest` with
the count expanded at $`n=6a+b`$ and `triple_ten_iff` for every
finite vertex type, audits the axioms and replays the proof modules.
