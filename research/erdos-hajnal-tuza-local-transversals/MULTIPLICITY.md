# Repeated traces near the local transversal threshold

Part I of a partial result on [Erdős problem 616](https://www.erdosproblems.com/616)
([tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)).
The [second part](COVER.md) uses the closure proved here to obtain a strict asymptotic
improvement over the upper bound of Erdős, Hajnal and Tuza. The exact optimum remains open.

Suppose for contradiction there is a sequence of finite families with
$`t\to\infty`$, $`r=5t+o(t)`$, all edges of size $`r`$, transversal number
greater than $`t`$ and the following local property. Any nonempty collection
of edges with empty intersection has union of size at least $`3r-2`$.
In particular we can demand an edge avoiding any prescribed set of at most
$`t`$ points. Finiteness loses nothing here. Given a family with transversal
number greater than $`t`$, start with one edge and for each way of picking a
point on it add an edge avoiding that point. Continue branching on points
of each new edge until an edge has been added avoiding each branch of
length $`t`$. The finite family obtained still has no transversal of size $`t`$.

## Conventions

Work with sequences of sets of size $`O(t)`$. Write $`|S|`$ for limiting size
divided by $`t`$ and identify sets differing on $`o(t)`$ points. In particular
all unions written with $`+`$ have negligible overlap. Inclusion, disjointness
and equality of sets are understood in this sense, **except** where we specify
the actual finite sets. Pass to subsequences for limits as necessary. Each
argument requires only finitely many sets at a time. A set of mass $`a`$ admits
a subset of any mass between zero and $`a`$ by rounding. To require an edge to
miss a mass-one set in this notation one can discard $`o(t)`$ points from the
forbidden set to make its actual size at most $`t`$. When an actual empty
intersection matters we will arrange it separately.

By [the minimum-pair argument, §1](NEAR-THRESHOLD-PETALS.md), any pair of
edges meets in at least $`t+1`$ points and some pair meets in $`t+o(t)`$
points. Thus every pair intersection has mass at least one, with equality
for some pair.

## Tight triples and witnesses

Fix edges $`A,B`$ meeting in mass one. Set $`X=A\cap B`$. At the finite
level put $`k=\#X-t`$, so $`1\le k=o(t)`$. Choose a growing number of
disjoint actual $`k`$-sets in $`X`$. They can all be taken outside any
prescribed $`o(t)`$ points in $`X`$. For each such set choose a witness edge
missing its actual complement in $`X`$. Distinct witnesses have actually
disjoint intersections with $`X`$, and every edge meets $`X`$ since every
three edges intersect [by the same argument](NEAR-THRESHOLD-PETALS.md).

For any edge $`C`$ with $`|C\cap X|=0`$ we can choose a witness $`D`$
missing the actual intersection $`C\cap X`$. The four edges have empty
intersection. Each of $`C,D`$ contributes at most three outside $`A\cup B`$,
since each meets both $`A`$ and $`B`$ in mass at least one and meets $`X`$
in mass zero. The required union has mass at least fifteen, while
$`|A\cup B|=9`$. Thus both contributions have mass three, they are
disjoint in our limiting notation, and $`C,D`$ each meet $`A,B`$ in
exactly one unit apiece. This also holds for any two witnesses from
the disjoint sets. Their estimates are uniform since a violating
sequence of choices would give the same contradiction. Call $`A,B,C`$
a tight triple. At least one exists, by using a minimum pair and one witness.

A **row** is a set $`R`$ of mass two with a growing number of representative
edges, each containing $`R`$ up to $`o(t)`$ points and pairwise meeting outside
$`R`$ in $`o(t)`$ points, uniformly. From such a list one can select a
representative with exterior disjoint in the limit from any given set of
bounded mass. Indeed, for any fixed $`b`$ the sum of intersections of $`b`$
exteriors with this set is at most its mass plus $`o(1)`$ after normalization,
by the pairwise bound. Take the minimum, then let $`b`$ grow. Consequently
every edge meets every row in mass at least one. Applying the selection
again with another row as the test set shows that any two rows meet in
mass at least one.

## Balancing a tight triple

Write $`X=A\cap B`$, $`Y=A\cap C`$, $`Z=B\cap C`$ for the three disjoint
units of a tight triple. Write $`A_0,B_0,C_0`$ for the parts private to
the respective edges within this triple. Use the construction above on
all three pairs, avoiding the actual triple intersection in each choice
of cuts. Denote the resulting lists of witnesses by $`D`$ for $`A,B`$,
$`E`$ for $`A,C`$ and $`F`$ for $`B,C`$. A witness $`D`$ misses $`X`$ and $`C_0`$
in limiting mass, since the exteriors of $`D,C`$ beyond $`A\cup B`$ have
negligible overlap. Moreover
```math
 |D\cap Y|+|D\cap A_0|=|D\cap Z|+|D\cap B_0|=1 .
```
There are analogous statements for $`E,F`$. The parts outside
$`A\cup B\cup C`$ have pairwise negligible intersection within each list.

Thin all three lists so that the latter assertion holds also between
lists and their sizes still tend to infinity. To see this, for any fixed
number $`b`$ choose $`b`$ witnesses from the first list, then $`b`$ from the
second minimizing overlap of their exterior with the union of the first
exteriors, then $`b`$ from the third minimizing overlap with the previous
two groups. The preceding minimum argument works after deleting any
fixed number of choices. Use a diagonal choice with $`b`$ growing slowly
and all normalized pairwise overlaps tending to zero.

Now $`D,E`$ can meet only on $`Z`$ and $`A_0`$, so
```math
 1\le |D\cap E|\le |D\cap Z|+1-|D\cap Y|.
```
Comparing $`D,F`$ gives the reverse inequality between the two wing
masses. Thus $`|D\cap Z|=|D\cap Y|`$, and by symmetry the same balance
holds for each witness type. Equality in the comparison, also read
from the side of $`E`$, forces
```math
 D\cap Z=E\cap Z,\qquad D\cap A_0=E\cap A_0 .
```
Similarly $`D\cap Y=F\cap Y`$ and $`D\cap B_0=F\cap B_0`$.
All conclusions hold uniformly on the thinned lists, as can also be
seen by choosing any sequence of offending pairs and taking limits.

In particular the part of $`D`$ in $`A\cup B\cup C`$ is the same up to
negligible error for all $`D`$. It has mass two and gives a row. The
same is true of the other two lists. We will also use the balance
when one wing has mass one.

## Splitting any row

For every partition $`R=P+Q`$ of any row into units, there is a unit
$`L`$ outside $`R`$ such that
```math
 P+L,\qquad Q+L
```
are both rows.

Indeed choose edges $`H,H'`$ missing $`P,Q`$ respectively. Since each
meets $`R`$ in at least one unit, their traces are $`Q,P`$. Choose a
representative $`A`$ of $`R`$ with exterior missing both in limiting
mass. Then $`|A\cap H|=1`$ and $`|A\cap H\cap H'|=0`$. The tight-triple
argument gives $`|H\cap H'|=1`$. Put $`L=H\cap H'`$, disjoint from $`R`$.
Apply the three-list construction to $`A,H,H'`$. Each retained witness
for $`A,H`$ misses $`Q`$, hence contains $`P`$ since it meets the row $`R`$
in at least one unit. Balance forces it to contain $`L`$ as well. Its
common trace of mass two is therefore $`P+L`$. The other pair $`A,H'`$
gives $`Q+L`$, proving the assertion.

We call the union of three disjoint units a **triangle** if each pair
of units forms a row. The argument produces a triangle from every
split of every row. [Part II](COVER.md) shows why this freedom is
incompatible with the local property.
