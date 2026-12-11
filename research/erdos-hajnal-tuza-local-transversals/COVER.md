# A strict asymptotic improvement for local transversals

**Theorem.** There are absolute constants $`\epsilon>0`$ and $`r_0`$ such that
for every $`r\ge r_0`$ the following holds. If every nonempty subfamily of
an $`r`$-uniform family with union of size at most $`3r-3`$ has a common point,
then the family has a transversal of size at most $`(1/5-\epsilon)r`$.

This is a partial answer to [Erdős problem 616](https://www.erdosproblems.com/616),
from [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
It separates the optimum from the old asymptotic upper bound. It does
not determine the best coefficient or the exact finite function.

If false, take examples with $`r\to\infty`$ and transversal number
greater than $`t=\lfloor(1/5-o(1))r\rfloor`$, so $`r=5t+o(t)`$.
Use the normalized sets, rows and triangles of [Part I](MULTIPLICITY.md).
The facts we will need are as follows.

* Rows have mass two. Any two rows meet in mass at least one.
* For any split of any row into units $`P,Q`$ there is a unit $`L`$
  disjoint from that row such that $`P+L,Q+L`$ are rows.
* A triangle $`K=X+Y+Z`$ consists of three disjoint units with each
  two forming a row. Some triangle exists.

## Maximum escape from a triangle

Let $`d`$ be the greatest possible mass of a row outside a triangle.
Here we maximize over all sequences of the above kind with a marked
triangle and a marked row and with the indicated limit existing. The
supremum is attained in this sense. Choose sequences approaching it
and from the $`n`$-th take a term with $`t\ge n`$, size ratio within
$`1/n`$ of five, at least $`n`$ representatives for each of the four
marked rows and all the defining normalized errors within $`1/n`$.
Also require the outside mass within $`1/n`$ of its limit on that
sequence. This diagonal sequence works. Passing to subsequences or
making further choices of rows and triangles cannot increase $`d`$.

Fix maximizing $`K=X+Y+Z`$ and row $`A+D`$ with $`A\subseteq K`$ and
$`D`$ outside, $`|D|=d`$. Call a unit $`U\subseteq K`$ a hole if
$`K\setminus U`$ is a row. In particular $`X,Y,Z`$ are holes. Keep $`D`$
fixed, and consider **all** $`A\subseteq K`$ with $`A+D`$ a row. Write
$`B=K\setminus A`$. Then
```math
 |A|=2-d,\qquad |B|=1+d,\qquad |A\cap U|\le 1-d
```
for every hole, by intersection with its complementary row. Summing
over $`X,Y,Z`$ gives $`d\le 1/2`$. Each of $`|A\cap X|,|A\cap Y|,|A\cap Z|`$
is at least $`d`$ by the bounds on the other two. Any two such $`A`$'s
meet in at least $`1-d`$, or equivalently their complements in $`K`$
meet in at least $`d`$.

Here is the key operation. Choose **any** $`P\subseteq A`$ of mass
$`1-d`$ and put $`Q=A\setminus P`$. Split $`A+D`$ into $`P+D,Q`$.
The completing unit lies in $`K`$, for otherwise the new row through
$`P+D`$ escapes by more than $`d`$. Thus it is $`B\setminus E`$ for some
$`E\subseteq B`$ of mass $`d`$. The two new rows say precisely that
```math
 A'=P+(B\setminus E),\qquad B'=Q+E,\qquad U=P+E
```
are another admissible set, its complement, and a hole respectively.
If $`P`$ includes $`A\cap X`$ then necessarily $`E\subseteq X`$.
Indeed $`A'`$ then contains all of $`X`$ except $`E\cap X`$, and its
overlap with $`X`$ is at most $`1-d`$. The rule is symmetric in the units.

## Ruling out intermediate escape

Suppose $`0\lt d\lt 1/2`$. First arrange that $`|B\cap X|=d`$ by
including $`A\cap X`$ in $`P`$. Next take $`P`$ containing $`A\cap Y`$,
disjoint from $`X`$, which is possible since $`|A\setminus X|=1`$.
Then $`E\subseteq Y`$, so the resulting complement has masses
$`1-d,d,d`$ on $`X,Y,Z`$.

Say that a triple $`I\subseteq X,J\subseteq Y,N\subseteq Z`$ of
mass $`d`$ apiece is available if
```math
 B=(X\setminus I)+J+N
```
is an admissible complement. Thus some triple is available. In fact
any of the three coordinates can play the role of the complemented
one with the same triple. For example, choose $`P=Y\setminus J`$.
Then $`E=J`$ and $`B'=I+J+(Z\setminus N)`$. The other choice is symmetric,
and the moves are reversible by the same rule.

For equal-mass sets put $`\rho(S,T)=|S\setminus T|`$. Comparing two
available triples $`(I,J,N),(I',J',N')`$, take the first complement
large on $`X`$ and the second large on $`Y`$. Their intersection has
mass at least $`d`$, so
```math
 \rho(I,I')+\rho(J,J')+d-\rho(N,N')\ge d .
```
Thus the three coordinate distances satisfy all triangle inequalities.
In particular fixing one coordinate makes the other two distances
equal. Fixing two determines the third.

For fixed $`N`$ one can prescribe **any** new second coordinate $`J'`$
disjoint from $`J`$ in a single operation. Use the complement large on
$`X`$ and take
```math
 P=I+((Y\setminus J)\setminus J').
```
Then $`E\subseteq X\setminus I`$ and $`B'=E+J'+(Z\setminus N)`$.
This gives $`(E,J',N)`$. We can likewise prescribe a disjoint first
coordinate. Any two $`d`$-subsets of a unit are connected by finitely
many disjointness steps. Change one to the other in equal-mass swaps
of size at most $`1-2d`$. Between consecutive sets in this procedure
one can insert a $`d`$-set disjoint from both, since their union has
mass at most $`1-d`$.

Consequently, for a fixed available $`N`$ we have a surjective isometry
$`f_N`$ from the $`d`$-subsets of $`X`$ to those of $`Y`$, sending $`I`$ to
the corresponding $`J`$. This language needs only finite realizations.
For any finite list of inputs or desired outputs we use the paths above
one at a time, retaining all earlier sets on any subsequence taken.
The distance equalities ensure consistency. We never require a
simultaneous choice for infinitely many sets.

Choose an available third coordinate $`N'`$ disjoint from $`N`$ by the
same operation with coordinates permuted. The triangle inequalities
show $`f_N(I)`$ and $`f_{N'}(I)`$ must be disjoint for every $`I`$.
Hence $`h=f_N^{-1}f_{N'}`$ preserves intersection masses on $`d`$-subsets
of $`X`$ and sends each such set to a disjoint set.

This is impossible. Fix $`I`$, write $`J=h(I)`$ within $`X`$, and partition
$`J`$ into $`m\ge 2`$ equal pieces $`J_i`$ of mass $`q=d/m\le 1-2d`$.
Fix $`T\subset I`$ of mass $`q`$. The sets $`K_i=(I\setminus T)+J_i`$
have images containing exactly $`J\setminus J_i`$ inside $`J`$, by
disjointness and preservation of intersection with $`I`$. Their parts
outside $`J`$ are identical. Indeed two images meet in $`d-q`$, of which
$`d-2q`$ lies in $`J`$, so the two outside parts of mass $`q`$ coincide.

Choose $`V`$ of mass $`d`$ consisting of $`J_1`$, a mass $`q`$ outside
$`I+J`$ and a mass $`d-2q`$ inside $`I`$. For each $`i\ne1`$ the difference
$`|V\cap K_1|-|V\cap K_i|`$ is $`q`$. The same holds for the images.
Since the outside parts coincide, $`h(V)`$ must contain every $`J_i`$
for $`i\ne1`$. But $`|h(V)\cap J|=|V\cap I|=d-2q`$, a contradiction.

## Ruling out half a unit

Suppose $`d=1/2`$. Every admissible $`A`$ meets each of $`X,Y,Z`$ in
exactly half a unit. Taking $`P=A\cap X`$ in the operation keeps
this half of $`X`$ and complements both other halves. Together with
the two analogous moves and the original set we have four admissible
sets covering every point of $`K`$ twice, up to negligible error.
Each meets any given hole in at most half a unit. By summation each
therefore meets it in exactly half a unit. In particular this holds
for the original $`A`$ and **every** hole.

Keep a reference admissible set $`A_*`$ fixed. From a current $`A`$
with $`x=|A\cap A_*|`$ choose $`P`$ with $`p=|P\cap A_*|`$. The new hole
$`P+E`$ meets $`A_*`$ in exactly $`1/2`$, giving
```math
 |A'\cap A_*|=p+(3/2-x)-(1/2-p)=1-x+2p.
```
Starting with $`A=A_*`$, take successively $`p=1/2,1/4,0`$.
The overlaps become $`1/2,1,0`$. These choices are possible since at
each step we need $`p`$ in the overlap and $`1/2-p`$ in the remaining
$`3/2-x`$ of the current set. The final overlap contradicts the lower
bound $`1-d`$.

## A common triangle is also impossible

We now have $`d=0`$. All rows lie in $`K`$, so the unit completing
any split of a row is necessarily its complement in $`K`$. Every unit
$`V\subseteq K`$ is a hole. Indeed split the row $`X+Y`$ with one half
containing $`V\cap(X+Y)`$. That half together with $`Z`$ gives a row
containing $`V`$. Splitting it at $`V`$ gives $`K\setminus V`$ as a row.
Thus every actual edge meets $`K`$ in at least two units. Otherwise
deleting a unit from $`K`$ with maximum possible overlap with the
edge would give a row meeting it in less than one.

Partition $`K=W+Q_1+Q_2+Q_3+Q_4`$ with $`|W|=1/3`$ and
$`|Q_i|=2/3`$. For $`i=1,2,3`$ choose a representative of
$`K\setminus(W+Q_i)`$ with its exterior missing $`K`$ and all earlier
representatives in limiting mass, as in Part I. The actual triple
intersection has mass $`2/3`$. Choose a fourth edge avoiding **all**
of this actual intersection and as much of $`W`$ as possible with a
total forbidden budget of $`t`$ points. This misses all but $`o(t)`$
points of $`W`$. All four edges together have empty intersection and
their union has mass at most
```math
 3-1/3+4(5-2)=15-1/3.
```
The local property requires at least fifteen. This last contradiction
proves the theorem.
