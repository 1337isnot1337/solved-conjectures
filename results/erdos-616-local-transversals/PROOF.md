# An explicit unrestricted bound on local transversals

**Theorem.** Let $r\ge3$ and suppose every nonempty collection of
edges in an $r$-uniform family $`\mathcal F`$ spanning at most $3r-3$
points has a common point. Then
```math
 \tau(\mathcal F)\le
 \left\lceil\frac{r+2}{5+10^{-28}}\right\rceil .
```
In fact, if the transversal number exceeds a positive integer $t$ then
$`r+2\gt(5+10^{-28})t`$.

This is a partial answer to [Erdős 616](https://www.erdosproblems.com/616)
([issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019)).
It makes the [strict improvement](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/COVER.md) on the upper coefficient
of Erdős, Hajnal and Tuza effective. The numerical gain is tiny. The
classical construction still leaves a gap, and the optimum is open.
After the minimum-pair reduction, only collections of at most four edges are used.

## Normalization

Suppose $`\tau>t`$ and $`r+2\le(5+10^{-28})t`$. Thus any $t$ points
can be avoided by an edge.
Finiteness is unnecessary. All random choices in the proof use finite lists.

Here is the [minimum-pair argument](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/NEAR-THRESHOLD-PETALS.md)
in ordinary cardinalities. Every two edges meet by the span hypothesis.
If three had empty intersection their pair intersections would be disjoint
and nonempty, giving span at most $3r-3$. Thus every pair intersection
is a transversal. Let $m$ be the smallest size of a pair intersection and
$`j=\lceil m/t\rceil\ge2`$. Cover a minimum intersection by $j$ sets
of size $t$ in it and choose an edge avoiding each one. Each new edge
meets each original edge in at least $m$ points but meets the original
intersection in at most $m-t$. It adds at most $r-m-t$ points.
The resulting collection has empty intersection, so
```math
 0\lt(j-1)r-(j+1)m-jt+3.
```
For $j\ge3$, substituting $`m\ge(j-1)t+1`$ and $`r\le(11t+1)/2`$
puts the right side at most $`-(j-3)(j-3/2)t+(3-j)/2\le0`$.
Hence $j=2$, which gives $`3m+2t\le r+2`$ and $r\ge5t+1$.

From here on measure every set by its cardinality divided by $t$,
write $+$ for disjoint union, and put
```math
 \lambda=(r+2)/t-5,\qquad 3/t\le\lambda\le10^{-28}.
```
A unit has measure one. Any two edges meet in measure strictly greater
than one, and some pair meets in at most $`1+\lambda/3`$. Each edge
has measure less than six. For four edges with empty intersection the
sum of their measures minus the measure of their union is at most
$`5+\lambda`$. Every three edges intersect, so these four edges
must be distinct.

## Lists of witnesses

Write $`a_{AB}=|A\cap B|-1`$ for edges $A,B$. For three edges $A,B,C$
set $`q=|A\cap B\cap C|`$. If $q\le1$ and $a_{AB}\le1$, choose a set
of measure $a_{AB}$ in $`(A\cap B)\setminus C`$ and an edge $D$ avoiding
its complement in $`A\cap B`$. Then $A,B,C,D$ have empty intersection.
Writing $`s=|A\cap B\cap D|\le a_{AB}`$ and counting incidences
first in $A,B$, then adding $C,D$, gives
```math
 a_{AC}+a_{BC}+a_{AD}+a_{BD}
 +|(C\cap D)\setminus(A\cup B)|
 \le \lambda+q+s-a_{AB}\le\lambda+q.                    \qquad (1)
```
In particular take a minimum pair $A,B$ and $C$ avoiding a unit of
its intersection. This gives a triple with all three pair excesses
and $q$ at most $`u=2\lambda`$.

We record estimates for **any** triple with the three excesses and $q$
at most $v$, where $`\lambda\le v\le10^{-6}`$. For the pair $A,B$ use
$`k=\lfloor(1+a_{AB}-q)/a_{AB}\rfloor\ge(1-v)/v`$ disjoint choices of
the set of measure $a_{AB}$ above. Pick one $D$ as above for each.
Select $D$ uniformly from the resulting list. Construct the analogous
independent choices for pairs $A,C$ and $B,C$.

Partition the union of $A,B,C$, except for the triple intersection,
into three sets
```math
 G_A=((B\cap C)\setminus A)+(A\setminus(B\cup C)),
```
and its permutations $G_B,G_C$. For $D$ from the $A,B$ list, call
$`P_D=D\setminus(A\cup B\cup C)`$ its exterior. We have the following
estimates.

* At most $3v$ of $D$ inside the union is outside $G_A+G_B$. Indeed
  $`|D\cap A\cap B|\le v`$ and (1) bounds its part in
  $`C\setminus(A\cup B)`$ by $2v$.
* The measure of $`D\cap(G_A+G_B)`$ lies between $2-2v$ and $2+2v$.
  It equals $`2+a_{AD}+a_{BD}-2s`$, so this follows from (1).
* The expected overlap of two independent exteriors from this list
  is at most $`2v+6/k\le9v`$. For different indices the four edges
  consisting of the fixed pair and the two witnesses have empty
  intersection by disjointness of their cuts. Apply (1) with the
  other witness in place of $C$. A repeated index costs at most six.

The last bound is the sum of the squares of the point inclusion
probabilities for the exterior, divided by $t$. By Cauchy–Schwarz,
exteriors from two different lists also have expected overlap at
most $9v$, and the expected overlap of an exterior with any fixed
set of measure $m$ is at most $`3\sqrt{mv}`$.

If $D,E$ come independently from the $A,B$ and $A,C$ lists, their
intersection inside the union but outside $G_A$ has measure at most
$6v$ by the first estimate. Consequently
```math
 \mathbb E|D\cap E\cap G_A|\ge1-15v.                         \qquad (2)
```

## Three starting rows

Say that a set $R$ of measure two has representatives with error $e$ if,
for every test set $M$ of measure at most 15, there is an edge $F$ with
```math
 |R\setminus F|+|(F\setminus R)\cap M|\le e.                 \qquad (3)
```
Every edge meets $R$ in measure at least $1-e$, by taking that edge
as the test set and using the pair bound. Two sets with errors $e,e'$
meet in measure at least $1-e-e'$, by testing one against the other.

Use the initial triple with $v=u$. On $G_A$ let $f,g$ be the inclusion
probabilities of $D,E$ from (2), and integrate by summing and dividing
by $t$. Then $`\int fg\ge1-15u`$ and each of $`\int f,\int g`$ is at most
$1+17u$, by the second list estimate and (2) for the other active
part of the corresponding list. Put $h=f+g$. Choose a unit $X$ of
$G_A$ on the points where $h$ is largest. There is room since
$`|A\setminus(B\cup C)|\ge5-2(1+u)`$. We have
```math
 \int_X h\ge\int h^2/2-2\max(0,\int h/2-1)
 \ge2-30u-34u=2-64u.
```
Indeed the weights $h/2$ lie in $[0,1]$. Reduce them to total at most
one, losing at most two times the weight removed in the weighted sum
of $h$. That sum is then bounded by the sum over a top unit.
We also used $`h^2\ge4fg`$. Thus $`\int_{G_A\setminus X}h\le98u`$.
Construct $Y,Z$ on $G_B,G_C$ in the same way.

For $R=X+Y$ the expected amount of $D$ in $G_A+G_B$ outside $R$ is at
most $196u$. Hence $`\mathbb E|R\setminus D|\le198u`$, and $D$ inside
the original union but outside $R$ has expected measure at most $199u$.
Adding the bound for $P_D$ against any test set shows that $X+Y$, and
likewise $X+Z,Y+Z$, have representatives with error
```math
 \epsilon=12\sqrt u\ge397u+3\sqrt{15u}.
```

## Completing every split of a starting row

Split a starting row $R$ into units $P,Q$. Choose $H$ missing $P$
and $H'$ missing $Q$. Then they contain all but $\epsilon$ of $Q,P$
respectively. Take $A$ by (3) with test set $`H\cup H'`$.
Both pair excesses involving $A$ and the triple intersection of
$A,H,H'$ are at most $\epsilon$. Equation (1) on the pair $A,H$ shows
$`a_{HH'}\le\lambda+\epsilon`$. Use the list estimates on this triple
with
```math
 v=\lambda+\epsilon\le2\cdot10^{-13}.
```
Take a unit $`L\subseteq H\cap H'`$, automatically disjoint from $R$.

For a witness $D$ on $A,H$, at most $3v$ of $Q$ belongs to $D$.
Indeed $A,H$ each miss at most $\epsilon$ of $Q$, and
$`|D\cap A\cap H|\le v`$. Since $D$ meets $R$ in at least $1-\epsilon$,
it contains all but $4v$ of $P$. Thus it contains at least $1-6v$ of
$`P\cap A\cap H'`$, leaving at most $8v$ of its overlap with $A$ in
$`A\setminus(H\cup H')`$, by (1).

By (2), $D$ has expected overlap at least $1-15v$ with $G_A$ for
this new triple. Removing the part private to $A$ and the at most $v$
of $`H\cap H'`$ outside $L$ gives
$`\mathbb E|D\cap L|\ge1-24v`$. Thus $`P+L`$ has expected missing
measure at most $28v$. Inside the new triple union the witness has
measure at most $2+5v$, of which at most $33v$ in expectation is
outside $P+L$. By (3) and the exterior estimate, $P+L$ has
representatives with error at most $`61v+3\sqrt{15v}\le12\sqrt v`$.
The same argument on $A,H'$ gives this for $Q+L$.

In particular all the starting and resulting rows have error at most
$`\eta/2`$ for $`\eta=1/80000`$. They pairwise overlap in at least
$1-\eta$, and $`\eta\ge1/t`$. The
[finite three-row lemma](FINITE-ROWS.md) applies.

## Four edges of small span

Write $K=X+Y+Z$ and $`a=\lfloor t/3\rfloor/t`$. For any hole $T$
consisting of $1-a$ in one of the units and $a$ in another,
$`K\setminus T`$ has representatives satisfying each bound in (3) separately with
$`\gamma=1004\eta`$. Indeed split the corresponding starting row at
$T$ and use the **other** part with the completing unit, which differs
from the third unit by measure at most $1003\eta$ in each direction.
For (3) the two terms might each cost this much when changing the
unit. We will only need each term separately bounded by $\gamma$,
simultaneously for the same representative. Every edge therefore
meets $`K\setminus T`$ in at least $1-\gamma$ by the test-set argument.

Take $W$ of measure $a$ in $X$. Let $Q_1=X\setminus W$ and choose
$Q_2,Q_3$ of measure $1-a$ in $Y,Z$ respectively. Let $Q_4$ be the
rest of $Y+Z$, of measure $2a$. Use the three holes $W+Q_i$ for
$i=1,2,3$, the first using a starting row. Choose actual representatives
$E_i$ for their complements, testing against $K$ and all earlier
representatives together. Their combined test set has measure at most
15. Each $E_i$ contains at least $2-\gamma$ of its prescribed row
and has at most $\gamma$ in the test set outside that row.

The common intersection $F$ of these three edges has at most $3\gamma$
outside $Q_4$. Every point there is an excess point of some edge in
its test set, including the common points outside $K$. Since
$`|F|\le2a+3\gamma\lt1`$, choose a fourth edge $B$ avoiding all of $F$
and as much of $W+Q_4$ as possible with a total ban of at most one.
Then $`|B\cap(W+Q_4)|\le3\gamma`$, since $3a\le1$.

Put $`x_i=|B\cap Q_i|`$ for $i=1,2,3$. The three holes give
$`x_i+x_j\ge1-4\gamma`$ for different indices. Since $x_j\le1-a$,
each $`x_i\ge a-4\gamma`$. For any $i$ choose a hole consisting of $Q_i$
and an $a$-set in a different $Q_j$ covering as much of $`B\cap Q_j`$
as possible. The lower bound for the overlap with its complement gives
```math
 3\gamma+\sum_{\ell\ne i}x_\ell-(a-4\gamma)\ge1-\gamma.
```
Summing gives
$`|B\cap K|\ge3(1+a)/2-12\gamma\ge2-3/(2t)-12\gamma`$.

The union of the four edges uses at most $6\gamma$ of $W$, since
each $E_i$ uses at most $\gamma$ there and $B$ uses at most $3\gamma$.
Bounding the two contributions separately gives the safe upper bound
```math
 \left|B\cup E_1\cup E_2\cup E_3\right|
 \le 3-a+6\gamma+4r/t-6+3\gamma-2+3/(2t)+12\gamma
 =4r/t-5-a+21\gamma+3/(2t).
```
But $`a\gt\lambda+21\gamma+3/(2t)`$ with the above constants.
The last bound is strictly below $`4r/t-5-\lambda=(3r-2)/t`$,
impossible for an empty intersection. This proves the theorem.
