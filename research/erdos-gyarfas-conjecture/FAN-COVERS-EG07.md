# Packing fans from prescribed centres and separating a longest cycle

Research note for [Erdős–Gyárfás, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026, eg07. Written arguments and finite author checks only.
The results below hold without any cycle-length exclusion. They do not
resolve the conjecture.

## From disjoint paths to disjoint three-fans

Let $`G`$ be a finite simple graph of maximum degree $`\Delta`$. Let
$`W,S`$ be disjoint sets of vertices. A fan consists of three paths from
one centre $`w\in W`$ to three distinct tips in $`S`$. Their only common
vertex pairwise is $`w`$ and they meet $`S`$ only at the tips.
Suppose **each** vertex of $`W`$ is the centre of such a fan.
Let $`\nu`$ be the maximum number of vertex-disjoint fans, counting
centres and tips in the disjointness condition.

**Claim.** At most $`6\Delta\nu`$ vertices suffice to hit all paths from
$`W`$ to $`S`$, allowing deletion of endpoints. Equivalently, if there are
$`q`$ vertex-disjoint such paths then $`q\le 6\Delta\nu`$. The paths need
not be arms of one chosen packing.

The order in $`\Delta`$ is necessary here. For $`D\ge3`$ partition a cycle
on $`2D`$ vertices into pairs, put one centre next to both vertices of each
pair, and join every centre to a common new hub. Use the cycle as $`S`$
and all centres as $`W`$. The graph is 3-connected. If the hub is removed
with at most one other vertex the surviving cycle vertices form a connected
set meeting every surviving centre's neighbourhood. With the hub present
and two cycle vertices deleted, every surviving cycle vertex reaches the
hub through its own centre. With the hub present and at most one cycle
vertex deleted, the surviving cycle vertices stay connected and every
surviving centre sees them. Each centre admits a fan and every fan uses
the hub. Thus $`\nu=1`$ but $`D=\Delta`$ disjoint one-edge paths exist.
This example concerns general terminal sets. The cycle need not be longest.

### Rank and closure

For any vertex set $`Y`$ write $`\partial Y`$ for the vertices of $`Y`$
which are terminals in $`S`$ or have neighbours outside $`Y`$. Set

```math
f(Y)=\lvert\partial Y\rvert,\qquad
r(X)=\min_{Y\supseteq X} f(Y).
```

The latter counts disjoint paths from $`X`$ to $`S`$, allowing one-vertex
paths. Indeed each boundary hits all such paths. For a separator $`Z`$
take as $`Y`$ the union of $`Z`$ and the components of $`G-Z`$ missing $`S`$.
This contains $`X`$ and has boundary contained in $`Z`$. Apply vertex
Menger with endpoints allowed (or first remove $`X\cap S`$, charging
one per common vertex).

The function $`f`$ is submodular. Subtract from $`\lvert Y\rvert`$ one
for each $`v\notin S`$ with $`N[v]\subseteq Y`$. Each subtracted
indicator is supermodular. Taking unions and intersections of minimizers
now gives submodularity of $`r`$. The rank is monotone and adjoining a
vertex increases it by zero or one. For a fixed $`X`$ the union of all
minimizers is the largest minimizer. Denote it by $`\mathrm{cl}(X)`$.
It consists precisely of the vertices whose addition does not raise the
rank. Closure is monotone by submodularity and idempotent by maximality.
In particular if $`P\subseteq Y`$ and $`r(P)=r(Y)`$ then
$`Y\subseteq\mathrm{cl}(P)`$.

For each $`w\in W`$ we have $`r(N(w))\ge3`$ by removing the centre from
an individual fan. Also $`w\in\mathrm{cl}(N(w))`$ since adding a
nonterminal whose neighbours are already inside cannot increase the
boundary.

### Greedy packing

Start with $`A=\varnothing`$. Whenever possible choose a centre
$`w\notin\mathrm{cl}(A)`$ such that

```math
r(A\cup N(w))\ge r(A)+3.
```

Adjoin $`w`$ itself and then two of its neighbours, each time raising
the rank by one. The first addition works by the closure condition.
The other two exist by the displayed inequality and diminishing
marginal ranks. Stop when no such choice remains.

Write $`a=r(A)=\lvert A\rvert=3t`$. Disjoint paths from all of $`A`$ to
$`S`$ give $`t`$ disjoint fans. For each triple keep the path from its
centre and prepend that centre to the two paths starting at the chosen
neighbours. All chosen centres were already starts in the linkage.
Trim at the first terminals. Thus $`t\le\nu`$.

### Covering the remaining centres

Put $`R=\mathrm{cl}(A)`$ and $`Z=\partial R`$, so $`\lvert Z\rvert=a`$.
Every vertex of $`R`$ has a neighbour inside it. This holds for $`A`$ by
construction. Discard isolated nonterminals of $`G`$ in advance. This
changes none of the path or fan assertions. An isolated vertex of $`G[R]`$
outside $`A`$ could be removed, lowering the boundary.

For $`v\notin R`$ the sets

```math
L_v=\mathrm{cl}(A\cup\{v\})\setminus R
```

partition the vertices outside $`R`$ into classes. In fact if $`u\in L_v`$
then adjoining either vertex or both gives rank $`a+1`$, hence the
closures agree. Consider just those classes $`L`$ with an edge into $`R`$.
For each, choose a representative adjacent to $`R`$. Put

```math
T=R\cup L,\qquad I_L=Z\setminus\partial T,\qquad
Z_L=\partial T\setminus R.
```

The rank and boundary size of $`T`$ are both $`a+1`$, so
$`\lvert Z_L\rvert=1+\lvert I_L\rvert`$. Every vertex of $`T`$ has a
neighbour inside, by the choice of representative and the same
isolated-vertex argument as for $`R`$. Each $`z\in I_L`$ is a
nonterminal with at least one neighbour outside $`R`$, all such neighbours
in $`L`$. Hence the sets $`I_L`$ are disjoint. Write
$`H=\sum_L\lvert I_L\rvert\le a`$.

Build $`B`$ starting from $`A`$ and putting in all these representatives.

* For $`I_L=\varnothing`$ let $`x`$ be the unique vertex of $`Z_L`$.
  Include **one arbitrary** neighbour of $`x`$ outside $`T`$ if one exists.
* For $`I_L\ne\varnothing`$ include **all** neighbours of $`Z_L`$
  outside $`T`$.

There are at most $`(\Delta-1)(a-H)`$ classes of the first kind. An
edge into each must come from one of the $`a-H`$ remaining members of
$`Z`$ and each has at least one neighbour inside $`R`$. Each class of the
second kind costs, including its representative, at most
$`1+(\Delta-1)(1+\lvert I_L\rvert)\le (2\Delta-1)\lvert I_L\rvert`$.
Consequently

```math
r(B)\le a+2(\Delta-1)(a-H)+(2\Delta-1)H\le 2\Delta a.
```

Suppose $`w\in W`$ is outside $`\mathrm{cl}(B)`$. It is neither in $`R`$
nor in a class adjacent to $`R`$, so $`N(w)`$ misses $`R`$. The closed set

```math
Y=\mathrm{cl}(A\cup N(w))
```

contains $`w`$ and has rank at most $`a+2`$ by the stopping rule.
There is an edge between $`R`$ and $`Y\setminus R`$. Otherwise boundaries
add, giving $`f(Y)\ge a+r(N(w))\ge a+3`$. By closure, $`Y`$ contains an
entire adjacent class $`L`$. It strictly contains $`T=R\cup L`$ since
$`w\notin T`$, so has rank exactly $`a+2`$. It cannot contain another
adjacent class, since two different representatives together with $`A`$
would span $`Y`$.

Write $`U=Y\setminus T`$. There are no edges from $`U`$ to $`R`$.
Some edge goes from $`U`$ to $`T`$, necessarily landing in $`Z_L`$.
Indeed otherwise $`N(w)\subseteq U`$ and boundaries add as before.
If $`I_L\ne\varnothing`$ the construction put the endpoint in $`U`$
into $`B`$. This vertex together with the representative and $`A`$ spans
$`Y`$, a contradiction.

Finally let $`I_L=\varnothing`$. All of $`Z`$ stays on the boundary of
$`Y`$ since there are no edges from $`R`$ to $`U`$. Only two vertices of
$`\partial Y`$ are outside $`R`$. The three arms from $`w`$ first encounter
the boundary at distinct vertices, since $`w`$ is a nonterminal with
all its neighbours in $`Y`$. One arm therefore encounters the boundary
first in $`R`$. Before that it must enter $`T`$ from $`U`$ at the unique
$`x\in Z_L`$. In particular $`x`$ is interior to $`Y`$ and **every**
neighbour of $`x`$ outside $`T`$ belongs to $`U`$. At least one exists.
The arbitrary neighbour added to $`B`$ again spans $`Y`$ together with
the representative and $`A`$. This last contradiction proves
$`W\subseteq\mathrm{cl}(B)`$, giving $`r(W)\le2\Delta a\le6\Delta\nu`$.

## Ordered traces

Let $`C`$ be a longest cycle in $`G`$, or a longest path between specified
distinct terminals with at least three vertices. For a path use a formal
closing edge, always retained in the exchanges. Orient $`C`$ and let
$`h\ge1`$ be an integer. A trace is an interval of at most $`h`$ vertices
on the original cycle or path. Consider a family of vertex-disjoint fans
to $`S=V(C)`$ with centres at graph distance at least $`h`$ from $`C`$,
all tips in a collection of $`b`$ pairwise disjoint traces. We do not
require the traces to cover $`C`$.

A chord here means the path through a fan centre between two of its
tips. Use at most one chord from each fan. Each costs at least $`2h`$
edges. When an even number of selected endpoints lie on each trace,
delete the intervals between the first and second, third and fourth,
and so on there. This removes at most $`h-1`$ edges per selected chord
on average. If the chords and retained pieces form one cycle and a
chord was used, this contradicts longestness. For paths remove the formal
closing edge to get the contradiction.

### One distinct pair for each fan

Each fan uses three different traces, by the single-chord exchange.
Among the fans using traces $`a,b`$ their tips run in **opposite** orders
on those two traces. Indeed the same order gives alternating endpoints,
so that the two chords and two retained pieces form one cycle. These
are the one- and two-fan exchanges in
[eg17's note](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md).
In particular no two fans use the same triple of traces, by comparing
their orders at three places.

For a fan $`P`$ on traces $`a,b,c`$ in cyclic order, call $`ab`$ eligible
if $`P`$ comes first at $`a`$ among fans using $`a,b`$, and define $`bc,ca`$
cyclically. At least one of $`ca,bc`$ is eligible. Otherwise choose
a fan $`Q`$ on $`c,a`$ earlier than $`P`$ at $`c`$, hence later at $`a`$,
and a fan $`R`$ on $`b,c`$ earlier than $`P`$ at $`b`$. They are distinct
since no triple repeats. Use the chords $`ab,ca,bc`$ of $`P,Q,R`$
respectively. Their endpoint labels read

```math
P Q,\quad R P,\quad Q R\ \text{or}\ R Q.
```

In either case the retained pieces join each pair of distinct labels
once, giving one cycle after inserting the chords. This proves the
assertion. Rotating the argument shows that **at least two** of the
three pairs are eligible for every fan. Each unordered pair is eligible
for at most two fans, one for each direction. Double-count on any
subfamily and apply Hall's theorem. We can assign a different unordered
pair to every fan.

Thus the fans can be drawn as a simple graph on the ordered traces,
each incident edge with a specified endpoint position on its trace.
Every nonempty even subgraph whose above replacements give one cycle
is forbidden. The reduction uses no global ordering of the fans.

### A direct bound with a small table

The graph on the traces has $`O(b^{5/3})`$ edges. Here is a self-contained
proof to allow comparison with stronger bounds via multiple exchanges.
It is enough to forbid three earlier traces joined to every one of a
fixed large number of later traces, or vice versa.

Call the three earlier traces rows and the later ones columns. Pass
to columns with the same permutation of the three contacts. In each
row pass successively to a subsequence of columns whose contacts are
monotone in their column order. By the Erdős–Szekeres monotone
subsequence lemma, $`6\cdot3^8+1`$ columns suffice to retain four.
Indeed a sequence with no monotone subsequence of length $`s+1`$ has
at most $`s^2`$ terms by the distinct pairs of lengths of increasing
and decreasing subsequences ending at a term.

Number the rows $`0,1,2`$ and the four columns $`3,4,5,6`$. Write a
zero for a row with increasing contacts and a one for decreasing.
Write the three column ranks in row order using $`0,1,2`$, with zero
the first contact in the column. For any two rows with the earlier
row first in the column, a rectangle on two columns avoids a connected
exchange only if both rows increase. With the later row first, it
avoids one only if at least one decreases. To check this, in both
rows list the two columns in their local order and in both columns
list the two rows in their local order. Join the second contact in
each list to the first in the next list cyclically. Contract the
four chords. Of the four row-bit patterns, those giving a four-cycle
are 01, 10, 11 in the first case and just 00 in the second.

The resulting condition says the earlier row precedes the later one
in the column exactly when both rows increase. This leaves seven
cases. The last column below gives a cyclic list of traces to use,
one selected chord between each successive pair including the last
and first. In the last row the trace numbered one is visited twice.

| Row bits | Column ranks | Exchange |
| --- | --- | --- |
| 000 | 012 | 041325 |
| 001 | 120 | 031524 |
| 011 | 210 | 031524 |
| 100 | 201 | 031524 |
| 110 | 210 | 031524 |
| 111 | 210 | 031524 |
| 101 | 210 | 03152614 |

Each entry gives one cycle. This can be checked directly by writing
the selected chord names in contact order, joining the second name
to the third, the fourth to the fifth and so on, finally joining
the last to the first. These joins form a cycle through all names.
The last entry uses the two columns $`3,4`$ for the row pair $`0,1`$
and $`5,6`$ for $`1,2`$. This proves the forbidden complete bipartite
pattern by hand. A cyclic shift puts either side first.

Bisect the ordered traces. For an interval of $`m`$ traces let $`d_j`$
be the number of neighbours of right trace $`j`$ on the left. Counting
triples of common neighbours gives

```math
\sum_j\binom{d_j}{3}\le 6\cdot 3^8\binom{m}{3}.
```

Thus $`\sum_j d_j=O(m^{5/3})`$ by the power mean inequality applied
to $`\max(d_j-2,0)`$. Recurse within the two halves. The bounds sum
as a geometric series (pad to the next power of two if necessary).

### Consequences for separators

Assume $`G`$ is 3-connected and put $`c=\lvert V(C)\rvert`$. Each vertex
at distance at least $`h`$ from $`C`$ is the centre of a fan by Menger.
Delete any vertex set $`D`$ and group the components of $`G-D`$ into
parts. Suppose in part $`i`$ the surviving vertices of $`C`$ can be
partitioned into $`b_i`$ traces. Among disjoint fans at most
$`\lvert D\rvert`$ meet $`D`$, and every other fan lies in a single part.
The preceding two results show that a vertex set of size

```math
O\left(\Delta\left(\lvert D\rvert+\sum_i b_i^{5/3}\right)\right)
```

meets every path from $`C`$ to a vertex at distance at least $`h`$.
Distances and the longestness condition are in the **original** graph.

Taking $`D=\varnothing`$ gives $`O(\Delta(c/h)^{5/3})`$ by chopping
$`C`$ into consecutive traces. If any far vertex exists then $`c\ge2h`$
by one detour. With treewidth $`w`$, use the decomposition cuts in
[eg17's proof](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md#cutting-the-decomposition).
For $`h\ge4(w+1)`$ they have $`O(c/h)`$ parts, $`O(w+1)`$ traces in
each, and $`\lvert D\rvert=O((w+1)c/h)`$. For smaller $`h`$ take $`C`$
itself. The resulting bound is $`O(\Delta(w+1)^{5/3}c/h)`$.

### Combining with eg20

We can improve both exponents from $`5/3`$ to $`3/2`$ using the
[simultaneous exchanges and common-neighbour argument of eg20](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md#two-simultaneous-exchanges).
Their Lemmas 2 and 3 apply after the Hall assignment above. In detail,
when we split the traces into consecutive halves, the assigned edges
between the two halves form a simple bipartite graph. Each row and
column has its own linear order of endpoints, and each edge has its
own fan. In any even selection the even-to-next-odd test in that note
is exactly our test because each trace contributes an even number
of endpoints. Gaps between traces are never deleted. Thus the
two-switch table there forbids the five disjoint row pairs recurring
in sufficiently many disjoint intervals, just as in Lemma 2. Applying
Lemma 3 to all neighbour pairs gives $`O(m^{3/2})`$ edges across a split
of $`m`$ traces. The same geometric sum applies. This use of eg20
requires only the local orders, independently of the determinant
argument for synchronized lists.

In particular for a 3-connected graph we have proved, using that
count and the fan packing argument, a separator to distance $`h`$ of size

```math
O\left(\Delta\min\left\{(c/h)^{3/2},\ (w+1)^{3/2}c/h\right\}\right).
```

The counting argument uses neither a degree bound nor 3-connectivity.
The separator conclusion uses only that every far vertex individually
admits a fan, which follows from 3-connectivity. For example in the
nearest-site partition of eg17 these bounds also count the sites
whose cells have radius at least $`h`$. Choose one witness path inside
each such cell. They are disjoint.

### What remains

To obtain $`O(\Delta c/h)`$ by this route one sufficient step would
be a linear count of disjoint fans on $`b`$ traces when $`b=\lceil c/h\rceil`$.
Another sufficient step for longest cycles would be the following
weaker coverage property, allowing arbitrary loss of the gaps. Given
the cycle on the ordered tips of $`t`$ fans, with one extra vertex
joined to each triple, find a simple cycle through at least $`\eta t`$
extra vertices for some absolute $`\eta\gt0`$. Each lifted visit uses
at least $`2h`$ edges, so longestness would imply
$`2h\eta t\le c`$. The fan bound would then give the desired separator.
This second implication does not require keeping the edges between
traces. The coverage premise is not proved here.

Even a linear separator estimate counts paths. It does not choose
two simultaneous passages with many independent length changes
at affordable physical cost. The distinction matters for the
[separator examples](SEPARATOR-PASSAGES-EG07.md).

## Checks

[The Python checker](check_fan_covers_eg07.py) enumerates small
path systems independently of the rank formula and tests every
nonempty admissible centre set in each example. It also enumerates
even edge selections directly, including visits to a trace four
times. In fact five common columns suffice in the ordered
three-row obstruction. The proof of the exponent above does not
depend on this smaller finite cutoff. See
[receipts and sources](TWO-VERTEX-SOURCES.md#fan-packing-and-ordered-exchanges).
