# Bounding the number of vertices incident with extra edges

Part of the [power bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/POWER.md) for [Erdős 84](https://github.com/1337isnot1337/solved-conjectures/issues/820). We use the [square-root proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/SQUARE-ROOT.md) and its [cut lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-84-cycle-sets/CUT.md). We call these two references **Global** and **Cut**, respectively.

Take $`L=\lceil\log_2 n\rceil`$ and $`n^{0.49}\le q\le n`$. Let $`G`$ be a simple graph on $`n`$ vertices. Suppose that its cycle set contains no certificate of either kind of Global, Section 1, at this $`q`$. Explicitly, no subset of its spectrum with at least $`q`$ lengths is described by a rim and at most $`q/L^2`$ extra paths of length one or two, or by subtracting the subset sums of a multiset with at most $`\lceil 3\sqrt q\rceil`$ distinct positive entries from a length. The precise size limits are those of Global.

**Support lemma.** For every cycle of length $`h\gt n-q`$ in $`G`$, all edges other than its rim edges are supported on at most $`O(q^{5/3}L^{12})`$ vertices.

The cardinality being bounded is the number of *vertices* used by the extra edges. The number of extra edges itself can be quadratic in $`q`$.

## 1. Two ways of controlling a cut

Use the link families of Global, Section 2. On the rim numbered $`1,\ldots,h`$ a link $`(a,b)`$ with $`a\lt b`$ has length $`s\lt b-a`$, constant in its family. For $`s=1`$ it is a chord, for $`s=2`$ a path $`a w_a b`$ through an outside vertex determined injectively by $`a`$. For a single cut all the links in question have $`a\le j\lt b`$ for some fixed $`j`$. They lie in a rim interval $`I`$ containing their endpoints. Put

```math
 x=a+b,\qquad y=b-a.
```

Assume throughout Sections 1–3 that one of the two original endpoints is injective on the family, either all left endpoints or all right endpoints. We need two bounds for a family of $`m`$ such links at a single cut.

* **Certificate bound.** Under the hypothesis of the support lemma, $`m=O(q^{5/3}L^4)`$.
* **Path bound.** Let $`P`$ be the number of distinct savings made by simple paths between the ends of $`I`$ along this interval and at most four of the links. The saving is the length of the interval in edges minus the path length. Include zero and allow negative savings. Then $`m=O(P^{5/3} L^4)`$. This bound needs no prohibition of certificates.

In the path bound a path is allowed to use the specified outside vertices on links of length two. Its rim vertices must all be in $`I`$. In a node of the interval decomposition these savings combine additively across disjoint nodes.

Use $`Q=q`$ in the certificate setting and $`Q=P`$ in the path setting. We first show the following common estimate for any subfamily with $`R`$ distinct values of $`x`$ and $`S`$ distinct values of $`y`$, both $`O(Q)`$:

```math
 \#\{\text{links in the subfamily}\}\ll\sqrt{RSQ}\,L^3. \tag{1}
```

All implicit constants here may depend on an absolute constant in the bounds on $`R,S`$. For this estimate we may suppose $`x-y`$ injective. If the original right endpoint is injective, reflect the rim order so that $`x`$ becomes $`2(h+1)-x`$ and $`y`$ stays unchanged. All configurations used to prove (1) have pairwise distinct endpoints on both sides. In particular a reflection never causes the repeated use of an outside vertex. A path obtained in the reflected interval can be traversed in reverse in the original one.

Two useful configurations from Cut, Section 3, give lengths of cycles containing the complementary rim arc outside $`I`$. Erasing that arc gives the paths needed in the path setting.

1. Take two points $`(x,y_0),(x',y_0)`$ with $`x\lt x'`$, and another $`(u,y)`$ with $`x\le u\le x'`$ and $`y_0-y\gt x'-x`$. The first two links cross and the third is strictly inside both. Use the first link, go back to the start of the second using the inner link as a shortcut, and take the second link. The cycle length is

```math
 h-y-(x'-x)+3s. \tag{2}
```

The same formula holds whenever the third link is strictly inside both crossing links. The displayed inequalities are sufficient. The proof uses only this strict containment, including when $`u`$ is outside $`[x,x']`$.

2. Take two points $`(x,y_0),(x,y)`$ with $`y_0\gt y`$, and two more with $`x`$ coordinates $`x',u`$, in order $`x\lt x'\lt u`$. Suppose the latter two have their left and right endpoints both strictly beyond the corresponding endpoints of the nested pair, and their own left and right endpoints increase strictly with their $`x`$ coordinates. By the four-link tour in Cut the cycle length is

```math
 h-(y_0-y)-(u-x')+4s. \tag{3}
```

Indeed the endpoints in order are $`a_1,a_2,a_3,a_4,b_2,b_1,b_3,b_4`$ and the tour, by position in this order, is $`1,6,7,3,2,5,4,8,1`$ using the last arc around the rim. The skipped arcs have exactly the total length subtracted in (3).

We repeatedly use the following observation. Suppose a collection of distinct lengths is obtained by choosing one of $`O(Q)`$ first objects and one of $`O(Q)`$ second objects, where each object specifies at most two links. There may also be one fixed link. Only some pairs need work. If each length arises from (2) or (3), the collection has size

```math
 O(Q L^4). \tag{4}
```

In the path setting it has size at most $`P`$. In the certificate setting fix one representation per length. Sample uniformly without replacement up to $`\lfloor q/(10 L^2)\rfloor`$ objects on each side, independently, taking the whole side if smaller. The chosen links including the fixed link number at most $`q/L^2`$. Each representation survives with probability $`\gg L^{-4}`$, yet fewer than $`q`$ lengths can survive. This proves (4).

## 2. Three incidences at a time

Write $`m'`$ for the size of the subfamily in (1). In the $`(x,y)`$ array, a row has constant $`y`$ and a column has constant $`x`$. Set

```math
 t=\lfloor m'/(1000 L S)\rfloor,\qquad
 v=\lfloor m'/(32R)\rfloor.
```

Assume $`m'\gt0`$. If either integer is zero, (1) follows from $`R,S=O(Q)`$. Otherwise keep for consideration all points $`(x,y_0)`$ with at least $`t`$ successors to the right in their row and at least $`2v`$ predecessors below in their column, using increasing numerical coordinates. At most $`tS+2vR`$ points are lost. The neighbor ranks in what follows always refer to the original subfamily unless specified.

For each such point let $`A`$ be the gap to its $`t`$-th successor in the row, and $`B`$ the gap to its $`v`$-th predecessor in the column. If $`A=B`$, the two neighbors $`(x+A,y_0)`$ and $`(x,y_0-B)`$ have equal differences of coordinates, contrary to injectivity.

### 2.1. Many points with $`A\lt B`$

Suppose at least $`m'/4`$ points satisfy this. Choose any of the first $`t`$ row successors $`(x',y_0)`$, and any column predecessor $`(x,y)`$ of rank $`v`$ through $`2v-1`$. They give (2). We obtain $`\gg m'tv`$ choices of the four coordinates. For fixed $`x',x,y`$ there are at most $`2v`$ possible $`y_0`$ by rank in column $`x`$. Thus there are $`\gg m't`$ triples $`(x',x,y)`$.

Fix $`x'`$. The length in (2) distinguishes the target points $`(x,y)`$ because $`x-y`$ is injective. For each $`x`$, use the largest $`y_0`$ with both $`(x,y_0)`$ and $`(x',y_0)`$ present. This pair of links works for every target using that $`x`$, since increasing $`y_0`$ preserves the gap inequality. For each $`y`$ use the point $`(u,y)`$ with largest $`u\le x'`$ in the row. It satisfies $`x\le u\le x'`$ for every corresponding target, so this one link also works uniformly. Thus (4) applies with objects indexed by $`x`$ and by $`y`$. Summing over the $`R`$ possible $`x'`$ gives

```math
 m't\ll R Q L^4 .
```

Substitution of $`t\gg m'/(L S)`$ proves (1) in this case.

### 2.2. Many points with $`A\gt B`$

Otherwise there are at least $`m'/2`$ points with $`A\gt B`$. Select a class with $`D\le B\lt 2D`$ for a common dyadic $`D`$, containing at least $`m'/(4L)`$ points. There are at most $`2L`$ scales since the coordinates are between 1 and $`2n`$.

Consider points of this class with at least $`8t`$ successors of the same class in their row. At most $`8tS`$ class points are lost, leaving $`\gg m'/L`$. In each row the gap from a class point to its $`t`$-th class successor, when present, is greater than $`D`$ by the definition of $`A`$. For each retained point $`(x,y_0)`$ choose

* any one of its first $`v`$ column predecessors $`(x,y)`$ in the original subfamily, and
* a point $`(x',y_0)`$ between its $`3t`$-th and $`(4t-1)`$-st class successors, inclusive.

Then $`0\lt y_0-y\lt 2D`$ and $`x'-x\gt 3D`$. The $`8t`$-th class successor has first coordinate greater than $`x'+3D`$. For fixed $`x',y_0,y`$ there are at most $`4t`$ possible initial $`x`$ by the class ranks. Thus we get $`\gg m'v/L`$ triples $`(y,x',y_0)`$.

Fix $`y`$. Among all points with second coordinate in $`[y,y+2D]`$ choose a point with largest first coordinate $`u`$ and use this fixed link. For each target $`(x',y_0)`$ we have $`u\gt x'+3D`$ by the $`8t`$-th successor just noted. Choose the following objects.

* For each $`y_0`$, take the two points in rows $`y_0,y`$ with the smallest common first coordinate, which is at most the original $`x`$.
* For each $`x'`$, take any point in column $`x'`$ with second coordinate in $`[y,y+2D]`$.

The gaps in the first coordinates of these three groups exceed $`3D`$ and the second coordinates all lie in an interval of length $`2D`$. This ensures the strict orders in (3), since $`a=(x-y)/2`$ and $`b=(x+y)/2`$. Formula (3) gives a fixed constant plus $`x'-y_0`$, distinct for all the targets associated with this $`y`$. Applying (4) and summing over the $`S`$ choices of $`y`$ gives

```math
 m'v/L\ll S Q L^4.
```

Since $`v\gg m'/R`$, this proves (1).

## 3. Grouping rows by the spread of their middle entries

We will show that $`m=O(Q^{5/3}L^4)`$ in both settings, using (1). Assume $`Q`$ is sufficiently large. For bounded $`P`$ in the path setting, a single link gives saving $`y-s`$, and two different links of the same $`y`$ give saving $`|x-x'|-2s`$ by crossing. Thus there are at most $`P`$ rows of constant $`y`$ and at most $`2P+1`$ links in each, which suffices.

### 3.1. Two facts about rows

Assign links to $`O(Q)`$ rows. In a row one coordinate $`z`$ is constant and the other coordinate $`u`$ varies. The possible orientations are $`(z,u)=(y,x)`$ and $`(x,y)`$. Use only the first in the path setting. We handle each orientation separately, with only one row per value of $`z`$.

For any base $`A`$ of at least $`b=\lceil Q^{2/3}\rceil`$ entries from a single row, the following set of values has size $`O(Q)`$:

```math
 U(A)=\{u:\text{some link }(z,u)\text{ has }
 |u-u'|>|z-z'|\text{ for at least }|A|/10\text{ links }(z',u')\in A\}. \tag{5}
```

Here $`(z,u)`$ denotes the row and varying coordinates in the chosen orientation.

In the certificate setting the row assignment is given by the maximal matching argument of Cut, Section 2. For (5) apply the same section's array argument. If necessary take one representative per $`u`$ for a large constant times $`q`$ values in $`U(A)`$, and use $`A`$ against these representatives, labelling the pairs with strict inequality by the cycle length $`|u-u'|+2s`$. These labels use distinct endpoints on both sides and have multiplicity at most two in any row or column of the array. The array has density at least $`1/10`$. Taking $`\lceil\sqrt q\rceil\le b`$ base entries and $`O(\sqrt q)`$ representatives as in Cut would yield at least $`q`$ lengths, a prohibited certificate. This argument works at our smaller threshold $`b`$.

In the path setting the row count follows from the savings $`y-s`$. Whenever $`|x-x'|>|y-y'|`$ the links cross and give saving $`|x-x'|-2s`$. Thus for each fixed base link at most $`2P`$ different $`x`$ qualify. Count incidences with $`A`$ using one witness per $`x\in U(A)`$ to obtain $`|U(A)|\le20P`$.

### 3.2. Choosing groups

Discard rows with fewer than $`16b`$ entries. This costs $`O(Q^{5/3})`$ links. In a remaining row with $`p`$ entries, let its middle consist of the entries left after dropping the first and last $`\lfloor p/4\rfloor`$ in order of $`u`$. Divide the remaining rows into $`O(L)`$ classes by the diameter of their middles in $`u`$, writing $`[T,2T)`$ for one dyadic class.

Within such a class, choose the row of greatest $`z`$ as a pivot. Let $`A`$ be that whole row and $`A'`$ its middle. Use the list

```math
 U(A)\cup U(A').
```

Form one group consisting of the pivot and every remaining row of the class with at least half its middle entries on the list. Remove these rows and repeat. At every stage the pivot is covered. In fact if a row differs in $`z`$ from the pivot by at most $`T/4`$, **every** one of its entries is on $`U(A)`$. From any $`u`$, one of the two endpoints of the pivot middle is at distance at least $`T/2`$. The discarded quarter beyond that endpoint supplies the strict inequalities in (5).

Consequently different pivots of this class are at distances greater than $`T/4`$ in $`z`$. Also for any earlier pivot and any later one, more than half the later middle lies outside $`U(A')`$ for that earlier pivot. Each such later entry satisfies

```math
 |u-u'|\le |z-z'|
```

for at least nine tenths of the earlier middle. It therefore satisfies strict inequality for every entry of the earlier middle after trimming a quarter from each end of that middle. Indeed the qualifying earlier values lie in a closed interval, with the trimmed portion strictly between its endpoints.

### 3.3. How many pivots fit in one class?

We prove that there are only $`O(Q/b)`$ pivots in the class. Use as base the first pivot's middle after the extra trimming just described. It has at least $`b`$ entries and diameter less than $`2T`$. Keep just $`b`$ base entries, and let $`\mathcal D`$ be their $`b-1`$ distinct positive differences in $`u`$ from the first retained entry, all in $`(0,2T)`$.

If the asserted bound fails we can take $`K+1`$ later pivots with their $`z`$ coordinates separated by more than $`20T`$, where $`K=\lceil 2Q/(b-1)\rceil`$. Indeed each selection excludes at most an absolute constant of the $`T/4`$-separated pivots. In each of these rows choose one middle entry outside $`U(A')`$ for the first pivot. There are at least $`4b`$ choices per row. Choose them with pairwise distinct left endpoints and pairwise distinct right endpoints, possible since $`K=O(Q^{1/3})=o(b)`$ and each endpoint is injective within a row. All have strict dominance of the $`z`$ difference over the $`u`$ difference relative to every base entry.

*Suppose $`z=y`$.* Each selected link lies strictly inside every base link, since the first pivot has greater $`y`$. Pairs of base links cross. Formula (2) therefore gives the lengths $`h-y-d+3s`$ for every selected $`y`$ and $`d\in\mathcal D`$. These are all distinct by separation. In the path setting they give more than $`P`$ savings. In the certificate setting they give at least $`q`$ cycle lengths with $`O(b+K)=o(q/L^2)`$ links. Both are impossible.

*Suppose $`z=x`$.* This occurs only in the certificate setting. Every selected link has both endpoints strictly to the left of the corresponding endpoints of every base link. Take the selected link of greatest $`x`$ as reference $`(x_*,y_*)`$. For every other selected link put

```math
 H=\max\{|x-x_*|,|y-y_*|\}.
```

We have

```math
 x_*-x\le H\le x_*-x+4T.
```

In fact the two pivot middles used for these links contain some pair with $`y`$ difference at most $`x_*-x`$ by Section 3.2 applied to those pivots. Each middle has diameter less than $`2T`$. Thus the $`K`$ values of $`H`$ are separated by more than $`2T`$.

For every $`d\in\mathcal D`$ take the corresponding nested pair of base links and use the four-link tour of Cut, Section 3, with the reference and the selected link. It gives cycle length $`h-d-H+4s`$. This uses both possible right-endpoint orders for the selected pair as in Cut, reflecting the rim first. Distinct endpoints on each side ensure that no outside vertex is reused. Once again the translates are disjoint, giving at least $`q`$ lengths from $`O(b+K)`$ links, a contradiction.

### 3.4. Summation

Across the classes there are $`O((Q/b)L)`$ groups per orientation. In group $`i`$ let $`s_i`$ count its rows. We have $`\sum_i s_i=O(Q)`$. At least a quarter of the group's entries lie on its list of $`O(Q)`$ values. Apply (1) to just those entries with one coordinate count at most $`s_i`$ and the other at most $`O(Q)`$. Cauchy–Schwarz gives

```math
 m\ll Q^{5/3}+QL^3\sum_i\sqrt{s_i}
 \ll Q^{5/3}+QL^3\sqrt{(Q/b)L\cdot Q}
 \ll Q^{5/3}L^4
```

after summing both orientations. This finishes the two bounds of Section 1.

## 4. From one cut to all endpoints

Consider any family of links of the same kind, with no common cut required. Keep one representative per distinct left endpoint, or one per distinct right endpoint, and apply the median decomposition of Global, Section 2 to the retained family. We show there are $`O(q^{5/3} L^{12})`$ representatives.

There are $`O(L)`$ depths and fewer than $`q`$ nodes at each depth by the disjoint interval argument in Global. Fix a depth. For node $`i`$ write $`m_i`$ for its number of stored links and $`P_i`$ for the number of savings realized using the stored links and the rim interval of that node, with at most four links per path as above. Nodes at this depth have disjoint rim intervals and cannot use each other's outside vertices. We have

```math
 m_i\ll q^{5/3}L^4,\qquad m_i\ll P_i^{5/3}L^4. \tag{6}
```

In a dyadic range $`t\le P_i\lt 2t`$, for $`L^8\le t\le q`$, there are $`O(q/t)`$ nodes. This follows from pairing nodes as in Global, Section 2.2. Choose $`t`$ different savings per node. The sum array for each pair of nodes gives at least $`t/2`$ different sums with $`O(\sqrt t)`$ selected paths, since a row and a column have no repeated sums. The sign of the savings is irrelevant. With $`\lceil 4q/t\rceil`$ pairs, the sumset inequality would give at least $`q`$ distinct combined savings using $`O(\sqrt q+q/L^4)=o(q/L^2)`$ links. The disjoint replacements give simple cycles, a prohibited certificate. The same argument at $`t=q`$ shows there are $`O(1)`$ nodes with $`P_i\ge q`$.

The nodes of $`P_i\lt L^8`$ account for $`O(qL^{18})`$ links by (6). The others below $`q`$ contribute at most $`O(q t^{2/3}L^4)`$ per range, and summing over doubling $`t`$ gives $`O(q^{5/3}L^4)`$. The $`O(1)`$ nodes at or above $`q`$ contribute the same by the first bound in (6). Multiplication by $`O(L)`$ depths proves the asserted bound for the representatives, since $`q\ge n^{0.49}`$. For the doubling ranges one can start at $`L^8`$ and use the range intersecting $`q`$ only for points below $`q`$.

Finally, use this on the actual chords, once for each endpoint. For the fewer than $`q`$ vertices off the rim use a maximal matching to the rim as in Global, Section 3. The matched rim vertices account for all rim neighbors of the unmatched outside vertices. At a matched outside vertex use its anchor and cover rim neighbors at ordinary label distance at most two directly. The other incidences give two link families of length two, one in each rim orientation. The representative bound applies to each, and the anchors and their nearby positions cost only $`O(q)`$ more vertices. Together with the outside vertices this proves the support lemma.
