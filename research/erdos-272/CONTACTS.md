# How many nonprogressions can contain two given points?

Call a finite set of integers *crooked* if it is not an arithmetic progression (AP). Suppose $`\mathcal C`$ is a family of distinct crooked sets, all containing $`p,x`$ with $`p\ne x`$, such that each pairwise intersection is an AP. Write $`U`$ for the union, $`g=\lvert x-p\rvert`$ and let $`n`$ bound the span of the ground. Below, charges refer to counts of distinct points. The [common AP core lemma](CORE.md) gives $`\lvert\mathcal C\rvert\le\lvert U\rvert-2`$ for a nonempty family. We need three refinements for [the two-point problem](SMALL.md).

## 1. Dependence on the minimum size

**Lemma.** Suppose $`\mathcal C\ne\varnothing`$, $`n\le50`$ and every member has size at least $`a+1`$. Then

```math
\lvert\mathcal C\rvert\le \lvert U\rvert-a+\epsilon(n,g).
```

The allowance $`\epsilon`$ is zero except for the following entries. It can always be taken to be zero if $`3a>n`$.

| $`g`$ | Span bound $`n`$ | Allowance |
| --- | --- | --- |
| 6 | 18 to 50 | 1 |
| 12 | 24 to 35 | 1 |
| 12 | 36 to 50 | 2 |
| 24 | 48 to 50 | 1 |

For example the first allowance is necessary. Take $`p=0,x=6`$ and the following five sets on seven points. Adjoin either $`-6`$ or $`12`$ to either $`\{0,3,6\}`$ or $`\{0,2,4,6\}`$ to give four of them. Take $`\{0,2,3,4,6\}`$ for the fifth. These have minimum size four. Sets with the same starting triple or quadruple intersect in that AP. Sets with different starting grids intersect in $`\{0,6\}`$ with possibly one of the outside points, and the fifth set gives the original grids as intersections.

### Proof

Delete members with a private point while possible, each time removing at least one point from the union. If all are deleted, the last one removes at least $`a+1`$ points, proving the claim. Otherwise work with the remaining family and its union. Translate or reflect to put $`p=0,x=g`$.

Use the [layers of the common core proof](CORE.md#proof) for $`k=1`$. Recall that the label $`b`$ of a row (member) is a divisor of $`g`$ greater than one, all points of the row are multiples of $`g/b`$, and rows of labels $`b,c`$ intersect in an AP of step $`g/\gcd(b,c)`$. A layer of index $`d>1`$ consists of the $`\varphi(d)`$ points of $`[0,g]`$ with reduced denominator $`d`$ after division by $`g`$.

Let $`S`$ be the set of distinct labels. A label of an incomplete row, one missing part of its grid on $`[0,g]`$, is not a prime power and occurs once. It divides no other label. A complete row of label $`b`$ has a point $`z`$ beyond a gap of the $`g/b`$ grid. This point is shared with another row, whose label $`c`$ cannot be divisible by $`b`$ since that would fill the gap. In particular no label divides all the others. There must be two incomparable minimal labels. At least one of their grid steps is at least three, proving $`3a\le n`$ in the remaining family.

Let $`I\subseteq S`$ be the set of incomplete labels. The following layer indices $`d>1`$ are certainly occupied.

* All divisors of complete labels.
* All prime powers dividing incomplete labels.
* All divisors of $`\gcd(b,c)`$ for distinct $`b,c\in S`$.

Write $`D`$ for this union. A layer must be shared by two rows. Thus a layer in $`D`$ which divides no complete label must divide at least two incomplete labels.

### Exterior points

For each complete row fix one gap witness $`z`$ as above. Of the other rows containing it, choose one maximizing $`u=\gcd(b,c)`$. Then $`u\lt b`$ and the full grid of step $`g/u`$ extends from the core to $`z`$. We call the two possibilities left and right according to the position of $`z`$.

For fixed $`u`$ and side, the ratios $`b/u`$ of the rows charged there are pairwise coprime. Indeed, take two such rows. The nearer witness belongs to the other row by grid extension, also in case of equality. A common prime factor would give a larger gcd for the nearer row, contrary to the choice. The number of sides available at $`u`$ is at most

```math
s_u=\min(2,\lfloor(n-g)/(g/u)\rfloor).
```

Fix a distinguished row of label $`e`$. We bound the number of **other** rows minus the number of union points absent from this row.

* Further rows of label $`e`$ are complete. Their gap witnesses are distinct and absent from the distinguished row since the intersection would otherwise fill the gap. They use points divisible by $`g/e`$ outside $`[0,g]`$.
* The occupied layers $`d\in D`$ with $`d\nmid e`$ give $`\sum_{d\in D,\,d\nmid e}\varphi(d)`$ absent points inside $`[0,g]`$.
* For every used $`(u,\text{side})`$ with $`u\nmid e`$, count the first exterior point at distance $`g/u`$ from the core on that side. These points are distinct and are not divisible by $`g/e`$. Thus they are absent from the distinguished row and have not yet been used.

For fixed $`u`$ let $`M_u(e)`$ be the maximum number of pairwise coprime elements one can select from

```math
\{b/u : b\in S\setminus(I\cup\{e\}),\ u\lt b,
                     \gcd(b,c)=u\text{ for some }c\in S\}.
```

It follows that the excess is bounded by

```math
\lvert I\setminus\{e\}\rvert
-\sum_{\substack{d\in D\\ d\nmid e}}\varphi(d)
+\sum_{\substack{u\mid g\\ u\lt g}}s_u\max(0,M_u(e)-\mathbf1_{u\nmid e}).
```

The positive part allows unused sides. Minimize this expression over all $`e\in S`$. The distinguished row has at least $`a+1`$ points, so an upper bound of $`\epsilon`$ on this minimum proves the lemma.

The short check [layers.py](layers.py) enumerates the subsets $`S`$ of the nontrivial divisors and the possible subsets $`I`$ of their divisibility-maximal non-prime-powers. It applies exactly the necessary conditions above, including existence of a possible $`u`$ with $`s_u>0`$ for each complete label. The coprime maximum is determined recursively by taking or skipping the first candidate. For a fixed $`g`$ the set of retained choices and each upper bound are nondecreasing in $`n`$, so the five right endpoints $`17,23,35,47,50`$ suffice. The only positive upper bounds found are those in the table.

## 2. A set that every row must meet

Let $`T`$ be disjoint from $`\{p,x\}`$ and suppose every row meets $`T`$. Consider the AP hulls of $`\{p,x,y\}`$ for $`y\in T`$ that are contained in the available ground. A hull uses the two extreme points and the gcd of their differences with the remaining point as step. Let $`H`$ be the intersection of these hulls. If there is at least one such hull, $`H`$ is an AP containing $`p,x`$.

**Lemma.** For a ground of cardinality $`m`$,

```math
\lvert\mathcal C\rvert\le\max(\lvert T\rvert,m-\lvert H\rvert).
```

If there are no such hulls, use just $`\lvert T\rvert`$.

Delete any row having a private point in $`T`$. If all are deleted the chosen points give the first bound. Otherwise every remaining row shares some $`y\in T`$ with another remaining row, so contains the corresponding hull. All remaining rows therefore contain $`H`$. Apply the common AP core lemma to them. Each deletion has removed at least one union point, proving the second bound including all deleted rows.

One can enlarge the list of hulls by taking a larger available ground when forming $`H`$. This can only weaken the bound. In the application we omit the other root from the ground when forming the hulls, then keep this list even when excluding further points.

## 3. Ordinary intervals through both points

Suppose in addition we have ordinary integer intervals through $`p,x`$, with each row having AP intersection with each interval. For $`g\le50`$ put $`w(g)=1`$ if $`g=1`$ or a prime power, $`w(g)=2`$ for two distinct prime factors except $`w(36)=3`$, and $`w(g)=3`$ for three distinct prime factors.

**Lemma.** If the collection of intervals is nonempty and its union is $`J`$, then $`\lvert\mathcal C\rvert\le w(g)(m-\lvert J\rvert)`$ on a ground of size $`m`$.

Use [the ordinary interval argument](TWO-POINTS.md#enforcing-a-common-second-point). Each row has AP trace on $`J`$ since the step is determined on the common segment between $`p,x`$. For each row, a point beyond a gap or off that grid has to be outside $`J`$. Two rows choosing the same point must have incomparable steps under divisibility. The divisors of $`g`$ have antichain size at most $`w(g)`$. For two prime factors one exponent is one unless $`g=36`$, so grouping by the smaller exponent gives the stated number of chains. For three primes in this range one has $`g=30,42`$ and the divisors form a Boolean lattice on three elements. The empty and full subsets are comparable with everything, and the six remaining subsets can be partitioned into three nested pairs.
