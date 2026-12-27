# Light seven-sets around eight prescribed vertices

**Lemma for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$, choose any eight vertices $`O`$ and call the other eight exceptional. Write $`W(S)`$ for the number of unordered pairs of same-coloured edges in $`S`$, called collisions. At least one of the following holds.

1. Some seven-set with at most one exceptional point has weight at most seven.
2. Some seven-set with exactly two exceptional points has weight six.

A seven-set has weight at least six since its 21 edges use at most fifteen colours. We show that failure of both alternatives would force every colour to lie entirely inside the two teams $`O`$ and its complement, or entirely across them. The [regular split lemma](regular.md) then gives the second alternative directly. This proves a statement about weights alone, used in the [nine-deletion theorem](nine-deletions.md).

For context, [Boruszewski’s theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance) gives ten wild edges after any prescribed deletion for this split. The lemma concerns the order-15 problem in [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

## Lower bounds from extensions

Suppose both alternatives fail. Let $`D=W(O)`$. Call a subset of $`O`$ ordinary. Recall the [collision identities](seven.md). For $`k=|S|`$ and $`S+x=S\cup\{x\}`$,
```math
 \sum_{x\notin S} W(S+x)=(12-k)W(S)+(k-2)\binom{k}{2}.
```
Indeed each collision in $`S`$ occurs in all $`16-k`$ extensions. Each colour with $`t`$ internal edges adds $`t(k-2t)`$ collisions over the extensions. Also, the sum of weights over the single deletions of $`S`$ is $`(k-4)W(S)`$ since each collision uses four vertices.

An ordinary six-set has $`60+6W(S)\ge10\cdot8`$, hence weight at least four. A six-set with one exception has $`60+6W(S)\ge3\cdot8+7\cdot7`$, hence weight at least three. Summing on single deletions, ordinary seven-sets have weight at least $`\lceil7\cdot4/3\rceil=10`$, so $`D\ge20`$. An eight-set with one exception has weight at least $`\lceil(10+7\cdot8)/4\rceil=17`$.

Now every ordinary seven-set $`B`$ satisfies
```math
 105+5W(B)\ge D+8\cdot17\ge156.
```
Thus $`W(B)\ge11`$, improving the ordinary six-set inequality to $`60+6W(S)\ge2\cdot11+8\cdot8`$ and giving weight at least five there. Every ordinary five-set $`X`$ therefore satisfies
```math
 30+7W(X)\ge3\cdot5+8\cdot3=39,
 \qquad W(X)\ge2.
```
Each collision in $`O`$ belongs to four five-sets, so $`4D\ge56\cdot2`$ and $`D\ge28`$.

## A family of triples

The eight exceptional points add $`168-4D`$ collisions in total to $`O`$. Choose one, $`e`$, adding at most $`21-D/2`$. If it adds none, all eight colours joining it to $`O`$ are absent inside $`O`$. Each such colour pairs the two teams bijectively. These eight matchings use all crossing edges, so the split has no mixed colour. By the regular split lemma a seven-set of weight six with two exceptions exists, a contradiction.

Otherwise record the three ordinary vertices of each collision through $`e`$ in $`O+e`$. Keep the set $`H`$ of distinct triples. With $`r=|H|`$,
```math
 1\le r\le 21-D/2\le7.
```
Call a triple $`I`$ of $`O`$ covered if it is disjoint from some member of $`H`$. If $`I`$ is uncovered then $`O\setminus I`$ has weight at least three. Indeed adjoining $`e`$ adds no collision, and the resulting six-set has one exception.

For a pair $`Q`$ in $`O`$ let $`c_Q`$ count the covered triples containing it. Among the six five-sets in $`O\setminus Q`$, all have weight at least two, and at least $`6-c_Q`$ have weight at least three. Each collision in this six-set occurs twice. Therefore
```math
 2W(O\setminus Q)\ge18-c_Q,
 \qquad W(O\setminus Q)+\lfloor c_Q/2\rfloor\ge9.
```
Summing over the 28 pairs counts each collision in $`O`$ six times, so
```math
 \sum_Q\lfloor c_Q/2\rfloor\ge252-6D\ge12r.
```

## Counting the covered triples a second way

Let $`n_Q`$ count the members of $`H`$ disjoint from $`Q`$. Each can cover three triples containing $`Q`$. Thus $`c_Q\le\min(3n_Q,6)`$ and
```math
 \lfloor c_Q/2\rfloor\le n_Q
```
except when $`n_Q=2`$ and $`c_Q=6`$. Each exception contributes one extra unit. Its two members of $`H`$ must be disjoint, since among the six points outside $`Q`$ their complements there cover all six points. The two triples determine $`Q`$ as the complement of their union.

Join two members of $`H`$ when disjoint. The resulting graph is triangle-free since three disjoint triples need nine points. By Mantel’s bound it has at most $`r^2/4`$ edges. Indeed, if the maximum degree is $`d`$, a vertex of that degree has an independent neighbourhood. Every edge meets the other $`r-d`$ vertices, giving at most $`d(r-d)\le r^2/4`$ edges.

Each member of $`H`$ is disjoint from ten pairs. The upper bound now contradicts the preceding lower bound since $`0<r<8`$ gives
```math
 \sum_Q\lfloor c_Q/2\rfloor\le\sum_Q n_Q+r^2/4=10r+r^2/4\lt 12r.
```

## Lean verification

[WildNineAverage.lean](WildNineAverage.lean) proves the weight bounds and [WildNineSpokes.lean](WildNineSpokes.lean) constructs the family or derives the two-team structure. [WildNineCover.lean](WildNineCover.lean) proves the covering bound including the triangle-free graph estimate. [WildNineParity.lean](WildNineParity.lean) proves the paired inequalities and combines the four arguments in `WildFour.Factorization.nine_regular`. Its hypotheses are exactly the cardinalities, the one-factorization and the two seven-set lower bounds. This theorem needs no finite search or prior results about winning deletions. The separate theorem [`regular_six`](WildRegular.lean) rules out the resulting split under the second lower bound.
