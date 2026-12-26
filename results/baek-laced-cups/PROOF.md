# Interweaving longest cups

OpenAI Codex and Cinna Davis

## Statement

Give the triples of a finite linearly ordered set one of two colours, cup or cap. An increasing sequence is a **cup** if each consecutive triple of the sequence has colour cup. Define a **cap** in the same way. In particular, a singleton or a pair qualifies as both. Size counts vertices, and length counts edges. An $`r`$-cup has size $`r`$.

An $`(n-1)`$-cup from $`p`$ to $`q`$ is **laced** if there are cups $`A,B`$ such that $`A`$ ends at $`p`$, $`B`$ starts at $`q`$, and

```math
|A|+|B|=n-1.
```

A family of cups with respective starts $`p_r`$ and ends $`q_r`$ is **mutually interweaved** if its members can be indexed so that

```math
p_1\lt\cdots\lt p_k\le q_1\lt\cdots\lt q_k.
```

For $`k\ge2`$ this is precisely pairwise interweaving in Jineon Baek’s Definition 4.4. Sort the starts and apply the pair condition to the first and last cups to get the middle inequality. There is no disjointness requirement.

**Theorem (Baek’s Conjecture 5).** Let $`n\ge3`$ and $`k\ge1`$ be integers. If the colouring has no $`4`$-cap and no $`n`$-cup and the set has at least

```math
\binom{n-1}{2}+k
```

vertices, there are $`k`$ mutually interweaved laced $`(n-1)`$-cups.

The reference is Baek, *On the Erdős–Tuza–Valtr conjecture*, Definitions 2.1, 2.2, 4.4 and 4.5 and Conjecture 5, <https://arxiv.org/pdf/2206.04260v2#page=15>. Baek asks for equality in the size hypothesis and $`1\le k\le n`$. One may always restrict to that size. The count below shows that $`k\ge n`$ is impossible.

## Labels and ranks

Put $`u=n-2`$. The desired paths have length $`u`$. We use Baek’s slope labelling (Theorem 3.2) for the case of two labels. Give each increasing edge label 2 if it begins a cap triple, and label 1 otherwise. In a cap triple the second edge cannot begin another cap triple, since the four vertices would form a $`4`$-cap. Thus the two labels on a cap triple are 2 followed by 1.

Call an increasing path **admissible** if its labels are nondecreasing. Every admissible path is a cup, so its length is at most $`u`$. We shall use admissible paths even for the two lacing witnesses.

The following notation applies to any complete ordered graph with edges labelled 1 or 2 in which admissible paths have length at most $`u`$. At $`v`$ let $`a(v)`$ and $`b(v)`$ denote the greatest lengths of an all-1 path and an admissible path ending there. Let $`c(v)`$ and $`d(v)`$ denote the greatest lengths of an all-2 path and an admissible path starting there. A path of length zero is allowed. Concatenating at $`v`$ gives

```math
a\le b,\qquad c\le d,\qquad a+d\le u,\qquad b+c\le u.
```

Both $`a`$ and $`u-d`$ strictly increase on a 1-edge. Indeed, one can append it to an all-1 path or prepend it to any admissible path. Both $`b`$ and $`u-c`$ strictly increase on a 2-edge by the reversed argument.

A path of length $`u`$ from $`p`$ to $`q`$ has admissible lacing witnesses exactly when

```math
b(p)+d(q)\ge u-1.
```

The two witness sizes sum to their total length plus two. For sufficiency take a suffix of length $`r=\min\{b(p),u-1\}`$ ending at $`p`$ and a prefix of length $`u-1-r`$ starting at $`q`$ from paths attaining the two ranks.

## Finding one laced path

Baek describes the one-cup case after Conjecture 5. We give the induction for arbitrary edge labels, since we will use it after changing both the order and the labels.

**Lemma.** In a complete ordered graph as above, let $`u\ge1`$. If there are more than $`\binom{u+1}{2}`$ vertices, some admissible path of length $`u`$ from $`p`$ to $`q`$ has $`b(p)+d(q)\ge u-1`$.

**Proof.** When $`u=1`$ any edge works. Suppose $`u\ge2`$. The pairs $`(a,b)`$ are distinct since every edge increases one coordinate. If $`b`$ never reached $`u`$, all these pairs would lie in $`0\le a\le b\le u-1`$, which has only $`\binom{u+1}{2}`$ cells. Take the first $`q`$ with $`b(q)=u`$. If $`d(q)\ge u-1`$, any admissible path of length $`u`$ ending there suffices.

Assume $`d(q)\lt u-1`$. Delete the first vertex of each nonempty level $`b=0,\ldots,u-1`$. Every surviving $`v\lt q`$ has a deleted predecessor $`x`$ of its own level. The edge $`xv`$ has label 1, since a 2-edge would increase $`b`$. Every edge from $`q`$ to a later vertex also has label 1, since a 2-edge would extend a path of length $`u`$ ending at $`q`$.

No surviving admissible path of length at least $`u-1`$ starts at or after $`q`$. A path starting later could be prefixed by $`q`$, contradicting the bound on $`d(q)`$. A surviving path starting before $`q`$ can be prefixed by the deleted predecessor of its start, so has length at most $`u-1`$.

More than $`\binom{u+1}{2}-u=\binom u2`$ vertices survive. Apply induction to obtain an admissible path of length $`u-1`$ from $`v`$ to $`w`$ with $`b'(v)+d'(w)\ge u-2`$, where primes refer to the surviving graph. We have $`v\lt q`$. The first vertex of a path attaining $`b'(v)`$ also precedes $`q`$, so prefixing its deleted predecessor gives $`b(v)\ge b'(v)+1`$. Prefix the inductive path by the deleted predecessor $`x`$ of $`v`$. Its length is now $`u`$, and

```math
b(x)+d(w)=b(v)+d(w)\ge b'(v)+1+d'(w)\ge u-1.
```

This proves the lemma.

## Keeping both endpoint ranks

Return to the labelled graph of the theorem. Call a vertex a start or an end if it is the first or last vertex of an admissible path of length $`u`$. Such paths exist by the lemma. No end can precede a start. The edge between them would extend the path to the end if labelled 2, or the path from the start if labelled 1. Thus the last start $`P`$ and the first end $`Q`$ satisfy $`P\le Q`$.

Assign to each vertex $`v`$ the following cell, using ranks at $`v`$.

```math
(x,y)=
\begin{cases}
(a,b) & v\le P,
\\ (a,u-c) & P\lt v\lt Q,
\\ (u-d,u-c) & v\ge Q.
\end{cases}
```

If $`P=Q`$ then $`b=d=u`$ there, and the two rules agree at $`(0,u)`$. All cells belong to $`0\le x\le y\le u`$. For each of the three rules separately, the first coordinate increases strictly on a 1-edge and the second on a 2-edge. Passing to the next rule at any fixed vertex can only increase coordinates, by $`b\le u-c`$ and $`a\le u-d`$. The strict increases therefore hold even for edges across the cuts.

Hence the cells are distinct and there are at most $`\binom{u+2}{2}=\binom n2`$ vertices. Coordinatewise comparable cells occur in product order, since an edge in the reverse direction would increase neither coordinate.

At a start $`p`$ we have $`d(p)=u`$, so its cell is $`(0,i)`$ with $`i=b(p)`$. At an end $`q`$ we have $`b(q)=u`$, so its cell is $`(j,u)`$ with $`j=u-d(q)`$. For a length-$`u`$ admissible path between these cells the test for admissible lacing witnesses is therefore

```math
j\le i+1. \qquad (1)
```

## Changing the order

Sort the cells by increasing $`x+y`$, retaining the original order on ties. Label each forward edge by its larger coordinate increment, 1 for the first coordinate and 2 for the second. If the increments agree, keep the old label. In that case both increments are positive and the direction agrees with the old order. In all cases the chosen coordinate increases strictly.

In either graph, let $`(x,y)`$ be the cell where an admissible path changes from 1-edges to 2-edges. An empty first or last run places this cell at the corresponding endpoint. For starting column $`x_0`$ and final row $`y_1`$ the length is at most

```math
(x-x_0)+(y_1-y)\le y_1-x_0\le u.
```

Equality with $`u`$ forces $`x_0=0`$, $`y_1=u`$, and a turn at some $`D_t=(t,t)`$. There are $`t`$ first-label steps and $`u-t`$ second-label steps, each increasing its chosen coordinate by exactly one.

**Transfer.** Every admissible path of length $`u`$ in the new graph has the same directions and labels in the old graph. Indeed, on each of its edges the other increment is at most one by the larger-increment rule and at least minus one by the sum order. If it is $`-1`$, the sum tie preserves direction. If it is 0 or 1, product order preserves direction. In the first two cases only the chosen coordinate increases, forcing the old label. In the last case the label was retained.

Shorter paths need not transfer. Instead, the length bound just proved shows that in any restriction of the new graph a path ending at $`(0,i)`$ has length at most $`i`$, and one starting at $`(j,u)`$ has length at most $`u-j`$. Thus a length-$`u`$ path with admissible lacing witnesses in that restriction satisfies (1). Transfer the long path and use the exact old boundary ranks to obtain witnesses in the old graph.

## Selecting and sorting the paths

Make a bipartite graph with one left copy of each occupied $`(0,i)`$ and one right copy of each occupied $`(j,u)`$. Join them when (1) holds and the new graph has an admissible path of length $`u`$ between them.

A vertex cover of size less than $`k`$ would delete fewer than $`k`$ underlying cells if we removed a cell whenever one of its copies lay in the cover. The restriction of the new graph would still have more than $`\binom{u+1}{2}`$ vertices. The lemma would produce a length-$`u`$ admissible path with lacing witnesses there. Its endpoints satisfy (1), giving an uncovered edge. By König’s bipartite matching theorem we may therefore choose $`k`$ matched pairs. Choose a witnessing path for each.

List the paths in nondecreasing order of their turn indices $`t`$, allowing ties. Each runs rightward, one column at a time, to $`D_t`$, then upward, one row at a time, to the top. The other coordinate changes by at most one at each step. We sort the two sets of endpoints independently while fixing the turns.

* Suppose consecutive turns are $`D_s,D_t`$ with $`s\le t`$, and the first path starts higher than the second. At column $`s`$ the first has height $`s`$ and the second has height at least $`s`$. If the rightward parts meet, exchange their prefixes up to a common cell. Otherwise, at two successive columns their height difference changes from positive to negative. The bounds on the steps force a change from 1 to $`-1`$ along the two diagonals of a unit square. All four corners are present. Replace the diagonals by the horizontal sides, directed right with label 1. This joins each incoming prefix to the other continuation.
* Suppose instead that the first path ends farther right than the second. In row $`t`$ its column is at most $`t`$, where the second upward part starts. Exchange suffixes at a common cell if the upward parts meet. Otherwise their column difference changes from $`-1`$ to 1 across a unit square. Use the vertical sides, directed up with label 2, to exchange the ends.

Each exchange preserves the run lengths at the fixed turns because steps advance one column or one row. The new parts concatenate in the increasing order of the new graph, so no vertex repeats on a path. Equal turns give a common cell. Sorting adjacent inversions first among the starts and then among the ends leaves both lists increasing. The paths may share vertices, and intermediate pairs need only preserve admissibility and length.

Write the sorted starts as $`(0,i_r)`$ and ends as $`(j_r,u)`$. Both lists of indices are strictly increasing by the matching. In the original matching, the $`r`$ smallest starts had $`r`$ different partners of index at most $`i_r+1`$. Thus $`j_r\le i_r+1`$ for each $`r`$.

Every sorted path transfers to the old graph. By (1) each has lacing witnesses there. Product order sorts the starts and the ends in the original vertex order, and $`P\le Q`$ puts the last start at or before the first end. These are the required mutually interweaved laced cups.
