# Three parts with unequal degree thresholds

**Theorem.** Let $`A,B,C`$ be three disjoint linear-sized sets in a sequence of six-critical graphs of order $`n\to\infty`$, with $`S`$ of size $`o(n)`$ left over. Six-critical means that the chromatic number is six and every edge deletion lowers it. For any fixed $`\varepsilon>0`$, the following conditions cannot all hold for arbitrarily large $`n`$.

- Every vertex of $`B\cup C`$ sees at least a $`3/4+\varepsilon`$ fraction of $`A`$.
- Every vertex of $`A\cup C`$ sees at least a $`2/3+\varepsilon`$ fraction of $`B`$.
- Every vertex of $`A\cup B`$ sees at least a $`2/3+\varepsilon`$ fraction of $`C`$.

No condition is imposed on internal edges. This allows the last two thresholds in the [three-quarter theorem](https://github.com/1337isnot1337/solved-conjectures/blob/938688d149842d79eddec74c06e0d082ba853701/research/erdos-917-six-critical/THREE-QUARTERS.md) to drop to two thirds. The argument below uses a bounded decision tree in place of cyclic sampling. It remains conditional progress on [Erdős 917(ii)](https://www.erdosproblems.com/917).

## A bounded number of restrictions

For each deleted cross edge choose a five-coloring of the remaining graph. In each coloring the deleted edge is the unique monochromatic edge of the original graph.

Let $`I,J`$ be disjoint vertex sets and consider any family of these colorings. Suppose there is a fixed $`\eta>0`$ such that whenever $`v\in J`$ has color $`i`$ in one member and a different color in another, it has at least $`\eta|I|`$ neighbors of color $`i`$ in the latter. If $`|I|\ge2/\eta`$, the number of distinct restrictions to $`J`$ is bounded in terms of $`\eta`$ alone.

Indeed, as long as some vertex of $`J`$ has different colors among the remaining members, branch on its color. Along a branch keep for each color $`i`$ the union of the neighborhoods in $`I`$ of all vertices assigned that color so far. When placing $`v`$ in branch $`i`$, use a coloring from a different branch at that node. At least $`\eta|I|`$ neighbors of $`v`$ in $`I`$ have color $`i`$ in this other coloring. At most one of these is in the previous union for $`i`$, since the earlier assignments hold there too and only one edge is monochromatic. The union for $`i`$ therefore gains at least $`\eta|I|/2`$ elements. The five sizes sum to at most $`5|I|`$. Depth at most $`10/\eta`$ and branching at most five prove the assertion.

## Counting exceptional deletions

Assume the three degree conditions. A color is private to a part if it is used there and in neither other part. Its use on $`S`$ is immaterial. Write $`d_A=1/4-\varepsilon`$ and $`d_B=d_C=1/3-\varepsilon`$, taking $`0<\varepsilon<1/4`$. A nonprivate color occurs at most $`d_I |I|+1`$ times in any part $`I`$, by considering a vertex of that color in another part.

Classify colorings by which parts lack a private color. Let $`m`$ be their number, and suppose $`m>0`$. Each of these parts uses at most $`m+2`$ colors, since every other part has a private color. The case $`m=1`$ is impossible for large orders since three nonprivate classes cannot fill any part.

If $`m=2`$, let $`I,J`$ be the two parts lacking private colors. Each uses all four colors other than the third part's private color, since three classes do not suffice. For $`v\in J`$ of color $`j`$ and another color $`i`$ from these four, its neighbors in $`I`$ include at most one of color $`j`$ and at most $`2(d_I |I|+1)`$ outside colors $`i,j`$. Thus at least $`(1-3d_I)|I|-3`$ of its neighbors in $`I`$ have color $`i`$. Fix the name of the private color by subdividing into at most five families. The restriction argument in both directions bounds the number of possible assignments on $`I\cup J`$ by a constant.

If $`m=3`$, take $`I=A`$ and $`J=B\cup C`$. A vertex of $`J`$ has at least $`(1-4d_A)|A|-4`$ neighbors in $`A`$ of each color other than its own, counting the other three classes as before. Thus there are only boundedly many restrictions to $`B\cup C`$.

In either case the colors are fixed on two whole parts in each of boundedly many subfamilies. For one such assignment, there is at most one possible deleted edge between the fixed parts. For any vertex in the third part, at most five edges to the fixed pair can be deleted. The opposite endpoint must be the only neighbor in those two parts with the vertex's chosen color. Thus in total only $`O_\varepsilon(n)`$ cross deletions fail to have a private color for each part.

## The contradiction

Call all remaining cross deletions ordinary. We show $`B,C`$ are independent. Suppose $`uv`$ is an edge within $`B`$. Set $`X=A\cap N(u)\cap N(v)`$, so $`|X|\ge(1-2d_A)|A|`$. For an ordinary deletion $`xy`$ with $`x\in X`$ and $`y\in C`$, choose a private color in each of the three parts. Call the common endpoint color $`0`$ and the fifth color $`1`$. The adjacent vertices $`u,v`$ see $`x`$ so cannot use $`0`$. Thus one uses $`1`$. Every vertex of $`X`$ avoids $`1`$, and every vertex in $`X\cap N(y)`$ except $`x`$ has the private color of $`A`$.

If $`X`$ contains an edge, its ends have at least $`(1-2d_C)|C|`$ common neighbors $`y`$ in $`C`$. For each there are at least $`(1-3d_A)|A|-2`$ choices of $`x\in X\cap N(y)`$ other than the two ends. These give quadratically many distinct pairs, so one deletion is ordinary. Both ends would then have the same color, which proves $`X`$ independent.

As in the three-quarter proof, $`x`$ needs a neighbor $`w`$ of the private color of $`A`$, to prevent recoloring $`x`$. Then $`w\in W=(A\setminus X)\cup S`$ and $`N(w)\cap X\cap N(y)=\{x\}`$. Write $`W_1,W_2`$ for the vertices of $`W`$ with exactly one and at least two neighbors in $`X`$, respectively, and let $`X'=X\setminus N(W_1)`$. Here $`N(W_1)`$ denotes the union of the neighborhoods. Every ordinary edge from $`X'`$ to $`C`$ has a witness in $`W_2`$. The vertex $`y`$ must miss at least one of two fixed neighbors in $`X`$ of this witness and then determines $`x`$ uniquely. Hence

```math
 (1-d_C)|C|\,|X'|-O_\varepsilon(n)\le 2d_C|C|\,|W_2|.
```

Since $`1-d_C>2d_C`$, this gives $`|X|\le |W_1|+|W_2|+O(1)`$. But $`|W|=|A|-|X|+o(n)`$ and $`|X|\ge(1/2+2\varepsilon)|A|`$, a contradiction. This excludes internal edges of $`B`$, and interchanging $`B,C`$ excludes those of $`C`$.

Apply the [rectangle counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/b9062ae9a23d395e75abdb43e6ad4f248eabaf74/research/erdos-917-six-critical/PROOF.md#counting-lemma) between $`B,C`$. Each ordinary deletion there needs two private-color witnesses, both in $`S`$. Their neighborhoods in the respective parts use only colors $`0,1`$, so the deleted edge is a bridge in that rectangle. Another path would be odd and would alternate colors, although its ends agree. Each neighborhood family has rank at most $`|S|`$, so there are at most $`|S|(|B|+|C|)`$ ordinary edges. Adding $`O_\varepsilon(n)`$ exceptional ones still contradicts the stipulated degrees.
