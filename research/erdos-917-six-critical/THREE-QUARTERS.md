# A three-quarter threshold for three large parts

**Theorem.** Fix $`\varepsilon,\alpha>0`$. Let $`G`$ run through a sequence of six-chromatic graphs of order $`n\to\infty`$ for which every edge deletion lowers the chromatic number. In each graph take three disjoint parts $`A,B,C`$, each of size at least $`\alpha n`$, leaving a set $`S`$ of $`o(n)`$ other vertices. Then, for all sufficiently large $`n`$, there are two different parts $`I,J`$ and a vertex of $`I`$ with at most $`(3/4+\varepsilon)|J|`$ neighbors in $`J`$.

There is no condition on edges within the parts. Equivalently, one of the three pairs has a positive proportion of vertices on one side missing at least $`1/4-\varepsilon`$ of the opposite side, for all sufficiently large orders. For this stronger-looking version, if the proportion could tend to zero on all six ordered pairs, remove those vertices to $`S`$ and apply the theorem with $`\varepsilon/2`$ and $`\alpha/2`$.

This improves the earlier [linear defect bound](https://github.com/1337isnot1337/solved-conjectures/blob/b9062ae9a23d395e75abdb43e6ad4f248eabaf74/research/erdos-917-six-critical/PROOF.md), which gives a missing fraction of at least $`1/6-o(1)`$ for equal parts. The density in a balanced three-partite graph with each pair of density $`3/4`$ is $`n^2/4`$ in the normalization of [Erdős 917(ii)](https://www.erdosproblems.com/917). The theorem concerns vertex degrees into the other parts. It does not bound the total number of edges in the unrestricted problem.

## Colorings without private colors

Suppose instead every vertex in each of the three parts misses at most $`d|J|`$ vertices of either other part $`J`$, where $`d=1/4-\varepsilon`$ and $`0<\varepsilon<1/4`$. For every edge between parts choose one proper five-coloring after deleting that edge. Use the same five names throughout. There is exactly one monochromatic edge of $`G`$ in each coloring, so these colorings are distinct.

A color in one of the three parts is *private* to it if it occurs in neither other part. Colors on $`S`$ do not enter this definition. A color used more than $`d|I|+1`$ times in $`I`$ must be private to it. If some part has no private color, it therefore uses all five colors once $`n`$ is large. Every color in that part also occurs elsewhere, and every color elsewhere occurs in that part. Consequently each color occurs at most $`d|I|+1`$ times in **each** part $`I`$.

**Claim.** Only $`O_\varepsilon(1)`$ deleted edges have a chosen coloring of this kind.

Take one such coloring. For a vertex $`v`$ in a different part from $`I`$, let $`i`$ be its color. It has at most one neighbor in $`I`$ of color $`i`$. For any $`j\ne i`$, at most $`3(d|I|+1)`$ vertices of $`I`$ lie outside colors $`i,j`$. Hence $`v`$ has at least

```math
 (1-4d)|I|-4=4\varepsilon|I|-4
```

neighbors in $`I`$ of color $`j`$. Thus if two such colorings differ at $`v`$, they differ on at least $`4\varepsilon|I|-5`$ vertices of $`I`$.

Sample $`k`$ vertices independently with replacement from each part, for a fixed $`k`$ to be chosen. Predict the color of each vertex of $`A`$ from the sample in $`B`$, cyclically using the sample in $`C`$ for $`B`$ and that in $`A`$ for $`C`$. Predict the unique color absent on its neighbors in the sample, choosing any fixed answer if there is no unique choice. With sample part $`I`$ the error probability at a vertex is at most

```math
 k/|I|+4(1-2\varepsilon)^k .
```

Indeed the sample might see its one possible same-color neighbor or miss one of the other four colors. Choose $`k`$ and then $`n`$ large enough that this probability is less than $`\varepsilon/6`$. By Markov's inequality and a union bound, with probability at least $`1/2`$ the prediction errs on at most an $`\varepsilon`$ fraction in each part. Some fixed sample has this property for at least half of the colorings under consideration.

Two such successful colorings agreeing on this sample must agree on all three parts. Otherwise they would differ on at least $`4\varepsilon|I|-5>2\varepsilon|I|`$ vertices of another part, although the predictions coincide. Agreement on all three parts determines the monochromatic edge, since we considered only deletions between these parts. This proves the claim with bound $`2\cdot5^{3k}`$.

## Excluding internal edges

Call the other chosen colorings ordinary. For each one choose a private color for each part. In addition there are just two colors left, denoted by $`0`$ for the common endpoint color and $`1`$ for the other. Each part uses only its chosen private color and possibly $`0,1`$.

Suppose $`uv`$ is an edge in $`B`$, and put

```math
 X=N(u)\cap N(v)\cap A,\qquad |X|\ge(1-2d)|A|.
```

Consider an ordinary deletion $`xy`$ with $`x\in X`$ and $`y\in C`$. The vertices $`u,v`$ see $`x`$, so neither has color $`0`$. They must have the private color of $`B`$ and color $`1`$ in some order. Thus every vertex of $`X`$ avoids $`1`$, and every member of $`X\cap N(y)`$ except $`x`$ has the private color of $`A`$.

It follows that $`X`$ is independent. Indeed, if two vertices in $`X`$ are adjacent, choose a common neighbor $`y`$ of theirs in $`C`$. Such vertices exist since $`2d<1`$. There are at least $`(1-3d)|A|`$ vertices in $`X\cap N(y)`$. Choose a third vertex $`x`$ there for which $`xy`$ is an ordinary deletion, using the claim. This forces both ends of the internal edge to have the same color.

For every ordinary deletion $`xy`$ as above, $`x`$ needs a neighbor $`w`$ of the private color of $`A`$. Otherwise recolor $`x`$ with that color to restore the edge. Necessarily

```math
 w\in W=(A\setminus X)\cup S,\qquad
 N(w)\cap X\cap N(y)=\{x\}.
```

The singleton equality holds because all other vertices of $`X\cap N(y)`$ have the color of $`w`$.

Write $`W_1,W_2`$ for the vertices of $`W`$ with exactly one, respectively at least two, neighbors in $`X`$. Let $`X'`$ consist of the vertices of $`X`$ having no neighbor in $`W_1`$. Every ordinary edge from $`X'`$ to $`C`$ needs a witness in $`W_2`$. For each $`w\in W_2`$ fix two of its neighbors in $`X`$. A vertex $`y`$ allowing $`w`$ as a witness must miss at least one of these two. There are at most $`2d|C|`$ such $`y`$, and each determines at most one $`x`$ by the singleton equality. Hence

```math
 (1-d)|C|\,|X'|-O_\varepsilon(1)\le 2d|C|\,|W_2|.
```

As $`2d<1-d`$, we have $`|X|\le |W_1|+|X'|\le |W|+o(1)`$. But $`|X|\ge(1/2+2\varepsilon)|A|`$ and $`|W|=|A|-|X|+o(n)`$, a contradiction. The three parts are therefore independent for all sufficiently large orders.

## The remaining cross edges

Use the [counting lemma for witness rectangles](https://github.com/1337isnot1337/solved-conjectures/blob/b9062ae9a23d395e75abdb43e6ad4f248eabaf74/research/erdos-917-six-critical/PROOF.md#counting-lemma) for the bipartite graph between $`A,B`$. Use on each side the family of neighborhoods of vertices in $`S`$, restricted to that side.

In every ordinary deletion $`xy`$ between these parts, each endpoint needs a neighbor of its own part's private color. Both witnesses are in $`S`$, since the parts are independent. Their respective neighborhoods on the two sides use only colors $`0,1`$. In the rectangle they determine, $`xy`$ is a bridge. Any other path between its ends has odd length and would force different colors there. Both neighborhood ranks are at most $`|S|`$, so the lemma bounds the number of ordinary edges by $`|S|(|A|+|B|)=o(n^2)`$. Even after adding the bounded number of other edges, this contradicts $`e(A,B)\ge(1-d)|A||B|`$.
