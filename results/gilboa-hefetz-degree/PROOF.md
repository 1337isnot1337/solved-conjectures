# Strict separation of two rainbow thresholds for bicliques

OpenAI Codex and Cinna Davis, 27 December 2026

For a finite simple graph $`H`$, its degree anti-Ramsey number $`AR_d(H)`$ is the least maximum degree of a finite simple graph $`G`$ such that **every** proper edge-coloring of $`G`$ contains a rainbow copy of $`H`$. Proper means incident edges have different colors. Rainbow means all edges of the copy have different colors. There is no bound on the number of colors.

For $`1\le s\le t`$, write $`f(s,t)`$ for the least $`n`$ such that the balanced complete bipartite graph $`K_{n,n}`$ forces a rainbow $`K_{s,t}`$ in this sense. Gilboa and Hefetz ask for comparisons in [Section 5, inequality (6)](https://arxiv.org/pdf/1507.07381v1#page=11) of [On degree anti-Ramsey numbers](https://doi.org/10.1016/j.ejc.2016.09.002). On [the following page](https://arxiv.org/pdf/1507.07381v1#page=12) they report no example of $`AR_d(K_{s,t})\lt f(s,t)`$.

**Theorem.** For every integer $`t\ge3`$, every proper edge-coloring of $`K_{3t-2}`$ contains a rainbow $`K_{2,t}`$.

Write $`AR(H)`$ for the [local anti-Ramsey number](https://arxiv.org/pdf/1507.07381v1#page=1), the smallest order of a complete graph forcing a rainbow $`H`$ in every proper edge-coloring. For all $`t=3^r+1`$ with $`r\ge1`$, the local and balanced thresholds are exact and give
```math
 AR_d(K_{2,t})\le3t-3\lt 3t-2=AR(K_{2,t})=f(2,t).
```
In particular the first inequality of (6) is strict for infinitely many targets. Already $`K_{10}`$, of maximum degree nine, forces a rainbow $`K_{2,4}`$ whereas $`K_{9,9}`$ does not. The exact degree anti-Ramsey number is not asserted.

The proof compares the cycles of permutations arising from pairs of vertices with the cycles formed by pairs of colors. We work throughout with copies as subgraphs, so the edges inside the two parts of a copy are unrestricted.

## The two-row test

Put $`q=t-1\ge2`$. Suppose a proper coloring of $`K_n`$, with $`n=3q+1`$, avoids a rainbow $`K_{2,q+1}`$. Denote edge colors by $`c(a,b)=c(b,a)`$. Fix two distinct vertices $`a,b`$. On the other $`3q-1`$ vertices draw an arc
```math
 x\longrightarrow y\qquad\text{when}\qquad c(b,x)=c(a,y).
```
There are no loops, and in-degree and out-degree are at most one. Components are directed paths, including singletons, or directed cycles, including cycles of length two. An independent set in this graph, ignoring directions, is exactly a choice of columns giving distinct colors across the two rows. Indeed, properness has already ruled out repeated colors within a row or a column. Thus its independence number is at most $`q`$.

On $`m`$ vertices a path has independence number $`\lceil m/2\rceil`$ and a cycle has $`\lfloor m/2\rfloor`$. Consequently the excess $`3\alpha-m`$ of each component is nonnegative. It is zero only for a triangle. It is one only for a two-vertex path, a two-cycle or a five-cycle. Since the total excess is at most $`3q-(3q-1)=1`$, and $`3q-1`$ is not divisible by three, we have exactly one of those three exceptional components. All remaining components are triangles.

## Reducing the palette

At a vertex the set of incident colors has size $`n-1`$. Two such sets have their common edge color and one other common color per arc in the two-row test. Thus their intersection has size at least $`n-2`$.

We can assume that the union of all the sets has size at most $`n`$. To see this, if two of them differ write them as $`C\cup\{x\},C\cup\{y\}`$, with $`|C|=n-2`$. Each further set either contains $`C`$ or is contained in $`C\cup\{x,y\}`$. A set going outside this union would meet any set omitting an element of $`C`$ in at most $`n-3`$ elements. In that case all sets must contain $`C`$, and all colors outside $`C`$ can be merged into one color. Each vertex has just one incident edge of such a color. Merging preserves properness and cannot create a rainbow copy. The two-row conclusion still applies to the resulting coloring.

Use a palette of size $`n`$, adding one unused color if necessary. Write $`L(a,b)=c(a,b)`$ for $`a\ne b`$ and fill $`L(a,a)`$ with the unique missing color at $`a`$. This gives a symmetric Latin square. Order the vertex set and the palette, and give each row $`L_a`$ its permutation sign. For each pair of rows put
```math
 p_{ab}=L_a^{-1}L_b.
```
Its sign is the product of the row signs. Reversing $`a,b`$ inverts the permutation and preserves its undirected cycles. We have $`p_{ab}(a)=b`$. Removing $`a,b`$ and all arcs incident to them gives exactly the two-row test.

* Equal diagonal entries give a transposition $`(a\,b)`$. The remaining cycles are triangles with one additional two-cycle or one five-cycle. The row signs agree in the two-cycle case and disagree in the five-cycle case.
* Unequal diagonal entries put $`a,b`$ in a longer cycle. Deleting the two consecutive vertices leaves a path, which must have two vertices by the test. Hence this cycle has length four, the other cycles have length three, and the row signs disagree.

There are at most two diagonal colors, since three distinct ones would give three pairwise opposite signs. We now rule out two.

Suppose the diagonal is $`A`$ on $`X`$ and $`B`$ on $`Y`$, both nonempty and $`A\ne B`$. Color $`B`$ pairs up the vertices of $`X`$, and $`A`$ pairs up those of $`Y`$, since these colors are missing at every vertex on the other respective side. Denote mates by a star. For $`a\in X,b\in Y`$ the four-cycle is
```math
 (a\,b\,a^*\,b^*).
```
Indeed $`p_{ab}(b)=a^*`$ and $`p_{ab}(b^*)=a`$. It follows that $`L(b,a^*)=L(a,b^*)`$. Applying this also with $`b^*`$ in place of $`b`$ shows that $`p_{a a^*}`$ exchanges each $`b`$ with $`b^*`$. This permutation can have at most one transposition beyond $`(a\,a^*)`$. Hence $`|Y|\le2`$, and by symmetry $`|X|\le2`$. This contradicts $`n\ge7`$.

## Two ways to count paths of length two

The diagonal is now constant, so the $`n-1`$ colors used on actual edges are perfect matchings. In particular $`n`$ is even, which forces $`q`$ odd and $`n\ge10`$.

For an unordered vertex pair $`R=\{a,b\}`$, call the cycles of $`p_{ab}`$ outside $`R`$ its outside cycles. Write $`D`$ for the number of pairs whose exceptional outside cycle has length five. These are precisely the pairs with opposite row signs, so
```math
 D\le n^2/4. \tag{1}
```

Each column $`u`$ outside $`R`$ describes a path $`a,u,b`$ with unordered endpoints. Equivalently, the path is given by its center $`u`$ and its unordered pair of colors. These two colors together form a collection of disjoint even cycles spanning all $`n`$ vertices. Call the path **long** if its component in this collection has length at least eight. Denote the number of long paths by $`W`$.

A path $`a,u,b`$ lies on a two-color four-cycle precisely when $`u`$ belongs to an outside two-cycle for $`R`$. Indeed the other center $`v`$ must exchange the colors at $`a,b`$. Each such four-cycle is counted at its two opposite pairs. There are therefore exactly
```math
 \frac{\binom n2-D}{2}
```
two-color four-cycles in total. In particular at least $`\binom{n-1}{2}-(\binom n2-D)/2`$ pairs of colors have no four-cycle. For each of those pairs, all cycles have length six or at least eight. Since $`n=3q+1\equiv4\pmod6`$, the total length of its cycles of length at least eight is at least ten. Each center there supplies one long path. Thus
```math
 W\ge 10\left(\binom{n-1}{2}-\frac{\binom n2-D}{2}\right)
   = 10\left(\frac{(n-1)(n-4)}4+\frac D2\right). \tag{2}
```

## Bounding long paths by five-cycles of row permutations

The outside five-cycles contribute at most $`5D`$ long paths. We show that the outside three-cycles together contribute at most another $`5D`$.

Say $`S=\{u,v\}`$ is consecutive for $`R=\{a,b\}`$ if $`u,v`$ are consecutive in an outside cycle for $`R`$. This is equivalent to disjointness of $`R,S`$ and at least one of
```math
 L(b,u)=L(a,v),\qquad L(b,v)=L(a,u).
```
By symmetry, $`R`$ is then consecutive for $`S`$. Both equalities hold precisely in a two-cycle, in both directions.

Fix an outside three-cycle for $`R`$. Write its columns in cyclic order as
```math
\begin{array}{c|ccc}
 &u&v&w
 \\ \hline a&A&B&C
 \\ b&B&C&A
\end{array}
```
with $`A,B,C`$ distinct. For each of its three unordered column pairs $`S`$, the consecutive pair $`R`$ lies on an outside three-cycle or five-cycle for $`S`$. We call the latter a reverse five-cycle incidence.

**Claim.** The number of long paths among $`a,u,b`$, $`a,v,b`$ and $`a,w,b`$ is at most the number of reverse five-cycle incidences among the three column pairs.

If there are three reverse five-cycle incidences the claim holds. Otherwise, cyclically rename the columns so that $`p_{uv}`$ has a three-cycle $`(a\,b\,x)`$. Its first step follows from $`L(v,a)=L(u,b)=B`$. The other steps give
```math
 L(u,x)=C,\qquad L(v,x)=A.
```
The vertex $`x`$ is distinct from $`u,v,a,b`$ by the outside cycle condition. It cannot be $`w`$ either. Indeed $`L(a,w)=C`$ and $`L(u,x)=C`$ would then repeat the color at $`w`$. So
```math
 a,u,x,v,b,w,a
```
is a six-cycle alternating between $`A`$ and $`C`$. In particular the path centered at $`w`$ is not long. This suffices when exactly two of the column pairs give reverse five-cycle incidences.

If at least two column pairs give reverse three-cycles, arrange by cyclic rotation that they are $`\{u,v\}`$ and $`\{v,w\}`$. For the latter, $`p_{vw}`$ has cycle $`(a\,b\,y)`$ and hence $`L(v,y)=A`$, $`L(w,y)=B`$. Row $`v`$ is injective, giving $`x=y`$. Thus the row $`x`$ on these columns is $`C,A,B`$. The three rows and three columns form a disjoint $`K_{3,3}`$ colored by three perfect matchings. Each two of those matchings form a six-cycle. None of the three paths is long, completing the claim.

Each reverse five-cycle incidence records the ordered pair $`(S,R)`$, with $`R`$ a consecutive unordered pair on the outside five-cycle for $`S`$. There are at most $`5D`$ such records. No record arises twice, since $`S`$ lies in only one outside cycle for $`R`$. Summing the claim proves $`W\le10D`$. Together with (2) this implies
```math
 D\ge\frac{(n-1)(n-4)}2>\frac{n^2}4
```
for $`n\ge10`$, contrary to (1). This proves the theorem.

## Sharpness and the bipartite comparison

Let $`q=3^r`$ with $`r\ge1`$ and $`t=q+1`$. We recall the argument of [Gilboa and Hefetz](https://arxiv.org/pdf/1507.07381v1#page=11) for $`f(2,t)`$. In a properly colored $`K_{3q+1,3q+1}`$, apply the two-row test with two vertices from one part and all $`3q+1`$ vertices of the other as columns. Every component has independence number at least a third of its order, yielding at least $`q+1`$ independent columns.

Identify both sides of $`K_{3q,3q}`$ with the additive group of $`\mathbb F_3^{r+1}`$ and give edge $`xy`$ color $`x+y`$. This is proper. For two fixed distinct vertices on either side, the conflict permutation on the other side is translation by a nonzero element, which splits the $`3q`$ columns into $`q`$ three-cycles. Thus no rainbow $`K_{2,q+1}`$ occurs in either orientation.

The same sum rule on a single copy of the group gives a proper coloring of $`K_{3q}`$ without a rainbow $`K_{2,q+1}`$. Any two rows and disjoint set of columns would also give a rectangle in the bipartite coloring. Restricting these colorings gives avoidance at all smaller orders. This proves both equalities in the comparison. Finally, the forcing host $`K_{3q+1}`$ has maximum degree $`3q`$, giving the strict inequality.
