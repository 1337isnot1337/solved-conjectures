# Two finite reductions

Throughout, $`r\ge 2`$ and $`s\gt r`$ are fixed. An admissible graph is a finite simple graph with no $`K_{r+1}`$ and chromatic number at least $`s`$. We give details that let the bounds in the [structure theorem](STRUCTURE.md) be computed from the two inputs.

## Finding the best leading cost

Distinguish an ordered $`r`$-clique $`C`$ in an admissible graph. Write $`k_v`$ for the number of neighbors of $`v`$ in $`C`$. Consider either sum

```math
L=\sum_v(r-1-k_v),\qquad
W=\sum_v((r-1)^2-k_v^2).
```

Both charges vanish at $`k_v=r-1`$ and are positive integers below that. The vertices of positive charge form a set $`F`$, disjoint from $`C`$. Both minima are computable, as are witnesses achieving them.

To start, a finite witness exists. Take the disjoint union of $`K_r`$ and a triangle-free graph of chromatic number $`s`$. For the latter start at an edge, repeatedly add independent copies of the vertices joined to the old neighbors of their originals, and add one new vertex joined exactly to the copies. No triangle is created. One additional color suffices. In any coloring, replace the color of every original matching the new vertex by its copy's color. This gives the original graph a coloring omitting that color, proving the increase by one.

Bound $`|F|`$ by the cost of this first witness. Enumerate all clique-free choices on $`C\cup F`$ (here and below the forbidden clique has order $`r+1`$) with the stipulated degrees into $`C`$. For each choice form the following auxiliary graph $`Q`$.

1. Retain the vertices and edges on $`C\cup F`$.
2. For each possible neighborhood in $`C\cup F`$ meeting $`C`$ in exactly $`r-1`$ vertices, add a single vertex of this type if its one-vertex extension is allowed.
3. Join two types if the extension by the two adjacent vertices is allowed. Test this on the base and these two vertices alone.

Every original witness maps by a graph homomorphism to $`Q`$. Vertices of one type are independent, since they share an $`(r-1)`$-clique. Thus $`\chi(Q)\ge s`$ is necessary. It is also sufficient, even though $`Q`$ may contain forbidden cliques.

Put $`q=s-1`$. Replace each of the $`b`$ type vertices by an independent set of size $`B`$, preserving its base neighborhood. Between sets for adjacent types, insert edges independently with probability $`B^{-3/4}`$. The expected number of triangles entirely off the base is at most $`b^3 B^{3/4}`$. The probability that some allowed pair has two subsets of sizes at least $`B/(2q)`$ with no edge between them is at most

```math
 b^2 4^B\exp\!\left(-B^{5/4}/(4q^2)\right).
```

For sufficiently large $`B`$ this probability plus $`2b^3 B^{-1/4}`$ is below one. By Markov's inequality we can choose the graph with the subset property and fewer than $`B/2`$ triangles off the base. Delete a vertex of each such triangle. Each type retains more than half its vertices. Every clique now contains at most two vertices off the base, so the one- and two-vertex tests suffice. Any $`q`$-coloring would color $`Q`$ by using a most frequent surviving color in each type, a contradiction. The case of no type vertices just uses the base.

This extension preserves both costs. The finite test on $`Q`$ therefore decides which bases occur. For a passing base one can simply enumerate finite extensions until finding a witness. In particular this step needs no oracle for existence of a graph of unbounded order.

## Bounding the number of distinct neighborhoods

A graph is saturated here if it is $`K_{r+1}`$-free and adding any missing edge creates a $`K_{r+1}`$. Twins have equal open neighborhoods. Suppose that after discarding $`b`$ vertices the rest have been partitioned into $`r`$ independent parts. For a vertex $`u`$ in one part, let $`S_u`$ be its list of nonneighbors in the other parts.

**List bound.** Among vertices in one part with fixed neighbors in the discarded set and with $`|S_u|=d`$, at most

```math
 H_r(d)=\sum_{j=0}^d ((r-1)d)^j
```

distinct lists occur. The term of exponent zero is one.

Indeed, take one vertex per distinct list. At a node of a branching argument the lists share a specified subset $`P`$. Choose one representative $`u`$ and count it at this node. For each $`y\in S_u\setminus P`$ take an $`(r-1)`$-clique $`D_y`$ in the common neighborhood of $`u,y`$, using saturation. Every other representative $`v`$ has some $`y\in S_u\setminus S_v`$ by equal list sizes. Now $`v`$ sees $`y`$ and must miss a vertex $`w`$ of $`D_y`$. That vertex lies outside the discarded set since $`u,v`$ agree there. It lies outside their part and outside $`S_u`$ since it sees $`u`$. Assign $`v`$ to a child node with common subset $`P\cup\{w\}`$. There are at most $`(r-1)d`$ children, and the depth is at most $`d`$. This proves the bound.

In particular, among all $`r`$ parts at most

```math
 B(r,b,D)=r\,2^b\sum_{d=0}^D H_r(d)
```

vertices of list size at most $`D`$ have no twin. Indeed, equal lists within one category give twins.

## Initial density estimate

Here is a quantitative version sufficient for our use of the twin phenomenon in [Tyomkyn and Uzzell, Corollary 3.10](https://arxiv.org/pdf/1409.8665). Put $`c=(r-1)/r`$. In a saturated graph with $`e\ge cn^2/2-An`$ for fixed $`A\ge 1`$, the number of vertices without twins is $`o(n)`$ with computable thresholds.

To see this, in any $`K_{r+1}`$-free graph partition the vertices into $`r`$ parts with at most $`cn^2/2-e`$ internal edges. Induct on $`r`$ starting at one. Take the neighborhood of a maximum-degree vertex, of size $`a`$, and its complement $`R`$. The neighborhood induces a $`K_r`$-free graph with $`e_0`$ edges. Use induction there and take $`R`$ as the last part. The inequalities

```math
 e\le e_0+a(n-a)-e(R),\qquad
 \frac{r-2}{2(r-1)}a^2+a(n-a)\le \frac{cn^2}{2}
```

prove the assertion. The first follows by summing degrees over $`R`$, and the second by completing the square.

There are at most $`2An`$ missing cross-edges, and each part size differs from $`n/r`$ by at most $`2\sqrt{An}`$, by counting all possible cross-edges. Discard the vertices missing more than $`n/(4r^2)`$ cross-neighbors. There are at most $`16Ar^2`$ such vertices. For large $`n`$ the remaining parts are independent. Indeed, an internal edge among the remaining vertices extends greedily to a forbidden clique, choosing a remaining vertex in each other part. At every step there are at least

```math
 n/r-2\sqrt{An}-16Ar^2-rn/(4r^2)
```

choices, which is positive eventually. With $`b=\lceil 16Ar^2\rceil`$, the number of vertices without twins is therefore at most

```math
 b+B(r,b,D)+4An/(D+1)
```

for each integer $`D\ge 0`$. Taking $`D`$ large first gives the claim.
