# Signed quotients and shared neighborhoods

**Partial result toward Erdős #713.** This records an exact construction criterion for a subclass of the [paired graphs](paired-vertices.md), a quantitative penalty for using split cross edges, and an obstruction to simply collapsing orbits in the existing extremal signed quadrilateral construction. The calculation leaves the mixed-chain leading limit undetermined. See the [later counterexamples to the general conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-713-bipartite-turan-exponents/README.md).

## Quotient criterion for full matchings and shared cross edges

In a paired graph write $A$ for the matched vertices and $B$ for the singleton vertices. Suppose every nonempty block between two matched pairs is a perfect matching, and a singleton adjacent to either member of a pair is adjacent to both. The quotient $Q$ collapses each pair. Write $X$ for the collapsed pairs and keep the notation $B$ for the other quotient vertices. An edge inside $X$ receives a sign according to its matching, using binary labels on the members of each pair.

Conversely, such a quotient and a signing define a graph by lifting the $X$ edges to matchings, the $X$–$`B`$ edges to both cross edges, and keeping the $B$ edges ordinary. The graph is in the paired class if and only if each simple quadrilateral of $Q$ lies entirely in $X$ and is negative. To see this, a simple quotient quadrilateral in $X$ lifts exactly when its sign product is positive. A simple quotient quadrilateral meeting $B$ always lifts. The singleton vertices break it into paths, and a label chosen at the first paired vertex of each path propagates uniquely along matchings. Its cross edges accept either label. Finally, a quadrilateral whose projection repeats a vertex must repeat at an opposite pair. That pair consists of both copies of a vertex of $X$. It cannot have a common neighbor among other copies in $X$, since edges between pairs are matchings. Its two opposite neighbors are therefore singleton vertices, the permitted pattern.

For the all-$`X`$ portion this is the signed quadrilateral condition. Wang and Yu characterize the allowed signings by the absence of an odd dependence among cycle incidence vectors over the field of two elements. They also give the extremal leading coefficient $1/\sqrt2$ for the signed problem on the quotient. The additional restriction here is that every quotient quadrilateral avoids $B$. [Wang and Yu, §§2 and 4](https://arxiv.org/abs/2609.10975)

## How many negative quadrilaterals a degree profile needs

Under the same hypotheses, two distinct vertices of $X$ have at most two common neighbors in $Q$. Indeed three give three quadrilaterals on the same opposite pair, and the product of their signs is positive as every edge appears twice. They cannot all be negative. An $X$ pair with codegree two gives one quadrilateral in $Q[X]$, and each such quadrilateral gives two opposite pairs. Let $C$ denote the number of quadrilaterals in $Q[X]$ and $a=|A|$. Counting quotient paths with both endpoints in $X$ proves

```math
 2\sum_{v\in A}d_A(v)^2+\sum_{v\in B}d_A(v)^2
 \le a^2+16C+O(n^{3/2}).
```

Indeed the sum of binomial degree moments in the quotient is at most $\binom{a/2}{2}+2C$. The quotient $X$ degree at a collapsed vertex equals the $A$ degree of either copy, while the quotient $X$ degree at a singleton is half of its $A$ degree. Multiply the quadratic moment by eight and use the linear degree bounds from the [coupled count](coupled-degree-count.md).

For instance, within the fully shared, full-matching subclass, a sequence whose normalized quadratic moments tend to the values of the [rational moment profile](mixed-codegrees.md#a-limitation-of-the-moment-bounds) would require

```math
 C\ge \left(\frac{253}{640000}-o(1)\right)n^2.
```

For this calculation the profile gives $2\sum_A d_A^2/n^2+\sum_B d_A^2/n^2$ tending to $5878/40000$. The difference from $(3/8)^2$ is $253/40000$. Thus a realization of that profile within this subclass requires a genuinely signed quotient with quadratically many negative quadrilaterals.

## The penalty for split cross edges

For an arbitrary graph in the paired class, let $d,d'$ be the $B$ degrees of a matched pair and let $c$ be the size of their common neighborhood in $B$. This pair covers exactly $\binom d2+\binom{d'}2-\binom c2$ pairs of singleton vertices. Two singleton vertices can have only one group as common neighbors. Counting the covered pairs over all groups therefore gives the refined inequality

```math
 \sum_{v\in B}d_B(v)^2+\frac12\sum_{v\in A}d_B(v)^2
 +\sum_{\text{matched pairs}}\left(\frac{d^2+(d')^2}{2}-c^2\right)
 \le b^2+O(n^{3/2}),\qquad b=|B|.
```

Let $s$ be the number of cross edges that appear at just one member of their pair, summed over all pairs. The last sum is at least $s^2/(2a)$ when $a>0$. Each term is at least $((d-c)^2+(d'-c)^2)/2$, and Cauchy–Schwarz over the $a$ summands gives the bound. Thus any sequence approaching equality in the weighted singleton moment has $s=o(n^{3/2})$ and can make its cross edges shared by deleting only that many.

Let $\Delta$ be the sum of the penalties in the displayed inequality. In the [mixed-codegree bound](mixed-codegrees.md#three-moment-bounds), substitute the refined inequality into the weighted sum of squares. With $q=b/n$, $p=1-q$, $k=(15-9q)/20$, and $\mu=(2-k)^2+(1/k-2+k)^2$, it gives

```math
 \frac{(2e(G))^2}{n^3}\le F(q)-2k^2(p+q\mu)\frac{\Delta}{n^2}+O(n^{-1/2}).
```

The coefficient of $\Delta/n^2$ is uniformly positive. Thus a sequence reaching the supremum of this Cauchy–Schwarz relaxation, if any such sequence exists, must have a negligible proportion of its edges split between the paired neighborhoods. This step does not address the completion of partial matchings between pairs.

## Collapsing the full signed affine construction

The extremal signed support from [Wang and Yu, Theorem 4.1](https://arxiv.org/html/2609.10975v1#S4.Thmtheorem1) has orbits of $(x,y)\mapsto(-x,y)$ over an odd prime field. Its representatives have $x\ne0$ and $x^2+2y\ne0$. Two orbits are adjacent when $y+y'$ equals either sign of $xx'$. In this support every vertex belongs to a number of projected quadrilaterals of order the square of the field size.

For a representative $(x,y)$ choose an opposite representative $(z,w)$ with $z\ne0$ and $`z\notin\{x,-x\}`$. The two possible common orbits, oriented by their adjacency to $(x,y)$ using the positive sign, have coordinates

```math
 r_\pm=\frac{y-w}{x\mp z},\qquad t_\pm=xr_\pm-y.
```

With $w\ne y$, the two slopes $r_\pm$ are nonzero and distinct even up to sign. Exclude the one value making $(z,w)$ inadmissible, up to two per sign making $r_\pm^2+2t_\pm=0$, and up to four per sign with $`r_\pm\in\{x,-x,z,-z\}`$. This leaves all but at most fourteen values of $w$, including the initial exclusion $w=y$. Every valid opposite representative gives a projected quadrilateral. There are order the field size choices for $z$ up to sign and for $w$. Conversely any quotient edge is in at most twice the maximum degree many quadrilaterals, by choosing one next vertex and using the codegree bound two. The maximum degree is at most twice the field size from the adjacency rule.

Consequently if a positive fraction of the orbits of this full support are declared singletons, a number of projected quadrilaterals of order the square of the support order meet that fraction. Deleting one edge can destroy only order the square root of the support order many of them. The same bound applies to deletions in the lifted graph, charged to their quotient edges. Its inherited pairing cannot satisfy the paired-class condition after collapsing such a fraction with only a lower-order number of edge deletions. A construction using this signing must design its singleton part and its quadrilateral support jointly.
