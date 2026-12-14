# Binary examples with the exact deficit budget

This proves the construction bounds in [the two-part theorem](TWO.md). We use its notation $`S,L,m,f,u`$ and $`t(n)=\lfloor n^2/4\rfloor`$. Rounding in the edge budget matters in (1) and (2).

## 1. Edges offering binary choices

Take disjoint independent core parts $`A,B`$ of orders $`x,y`$ and join them completely. Outside them place $`p`$ disjoint edges assigned to $`A`$ and $`q`$ disjoint edges assigned to $`B`$. Put $`k=p+q`$, so $`x+y=n-2k`$. A vertex in a part takes one endpoint from each assigned edge as its outside neighbors and no other outside vertices. These choices give a binary word in that part. For each pair of edges assigned to opposite parts, join the two pairs of endpoints by a perfect matching.

There is no triangle. Among the outside vertices a triangle would have to contain the two endpoints of an edge and a common matching neighbor. No core vertex sees both endpoints of an edge, or outside vertices from opposite assignments. Each outside vertex meets only one core part. The edge count is

```math
      xy+px+qy+k+2pq=(x+q)(y+p)+pq+k.
```

The two factors in the last product sum to $`n-k`$. Thus the exact initial deficit is

```math
                  t(n)-(x+q)(y+p)-pq-k.                     \tag{1}
```

Use as many distinct words as the size of the part and the alphabet allow. Require the zero word and all words with a single one when there are coordinates, which fits in all uses below. Any repeated copies can all use the same word. Thus at least $`\min(x,2^p)-1`$ vertices have unique words in $`A`$ and similarly in $`B`$.

Every nonedge incident to a core vertex is blocked. Use the opposite core part for pairs within one part, the chosen endpoint of an edge for the other endpoint, and a core neighbor of the outside vertex for edges assigned to the other part. Each outside vertex has partial adjacency in its assigned part. The required words distinguish all the outside vertices on the core. The core vertices are full or empty on each part. Thus after greedy triangle-free saturation on the outside, the vertices of unique words remain single, and all outside vertices are single. When an entire part is assigned distinct words, there is no loss of one vertex in that part.

## 2. The first two ranges

For all $`0<c<1/2`$ we may take $`p=m,q=0`$ and balance the two factors in (1). The deficit is $`t(n)-t(n-m)-m\le nm/2`$, and $`S\ge u-1`$.

**Up to a quarter.** Suppose $`0<c\le1/4`$. Put $`b=\min(1,fn/(2u^2))`$. If $`bu<2m+2`$, the preceding construction suffices for (1) of [the theorem](TWO.md). Otherwise take a new construction with an independent set $`Z`$ of $`m`$ outside vertices and two independent parts $`A,B`$ each of size within one of $`(n-m)/2`$. Label each core vertex by its neighborhood in $`Z`$. Use each nonempty subset once in $`A`$ and use $`\lfloor bu\rfloor-1`$ distinct nonempty subsets once in $`B`$, including all one-element sets. Fill both parts with empty labels. Join vertices across the parts exactly for disjoint labels.

This is triangle-free and saturated. Empty labels witness pairs in the opposite part, intersecting labels give common neighbors, and a vertex missing $`z\in Z`$ sees a vertex of the opposite part with label $`\{z\}`$. A pair in $`Z`$ has a joint neighbor in $`A`$. The nonempty labels give single vertices since the two sides see different empty-label vertices. No outside vertex sees an empty-label vertex. The deficit is at most

```math
               t(n)-t(n-m)+bu^2\le nm/2+fn/2=cnL .
```

Indeed all missing cross pairs lie between nonempty labels, and outside adjacencies only help. We get $`S\ge(1+b)u-O(1)`$, proving the lower bound.

**Between a quarter and a half.** Suppose $`1/4<c<1/2`$ and put $`k=m+1`$ and $`j`$ as in (2) of the theorem. If $`j\ge k`$, the preceding baseline $`u-1`$ suffices. Otherwise take $`p=k,q=0`$ in Section 1 with balanced factors. Mark the first endpoint of each outside edge and add a star of $`j`$ edges on these marked endpoints. Interpret a one in a word as choosing the marked endpoint. Use all words whose ones form an independent set of the star. Their count is

```math
                 2^{k-1}+2^{k-1-j}=u(1+2^{-j}).
```

They fit in $`A`$ since $`2^k=o(n)`$. The zero word and each one-coordinate change are allowed. The outside graph is triangle-free, the new edges have no common core neighbor and all previously blocked pairs remain blocked. The deficit drops by $`j`$ from (1), meeting the exact integral bound by definition of $`j`$. This proves the lower estimate.

## 3. A half and the balancing term

For $`1/2\le c\le3/4`$ take $`q=0`$ and write $`p`$ for the number of coordinates. Choose

```math
      x=\left\lfloor (n-p)/2+\sqrt{(cL-p/2)n}\right\rfloor
```

unless specified otherwise. We may use this choice whenever the radicand is nonnegative. Equation (1) and $`x(y+p)=x(n-p-x)`$ give

```math
      D\le np/2-p^2/4-p+\max\{1,(cL-p/2)n\}\le cnL
```

for large $`n`$.

At $`c=1/2`$ take $`p=m`$ and cap $`x`$ at $`u`$ if necessary. Since $`u\ge n/2`$, the cap can only improve the edge estimate. Assign all distinct words, giving the lower bound in (3) of the theorem. For $`1/2<c\le3/4`$ take $`p=\lceil L\rceil`$. Then all $`x`$ words can be distinct and the displacement from $`n/2`$ is asymptotic to $`\sqrt{(c-1/2)nL}`$.

## 4. The second growing family

For $`3/4<c<1`$ choose $`p=\lceil L\rceil-1`$, $`q=m-p`$ and balance the factors in (1), with $`x+q=\lfloor(n-m)/2\rfloor`$. The deficit is at most $`mn/2\le cnL`$. All $`x`$ words can be distinct since $`2^p\ge n/2`$, and at least $`2^q-1`$ words in $`B`$ occur once since $`2^q=o(n)`$. Thus for $`\gamma=2c`$,

```math
             R_n\ge 2^{L-p-f}-o(1).                         \tag{2}
```

If $`\gamma=a/b`$ is rational in lowest terms, then at $`n=2^{bj}`$ the exponent is one. For a lower bound for all $`n`$ write $`l=\lfloor L\rfloor`$ and $`z=L-l`$. If $`z\ge1/a`$ then $`L-p-f=z-f\ge -1+1/a`$. If $`0<z<1/a`$, then

```math
                 z-f\ge -(1-1/b)-(\gamma-1)z\ge-1+1/a .
```

At $`z=0`$ the exponent is positive. This gives the matching bounds for rational $`\gamma`$.

If $`\gamma`$ is irrational the exponent is always greater than $`-1`$. For fixed small $`\varepsilon>0`$ use density of irrational rotations to choose integers $`l`$ tending to infinity with $`\{\gamma(l+1)\}\to2\varepsilon`$. Take $`n`$ nearest to $`2^{l+1-\varepsilon/\gamma}`$. Then $`z\to1-\varepsilon/\gamma`$ and $`f\to\varepsilon`$. Applying (2) and letting $`\varepsilon`$ tend to zero gives upper limit at least two.

Finally at $`c=1`$ take $`p=q=\lceil L\rceil-1`$ and balance the factors. Both parts can use all distinct words. The deficit is at most $`np\le nL`$ by (1) and all vertices are single.
