# A square metric separates integral and half-integral path-pairability

For [Girão, Mészáros, Popielarz and Snyder, Problem 16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13), let $`G`$ be a path-pairable simple planar graph of even order $`n`$. This means that each partition of the vertices into pairs admits edge-disjoint paths joining the pairs.

**Theorem.** We have

```math
\Delta(G)\ge 4n/9-O(1).
```

This separates integral path-pairability from the [half-integral version](exact-half.md), where the optimal leading coefficient is $`2/5`$. It also extends the [earlier obstruction for separate two-vertex cells](exact-cells.md) to arbitrary planar graphs, without a degree restriction on the nonhubs.

## 1. Counts on five hubs

We will also prove that at $`\Delta(G)=4n/9+o(n)`$ all nine types below have $`n/9+o(n)`$ vertices each. With a bounded error in the degree, all the errors in these counts are bounded too.

Consider any sequence with $`\Delta(G)\le4n/9+o(n)`$ and $`n\to\infty`$. In particular we may use a fixed degree coefficient less than one half. Use the [five-hub theorem](LOWER.md) and the [strip reduction](exact-lower.md). We recall the details needed here, passing to a subsequence on which the type proportions converge.

* There are $`N=n-O(1)`$ good nonhubs. Each has two hub neighbours, called its type. The actual type graph on the five hubs is planar, by keeping one two-edge path of each type. Choose a missing edge $`AB`$ and call the other vertices $`1,2,3`$, passing to a further subsequence to keep this choice fixed. The graph of types with positive limiting proportion has minimum degree at least three by [Sections 3 and 4 of the five-hub proof](LOWER.md). Hence all six spokes $`Ai,Bi`$ have positive limiting proportion.
* Deleting boundedly many edges leaves the hub incidences of the good vertices and a bounded number of strips. In a strip all positions have the same type and the only additional edges allowed are between consecutive positions. This uses the face count in [Section 1 of the strip reduction](exact-lower.md), where connectedness of the positive type graph suffices. A bounded number of further splits cost only boundedly many deletions.

Write $`a_i,b_i,r_i`$ for the numbers of good positions of types $`Ai,Bi,jk`$, where $`\{i,j,k\}=\{1,2,3\}`$. Put $`a=\sum a_i`$, $`b=\sum b_i`$, $`R=\sum r_i`$. Write $`N=a+b+R=18t`$, with $`t`$ possibly nonintegral. Count only good neighbours in hub degrees. For the numerical hubs these degrees satisfy

```math
 d_i=a_i+b_i+R-r_i,\qquad d_1+d_2+d_3=18t+R.
```

The cut on the endpoints of a spoke gives

```math
 b+d_i-2b_i\ge9t-O(1).
```

Indeed the left side is the number of positions whose type crosses the cut. The positions internal to either side have positive limiting proportions, the complementary side having at least $`N-b-d_i`$ positions. If either internal count exceeded half the order, placing all crossing positions on the other side would violate path-pairability, since the smaller side would exceed the number of crossing positions by a linear amount. Otherwise distribute the crossing positions to balance the cut up to bounded error, splitting at most one strip. Each crossing position contributes one boundary edge to a hub. The discarded edges cost only a bounded amount. Every smaller-side vertex can be paired across a cut, giving the inequality.

Adding the cuts for $`Bi,Bk`$ gives the useful cancellation

```math
 2b_j\ge18t-d_i-d_k-O(1)=d_j-R-O(1).
```

## 2. The square and the obstruction criterion

Fix $`i`$. Interchange $`A,B`$ if necessary so $`p=a_i\ge q=b_i`$. Write $`z=r_i`$. We show there is a contradiction if all the following quantities tend to positive infinity:

```math
 p-z,\qquad b-q-z,\qquad
 9t-q-d_\ell+b_\ell\quad(\ell=j,k).
```

Give the hubs the distances of a unit square in cyclic order $`X,j,B,k`$, identifying $`A,i`$ with $`X`$. Use shortest-path distances along the square, so opposite corners have distance two. Group the types by their images. Split the collapsed positions into two groups, putting exactly $`q`$ of them into $`P`$ and the rest into $`F`$. The last column assigns a price per position.

| Group | Types | Count | Length | Price |
| --- | --- | ---: | ---: | ---: |
| $`P`$ | $`Ai`$ | $`q`$ | 0 | 2 |
| $`F`$ | $`Ai`$ | $`p-q`$ | 0 | 0 |
| $`Q`$ | $`Bi`$ | $`q`$ | 2 | 0 |
| $`Z`$ | $`jk`$ | $`z`$ | 2 | 2 |
| $`U`$ | $`Aj,ij`$ | $`u=d_j-b_j-z`$ | 1 | 1 |
| $`V`$ | $`Ak,ik`$ | $`v=d_k-b_k-z`$ | 1 | 1 |
| $`S`$ | $`Bj`$ | $`s=b_j`$ | 1 | 1 |
| $`T`$ | $`Bk`$ | $`w=b_k`$ | 1 | 1 |

The sum of all prices equals the sum $`W`$ of all lengths. Allow precisely the following pairs, in either order.

* $`Q`$ meets every group, including itself.
* $`F`$ can also meet $`Z`$ or any side.
* $`P`$ can also meet $`S,T`$.
* Any two different groups among $`U,V,S,T`$ can meet.

For each allowed pair of types $`e=\{e_0,e_1\}`$ and $`f=\{f_0,f_1\}`$, the sum of the prices is at most

```math
 C(e,f)=\min\{d(e_0,f_0)+d(e_1,f_1),\ d(e_0,f_1)+d(e_1,f_0)\}.
```

Indeed two distinct sides give two, a side and diagonal $`Q`$ give one, and the two diagonals give two. The collapsed type gives three against a far side, one against a near side and two against either diagonal. The self-pair gives zero.

## 3. Realizing the pairing

Reserve $`h`$ positions of $`Q`$ for self-pairs, with $`h\to\infty`$, $`h=o(n)`$ and $`h`$ smaller than the margins in Section 2. This is possible since $`q`$ is linear. We can take $`h`$ divisible by fourteen. Write $`N'=N-h`$.

Make left and right copies of all remaining positions, joining copies whose groups may meet. Include a link between the copies of the same $`Q`$ position. For Hall's theorem it suffices to test sets of whole groups, since members of a group have the same neighbours. It even suffices to test independent sets of groups. For a set $`L`$, its part outside its neighbourhood is independent and has neighbourhood contained in the neighbours outside $`L`$. The inequality for this part implies the inequality for $`L`$.

An independent set cannot contain $`Q`$. If it contains $`F`$, its only possible companion is $`P`$. Otherwise it can contain $`Z`$, at most one side and possibly $`P`$. The tests follow from

```math
\begin{aligned}
 p&\le N'/2, & z&\le p-h, & q+z&\le b-h,
 \\ q+z+\max(u,v)&\le N'/2,\qquad &&
 z+\max(s,w)&\le N'/2 .
\end{aligned}
```

In detail, $`P,F`$ together see every other group, and $`F`$ alone sees the same groups. Group $`Z`$ sees $`Q,F`$, while $`P`$ alone or with $`Z`$ sees at least $`Q,S,T`$. With a near side, $`P,Z`$ and that side together see every other group. Dropping $`P`$ or $`Z`$ or both keeps that neighbourhood. A far side with $`Z`$ sees every other group, and dropping $`Z`$ keeps that neighbourhood too.

The first test holds since $`p\le a\le4n/9+o(n)`$. The next three follow from Section 2, since $`q+z+u=q+d_j-b_j`$. Finally $`z+s\le d_j`$ and $`z+w\le d_k`$ suffice for the last test.

By Hall's theorem there is a perfect matching between the two copies. Average its table of group counts with its transpose. For distinct groups use the integer part of each symmetric entry as the number of demands. Use half the diagonal entry for $`Q`$, rounded down, as additional self-pairs. Only a bounded number of positions are left. Split the counts among actual types and arrange each type consecutively by group and partner group and then by actual partner type in the strip order, with arbitrary bijections for demands between different types. Put all $`Q`$ self-pairs in a single consecutive group. On successive blocks of fourteen of its positions use the [earlier obstruction](exact-lower.md). Set aside any incomplete block. Complete the pairing arbitrarily on the bounded remainder, including the five hubs.

## 4. Paying for hub traversals

Take an integral routing by simple paths. Delete the boundedly many exceptional edges and split strips at the group boundaries, keeping only paths avoiding these deletions and dropping the exceptional pairs. This loses boundedly many paths. Retain the consecutive order for each group even if some links are missing.

A terminal segment ends at the first hub reached from its terminal. Between successive hubs a traversal lies in a single group and uses a hub edge at each end, one at each of that type's hubs. Give it the length of its type in the square. A path joining different types must reach a hub. The length of all its traversals is at least the square distance between its two terminal hubs. This is true even if the hubs have distance zero.

Write $`W`$ for the sum of lengths over all good positions. Consider $`l`$ demands between two distinct actual types $`e,f`$, in their respective groups. Up to bounded errors each group has $`l`$ served terminals. For $`e`$ let $`l/2\pm\delta_e`$ be the two terminal counts at its hubs, using $`l`$ for the number of retained demands. Each of these hubs has only $`l+O(1)`$ available edges to this group. Its traversal capacity is thus at most $`l/2-|\delta_e|+O(1)`$. Likewise for $`f`$.

Write $`d_e,d_f`$ for the type lengths. The sum of distances required by the demands is at least

```math
 \tfrac l2 C(e,f)-d_e|\delta_e|-d_f|\delta_f|.
```

Indeed one can rebalance the two counts on each side by moving masses $`|\delta_e|,|\delta_f|`$ between their own hubs. Each move costs at most the distance moved, by the triangle inequality. Fractional splitting here is just a way to estimate costs. The balanced two-by-two table is a mixture of the two bijections, giving the stated bound. Thus every possible saving from imbalance is offset by a loss of traversal capacity.

Let $`H`$ be the size of the final group of self-pairs on $`Q`$, so $`H\to\infty`$. In this group let $`K`$ count direct pairs joined without a hub, $`X'`$ the other pairs whose first hubs differ, and $`U'`$ the number of unused hub incidences. The group can supply at most $`H/2+K-U'/2+O(1)`$ traversals, each of length two. Its pairs require total distance at least $`2X'`$. By [Section 2 of the fourteen-position argument](exact-lower.md),

```math
 U'+2X'-2K\ge H/14-O(1).
```

Here no traversal returns to the same hub because all paths are simple. The block argument only needs integrality and the terminal sides at the two distinct hubs of $`Q`$. A direct pair forces at least three unused hub incidences in its interior. Without direct pairs, zero loss would force a matching of consecutive strip edges, with opposite terminal sides across each matching edge and equal sides on each demand. Each matching parity has an odd cycle of reversals. Dropping boundedly many broken blocks changes the estimate by a bounded amount.

Finally the sum of all prices is $`W`$. Each self-pair costs zero in this sum. Adding the distance inequalities and the capacity inequalities, the imbalance terms cancel, leaving

```math
 W/2+2X'\le W/2+2K-U'+O(1).
```

This contradicts the unbounded loss in the preceding display and proves the obstruction criterion.

## 5. Applying the criterion

Choose $`z=r_i`$ minimum. To prove the lower bound, suppose instead $`\Delta(G)\le8t-E`$ for $`E\to\infty`$. We have

```math
 R\le6t-3E,\qquad z\le2t-E,\qquad
 b\ge4t+4E,\qquad d_i\ge R+2t+2E.
```

Since $`p+q=d_i-R+z`$, we obtain $`p-z\ge3E/2`$. The cut for $`Bi`$ gives $`b-2q\ge t+E-O(1)`$, so $`b-q-z`$ is positive and linear. Finally for $`\ell=j,k`$ use the cancellation in Section 1:

```math
 q+d_\ell-b_\ell\le \tfrac12(d_i-R+z)+\tfrac12(d_\ell+R)+O(1)
 \le9t-3E/2+O(1).
```

Section 2 now applies. Every sequence violating the claimed bounded error would have a subsequence of this form, an impossibility.

For the structural conclusion let $`\Delta(G)\le8t+E`$ with $`E\ge1`$ and $`E=o(n)`$. First $`R\le6t+3E`$ and $`z\le2t+E`$. If $`(2t-z)/E`$ is unbounded above, pass to a subsequence on which it tends to infinity. Then $`p-z\ge(2t-2E-z)/2`$ tends to infinity. As before $`b-q-z`$ is positive and linear, and the last display now gives at most $`8t+E+z/2+O(1)`$, again a contradiction. Thus all three $`r_i`$ equal $`2t+O(E)`$, their sum is $`6t+O(E)`$, and all $`d_i=8t+O(E)`$ by their sum.

At any index $`i`$ we now have $`p+q=4t+O(E)`$. If $`(p-q)/E`$ tends to infinity on a subsequence, then $`p-z`$ and $`2t-q`$ both grow faster than $`E`$. But $`d_\ell-b_\ell\le(d_\ell+R)/2+O(1)\le7t+O(E)`$, so the criterion again applies. This proves the claimed equalities up to $`O(E)`$ for all nine counts. The subsequence argument proves the assertions for the original sequences as well.

## Scope, audit and checks

The exact minimum remains open here. The construction with doubled edges in [the half-integral result](exact-half.md) has a smaller leading coefficient. The loss in Section 4 uses an integral matching of strip edges. Distances are a sum of two cut metrics, but the same routing must pay both costs simultaneously.

The [finite checks](square.py) verified all 256 subsets of the eight groups against the Hall tests by comparing their linear forms coefficient by coefficient. They checked the 21 allowed group pairs against the square distances and the imbalance estimate on all 36,380 tables of total size from one through twelve for pairs of distinct groups. The [previous check](exact-lower.py) covers the fourteen-position obstruction. The proof does not depend on finite enumeration.

A preliminary argument [reversed the sign](https://github.com/1337isnot1337/solved-conjectures/issues/1655#issuecomment-7651204140) in the difference between total price and length. The repair here assigns the high price to exactly as many collapsed positions as there are opposite spoke positions. The additional zero-price group allows the Hall argument even for unequal spokes. The only loss required from the fourteen-position obstruction is unbounded growth.

See the [source audit](REVIEW.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1655). The source question also appears as [preprint Problem 4.2](https://arxiv.org/pdf/1705.06068v1#page=13). A further bounded search for planar path-pairability, maximum degree, the four-ninths threshold and related multiflow results found no earlier resolution in the checked material. Cinna Davis directed the research. Codex developed and checked the argument on 12 December 2026. No independent mathematical review, external refereeing or Lean verification is claimed.
