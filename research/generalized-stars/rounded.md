# Sharp counts after deleting one point of a Steiner system

The [49-point affine plane](blocks.md) gives 1960 four-sets with pair link
supports of size at most five. On 48 points the [incidence bound](link-equality.md)
gives 1880. **The exact maximum is 1800**, both for this restricted family
and for four-cliques in a triple system with pair degrees at most five.
Every optimizer in either problem comes from deleting one point of a
Steiner system $`S(2,7,49)`$.

See also [equality for all remainders](residues.md), [higher host ranks](ranks.md), [the sharp vertex degree range](sharp.md), [large orders](asymptotic.md) and the [pair correction](pairs.md).

## The rounded bound

Let $`E`$ be a family of $`r`$-sets on $`n`$ points, with $`1\le i\le n`$ and
$`i+2\le r\le k=i+t`$. Write
```math
 B(I)=I\cup\bigcup_{F\in E,\ I\subseteq F} F.
```
Assume $`|B(I)\setminus I|\le t`$ for each $`i`$-set $`I`$. Put
$`p=r-i+1`$, $`d=t+1`$ and $`N=n-i+1=ad+b`$, where $`0\le b\lt d`$. Then
```math
 |E|\binom r{i-1}\le \binom n{i-1} R(N),\qquad
 R(N)=a\binom dp+\binom bp.
```
The same bound holds for the family $`E`$ of $`r`$-cliques of an
$`(i+1)`$-uniform host $`H`$ of maximum $`i`$-degree at most $`t`$. Indeed,
each point of $`B(I)\setminus I`$ extends $`I`$ to an edge of $`H`$.

**Equality when $`b=t`$.** If $`S(i,k,n+1)`$ exists, deleting a point
attains the bound in both problems. For $`r\lt k`$ the converse holds.
Every family attaining equality is the $`r`$-shadow of the resulting
blocks, and every host attaining equality is their $`(i+1)`$-shadow.
Here the $`j`$-shadow consists of all $`j`$-subsets of blocks. Deletion
removes the point from each block and keeps the shortened blocks.

In this case $`S(i,k,n)`$ cannot exist. Its blocks through an
$`(i-1)`$-set would partition the other $`N`$ points into parts of size
$`d`$. The improvement is strict. In the displayed bound the old
incidence estimate would replace $`R(N)`$ by $`N\binom dp/d`$, and
```math
 \frac Nd\binom dp-R(N)=\frac td\binom dp-\binom tp
 =\frac{p-1}d\binom dp\gt0.
```

The clique result treats the codimension-one analogue of
[Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19).
Their [paper](https://doi.org/10.1137/22M1507565) distinguishes the
case $`s=i+1`$ in Problem 2. Their parameters $`(s,t,r)`$ correspond to
$`(i+1,r,k)`$ here.

## A singleton support bound

Join two points if they occur in a common edge of a $`p`$-uniform family
$`\mathcal F`$ on $`N`$ points. Suppose each closed neighborhood $`C_v`$
has size $`c_v\le d`$. Each edge is a clique in this graph, so
$`|\mathcal F|\le R(N)`$ follows from the [Gan–Loh–Sudakov](https://doi.org/10.1017/S0963548314000546)
conjecture proved by [Chase](https://doi.org/10.19086/aic.16788) using
their reduction. We give the counting argument directly for the family,
following [Chao and Dong](https://doi.org/10.37236/10972),
[Theorem 1 and Lemma 2](https://arxiv.org/pdf/2201.05181v2#page=1),
to track equality. For the graph equality case see [Chakraborti and Chen, Theorem 1.2](https://arxiv.org/pdf/2003.07943#page=2) when the remainder supports a clique and [Zhao and Peng, Lemma 2.10](https://arxiv.org/pdf/2608.25746v1#page=10) for the graph covered by its cliques. See also the [existing Lean development of the graph bound](https://github.com/google-deepmind/formal-papers/blob/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib/Combinatorics/ExtremalGraphTheory/MaxDegreeCliques.lean#L11-L32).

Let $`h_v`$ count edges meeting $`C_v`$. We claim
```math
 \sum_v h_v\le\sum_v\binom{c_v}p.
```
For edges containing $`v`$, charge the edge itself on the right. For the
remaining pairs $`(v,F)`$, group by $`X=F\cup\{v\}`$. Let $`P`$ consist of
the points $`v\in X`$ whose deletion leaves an edge meeting $`C_v`$.
The available terms on the right are $`X\setminus\{u\}`$ at each $`u\in X`$
with $`X\subseteq C_u`$. If $`|P|=1`$, any neighbor of the omitted point in
the remaining edge works. If $`|P|=2`$, each of the $`p-1\ge2`$ points
outside $`P`$ works. If $`|P|\ge3`$, every pair of points lies in some
remaining edge, so all points work. This proves the claim. Equality forces
every $`p`$-subset of $`C_v`$ containing $`v`$ to be an edge, since the
charges through $`v`$ must exhaust their own terms.

Some $`v`$ has $`h_v\le\binom{c_v}p`$ whenever $`N\gt0`$. Delete $`C_v`$
and induct on the number of points, starting at zero. The remaining
family still satisfies the cap, and we use
```math
 \binom cp+R(N-c)\le R(N)\qquad (1\le c\le\min(d,N)).
```
Indeed, combine the part of size $`c`$ with the remainder in $`N-c`$.
Moving points from the smaller part to the larger until one is empty or
the other reaches $`d`$ never decreases the sum, since the successive
increments $`\binom{x}{p-1}`$ are nondecreasing.

For the original family, fix an $`(i-1)`$-set $`P`$ and take the link
$`\{F\setminus P\mid F\in E,\ P\subseteq F\}`$. This is a $`p`$-uniform
family on $`N`$ points with $`C_v=B(P\cup\{v\})\setminus P`$. The
singleton bound applies. Summing over $`P`$ proves the rounded bound,
with equality only if every link attains $`R(N)`$.

## Deletion and reconstruction

In $`S(i,k,n+1)`$ each $`i`$-set belongs to exactly one block of size $`k`$.
After deleting $`z`$, the blocks through each surviving $`(i-1)`$-set $`P`$,
with $`P`$ removed, partition the remaining $`N`$ points into $`a`$ parts
of size $`d`$ and one of size $`t`$. The short part comes from the unique
block through $`P\cup\{z\}`$. Their $`p`$-subsets give exactly $`R(N)`$
edges in the link of the $`r`$-shadow. Each surviving $`i`$-set still
belongs to just one block, so both shadows satisfy their respective caps.
All these $`r`$-sets are cliques of the $`(i+1)`$-shadow, and the bound
leaves room for no more.

Conversely, suppose $`b=t`$, $`r\lt k`$ and equality holds. Thus
$`3\le p\le t`$. In any link above, deleting **any** $`C_v`$ gives
```math
 h_v\ge R(N)-R(N-c_v)\ge\binom{c_v}p.
```
The sum inequality forces equality throughout for every $`v`$. A size
$`0\lt c_v\lt t`$ would split the last part of size $`t`$ into two
nonempty parts, losing at least one mixed $`p`$-set. Thus every $`B(I)`$
has size $`k`$ or $`k-1`$, and all $`r`$-sets through $`I`$ inside $`B(I)`$
belong to $`E`$.

Adapt [Kirsch and Radcliffe, Lemma 44](https://arxiv.org/pdf/2207.02336v2#page=15)
to these two sizes. If $`J`$ comes from $`I`$ by one exchange in $`B(I)`$,
then for each $`x\in B(I)`$ we can extend $`I\cup J\cup\{x\}`$ to an
$`r`$-set inside $`B(I)`$, since $`i+2\le r\le k-1`$. This edge puts
$`x`$ in $`B(J)`$. Now $`I\subseteq B(J)`$, so the reverse argument gives
$`B(J)=B(I)`$. Exchanges reach every $`i`$-set of the block. Hence the
distinct blocks cover each $`i`$-set exactly once and their $`r`$-shadow
is $`E`$.

Fix $`P`$ as above. Removing it from its incident blocks again gives a
partition. If $`u`$ parts have size $`d`$ and $`v`$ have size $`t`$, then
```math
 ud+vt=ad+t,\qquad u\binom dp+v\binom tp=a\binom dp+\binom tp.
```
The counts per point satisfy
$`\binom dp/d=\binom{d-1}{p-1}/p\gt\binom{t-1}{p-1}/p=\binom tp/t`$.
Thus the two equations force $`v=1`$. Adjoin the same new point $`z`$ to
every short block. Each $`P\cup\{z\}`$ is covered exactly once, and
coverage of all old $`i`$-sets is unchanged. This recovers $`S(i,k,n+1)`$.

For a clique family, every $`(i+1)`$-subset of a block extends to an
$`r`$-clique there and therefore belongs to $`H`$. Any extra edge would
have all its $`i`$-subsets in short blocks, since a full block already
uses all $`t`$ extensions. Fix $`i-1`$ points in the extra edge. Its two
remaining points must both belong to the unique short block through
those fixed points, a contradiction.

## The count on 48 points and its scope

Take $`i=2,t=5,r=4`$. Now $`47=7\cdot6+5`$, so each point lies in at most
$`7\binom63+\binom53=150`$ four-sets. This gives $`48\cdot150/4=1800`$,
where the incidence bound gave $`\binom{48}2\binom52/\binom42=1880`$.
Deleting one point of the affine plane over $`\mathbb F_7`$ leaves 48
full lines and shortens eight, giving $`48\binom74+8\binom64=1800`$.
For the [generalized star](blocks.md) with degrees $`(2,2,2)`$, the
pair support restriction suffices for avoidance since $`L_2=6`$.
The maximum proved here is for the restricted problem.

Run `python3 blocks_check.py` to reconstruct the lines with one point
deleted and compare all their four-sets with the four-cliques found by
enumerating every four-set of the remaining points. The [check](blocks_check.py)
counts 1840 triples, 120 pairs of degree four and 1008 of degree five.
Each point lies in 150 of the 1800 four-cliques.

At $`r=k`$ the bound and the deletion construction still apply. The
family is then an $`i`$-packing, and the bound uses the innermost floor of
[Johnson–Schönheim](https://arxiv.org/pdf/2410.22607v2#page=2).
The converse can fail. For $`i=2,k=4,n=15`$, deleting a point from the
affine plane of order four leaves five disjoint triangles of uncovered
pairs. Colbourn and Ling constructed a maximum packing whose uncovered
pairs form a Hamilton cycle (see [Chang, Dukes and Feng, p. 2](https://arxiv.org/pdf/1905.12151#page=2)).

## Lean correspondence

The cap index $`i`$ above is written `i+1` in the general link statements.
[Singleton charging](StarNeighborhood.lean) and [deletion](StarRounding.lean)
give `ShortLinks.rank_one`. [Link counting](StarResidual.lean) gives
`ShortLinks.rounded_bound`. [Point deletion](StarDeletion.lean) proves
`IsSteiner.deleted` and `IsSteiner.deleted_cliques` including $`r=k`$.
[Reconstruction](StarRigidity.lean) proves `punctured_iff` and
`punctured_cliques_iff` for $`r\lt k`$ and $`b=t`$. The two
[48-point maxima](StarFortyEight.lean) are `forty_eight_links` and
`forty_eight_cliques`, using `Fin 49` with zero excluded.
