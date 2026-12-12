# Extensions of the square-minus-one construction

**Partial result on [Erdős 85](https://www.erdosproblems.com/85).** Write $f(n)$ for the least minimum degree forcing a four-cycle at order $n$. The known binary construction gives $`f(q^2-1)\ge q+1`$ for every power of two $q$. The question is whether $`f(n+1)<f(n)`$ for unbounded $n$. See [Walters et al., Section 5](https://zenodo.org/records/23519149) and the [scope and source check](RIGIDITY-AUDIT.md).

We classify **all** graphs sufficiently close to the construction, even with a small increase in the number of vertices and only a minimum-degree requirement. In this range the added vertices must occur in pairs. Thus a witness of minimum degree $q$ at order $`q^2`$ must be far from every labelling of that construction. This does not exclude a distant witness.

Throughout take $`q\ge16`$ and $`c=1/8000000`$. The constants are chosen for the proof.

## The general setting

Let $P$ be a symmetric zero-one matrix of row sum $q$ with distinct rows meeting in at most one point. Suppose its indices are split into groups of size $`g\le q`$, with two distinct rows disjoint precisely when their indices are in the same group. The number of indices is $`n=q(q-1)+g`$ by counting the other rows meeting a fixed one. Each row meets a group in at most one point, by symmetry. Consequently the leave $B$ in the [rigidity theorem](RIGIDITY.md) is a union of cliques and every entry of $PB$ is at most one. The theorem applies with $`\eta=1/2`$.

Let $T$ be any simple four-cycle-free graph of minimum degree at least $q$ on $`m\le n+cq`$ vertices, with at most $`cq^2`$ ordered losses from $P$ after padding and identifying labels as in that theorem. Use an identification minimizing losses. We know that $`m=n+t`$ with $`0\le t\le cq`$, and all old-old entries of $T$ are contained in $P$. Each old vertex loses at most as many old neighbours as it gains new neighbours. This counts deletion of a loop as one loss.

**Claim.** The old neighbours of each new vertex are all in one group. Different new vertices use different groups.

To prove this, fix a new vertex $a$ and let $Z$ be its old neighbours, of size $`s\ge q-t+1`$. For old $x$ let $d_x$ count its old losses. Each other new vertex has at most one common neighbour with $a$, so
```math
 \sum_{x\in Z}d_x\le s+t-1.
```
For a pair in $Z$ from different groups, the unique common old neighbour $w$ in $P$ must lose at least one of the two incidences. Charge the pair to one such loss $xw$. At most $t$ pairs are charged to it. Indeed $w$ retains at most one neighbour in $Z$ and loses at most $t$, including $x$. If $M$ is the largest group size within $Z$, counting the pairs gives
```math
 s(s-M)/2 \le t(s+t-1),\qquad M\ge s-3t>2t .
```

Take any point $z$ outside that largest group in $Z$, if one exists. Its common old neighbours with those $M$ points are distinct because points of one group have disjoint rows. At most $t$ of those neighbours lose their edge to $z$. Each remaining one loses the other incidence, so it must acquire some new neighbour. For each of the $t$ new vertices there is at most one common neighbour with $z$ in $T$. This gives $`M\le2t`$, a contradiction. Finally two subsets of a group of size at most $q$, both of size at least $`q-t+1`$, overlap in at least two points. This proves the claim.

## Classification for simple graphs at order $`q^2-1`$

Suppose $q$ is even, $`g=q-1`$ and $P$ has zero diagonal. There are $`q+1`$ groups. Between any two groups $P$ has a perfect matching, and each group is independent. Indeed, $P$ commutes with $`B+I`$, whose diagonal blocks are all ones. The vectors constant on each group form the image of this matrix, so $P$ maps them into the same space. Applying this to a group indicator shows each block has constant row sum, zero or one. The diagonal blocks cannot be matchings covering an odd number of vertices. The row sum $q$ now forces all other blocks to be perfect matchings.

**Classification theorem.** Under the above loss and order bounds, $t$ is even. Up to relabelling, the only possibilities are obtained by the following operation.

1. Choose $t$ distinct groups and partition them into pairs.
2. For each pair remove the perfect matching between its groups. Add two adjacent vertices, each joined to the entirety of its own group.

Indeed the claim gives disjoint groups for the new vertices. Each old vertex can lose at most one incidence. Each new vertex needs at least one new neighbour since its group has only $`q-1`$ points. If two new vertices are adjacent, every old matching edge between their respective old neighbourhoods must be deleted, or it closes a four-cycle. At most $t$ points of each assigned group are omitted from its corresponding neighbourhood. If a new vertex had two new neighbours, all but at most $`3t`$ points of its group would belong to its neighbourhood and have matching partners in both other neighbourhoods. There is such a point since $`q-1>3t`$. It would lose two edges. Hence the new vertices induce a perfect matching, forcing each old neighbourhood to be the whole assigned group. The forced deletions exhaust the allowed losses.

Conversely the operation always gives a simple $q$-regular graph. Two old points in the same group originally had no common neighbour and gain at most one. Those in different groups cannot gain one. An old point and a new vertex have at most one common old neighbour. If they also have a common new neighbour then the old point is in the paired group and the old matching edge was deleted, so there is no common old neighbour. Two new vertices have no common neighbour. Thus there is no four-cycle. The operation loses $`t(q-1)`$ ordered entries.

### The binary construction

On the nonzero vectors of $`\mathbb F_q^2`$ for $`q=2^k`$, join $x,y$ when $`\det(x,y)=1`$. This is symmetric in characteristic two and has no loops. Each row has $q$ points. Distinct multiples of one vector have no common neighbour and two linearly independent vectors have exactly one by solving the two equations. Thus the groups are precisely the nonzero parts of the one-dimensional subspaces.

At order $`q^2`$ the classification would require $`t=1`$, which is impossible whenever $`cq\ge1`$. To cover $`cq<1`$ as well, recall the even-degree regularity argument of [Walters et al., §5](https://zenodo.org/records/23519149). A vertex of degree at least $`q+1`$ would have exactly $`q+1`$ neighbours since its nonreturning two-edge walks have distinct ends. They would cover all $`q^2-1`$ other vertices, including every neighbour exactly once. The neighbours would thus induce a perfect matching on an odd number of points. So the target is regular, and each of the $q$ neighbours of the added vertex must lose an old incidence, giving more than $`cq^2`$ losses in this case. Under **any** injection of the old vertices into a graph of minimum degree at least $q$ at this order without four-cycles, more than $`cq^2/2`$ of the old undirected edges must be absent. The same conclusion holds for all odd $`1\le t\le cq`$.

## Two other consequences

### The affine model

For $`P_{(a,b),(x,y)}=1`$ exactly when $`y=ax-b`$ over a field of order $q$, the groups have size $q$ and are given by the first coordinate. There are $q$ diagonal ones, since $`2b=a^2`$ has $q$ solutions in either characteristic. A simple target at any order $`m\le q^2`$ cannot have at most $`cq^2`$ losses, by rigidity. In particular for $`q\ge2/c`$ it must omit more than $`cq^2/4`$ undirected nonloop edges of this model. This gives the exponent proposed in the [earlier draft](https://github.com/1337isnot1337/solved-conjectures/blob/16ef2bd7856667afd8a37ca1b68aeea6685e2f2f/research/erdos-85-four-cycle-threshold/QUADRATIC-EDIT.md).

### Deleting a Baer subplane

Let $`q=r^2`$ for an odd prime power $r$. In $`\mathrm{PG}(2,q)`$ take the orthogonal polarity for the quadratic form $`XZ-Y^2`$ defined over $`\mathbb F_r`$. Keep only points outside the subplane $`\mathrm{PG}(2,r)`$ and use incidence with polar lines for $P$, including loops. This gives $`n=q^2-r`$ points.

Every exterior point lies on exactly one extended subplane line. The conjugate point under the $r$-power map is different and the line through the pair is fixed, hence defined over the subfield (normalize one nonzero line coefficient to one). Two subplane lines meet in the subplane. Dually its polar line contains precisely one subplane point, so $P$ has row sum $q$. Two distinct exterior points have no common exterior neighbour exactly when their joining line is defined over the subfield, since the pole of the line is their unique common neighbour in the plane with loops. Thus the groups consist of the $`q-r`$ exterior points on each extended subplane line.

The absolute conic has $`q+1`$ points, $`r+1`$ in the subplane, by its parametrization $`[1:u:u^2]`$ and $`[0:0:1]`$. A line contains at most two of these points. Hence at least $`(q-r)/2`$ groups have a loop. A simple target must remove all loops. The affected points must gain new neighbours, requiring at least $`(q-r)/2`$ new vertices by the claim. This exceeds $`cq`$.

In particular any simple four-cycle-free target of minimum degree $q$ at **any** order at most $`q^2-r+cq`$ has more than $`cq^2`$ ordered losses from this looped model. For sufficiently large $r$ this includes every order up to $`q^2`$ and forces more than $`cq^2/4`$ missing undirected nonloop edges. No restriction was imposed on which old edges could be deleted or which new edges could be tried. This covers the entire interval of orders below the square relevant to a parity drop at odd degree $q$, for this particular model.
