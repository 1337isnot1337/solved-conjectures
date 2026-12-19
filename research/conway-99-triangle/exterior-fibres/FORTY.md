# Reconstruction from the common forty rows

**Partial theorem for [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** Take two different triangles through a point. Let $W$ be the intersection of their two 60-point exteriors and $X,Y$ the two differences. Supply only the partition into $W,X,Y$ and the two matrices

```math
Z=A[W,W],\qquad F=A[W,X\cup Y].
```

Both matrices are 40 by 40. If $`\mathop{\mathrm{rank}}_{\mathbb R} F\ge37`$ then the full graph and marked triangles are determined up to a unique isomorphism fixing the supplied points, provided a completion exists. The input omits **all** edges within $`X\cup Y`$.

The [two-exterior theorem of c9915](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#two-exteriors-without-a-rank-hypothesis) has no rank assumption and includes $`A[X,X],A[Y,Y]`$ in the input. We use its recovery of the common rows. The extra work is to handle changes of the two omitted blocks. We require no projective transport, lattice minimum, connected shell, grid or symmetry. We have no proof that some pair attains the rank threshold.

## Notation and inputs to the comparison

The common point $o$ has fourteen neighbours called anchors. These form seven mate pairs. The two selected pairs are the other points on the marked triangles. Call the ten ordinary anchors $L$. Each of the 84 nonneighbours of $o$ has a label consisting of its two anchor neighbours. Every nonmate pair occurs once, by the common-neighbour equation. The 84 points split by label as follows.

- $W$ has the 40 ordinary pairs.
- $X$ has one ordinary anchor and one anchor of the first selected pair. $Y$ uses the other selected pair in place of the first. Write $`\Omega=X\cup Y`$.
- $C$ has the four corners using both selected pairs.

Write $b_v$ for the column of contacts with $W$ of a point $v$ outside $W$. We detail which parts of the [prior proof](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#recovering-the-ordinary-stars-and-the-four-corner-columns) apply with the smaller input.

**The ordinary stars.** The matrix $`12I+2J-Z-Z^2-FF^\mathsf T`$ is the sum of $`b_v b_v^\mathsf T`$ for $`v\in L\cup C`$. The other five missing columns vanish. Its star recovery uses only this Gram matrix. Hence both completions agree on the columns for $L,C$, and on the mate pairs in $L$. Write $`G=A[W,L]`$. Columns of $G$ have weight eight and pairwise overlap at most one.

**Corners.** For $`p\in\Omega`$ let $q_p$ count its corner neighbours. Its degrees to its own class, the other class and $W$ are $`2-q_p,4-q_p,6+q_p`$ by counting common neighbours with the selected anchors. Thus $q_p$ is already known. Put $`U=L\cup C\cup\Omega`$. For every $`v\in U`$ the equation with $W$ is

```math
\sum_{u\in U,\ u\sim v} b_u=2\mathbf1-b_v-Zb_v .
```

The [corner argument](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#corner-rows-cannot-change) compares these sums for each $`v\in C`$. Its only use of edges within $`\Omega`$ is to count previously used common neighbours in one graph. No edge there is required to agree across the two graphs. All corner contacts in $U$ are therefore fixed.

**Label changes.** Each $`z\in L`$ sees a set $S_z$ of four points in $`\Omega`$, one per selected anchor. The above equation gives the same sum of columns for the old and new sets. If the sets differ they are disjoint. One or two replacements cannot cover a column of weight at least six. For three replacements some class has two deletions and two additions. Each addition there shares an old selected anchor with one deletion, leaving at most five common $W$ entries in total with the three deletions. This is exactly the first step of the [ordinary-label argument](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#ordinary-labels-cannot-change).

In particular every column of $F$ has weight at least six, and any two distinct columns have overlap at most two. The vector $`d=\mathbf1_X-\mathbf1_Y`$ lies in its kernel. Indeed each point of $W$ sees four points using each selected pair, counting its corner neighbours in both totals.

## Two compatibility equations

Let $M$ be the ordinary label matrix on $`\Omega`$, one unit entry per row and four per column. Let $H$ be adjacency within $`\Omega`$. Use primes for a second completion and put

```math
R=M'-M,\qquad K=H'-H .
```

Since the corner rows agree, the preceding equations at $L$ and at $`\Omega`$ give

```math
FR=0,\qquad FK=-G R^\mathsf T . \tag{1}
```

Every row of the symmetric hollow matrix $K$ loses as many neighbours as it gains, at most six of each. If $p$ changes ordinary label from $i$ to $j$, then the added neighbours must cover $b_i$ except for its overlap with $b_j$. At most two entries per added column can be covered. At least four neighbours must be added, and at least four lost. Two identical nonzero rows of $K$ with at least three losses are impossible, as the corresponding points would have three old common neighbours.

Form the directed multigraph on changed ordinary labels with an arc from the old to the new label of each relabelled point. Each changed label has four outgoing and four incoming arcs by disjointness of the old and new stars. Let $B$ be the set of relabelled points. If $`m=\mathop{\mathrm{rank}}R`$ and $s$ labels change, then $m$ is $s$ minus the number of weak components of this multigraph. This follows by taking the kernel on the label coordinates, where the values must be constant on components. Thus $`s\le2m`$ and $`\lvert B\rvert=4s\le8m`$.

As $`\dim\ker F\le3`$, initially $`m\le3`$. Hence $d$ is outside the column space of $R$ by its full support. This gives $`m\le2`$.

## No label change

Suppose $`m=0`$. Then $`FK=0`$. Three columns of $K$ together use at most 36 positions, so cannot span $d$. Thus $K$ has rank at most two. Any nonzero row loses at least three neighbours, since a lost column of weight at least six has to be covered by the added columns.

If $`K_{ij}\ne0`$ then the two corresponding rows span the row space. By the zero diagonal, every row with nonzero entry in column $i$ is proportional to row $j$. Indeed such a row cannot have nonzero entry also in column $j$, as the three-point principal determinant would be nonzero. At least six rows are therefore equal to row $j$ up to sign. Two coincide, a contradiction. Hence $`K=0`$.

## One-dimensional label change

The only case is a swap of the two four-point stars of labels $i,j$. Let $a$ be their difference of indicators. Then $`Fa=0`$.

**The kernel on these eight columns is just the span of $a$.** The common sum of the four columns on either side has entries at most two, by the equation with the ordinary anchor. Its squared norm is at most 28 by taking the cross product of the two sums. The sixteen pairs have overlap at most two each and four share a selected anchor. Since its coordinate sum is at least 24, at most two coordinates have value two.

Join a point on the first side to one on the second when they occur at a coordinate of value one. Each point occurs at least four times in such coordinates and needs at least two distinct neighbours. Disconnection would therefore give two components with two points on each side. Then each point could occur only four times at single coordinates, so all eight points would have to use both double coordinates. Each double coordinate uses only four points. This proves connectivity, and the equations at single coordinates force any kernel vector on these eight points to be a multiple of $a$.

For $`p\notin B`$ the column $`K_{\cdot p}`$ lies in $`\ker F`$. Together with $a$, any two such columns use at most 32 positions, so the span of all these columns and $a$ has dimension at most two. Restricting off $B$ kills $a$. Thus the principal block off $B$ has rank at most one and vanishes by symmetry and hollowness. Each such column is now supported on $B$, hence proportional to $a$. A nonzero multiple would lose all four neighbours of one old star, contrary to the common-neighbour bound with that anchor. All these columns vanish.

On $B$, the columns $`K_{\cdot p}/a_p`$ have the same image under $F$ by (1). Thus their differences are multiples of $a$. Dividing also row $q$ by $a_q$, the resulting matrix has entries of the form $`u_q+v_p`$. Symmetry and the zero diagonal force it to vanish. This contradicts the required four losses at each relabelled point.

## Two-dimensional label change

Here $`\ker F=\mathop{\mathrm{im}}R+\mathbb R d`$. For $`p\notin B`$ the column $`K_{\cdot p}`$ lies in $`\mathop{\mathrm{im}} R`$. Otherwise it would be nonzero on all points outside $B$, at least 24. For any $v$ perpendicular to $`\mathop{\mathrm{im}}R`$, the vector $Kv$ consequently vanishes off $B$ and by (1) belongs to $`\ker F`$. Thus $`Kv\in\mathop{\mathrm{im}}R`$. Equivalently there is a matrix $T$ with

```math
K=RT^\mathsf T+TR^\mathsf T .
```

Indeed if $P$ is orthogonal projection onto $`\mathop{\mathrm{im}}R`$, then $`(I-P)K(I-P)=0`$. Split $PKP$ equally between the two terms and use the other two blocks directly. In particular the row $T_p$ is orthogonal to $R_p$ by the zero diagonal, so entries between proportional nonzero rows of $R$ vanish.

**Two disjoint swaps.** A column outside $B$ is a linear combination of the two disjoint star differences. Any nonzero term would again lose four neighbours of one old star. So all changes are between the two eight-point groups. At least four losses and four gains force every cross entry to be a sign. On the two groups write the nonzero rows of $R$ as a fixed difference of coordinate vectors per group, times signs $a_p,b_q$. Then $`K_{pq}/(a_p b_q)`$ has the form $`u_p+v_q`$. If both lists varied there would be at least three different sums. One list is therefore constant, giving repeated rows of $K$ up to sign throughout one group, impossible.

**Three changed labels.** A column outside $B$ is given on each transition by new minus old potential on these three labels, since it lies in the image of $R$. If the maximum potential is unique, all four outgoing arcs there give losses, impossible. Thus for a nonzero column two maxima tie and there is a unique minimum. The minimum determines the whole column since the potential difference is one. There are at most three such columns outside $B$ as repetitions are impossible.

Number the labels cyclically modulo three. Group the points in $B$ by the missing label $i$ in their transition. Each group has size four since each label occurs at eight of the twelve points. For a point $p$ in group $i$ write $`R_p=\sigma_p(e_{i+2}-e_{i+1})`$ with $`\sigma_p=\pm1`$. Up to adding a constant on these three labels, $`T_p=\sigma_p t_p e_i`$ there by the zero diagonal. Between different groups the entry $`K_{pq}`$ is therefore $`t_p-t_q`$ up to a sign. Within one group it is zero.

In any one group, equal $t_p$ and equal sign would give identical rows of $K$, including on the outside columns. Thus each group has at least two values of $t$. All differences across groups are in $`\{-1,0,1\}`$. Consequently the values lie in a common translate of the integers and each group has the same two consecutive values. Indeed an extreme gap of two within one group would force every other group to be constant, and a larger gap is impossible. Each value occurs twice per group since there are just two signs. Each row in $B$ now has only four nonzero entries on $B$ and at most three off it. This is fewer than eight, the final contradiction.

## Completion and limits

Having recovered $H$, we know the two entire aligned exteriors, so the [unique extension step](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#last-edges-and-unique-extension) applies. Equivalently subtract known common-neighbour contributions on the 84 outer points to recover the Gram of their two-anchor labels. The full stars of size twelve are the large cliques of intersecting pairs. Missing pairs identify mates. The supplied point classes distinguish the two selected axes.

For a direct finite search let $`t=\dim\ker F`$, and choose $t$ positions of $`\Omega`$ whose deletion leaves independent columns. For fixed corner rows, the ordinary-label equations require trying at most $`10^t`$ label assignments at those positions. Once these contacts are fixed, trying the $`\binom t2`$ edges among those positions suffices for the symmetric unknown $H$. Indeed a symmetric difference with $`FK=0`$ and zero principal block there is zero. First its columns at those positions vanish by injectivity, then its remaining columns vanish by symmetry and injectivity. Enforce every input and check the whole binary, symmetric and loopless adjacency, all degrees and $`A^2+A=12I+2J`$ on the candidate.

This does not establish existence of any compatible $Z,F$, nor does it produce an arbitrary family of [89 signed rows](https://github.com/1337isnot1337/solved-conjectures/blob/1389b0b0721bac28e0d774da38cda401b780532f/research/conway-99-seven-code/LIFT.md). That criterion needs different input. See the [source record](SOURCES.md) for overlap. No independent mathematical review or formal verification.

### Parameter control

[The control script](overlap_control.py) checks the undifferenced equations behind (1), all column and row weights and the forced kernel vector on 440 pairs in [Djematene’s eight graphs](https://doi.org/10.5281/zenodo.25077279), using all 55 choices at vertex zero of each. Here the parameters are $`(243,22,1,2)`$, so the contact rectangle is 144 by 72. Exact ranks are 70 for all 55 choices in each of the first graph and its twin, and 71 for the other six graphs. The rank proof for each matrix uses modular pivots for a lower bound and explicitly checked integral kernel vectors for an upper bound. Run the script with NumPy and the original supplement ZIP as its argument. This checks the block equations on controls only. The 40-by-40 rank bound used in the theorem remains a hypothesis.

### Link to the two eigenspaces

There is a separate sufficient test for the rank condition, using data already recovered on $`W\cup L`$. Let $`k_+`$ be the dimension of the 3-eigenspace of $A$ supported on $W$, and $`k_-`$ the dimension of the negative eigenspace supported on $`W\cup L`$. Then

```math
40-\mathop{\mathrm{rank}} F
\le 2+k_++k_-
\le 2+\mathop{\mathrm{null}}(3I-Z)
     +\mathop{\mathrm{null}}(4I+A[W\cup L]).
```

Indeed put $`J_C=A[W,C]`$. The two selected pairs distinguish two sign vectors on $C$, according to which anchor occurs. They are independent. Each is sent by $J_C$ into the image of $F$ since a point of $W$ sees two neighbours using each selected anchor. Subtract the equations at the two anchors in the selected pair. Thus adjoining all four corner columns increases rank by at most two.

If $`F^\mathsf T x=J_C^\mathsf T x=0`$, then $x$ is centred, since $`4\mathbf1=A[W,X]\mathbf1+J_C\mathbf1`$. Extend it by zero. Its image under $`3I-A`$ is a negative eigenvector supported on $`W\cup L`$ or zero. The kernel of this map on these vectors consists precisely of the 3-eigenvectors supported on $W$. This proves the first inequality. The second follows by restriction. For the negative term restriction gives equality because $`4I+A`$ is positive semidefinite. This test handles the case in which the two displayed nullities sum to at most one. It gives no general bound proving that such a pair must occur.
