# Comparing the 44 missing sites in the negative eigenspace

**A second sufficient condition for uniqueness.** Fix the [four corners and the 51 exterior sites](README.md), including their labels. Together call them $`Z`$. For each completion represent the sites by Euclidean vectors in dimension 44 with Gram matrix
```math
G=3I-A+J/9 .
```
Indeed $`G/7`$ is the orthogonal projector onto the $`-4`$ eigenspace. Identify the vectors of $`Z`$ by an isometry, possible since their Gram matrices coincide. Use $`u_i`$ in the first copy and $`u'_j`$ in the second.

**Theorem.** Suppose
```math
Y_{ij}=(u_i,u'_j)-1/9\in\mathbb Z
\quad\text{for every pair } i,j .
```
If the square has zero or one edge between opposite caps, the two sets of vectors coincide. Thus the isomorphism fixes the labeled corners and the entire exterior pointwise. With two opposite cap edges the only possible failure requires all forty ordinary sites in each copy to induce a triangle-free 5-regular graph and all forty to change.

The [51-site Smith test](GLUE.md) gives a sufficient condition on a completion to arrange this comparison, up to relabeling the square. The comparison theorem itself has no rank assumption.

## Which columns can change?

Match any site of one copy to a site with identical vector in the other. The matches are unique because each single copy has distinct vectors. They include $`Z`$ and preserve adjacency among matched vertices. Let $`T,T'`$ be the unmatched sets, each of size $`n`$.

A column $`y`$ of $`Y`$ has sum $`-11`$, sum of squares 23 and
```math
Ay=-4y-2\mathbf1
```
by centering, tightness and the eigenvalue equation. The same conclusions hold for the rows with the second adjacency. We use Yongxian Zhang's [marked coset profile calculation](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/marked-coset-shells/README.md#short-vectors-in-the-marked-coset). For completeness, an entry 3 certifies equality of the vectors by their norms. All unmatched columns are of two kinds.

* In the unit case there are six positive ones and seventeen negative ones.
* In the reflection case there is a single 2, three positive ones and sixteen negative ones.

The elementary enumeration uses $`\sum_i y_i(y_i+1)=12`$ and bounds each neighbor sum by the extreme fourteen entries at other sites. The extra profile of two twos and fifteen negative ones would give the two sites at least five common neighbors.

For a unit column the negative sites span at most two edges. Indeed, for positive and negative internal edge counts $`e_+,e_-`$, the neighbor sums give $`e_-=1+e_+`$. At negative sites the positive degree equals the negative degree plus two. Counting pairs of positive neighbors there gives at least $`17+4e_-`$ and at most $`30-e_+`$, so $`e_+\le1`$.

For a reflection column $`j`$ put $`a=u_k-u'_j`$ where $`k`$ has entry 2. Then $`a`$ has norm squared two, $`(a,u_k)=1`$, and all evaluations $`t_i=(a,u_i)`$ are integers. They form a $`-4`$ eigenvector of squared norm 14. We use the [signed Fano description](https://github.com/mxym/math/tree/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/short-support-packing). There are seven positive sites $`P`$ and seven negative sites $`N`$, all of absolute value one. Each side is independent, each site sees four on the other side, and each same-side pair has both common neighbors on the opposite side. Each external site sees at most one of each sign. Now
```math
y=(3I-A)e_k-t .
```
Its negative sites are the six other positives and the ten neighbors of $`k`$ outside $`N`$. The two groups have no joining edges by the same-side pair property. The ten contain exactly three edges, since the fourteen neighbors of $`k`$ are paired and four pairs touch $`N`$.

All such root vectors $`a`$ have integral pairings with one another by the cross product hypothesis. Distinct directions are orthogonal by Zhang's [orthogonality argument](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/maximal-marked-lattice/README.md#roots-of-the-enlarged-lattice). Indeed their evaluation dot product is seven times this integer. Its absolute value is at most four since three same-sign sites determine the whole Fano configuration. We use Zhang's [exclusion of three pairwise orthogonal configurations](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/README.md#three-orthogonal-fano-configurations-cannot-coexist). Hence at most two directions are available.

## Degrees and a bound of four

Take an unmatched vertex $`j`$ of the second copy with $`d`$ neighbors in $`T'`$. Of the seven pairs in its neighborhood at least $`7-d`$ pairs are entirely matched. These give edges among the negative sites of its column. Thus $`d\ge5`$ for a unit column and $`d\ge4`$ for a reflection column. The same reasoning applies in the other copy.

A cap has at most two neighbors on the 44-site boundary. It must be matched. Each ordinary site touching $`i`$ caps has boundary degree $`5-i`$ by the [fiber count](FOREST.md#the-witnesses). As the caps are now matched, every ordinary witness is matched as well. Unmatched sites are confined to ordinary sites touching no cap. Their internal degree is four or five.

In fact there are at most **four reflection columns**. Fix a direction and orientation $`a`$. For an occurrence write $`p,q`$ for the numbers of matched sites in $`P,N`$ respectively. The old center $`k`$ is unmatched because a matched row cannot contain a 2. Count incidences from the square to the fourteen signed sites. If $`f`$ corners are signed, the count is at most $`4f+2(4-f)`$. The signed corners consume $`2f`$ incidences themselves. Each signed unmatched site uses one further incidence, so at most eight signed sites are unmatched. Thus $`p+q\ge6`$. Summing $`y=(3I-A)e_k-t`$ over the matched sites shows that $`p-q`$ is the difference of the matched degrees of $`j`$ and $`k`$. Both degrees belong to $`\{9,10\}`$. Consequently $`p,q\ge3`$.

All $`q`$ matched negatives of the field must be neighbors of $`k`$, as otherwise the corresponding column entry would be positive on a matched site. Three common neighbors determine at most one center by the graph parameters. This fixes $`u'_j=u_k-a`$, giving at most one column for this orientation. Two antipodal pairs give the bound four. In particular, in each copy
```math
b=5n-2e(T)\le\min(4,n),
```
where $`e(T)`$ counts edges of the unmatched graph in the indicated copy. Indeed $`b`$ counts its degree-four vertices, all of which require reflections. It is also the number of boundary edges from unmatched sites to matched sites.

## Projecting off two sums

Let $`s,c,v`$ be the sums of the vectors of the four corners, the four caps, and $`T`$ respectively. Let $`h`$ count the opposite cap edges. These are the same in both copies because a matched cap is identified by its two corner contacts. On $`s,c`$ the Gram matrix is
```math
\frac19\begin{pmatrix}52&-56\\-56&124-18h\end{pmatrix}.
```
The two inner products with $`v`$ are $`-5n/9,4n/9`$. Also $`(v,v)=b-2n+n^2/9`$. Removing its projection onto these sums gives
```math
b\ge2n-\gamma_h n^2,\qquad
(\gamma_0,\gamma_1,\gamma_2)=(5/92,7/132,1/20).
```
With $`0\lt n\le 40`$ and $`b\le\min(4,n)`$, this requires $`n\ge35,36,38`$ respectively.

A matched vertex cannot have exactly one unmatched neighbor. The sum of all its neighbor vectors equals minus four times its own vector in each copy. Subtracting the common matched neighbors would give equal vectors for the remaining two sites, forcing a match.

* For $`h=0`$, a double witness sees just two caps and its own ordinary mate on the boundary. That mate must be matched. The mates are distinct and touch no cap, since double witnesses are isolated among witnesses. There are $`8-2\ell`$ single witnesses, $`\ell`$ doubles and these $`\ell`$ additional matches among the forty ordinary sites. Hence $`n\le32`$.
* For $`h=1`$ there are four single witnesses and no doubles. Thus $`n=36`$ would be necessary. The four witnesses have three ordinary neighbors apiece, and they span at most two edges by the [forest bound](FOREST.md). At least eight edges would lead to unmatched sites.
* For $`h=2`$ there are no witnesses. One or two matched ordinary sites would send at least five or eight boundary edges respectively into the unmatched set, impossible. The only option for a discrepancy is $`n=40`$, with all sites of degree five.

## The last alternative with two opposite cap edges

We show that in this alternative the graph on forty sites has no triangle. A triangle vertex $`k\in T`$ has three pairs of matched neighbors. Indeed at least three pairs are matched, and four would exceed the maximum of three negative edges. Its row has to be a reflection, with corresponding center $`j\in T'`$ given by the entry 2. Conversely the column for $`j`$ is a reflection centered at $`k`$.

Consider the row for $`k`$. Its three negative edges are all among matched sites, since it already uses three there. Each is a pair of neighbors of $`j`$ outside the row's signed support by the reflection description. Thus $`j`$ also has three matched pairs, and is itself in a triangle on the unmatched sites. Applying the same argument to the column shows that the three pairs at $`k`$ outside the signed support are all matched. The triangle pair at $`k`$ therefore has exactly one member in the negative side of the field of $`u_k-u'_j`$.

In each copy there are at most four triangle vertices by the reflection bound, hence at most one triangle since distinct triangles share at most one vertex. The three centers must consequently form the triangle in the second copy. Write $`a_i=u_i-u'_i`$ for the three differences after indexing these centers by the first triangle. For distinct triangle indices $`i,j`$,
```math
(a_i,u_j)+(a_j,u_i)=(a_i,a_j)
```
by equality of the corresponding edge products. Each term on the left is zero or minus one, and each index $`i`$ gives minus one exactly once among the other two indices. But the right side is even by orthogonality or parallelism. Summing over the three pairs would give $`-3`$ even. This proves the last assertion.

No existence, nonexistence, or unrestricted uniqueness conclusion follows here. In particular different full lattices across the same visible set could violate the cross product hypothesis.
