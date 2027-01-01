# Coupling the nine-point frames to adjacent sizes

Use the [frame notation](frames.md). Every band moment includes the indicator of that band and of passing. The proof uses Krystian Boruszewski’s [catalogue of minimal blockers](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md) and his [parity example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/exterior-nine.md).

## Blockers and nonblockers

On a passing nine-point frame take the family of triples with $`B=1`$ and let $`b`$ be its size. A blocker meets every partition of the nine points into triples. There are 280 such partitions, ten through a given triple, so blockers have $`b\ge28`$. A nonblocker misses at least one partition and hence has $`b\le81`$. Keep one band for all nonblockers, the three [earlier blocking bands](../order-39/frames.md#the-nine-point-obstruction) at sizes 28–33, 34–39 and 40–84, and a separate band removed from the last one for the parity blockers below. The indices for nonblocking and parity frames in [nine.py](nine.py) are 0 and 85.

Within each band use nonnegative masses on the possible sizes. These give the mean and mean square of $`b/84`$. The latter is $`H_0(B,B)`$. Use the same Gram matrices, binary identities, nonnegative fields and products as before, including multiplication of the range endpoints for $`b`$ by each nonnegative field. Also multiply $`27-U\ge0`$ by $`U-B-E+D`$. Adding the band moments recovers the passing moments.

Let $`P,\beta,\gamma`$ be the band mass, mean of $`B`$ and its product on disjoint arguments, all with the same weight. Let $`w=p`$ in the nonblocking band, zero elsewhere. The four masses with 0, 1, 2 and 3 bad parts in a uniform subdivision are respectively

```math
 w,\quad 3(P-2\beta+\gamma-w),\quad
 3(3\beta-P-2\gamma+w),\quad P-3\beta+3\gamma-w .
```

This follows by counting bad parts and ordered pairs of bad parts. A win has zero bad parts since each proper cut has a side with one hub part. Thus $`P\le280p`$ on the nonblocking band.

On blocking bands the mean of $`B`$ at intersection one with any given triple is at least a third. Indeed a uniform partition into three parts meeting that triple once each still has a bad part. Multiply by any of the nonnegative fields on the given triple.

## The catalogue and two special families

Apply the [pivot enumeration](../order-39/frames.md#the-nine-point-obstruction) to minimal blockers through size 42, using the 6,428 leaves at the pinned revision. Every blocker in this range contains such a family. For degrees $`d_x`$ on points and $`d_e`$ on pairs use

```math
 84^2 H_1(B,B)=\sum_x d_x^2-b^2,\qquad
 756 L_2(B,B)=\sum_e\binom{d_e}2
```

on each frame. The second equality counts ordered triples of intersection two in both orders. For a minimal family extended by further triples, relax the three increments per triple to arbitrary unit increments. Assign each to a least current degree. This minimizes the corresponding sum by exchanging increments. Use this separately for points and for pairs and take minima over the leaves. Keep also the [earlier pair bounds](../order-39/frames.md#the-nine-point-obstruction), including $`9b-216`$ from $`\binom d2\ge3d-6`$ for large sizes.

For $`b\le33`$ on a blocking band the catalogue guarantees all 28 triples through a centre. As in the earlier proof, pick one such centre on the frame alone. Let $`S`$ indicate triples containing it. Use $`SD`$ and $`Z=SE`$ to split the corresponding nonnegative fields. Intersections with the centre give the degree-zero and degree-one contributions for $`S`$.

On every passing nine-point frame the nine possible root mates supply at most three ordinary edges each. Four would close the entire hub with the root, so the exterior would fail. Thus there are at most 27 immediate labels. At most eleven are on centre triples, three from its own root colour and one from each of the other eight. The sum of the squares of the loads on the eight pairs containing the centre is at most three times the sum of those loads. Each centre triple is counted twice on the diagonal, and each ordered pair with intersection two once off it. Hence

```math
 2 L_3(Z,Z)+18 L_2(Z,Z)\le6\mathbf E Z .
```

**Parity band.** Separate the family of all 40 triples meeting a fixed five-set $`S`$ oddly. Each subdivision has an odd number of hits. Every member is essential, since its complement can be split into two triples both meeting $`S`$ evenly. Its point degrees are 12 on $`S`$ and 15 elsewhere, so the test recovers $`S`$. The squared-degree excess is 20 and the pair sum is 150. Six pair degrees are five and thirty are three, so the latter sum increases by at least nine per added triple. Include extensions at sizes 41 and 42 with pair bounds 159 and 168. Outside this band at size 40 the two minima are 88 and 194.

Given a triple $`A`$ in this family, count triples $`C`$ meeting it in $`i`$ points by choosing the points inside and outside $`A`$ separately. The fractions with $`B(C)=1`$ are

| $`\lvert A\cap S\rvert`$ | $`i=0`$ | $`i=1`$ | $`i=2`$ |
| --- | --- | --- | --- |
| 1 | $`2/5`$ | $`23/45`$ | $`4/9`$ |
| 3 | $`3/5`$ | $`7/15`$ | $`1/3`$ |

For a field $`G`$ supported on $`B`$ write $`g=\mathbf E G`$ and $`L_i=L_i(B,G)`$. Consequently

```math
 20L_0+90L_1=54g,\qquad 5L_0+9L_2=6g,\qquad
 J(G)=5L_0-2g ,
```

where $`J`$ restricts the mean to triples contained in $`S`$. Use the identities for $`B,E,D,U,M`$ and restrict the nonnegative combinations supported on $`B`$ to each orbit. Of the 84 triples, ten lie inside $`S`$. Each of the five possible mates supplies at most two labels there. Triples with two or more labels cannot share a pair. Three such triples require at least six points by inclusion and exclusion, so at most two occur there. This bounds the sum of $`E-D`$ inside $`S`$ by four.

## Which side uses the exterior triple?

For the split from twelve to nine, retain the choice of distinguished exterior triple within each band. Use the [child pass matrices and inequalities](frames.md#moving-a-triple-into-the-exterior) separately in each band, then sum the products back to those on all child passes. The band is determined by the child alone. Consequently the distinguished triple is uniform among its exterior triples and averaging $`V`$ gives $`(U+M)/2`$, also in products with any unmarked child field. In the parity band, $`X,Y`$ are supported on $`B`$, so the orbit identities and restrictions apply to them too.

For the split from nine to six, take triples $`A,C,T`$ uniformly with $`\lvert A\cap C\rvert=i`$ and $`T`$ disjoint from both. In each band put

```math
 Q_i(G)=\mathbf E[G(A)B(C)(1-B(T))],\qquad G=B,E,D,U,M .
```

Write $`g,L_i`$ as above. In every band $`Q_3=g-L_0`$ and $`Q_0(B)`$ is one third of the mass of subdivisions with two bad parts. In the parity band, count choices of $`C,T`$ by their intersections with the five-set. For the two orbits the factors multiplying the respective restricted means of $`G`$ are

| $`\lvert A\cap S\rvert`$ | $`i=0`$ | $`i=1`$ | $`i=2`$ | $`i=3`$ |
| --- | --- | --- | --- | --- |
| 1 | 0 | $`1/3`$ | $`4/15`$ | $`3/5`$ |
| 3 | 0 | $`4/15`$ | $`2/15`$ | $`2/5`$ |

Thus $`Q_0=0`$, $`Q_1=7g/15-L_0/3`$ and $`Q_2=8g/15-2L_0/3`$ there. In the other bands take each of the nonnegative combinations supported on $`B`$. The two binary variables give $`0\le Q_i\le\min(L_i,g-L_0)`$ and $`Q_i\ge L_i-L_0`$. By swapping $`C,T`$ we have $`2Q_0\le g`$. On blockers we also have $`Q_1+Q_2\ge g-L_0`$. When $`B(T)=0`$, at least one of $`C`$ and its complement in the six remaining points is bad.

Sum over bands. For $`G=B,E,D,U`$ the sums equal the six-point child products of $`X,E,D,V`$ with $`X`$ at intersection $`i`$. There are eight exterior triples before the split. In the remaining six-point hub the other side is the complement, giving

```math
 9 L_i(M',X)=8\sum_{\mathrm{bands}}(Q_i(M)-Q_{3-i}(M))
       +\sum_{\mathrm{bands}}(Q_i(U)-Q_{3-i}(U)).
```

These are the links in [arms.py](arms.py).

## Simultaneous subdivisions

[The finite counts](masks.py) keep a common subdivision when comparing several possible choices of the new exterior triple. All masses are unconditional probabilities of particular passing events.

**Four parts.** Subdivide a passing twelve-point hub uniformly into four labelled triples. Keep four bits $`x_a=B(a)`$ and three bits $`y_{ab}=B(a\cup b)`$, equal on complementary pairs. Put the $`f`$ bad triples first by relabelling and index the three pairings by the bitwise exclusive OR of the two labels in $`0,1,2,3`$. Write $`g`$ for the number of bad pairings. For every $`a`$ with $`x_a=0`$ the remaining child passes. For its three parts $`b`$ the fields are $`X_b=x_b`$, $`Y_b=y_{ab}`$ and $`B'_b=X_b\lor Y_b`$.

Use nonnegative masses on the resulting profiles. The expectations of $`1,f,g,f(f-1),g(g-1),fg`$ are respectively the parent pass mass, four times the mean triple bit, three times the mean six-set bit, twelve times the disjoint triple product, six times the six-set product at intersection three and twelve times the triple and six-set product at intersection three. For the last entry orient the pairing to include the triple.

Over the retained children count $`\sum_b X_bY_b`$ and the numbers of children with zero and with two bad parts. Their expectations are twelve times the child diagonal product, $`4p`$ and four times the two-hit mass computed above. Sum the six products from $`X,Y,B'`$ over ordered distinct remaining parts and retained children. Their expectations are 24 times the corresponding disjoint products. These 15 counts give 22 different profiles.

**Five parts.** On a passing fifteen-point hub keep all five single bits and ten pair bits. Again put the bad singles first. For $`x_a=0`$ the child single bits at $`b`$ are $`x_b\lor y_{ab}`$ and its pairing bits at $`bc`$ are $`y_{bc}\lor y_{de}`$, where $`d,e`$ are the remaining two parts other than $`a,b,c`$. This uses the complementary representative of the parent cut.

Count singles, pairs, ordered distinct singles, single with pair containing or avoiding it, and ordered distinct pairs meeting or disjoint. The multipliers of the corresponding moments are $`5,10,20,20,30,60,30`$. As before the child products have multipliers 20 on the diagonal and 60 off it. Also sum $`X`$ or $`Y`$ times each child pairing bit, orienting the pairing to include the triple. The multiplier is $`5\cdot4\cdot3=60`$. For each of the 22 profiles count the children of that profile. Its expected count is five times the corresponding four-part mass, since removing a uniform labelled part and requiring child pass gives exactly the same weighted experiment. Grouping the $`6\cdot2^{10}`$ possibilities by all these counts leaves 527 profiles.

[An independent enumeration](check_profiles.py) starts with every labelled pattern, without putting the bad parts first, and compares the resulting columns.
