# Recognizing coordinates from two projected labels

[Conway 99, issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Binary incidence](README.md) · [Arithmetic checks](check_joint.py)

**Research result, 12 December 2026.** Suppose there is a strongly regular graph with parameters $`(99,14,1,2)`$. Write $`A`$ for adjacency and $`B`$ for its 99 by 231 point-triangle incidence matrix. Form the two sets of integral columns

```math
\begin{aligned}
\mathcal P&=\{p:Ap=-4p-2\mathbf1,\quad p^\mathsf Tp=23\},
\\ \mathcal Q&=\{q:Aq=3q+2\mathbf1,\quad q^\mathsf Tq=30\}.
\end{aligned}
```

Write $`p_i^*=(3I-A)e_i`$, $`q_i^*=(4I+A)e_i`$, and let $`c_i`$ denote the indicator of vertex $`i`$ and its fourteen neighbors. For $`(p,q)\in\mathcal P\times\mathcal Q`$ put

```math
x=p+q,\qquad t=B^\mathsf T x,\qquad
z=Bt=3p+10q .
```

**Theorem.** The following tests all pick out exactly the 99 pairs $`(p_i^*,q_i^*)`$.

1. Precisely seven of the 231 entries of $`t`$ are odd. This is the minimum.
2. On every triangle the least nonnegative residues of $`t`$ modulo two and three coincide.
3. For some $`i`$, on any specified 86 of the 99 point positions, the binary residues of $`p`$ and ternary residues of $`q`$ both agree with $`c_i`$. Equivalently, $`z\equiv c_i\pmod6`$ at those positions.
4. The binary reductions of the two labels have Hamming distance at most one on any specified 88 positions. This last test uses a finite [integer check](check_parity.py).

In test 3 a wrong pair for a fixed $`i`$ differs from $`c_i`$ on at least 14 positions. The only possible equality cases come from a norm-14 eigenvector on one side, as specified below.

The conclusion holds if the binary point kernel is zero, and also if the only ternary line-sum colorings are constants. No symmetry, seven-rank or choice between the translated minima $`178/9`$ and $`196/9`$ is assumed. Norms in this note are squared norms.

## What the pairs encode

The identity $`A^2+A=12I+2J`$ gives $`p_i^*\in\mathcal P`$ and $`q_i^*\in\mathcal Q`$. For arbitrary labels the sums are $`-11`$ and $`18`$. Centering puts the labels in orthogonal eigenspaces, so $`p^\mathsf Tq=-2`$, $`\sum x_i=7`$ and $`x^\mathsf Tx=49`$. Also $`Ax=3x-7p`$. Thus $`x=7e_i`$ forces the stated pair.

The [seven-frame theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/FRAMES.md) uses the additional conditions $`p\bmod7\in 3\mathbf1+C_7`$ and $`q\bmod7\in4\mathbf1+C_7`$, where $`C_7=\mathop{\mathrm{im}}_{\mathbb F_7}(I+2A-J)`$. With these conditions the sums $`x`$ are precisely the numerators oriented to have sum seven of the norm-seven vectors in $`(C_7+7\mathbb Z^{99})/\sqrt7`$. We allow the larger sets above. If $`Y_-,Y_+`$ are $`\sqrt7`$ times the restricted spectral projectors, the two contributions on a triangle with indicator $`b`$ can be read directly as

```math
p^\mathsf T b =
\left(\frac{p+\mathbf1/9}{\sqrt7},Y_- b\right)-\frac13,\qquad
q^\mathsf T b =
\left(\frac{q-2\mathbf1/11}{\sqrt7},Y_+ b\right)+\frac6{11}.
```

So the first two tests can be applied to paired triangle projections without knowing which vertices are on the triangles. Test 3 uses the point Gram $`G=BB^\mathsf T=7I+A`$. It uses only the values of the two labels and the chosen entries of the proposed closed neighborhood.

## Coordinate ranges

For every $`i`$ the inner products with the standard labels are $`7p_i+2`$ and $`7q_i+2`$. In particular

```math
\|p+p_i^*\|^2=50+14p_i,\qquad
\|q+q_i^*\|^2=64+14q_i .
```

The sums of these vectors are $`-22`$ and $`36`$. An integral vector has norm at least the absolute value of its sum. If $`p_i=-2`$ or $`q_i=-2`$, equality would hold, yet the entry at $`i`$ would be $`1`$ in a nonpositive vector or $`2`$ in a binary vector. Hence both lower bounds are $`-1`$. The budgets

```math
\sum_i p_i(p_i+1)=12,\qquad
\sum_i q_i(q_i-1)=12
```

give upper bounds three and four. Either upper bound forces its standard label by the inner product formulas. The positive mass of $`p`$ is at most six, and there are at most 17 negative sites of $`p`$ and six of $`q`$. Two entries of $`p`$ cannot both equal two. Each would need at least ten negative neighbors, while their common neighborhood has size at most two.

For a triangle $`T`$ let $`p_T,q_T`$ be the sums of the three corresponding entries. Each outside site sees at most one vertex of $`T`$. The sums over the 36 outside neighbors are therefore $`-6p_T-6`$ and $`q_T+6`$ respectively. The first lies between $`-17`$ and six, so $`-2\le p_T\le1`$. If $`q_T\ge7`$, the three entries use at least ten units of the second budget by convexity. There is at most one negative site outside, so the outside neighbor sum is at most $`18-q_T+1`$, too small. Thus $`-3\le q_T\le6`$.

## Test 1. Minimum binary weight on triangles

Put $`h=t\bmod2`$, lifted as a binary column. Then $`Bh\equiv p\pmod2`$. By the first budget the number of odd entries of $`p`$ is 15 for a standard label, 19 for one with a doubled entry and 23 otherwise. In fact the nonstandard possibilities have respectively three or six entries equal to one, together with 16 or 17 negatives. Consequently $`3\lvert h\rvert\ge15`$. Since

```math
t^\mathsf T t=x^\mathsf T(3p+10q)=343 ,
```

the weight $`\lvert h\rvert`$ is three modulo four. It is at least seven.

Suppose equality holds. The case of 23 odd sites is excluded. For 19 odd sites, writing $`p^{(2)}`$ for the binary parity vector, we have $`Bh=p^{(2)}+2e_j`$ since the left side sums to 21. This gives

```math
\sum_{T:h_T=1} p_T=-13+2p_j\le-9 .
```

Among the 21 incidences at most two are at even sites of $`p`$. Each selected triangle having sum $`-2`$ uses at least one such incidence. The lower bound $`-2`$ on each sum now gives a total of at least $`-9`$. Equality needs $`p_j=2`$ and two triangles of sum $`-2`$. But both even incidences are at $`j`$, and a triangle through that site has nonnegative sum.

Therefore $`p=p_i^*`$. Every neighbor of $`i`$ must be covered by the seven selected triangles because $`Bh\equiv c_i\pmod2`$. A triangle covers at most two neighbors, and one covering two must contain $`i`$ by uniqueness of the common neighbor of adjacent points. Thus $`h=B^\mathsf T e_i`$. It follows that $`q\bmod2`$ differs from $`Ae_i`$ by an even set $`S\in\ker_2 B^\mathsf T`$.

If the kernel is zero, there is no difference. Otherwise suppose $`S`$ is nonempty of size $`s`$. The [even-set calculation](README.md) gives $`s\ge36`$, seven neighbors in $`S`$ at each site of $`S`$, and a nonnegative integral column $`u=(A-7I)\mathbf1_S/2`$. Applying $`A`$ gives

```math
Au=s\mathbf1-22\mathbf1_S-8u .
```

If $`i\in S`$, then $`\lvert N(i)\mathbin{\triangle} S\rvert=s`$. Outside $`S`$ we have $`u_i\le s/8`$ and

```math
\lvert N(i)\mathbin{\triangle} S\rvert
=14+s-4u_i\ge14+s/2\ge32 .
```

Either value exceeds the maximum of 30 odd sites of $`q`$. Hence $`q\equiv q_i^*\pmod2`$. Now $`q_i`$ is zero, two or four. At zero, $`(q+q_i^*)/2`$ is integral of sum 18 and norm 16, impossible. At two, $`(q-q_i^*)/2`$ is integral of sum zero and odd norm seven, also impossible. We are left with $`q=q_i^*`$.

## Test 2. Agreement across two primes

The possible values of $`t_T=p_T+q_T`$ lie in $`[-5,7]`$. If the residues coincide, they belong to $`\{0,1\}`$ modulo six. The only negative possibility is $`-5`$, requiring $`p_T=-2,q_T=-3`$. Choose a vertex $`j`$ in this triangle at which both entries are $`-1`$. The seven triangles through it have total $`z_j=-13`$, requiring at least three negative triangles. Each of these has all three $`q`$ entries negative. They would use at least seven distinct negatives, a contradiction.

Thus $`0\le t_T\le7`$. We have $`\sum_T t_T=49`$ and $`\sum_T t_T^2=343`$. Equality in $`t_T^2\le7t_T`$ holds for every term. There must be seven sevens, and test 1 applies. Alternatively, $`B^\mathsf T`$ is injective modulo seven by [the incidence quotient proof, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/b1a4da48cd1d4b9adb5899cbadc811e13db9d210/research/conway-99-modular-incidence/PROJECTIONS.md). It follows that $`x`$ is a multiple of seven. Its sum and norm force $`x=7e_i`$.

## Test 3. Separation on points

For a fixed $`i`$, the residues of $`z`$ reduce to those of $`p`$ at two and $`q`$ at three. Both standard labels reduce to $`c_i`$ in their respective fields. We prove that a different label on either side gives Hamming distance at least 14 from $`c_i`$. In the following argument the subscripts on $`p`$ and $`q`$ denote entries, and stars distinguish the standard columns.

### The level-14 supports

We use two known descriptions of integral eigenvectors of norm 14.

* At eigenvalue $`-4`$, the two sign classes are independent sets of seven vertices joined by the complementary Fano design. Inside the support all degrees are four. Every outside point sees at most one of either sign, by exhaustion of the common-neighbor counts. See [Davis's proof](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/shortest_vectors.md).
* At eigenvalue three, each sign induces the graph on $`0,\ldots,6`$ with edge list $`01,02,03,04,12,34,15,35,26,46,56`$ in two-digit notation. The two copies are joined just at their centers $`0`$. See [the positive lattice](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md) and the [support proof](https://github.com/1337isnot1337/solved-conjectures/blob/49b85027129e19d900ddb71be013161f1d91ba9d/research/conway-99-positive-glue/ROOTS.md).

In both descriptions the entries on the support are units. In the second, two points of one sign can share an additional outside neighbor only for the pairs $`14,15,23,26,35,46,56`$, by subtracting their existing common neighbors from their quotas. These seven pairs form a triangle-free graph, so an outside point sees at most two of each sign. In particular every closed neighborhood meets the full support in at most five points in the first description, six in the second.

### High coordinates

Standard labels at $`j\ne i`$ have distance 24 or 26 since the two closed neighborhoods intersect in three points for an adjacent pair and two otherwise.

If $`p_j=2`$, then $`p-p_j^*`$ is a norm-14 negative eigenvector by the inner product formula. Likewise if $`q_j=3`$, then $`q-q_j^*`$ is a norm-14 positive eigenvector. Write $`D`$ for the corresponding support. It contains $`j`$. The distance from $`c_j`$ in the relevant field is exactly 14.

If $`j\ne i`$, put $`L=N[i]\mathbin{\triangle} N[j]`$, with brackets denoting the closed neighborhood. The distance from $`c_i`$ is at least $`\lvert L\rvert+14-2\lvert L\cap D\rvert`$ since all the positions in exactly one support differ. For nonadjacent $`i,j`$ this is at least $`26+14-24=16`$. For adjacent $`i,j`$ the common point $`j\in D`$ is counted twice in the two closed neighborhoods and omitted from $`L`$, so the bound is at least $`24+14-20=18`$.

### Remaining negative labels

Write $`p=\mathbf1_U-\mathbf1_V`$, with $`\lvert U\rvert=6`$ and $`\lvert V\rvert=17`$. This is the signed-unit case of [Djematene C1, note 244, Section 2](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/244_CODEX_FANTOMES_ET_CIBLE_INDEPENDANTE_UNIFORME.md). The following argument does not require the rank and shell assumptions there.

At a point of $`U`$ one has $`d_V=6+d_U`$, where $`d_W`$ counts neighbors in $`W`$. No such point has two neighbors in $`U`$. Otherwise the three points would require at least $`8+7+7`$ neighbors in $`V`$ with repetitions. The three pairwise overlaps total at most $`1+1+2`$, so at least 18 distinct points would be needed. Thus for $`i\in U`$, its closed neighborhood meets the support in at most nine places. At a point of $`V`$, $`d_V=d_U-2`$, giving at most eleven places.

Outside the support $`d_V=d_U+2`$. The 17 points of $`V`$ have at least 36 contacts with $`U`$, witnessing at least $`15+2\binom32=21`$ pairs in $`U`$ by integer convexity. In total there are at most $`2\binom62=30`$ such witnesses. A further point cannot see five members of $`U`$, since that would use ten more. Hence at an outside point the intersection size is at most ten. In all cases the distance is at least $`23+15-2\cdot11=16`$.

### Remaining positive labels

Here all values of $`q`$ lie in $`\{-1,0,1,2\}`$. If there are $`s`$ twos, there are $`6-s`$ negatives and $`24-3s`$ ones. Let $`a,b,c`$ count ones, negatives and twos within $`N[i]`$. Then $`a-b+2c=4q_i+2`$. The distance from $`c_i`$ modulo three is

```math
(30-3s)+15-2a-b-c=41-3s-8q_i-3b+3c .
```

Since $`b\le6-s`$, this is at least 15 when $`q_i\le1`$.

If $`q_i=2`$, put $`v=q-q_i^*`$. It has sum zero, norm 28, eigenvalue three and entries of magnitude at most two. Write $`d`$ for the number of entries of magnitude two. Its Hamming weight modulo three is $`28-3d`$ and its positive and negative masses are both $`14-d`$. Suppose $`d\ge5`$. Three doubled sites have the same sign, which we take positive. Two nonadjacent ones would each demand neighbor sum six from positive mass at most $`14-d-4\le5`$. Thus the three form a triangle. Each needs at least two units of positive mass outside it. No exterior neighbor is shared, and the remaining mass is at most $`14-d-6\le3`$. This is impossible. The distance is at least 16.

This proves the distance bound. For equality in the joint test exactly one label is nonstandard relative to $`i`$. Indeed, simultaneous equality on both sides would require the same support to induce the complementary Fano graph and the two joined seven-point graphs. One is bipartite and the other contains triangles. Conversely a norm-14 eigenvector with entry $`-1`$ at $`i`$ added to the corresponding standard label preserves its norm and equation, and gives distance 14 if the other label is unchanged.

## Test 4. Point parity and almost signed words

There is also a test requiring no proposed center, no triangle list and no ternary values. For $`p,q`$ as above let $`w`$ be the binary Hamming distance between their reductions modulo two. Then

```math
w=1 \quad\text{for the 99 standard pairs},\qquad
w\ge13 \quad\text{for all other pairs}.
```

Consequently distance at most one on **any 88 specified positions** recovers exactly the standard matches. A false match would have at least two discrepancies left. The test needs labels on the same point set. It does not construct the labels.

Here is a finite proof. Since $`w`$ counts the odd entries of $`x`$ and $`x^\mathsf Tx=49`$, only 1, 5 and 9 need testing. Count the sites in each occupied cell $`i`$ with fixed label $`(a_i,b_i)=(p_v,q_v)`$, writing $`n_i`$ for its size. The [integer check](check_parity.py) enumerates the marginal counts by the two budgets above, and then all joint tables with these marginals, $`\sum n_i a_i b_i=-2`$ and the chosen $`w`$. For completeness the enumeration even retains two doubled entries of $`p`$ and two threes in $`q`$ whenever the budgets allow them.

For a vertex in cell $`i`$ list its possible neighbor counts $`d`$ by cell, using

```math
0\le d_j\le n_j-[i=j],\qquad \sum_j d_j=14,\qquad
\sum_j d_j a_j=-4a_i-2,\qquad \sum_j d_j b_j=3b_i+2 .
```

The code solves the last three equations for the zero cell and two cells with linearly independent labels. These exist by the norm and product conditions, and there are at least 46 common zeros. Call the current lists $`D_i`$. Apply the following two necessary tests repeatedly until no list changes or some list is empty.

1. For $`d\in D_i`$ the number of oriented edges from $`i`$ to $`j`$ must lie between $`d_j+(n_i-1)\min_{e\in D_i} e_j`$ and the corresponding maximum. This interval must meet the reverse interval with endpoints $`n_j\min_{e\in D_j} e_i`$ and $`n_j\max_{e\in D_j} e_i`$.
2. For each $`j`$ with $`d_j>0`$, form $`D_{ji}=\{e\in D_j:e_i>0\}`$, which must be nonempty. Test each single cell as a target $`H`$, and also the union of the cells on which $`x`$ is nonzero. Put $`e(H)=\sum_{h\in H}e_h`$ and similarly for $`n,d`$. Counting walks of length two from the chosen vertex into the target gives

```math
\sum_{j:d_j>0} d_j\min_{e\in D_{ji}} e(H)
\le 2n(H)+12[i\in H]-d(H)
\le\sum_{j:d_j>0} d_j\max_{e\in D_{ji}} e(H).
```

The middle expression uses $`A^2=12I+2J-A`$. A realized neighbor list is never discarded as long as all other realized lists are retained. This proves the validity of every deletion by induction.

| Odd sites | Tables | No initial neighbor list | Edge test | Two-step test | Remaining |
| --- | --- | --- | --- | --- | --- |
| 1 | 9 | 8 | 0 | 0 | 1 |
| 5 | 89 | 88 | 1 | 0 | 0 |
| 9 | 384 | 346 | 26 | 12 | 0 |

The surviving table has one $`(3,4)`$, fourteen $`(-1,1)`$ and 84 zero pairs. This proves the assertion. Run `python3 check_parity.py` in this directory with the Python standard library. No floating point or optimization solver is used.

**Application to seven-code lifts.** Let $`S=I+2A-J`$. An integral column $`y`$ with

```math
y\bmod7\in C_7,\qquad \sum_i y_i=-70,\qquad
y^\mathsf Ty\lt112,\qquad
\#\{i:y_i\ \text{odd}\}\ge87
```

must be a column of $`S`$. This complements [the signed-word argument](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/SIGNED.md), which allows the larger kernel and assumes a specific residue pattern.

Indeed $`S^2=49(I+J)`$, so the norm is divisible by seven. It is even and at least 87, hence 98. Set

```math
x=Sy/7-7\mathbf1 .
```

Writing $`y=Su+7v`$ shows that $`x`$ is integral and reduces to $`Sv`$ modulo seven. Directly $`\sum_i x_i=7`$, $`x^\mathsf Tx=49`$ and $`Sx=7y`$. By [the seven-frame theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/FRAMES.md), $`x=p+q`$ for one of our pairs. Now $`y\equiv x+\mathbf1\pmod2`$, so $`w\le12`$. This forces $`x=7e_i`$ and $`y=Se_i`$. Conversely every such column meets all four conditions.

## A sufficient condition before a graph is known

There is a related formulation using only two lists of integral vectors, with no assumed adjacency matrix, incidence matrix or prescribed locations of large entries.

**Criterion.** A Conway graph exists if and only if there are 99 pairs $`(p^{(j)},q^{(j)})`$ of length-99 integer vectors satisfying the following conditions.

* The first components are distinct. Every first component has entries from $`-1`$ to three, sum $`-11`$ and norm 23. Every second component has entries from $`-1`$ to four, sum 18 and norm 30.
* Across the two lists, $`(p^{(j)})^\mathsf T q^{(k)}=-2`$ for **every** $`j,k`$.
* If $`[y]_6`$ denotes the least residue modulo six, then

```math
\sum_{j=1}^{99} R(p^{(j)},q^{(j)})\lt 1551,\qquad
R(p,q)=\sum_{i=1}^{99}[3p_i+4q_i]_6 .
```

The bound 1551 can be replaced by 1749 if one also imposes that every $`p^{(j)}+q^{(j)}`$ modulo seven is either zero or has Hamming weight at least 14. This latter condition holds, for instance, when all these sums reduce into a common code of minimum distance at least 14.

**Proof.** A graph supplies the standard pairs. Each score is 15 and each sum is zero modulo seven.

Conversely, a coordinate with $`p_i=3,q_i=4`$ exhausts both defect budgets. The labels then have the form $`3e_i-\mathbf1_D,4e_i+\mathbf1_E`$ with $`D,E`$ of size 14 off $`i`$. Their dot product forces $`D=E`$, and the score is 15. Two such pairs with the same center coincide by the cross dot products.

For every other pair the following elementary inequality holds at each coordinate $`(a,b)=(p_i,q_i)`$. The [check](check_joint.py) gives all the arithmetic.

```math
8[3a+4b]_6\ge -15a-13b+6a^2+3b^2+3ab .
```

Summing gives $`8R\ge153`$, and $`R\equiv3\pmod6`$ by the sums. Hence $`R\ge21`$. Under the additional condition at seven, at least 14 entries have $`p_i+q_i\ne0`$ since a zero residue vector would have all entries zero, contradicting the sum of seven. Use instead

```math
7[3a+4b]_6\ge -8a+2b+a^2-2b^2+2ab+12[a+b\ne0].
```

This gives $`7R\ge251`$, so $`R\ge39`$. In the graph setting the stronger gap applies to the restricted seven-frame labels by [the minimum distance bound](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/README.md). The criterion itself does not require that bound.

In either case, eleven or more pairs without centers would violate the stated strict inequality. Thus there are at least 89 distinct centers. For any two, say $`i,j`$, the cross dot products give

```math
3[i\in D_j]-4[j\in D_i]-\lvert D_i\cap D_j\rvert=-2
```

and the equation with indices reversed. Consequently the incidences are reciprocal and the intersection size is two minus the incidence. The 89 rows $`e_i+2\mathbf1_{D_i}-\mathbf1`$ have a single zero each and pairwise product 49. Now apply [the signed completion theorem](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/LIFT.md).

### Remaining gap

The threshold in the criterion is a constraint on simultaneous **integral lifts and their pairing**. In particular, [binary incidence rank at least 89](FOUR-WORDS.md) is a lower bound on the dimension of the image of a matrix belonging to an actual graph. It gives no list of 89 compatible centered pairs before a graph is known. Likewise, the 86-position test concerns identification among the labels of one graph. It gives no extension theorem for 86 arbitrary signed rows.

For a concrete warning about pairing, in a putative graph permute the standard second labels by a derangement. All individual labels, cross dot products, and the two separate lists of residues are unchanged as sets. Yet no paired sum is a coordinate multiple. A simultaneous realization or obstruction is still needed.

## Source and audit record

This is a continuation of [the same even-set study](SCREEN-60.md) of [Conway's Problem 2](https://oeis.org/A248380/a248380.pdf). The following notes give the closest overlaps checked on 12 December 2026 UTC.

* Mathieu Rannou, [Triangle Frames and Root-Sparse Lattices for Conway’s 99-Graph, v1](https://pdfs.assets.alphaxiv.org/2611.triangle-frames-root-sparse-latticesv1.pdf), [DOI](https://doi.org/10.83249/drp3-ga44), Sections 3.2, 5.1 and 6.1, uses the negative triangle frame, canonical even lattice and root geometry. The 19-page PDF and text were checked. The [projection quotient](https://github.com/1337isnot1337/solved-conjectures/blob/b1a4da48cd1d4b9adb5899cbadc811e13db9d210/research/conway-99-modular-incidence/PROJECTIONS.md) identifies the binary and ternary parts of the triangle index and its joint factor at seven. These tests add individual short-label matching.
* [Djematene C1, note 110](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/110_ROUTES_CLOSES_ET_CODES_DES_DROITES.md) and YesterdaysLemon [Wave 102](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave102-prism-incidence-code/derivation.md) analyze the binary line-sum kernel. [Note 243](https://github.com/amazing-source/conway99-c1/blob/18d4c08187065dbde2c0707c5364734ee64c67de/notes/243_CODEX_CONTACTS_NORME26_ET_TRIANGLES_IMPAIRS.md) bounds odd triangle sums of negative norm-26 vectors. Here we couple two different eigenspaces at norms 23 and 30. [Wave 191](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave191-global-star-module-proof-b/derivation.md) and [Zhang's ternary adjacency note](https://github.com/mxym/math/blob/3dda7ecbdc9639507fc3509affe1b80912d5db46/research/conway-99/unpublished-neighbor-sieve/shared-norm-18/ternary-adjacency-code.md) concern different ternary spaces.
* Compared the work linked above on the two permanent branches, the [issue thread](https://github.com/1337isnot1337/solved-conjectures/issues/1352), the three Davis heads [483b97d](https://github.com/1337isnot1337/conway-99/tree/483b97d5f3799a25b64244ab7a628b11eacfd485), [1427367](https://github.com/1337isnot1337/conway-99/tree/142736721631af16126eda0ad5b97322f12685f9) and [8fe94fa](https://github.com/1337isnot1337/conway-99/tree/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4), and the YesterdaysLemon branches including [Wave 212](https://github.com/YesterdaysLemon/conway-99-research/tree/2b9e52cc7346847a8e071f4f0406eeaaaf1a7787).
* Extended the earlier search with the graph name and parameters combined with triangle lattice, ternary, parity, binary, Smith, incidence, projection, Fano, triangle sums and matching. Used GitHub code, issues and commits, [DataCite](https://api.datacite.org/dois?query=%2299%2C14%2C1%2C2%22&page%5Bsize%5D=100&sort=-created), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%2299-graph%22+%22matching%22&format=json), [Hexagon Math](https://hexagonmath.org/api/v1/works?q=triangle+frames+Conway) including the earlier check of [Kovaľ v1](https://hexagonmath.org/pdf/2610.00225v1), and the linked preprints and supplements. The direct Zenodo search returned HTTP 400 and some GitHub queries initially returned 429. DataCite gave access to Zenodo records including [Wu and Peng](https://doi.org/10.5281/zenodo.24834120) and [Djematene v1.1](https://doi.org/10.5281/zenodo.25077422). The screen is bounded and gives no priority guarantee.

The point parity screen uses the neighbor histogram method of [the mod-seven profile test](https://github.com/1337isnot1337/solved-conjectures/blob/0f5fc83396118211383ef558044f360716ef914c/research/conway-99-seven-code/PROFILES.md) on pairs of integral labels. The 22:02–22:21 UTC source refresh also used triangle syndrome, Fano parity, weight seven, point lifts and norm-14 support. The GitHub code search for the parameters with ternary reported incomplete results. The even-sets query hit a rate limit.

The proof is a self-audit. There is no independent mathematical review or Lean verification. The small arithmetic checks illustrate the score bounds and the two known root supports. They assume no example of a Conway graph.
