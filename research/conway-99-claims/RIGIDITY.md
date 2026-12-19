# Rigidity at contact index 20,160

Use the [square notation and index](README.md). All ranks without a field label are rational. The index condition is computed from the 51 exterior vertices. The [finite checks](check.py) use Python's standard library.

**Theorem.** If $`\Phi`$ has rank 44 and $`\delta=20160`$, any two Conway completions of the labeled exterior are isomorphic by a bijection fixing it pointwise and carrying the first square to the second. This includes comparing a completion with itself after any automorphism of its exterior.

**Extension.** Keep rational rank 44. The same conclusion holds for any two completions for which $`7 L_0\subseteq L`$ and the rank of $`\Phi`$ modulo seven is at least 41. Here $`L_0`$ is the lattice imposed by the four corners in [Section 2 of the exterior calculation](README.md#2-the-forced-lattice-index). For example, to compare completions of Seidel rank at most 40, it suffices to check the exterior conditions

```math
\delta=2880\cdot 7^3,\qquad
\mathop{\mathrm{rank}}_{\mathbb F_7}\Phi=41.
```

Indeed the Seidel rank restriction gives at least three independent linear forms modulo seven on the boundary coordinates vanishing on $`L`$. The ambient index of $`L_0`$ is prime to seven and $`[L_0:L]=7^3`$, so the quotient is elementary abelian.

We first prove a separate fact about the full 99 vertices.

## 1. A rank-one level-seven switch must come from an eigenvector

A regular rational orthogonal matrix fixes the all-ones vector. Its level is the smallest positive integer clearing its denominators. Following [Wang, Wang and Yu, Section 2.2](https://arxiv.org/abs/2108.01888v2), call such a matrix primitive at seven if its level is seven and multiplying by seven gives a matrix of rank one modulo seven.

**Lemma.** Suppose $`A,A'`$ are adjacency matrices of Conway graphs and $`Q`$ is primitive at seven with $`QA=A'Q`$. Exactly fourteen columns are nonintegral. These columns of $`Q`$ support an integral eigenvector $`y`$ of $`A`$ with zero sum and squared norm 14. In fact $`Q`$ is a permutation times the reflection $`I-yy^\mathsf T/7`$ and $`A,A'`$ are isomorphic.

An entry of $`7Q`$ of absolute value seven exhausts its row and column. It is positive by regularity. A row or column vanishing modulo seven must be of this form. Remove these rows and columns temporarily. The remaining square block has order $`m`$, and its residue matrix has rank one with no zero row or column, so no zero entry. Let $`v`$ generate the residue row space on these $`m`$ positions, and write $`H`$ for this set of columns. The active rows are distinct vectors of sum seven and squared norm 49, with entries among the nonzero integers between $`-6`$ and $`6`$. Each reduces to a nonzero multiple of $`v`$.

Extend $`v`$ by zeros off $`H`$. Its span is invariant under $`A`$ modulo seven by $`QA=A'Q`$. It has zero sum by regularity. Hence the graph equation forces its eigenvalue to satisfy $`(\lambda-3)^2=0`$ modulo seven. Write $`n_j`$ for the number of coordinates of residue $`j`$ in $`H`$ and let $`P=\sum_{j=1}^3 n_j n_{-j}`$.

A vertex outside $`H`$ cannot have just one neighbor in $`H`$. If it has exactly two, their residues are opposite. There are at most $`2P`$ such vertices by the common-neighbor bound. Write $`e`$ for the number of edges inside $`H`$, and $`d_i`$ for its internal degrees. Using $`u\le\binom u2`$ for $`u\ge3`$ and counting pairs of neighbors yields

```math
\begin{aligned}
14m-2e
&\le m(m-1)-e-\sum_{i\in H}\binom{d_i}{2}+2P,
\\ m(15-m)&\le e-\sum_{i\in H}\binom{d_i}{2}+2P
\le m/2+2P .
\end{aligned}
```

The first line uses exactly $`m(m-1)-e`$ common-neighbor incidences of pairs from $`H`$ in the whole graph. The last bound follows from $`d/2-\binom d2\le1/2`$ for integer $`d\ge0`$.

### Finite arithmetic

The following small enumeration is included to avoid any assumption about the maximal size of a primitive matrix. It uses the perfect representatives of [Wang, Wang and Yu, Section 3](https://arxiv.org/abs/2108.01888v2).

1. Enumerate the multisets of entries of one active row by choosing the multiplicities of both signs of $`6,5,\ldots,1`$, spending total squared norm 49 and requiring sum seven. There are 531 multisets. Reducing and taking the lexicographically least sorted tuple over the six scalings, using representatives from $`-3`$ to $`3`$, gives 455 profiles.
2. Fix the order of the positions in each profile. For each nonzero scalar count all ordered lifts of that scalar multiple with the required sum and norm. At a coordinate of centered residue $`r`$ the only possible entries are $`r`$ and $`r-7\mathop{\mathrm{sgn}}(r)`$. Starting with count one at total and cost zero, add those two possibilities successively, dropping squared costs above 49. The sum over the six scalars must reach at least $`m`$. This leaves 22 profiles.
3. Impose $`2m(15-m)\le m+4P`$. The two remaining tuples, using exponents for multiplicities, are

```math
((-3)^6,-1,3^4),\qquad ((-3)^7,3^7).
```

In both cases the centered double is an integer vector $`y`$ with sum zero and squared norm 14. Undo the ordering and put zeros off $`H`$. Its residue spans the required line. Thus

```math
z=(A-3I)y/7,\qquad w=(A+4I)y/7
```

are integral. They are orthogonal, lie respectively in the negative and positive nonprincipal eigenspaces, and $`y=w-z`$. A nonzero integral eigenvector for three has at least four positive and four negative entries, by applying the eigen-equation at a positive maximum and a negative minimum. A nonzero integral eigenvector for minus four has negative mass at least four by applying the equation at a positive site, and equal positive mass by zero sum. In each case the squared norm is at least eight. Since $`14\lt16`$, one of $`z,w`$ is zero. Thus $`y`$ is a full eigenvector. This eliminates the first profile. Its centered double has an entry $`-2`$, with other negative mass four and positive mass six. The neighbor sum there can be neither $`-6`$ nor eight. The second profile has seven units of each sign. See Cinna Davis's [positive](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md) and [negative](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/shortest_vectors.md) eigenlattice notes for earlier classifications at that norm.

For the last assertion write an active row of $`7Q`$ as $`c y^\mathsf T+7u^\mathsf T`$, with $`7\nmid c`$ and $`u`$ integral. Its squared norm 49 implies $`c+u^\mathsf T y\equiv0\pmod7`$, by dividing by seven and reducing. The corresponding entry of $`Qy`$ is $`2c+u^\mathsf T y\equiv c\pmod7`$. Inactive rows have zero entry in $`Qy`$. Hence $`Q(I-yy^\mathsf T/7)`$ is integral, orthogonal and regular, so it is a permutation. The reflection commutes with $`A`$, proving the lemma.

## 2. The part of the boundary lattice forced by the four corners

Label the two boundaries so that the corner matrices $`V`$ agree. Write $`N,N'`$ for the actual contact matrices with their initial ones columns. The equality of their Grams and full row rank give a unique rational orthogonal $`Q`$ of order 44 with $`QN=N'`$: map each column to its counterpart, using a rational basis of columns. Thus $`Q\mathbf1=\mathbf1`$, $`QV=V`$, $`QB=B'`$ and $`QD=D'Q`$ by the intertwining identity. Appending the identity on the visible vertices intertwines the full graphs.

For the index-20,160 theorem, both $`L,L'`$ have index seven in $`L_0`$ and hence both contain $`7 L_0`$. In the extension this containment holds by hypothesis. For the standard inner product the dual of the latter is

```math
L_0^*=\{b+Va:b\in\mathbb Z^{44},\ Ga\in\mathbb Z^4,
2\mathbf1^\mathsf T a\in\mathbb Z\}.
```

Indeed $`V^\mathsf T`$ has an integer right inverse given by four ordinary sites. A dual functional on $`L_0`$ restricts to an integral functional on the integral kernel of $`V^\mathsf T`$. Subtract an integral extension using this splitting. The remainder factors through $`V^\mathsf T`$ and must pair integrally with $`\Lambda`$, giving the stated conditions.

**Short vectors.** If $`q\in L_0^*`$ has norm one and coordinate sum one, then $`q=e_j+Va`$ with $`\sum_i a_i=0`$. Center each $`a_i`$ modulo one, adjusting $`b`$ accordingly. The ten ordinary sites per corner give $`10\lVert a\rVert^2\le1`$, so every entry of $`Va`$ has magnitude at most $`1/\sqrt5`$. The nonzero entries of $`b`$ are therefore units, each contributing at least $`(1-1/\sqrt5)^2`$ to the squared norm of $`q`$. There are at most three such entries. If there are $`d`$, projecting off the columns of $`V`$ gives

```math
1\ge d-(V^\mathsf T b)^\mathsf T G^{-1}(V^\mathsf T b)
\ge d-2d^2/10.
```

Here each row of $`V`$ has norm at most $`\sqrt2`$ and $`G`$ has smallest eigenvalue ten. This rules out two and three entries. Since $`1=\sum b_i+12\sum a_i`$ and $`2\sum a_i`$ is integral, the only possibility is a single positive unit and $`\sum a_i=0`$.

## 3. Removing the denominators from the corner projection

All denominators of $`L_0^*`$ are prime to seven since its index over $`\mathbb Z^{44}`$ is 2,880. Each row and column of $`7Q`$ belongs to $`L_0^*`$, because $`Q L=L'`$ and $`7 L_0`$ lies in both lattices. Reduce $`7Q`$ modulo seven, using inverses for denominators prime to seven. Its row space lies in $`H=\ker N^\mathsf T`$ modulo seven since $`(7Q)N=7N'`$. In the index-20,160 case $`H`$ has dimension one since exactly one factor of seven occurs in the index. For the extension let $`h=\dim H`$ and $`t=\dim(H\cap H^\perp)`$. We have $`H^\perp=\mathop{\mathrm{im}}N`$, so $`44-h-t=\mathop{\mathrm{rank}}_{\mathbb F_7}\Phi\ge41`$. The rows of $`7Q`$ are mutually orthogonal and isotropic modulo seven. A totally isotropic subspace of $`H`$ has dimension at most $`t+(h-t)/2`$, by factoring out the radical and bounding the dimension in the nondegenerate quotient. In either case the residue has rank at most one. Write the residue as $`xy^\mathsf T`$, taking both factors zero in the rank-zero case.

If $`y_i=0`$, the column $`q=Qe_i`$ has denominators prime to seven. It lies in $`L_0^*`$ because $`7q`$ does and $`q`$ has those denominators. By the short vector result, $`Qe_i=e_j+Va`$ with $`\sum a_i=0`$. Since $`QV=V`$, we have $`Q^\mathsf T e_j=e_i-Va`$ and $`x_j=0`$. The match preserves ordinary versus cap type, by taking the inner product with $`V\mathbf1`$. The index $`j`$ is unique: a difference of two distinct unit coordinate vectors cannot lie in the span of $`V`$, where a nonzero vector has at least ten nonzero ordinary entries. By transposition these matches are bijective on zero-labeled sites.

For zero-labeled ordinary sites the match preserves their corner labels up to a common dihedral permutation. In fact project off $`V`$ and compare the Gram matrices of the matched coordinates before and after applying $`Q`$. The subtracted entries are precisely those of $`G^{-1}`$ at the two labels. Its diagonal, adjacent and opposite values are $`71/840,-1/140,1/840`$, respectively. This preserves equality, adjacency and opposition on the represented subset of the cycle. Any such partial isometry extends to the four-cycle, by fixing one image and choosing the orientation using an adjacent pair if present. Relabel the second square and its fibers accordingly. The matched ordinary column now equals $`e_j`$, since $`V^\mathsf T Qe_i=V^\mathsf T e_i=V^\mathsf T e_j`$ implies $`Ga=0`$. The matched rows are also unit rows. We continue with this labeling. Equivalently the new map sends the original $`V`$ columns to the newly matched ones, with the same action off their span. Its correction is $`V(\Pi-I)G^{-1}V^\mathsf T`$ for the corresponding cycle permutation $`\Pi`$ in the old coordinates. Since $`\Pi-I`$ kills the constant line and the other eigenvalues of $`G`$ are 10 and 12, this changes no residue of $`7Q`$ modulo seven. Boundary permutations merely reorder the labels.

**Repeated residues.** No nonzero residue occurs three times among the $`y`$-labels in one ordinary fiber. Suppose three columns have that residue. For each pair $`i,j`$ among them, $`e_i-e_j\in L_0`$, so $`7Q(e_i-e_j)`$ is integral. Its residue vanishes, so $`Q(e_i-e_j)`$ is integral. Its squared norm two and zero sum make it a difference of unit coordinates. Their $`V`$ rows agree because $`V^\mathsf T Q=V^\mathsf T`$. They thus lie in one ordinary fiber.

The differences from a fixed one of the three columns have mutual inner product one, so they share either their positive endpoint or their negative endpoint. Hence on this triple $`Qe_i=u+\epsilon e_{j_i}`$ for a common vector $`u`$, a common sign and three distinct positions $`j_i`$ in an ordinary fiber. Applying $`B'^\mathsf T`$ shows that the original three contact rows are the new three rows times this sign plus a common shift.

Every ordinary row has at least eight exterior contacts. Indeed a site in an ordinary fiber sees one corner, one mate in its own fiber and requires one, two and one more common neighbors with the three other corners after accounting for its own corner. A neighboring cap pays for two of these four requirements. Thus its degree in the boundary is at most five. Two ordinary sites of one fiber share at most one exterior contact, and no three share one by the two-common-neighbor rule with their corner. A negative sign would turn at least six private contacts of the first row into shared contacts of the other two, impossible. With a positive sign, a nonzero shift would force a triple contact on one side. Hence $`B'^\mathsf T u=0`$ and $`\mathbf1^\mathsf T u=0`$. Also $`V^\mathsf T u`$ is a difference of two four-coordinate unit vectors, possibly zero. Consequently

```math
u=V G^{-1}V^\mathsf T u .
```

Indeed the right side has the same products with $`V`$, $`B'`$ and $`\mathbf1`$ by $`B'^\mathsf T V=2J`$ and the zero sum of the four coordinates. Use full rank of $`N'`$. On the sum-zero subspace $`G^{-1}`$ has denominators prime to seven, as one can see by subtracting two of its columns. Thus $`Qe_i`$ has denominators prime to seven, a contradiction. The same argument applies to the $`x`$-labels by transposition.

**A variance bound.** Suppose $`7Q`$ is not integral. A nonintegral row belongs to $`L_0^*`$ and has fractional part $`Va`$ modulo integers, with $`Ga`$ integral. If two consecutive entries of $`a`$ are integral, the equations for those two entries of $`Ga`$ force the other two integral as well. Hence at least two ordinary column fibers have no zero $`y`$-label, since zero-labeled ordinary columns were already matched to unit columns. Applying the same argument to the transpose gives at least two ordinary row fibers with no zero $`x`$-label.

Choose three rows whose labels represent $`1,2,3`$ up to sign. Such rows exist in a single all-nonzero fiber by the repetition bound: two opposite residue pairs could accommodate only eight sites. Within any one all-nonzero column fiber, the ten entries of each chosen row of $`7Q`$ differ by integers, and their differences reduce modulo seven to the corresponding differences of $`x_i y_j`$. For a row of label $`\pm k`$, its sum of squares in this fiber is at least the minimum sum of squared deviations from the mean for ten integer representatives of $`k y_j`$ modulo seven. Translating and changing the sign do not change deviations.

A minimizing list has range at most six. Otherwise a point at least $`7/2`$ from the mean can be shifted by seven toward it, strictly decreasing the sum of squared deviations even after recentering. Thus one need only check the seven consecutive-residue cuts. For the 21 possible lists of six multiplicities between zero and two summing to ten, [the check](check.py) sums these minima for $`k=1,2,3`$. The resulting values **multiplied by ten** are 840, 854, 861 and 875 with frequencies 6, 6, 6 and 3. Two all-nonzero fibers therefore contribute at least $`2\cdot84=168`$, exceeding the total $`3\cdot49=147`$ of the three rows. This proves integrality of $`7Q`$.

## 4. Conclusion

If $`Q`$ is not integral, it is now primitive at seven. Extending by the identity on the visible positions gives the switch of Section 1, with its nonintegral columns all in $`W`$. The resulting eigenvector supported on $`W`$ contradicts full rank of $`N`$. Hence $`Q`$ is integral and is a permutation by regularity and orthogonality. It gives the required isomorphism after the allowed relabeling of the square. No case of this proof assumes that a completed graph has a nonidentity automorphism.
