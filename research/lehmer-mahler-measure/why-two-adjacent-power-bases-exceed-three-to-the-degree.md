# Why two adjacent power bases exceed three to the degree

Let $`S_n(\alpha)`$ be the binary subset sums of $`1,\alpha,\ldots,\alpha^{n-1}`$. For a nontorsion algebraic unit of degree $`d`$ and every integer $`L\ge2`$,
```math
 |S_{Ld}(\alpha)|\ \ge\ (L+1)^d(3/2)^{d/216}.                       \tag{1}
```
This holds for any $`L`$ disjoint intervals of $`d`$ consecutive exponents, with arbitrary spacing. Repeating one basis $`L`$ times gives exactly $`(L+1)^d`$ endpoints. At two adjacent blocks (1) exceeds $`3^d`$ by a factor exponential in $`d`$. The earlier strict collision bound at two blocks concerns the probabilities of the words. [Two consecutive power bases](a-strict-collision-bound-for-two-consecutive-power-bases.md)

There is also a test directly in a prime cycle. Call $`y\in\overline{\mathbb F}_p^\times`$ a common root if every ternary polynomial of degree below $`n`$ vanishing at $`x\in\mathbb F_p^\times`$ also vanishes at $`y`$. The coefficients are $`-1,0,1`$. If there are $`d`$ distinct common roots of order greater than $`2n`$ and $`Ld\le n`$, then
```math
 |S_n(x)|\ \ge\ \min\!\left(p,(L+1)^d
       \exp\!\left(\frac{d\ln(3/2)}{2700(L+1)\ln(L+1)}\right)\right).
                                                                         \tag{2}
```
This holds at every odd prime. For $`L=2`$ the extra factor can be taken as $`(3/2)^{d/2700}`$. Thus (2) limits how many high-order multipliers can preserve all of one multiplier's binary collisions. For reductions of a characteristic-zero source, (1) itself transfers whenever the native binary word partition is preserved. For consecutive exponents the elementary norm condition $`p>(Ld)^d M(\alpha)^{Ld-1}`$ suffices, since any nonzero native ternary word has absolute norm at most this bound.

## Independent subsets and binary sums

For a list of vectors in a field, put $`I(\boldsymbol z)=\sum_J\prod_{i\in J}z_i`$, summing over linearly independent subsets of labelled sites, including the empty set. In characteristic zero the binary support has at least $`I(\boldsymbol 1)`$ elements. Delete a nonzero vector $`v`$. On adjoining it again, each occupied line parallel to $`v`$ contributes at least one new point because a nonempty finite set cannot be invariant under that translation. Induction on the deleted list and its projection modulo the line counts independent subsets avoiding and containing the last site. Zero vectors can be removed. The argument allows parallel and repeated vectors and has no lattice-index hypothesis.

In characteristic $`p`$ the same bound holds capped at $`p`$. More generally, if site $`i`$ allows an arbitrary set of $`a_i+1`$ scalars, its sumset has size at least $`\min(p,I(\boldsymbol a))`$. On each occupied line adjoining the scalar choices increases a fiber of size $`b`$ to at least $`\min(p,b+a_i)`$. Indeed a nontrivial finite stabilizer has at least $`p`$ elements, so Kneser's addition theorem gives this inequality also in an extension field. If a fiber reaches $`p`$ we are done. Otherwise sum the gains over occupied lines and use the same induction. [Kneser's theorem](https://arxiv.org/abs/1303.3539)

## A quantitative bound for two bases

Take the two bases as the columns of the identity and of an invertible $`d`$-by-$`d`$ matrix $`B`$. A monomial matrix has one nonzero entry in each row and column. Let $`k`$ be the minimum rank of $`B-M`$ over such matrices with entries in the field. With weight $`w>0`$ on all $`2d`$ columns put $`s=(1+w)/(1+2w)`$. Then
```math
 I(w\boldsymbol 1)\ \ge\ (1+2w)^d
       \left(\frac{1+2w}{1+w}\right)^{s(1-s)k/6}.                       \tag{3}
```

Take a largest row set $`R`$ on which two disjoint column sets $`U,V`$ each give an invertible square submatrix. Write $`t=|R|=|U|=|V|`$. For each outside row, subtract a linear combination of the rows in $`R`$ that eliminates its entries in $`U`$. Independently compute the correction eliminating its entries in $`V`$. Off $`U\cup V`$ the two residual rows cannot have nonzero entries in distinct respective columns. Such a pair would enlarge both minors using the same new row, by the Schur complement formula. Consequently at least one residual has at most one nonzero entry on the unused columns. Choose that correction separately on each row, and subtract the entire row on $`R`$. The total correction has rank at most $`t`$. Zeroing columns $`U\cup V`$ costs rank at most $`2t`$, leaving a matrix with at most one nonzero per row. Its rank is at least $`d-3t`$. Keep a maximal set of independent rows and fill the others with entries in the unused columns to make a monomial matrix. This last change has rank at most $`3t`$, so $`k\le6t`$.

Partition the columns into $`C,C^c`$ with $`U\subseteq C`$ and $`V\subseteq C^c`$. For a set of rows $`D`$ let
```math
 \lambda(D)=\mathrm{rank}\,B_{D,C}+\mathrm{rank}\,B_{D,C^c}-|D|.
```
This is nonnegative since $`B`$ is invertible. It is submodular as a function of $`D`$, vanishes at the empty set and satisfies $`\lambda(R)=t`$. If $`D`$ samples every row independently with probability $`s`$, then $`\mathbb E\lambda(D)\ge s(1-s)t`$. Indeed the expected value of a submodular function along independent sampling with a common parameter is concave in that parameter: its second derivative sums expectations of nonpositive mixed differences. First sample on $`R`$ alone. The chord from zero to one gives expectation at least $`st`$. Given the result, apply the chord again to add rows outside $`R`$. Nonnegativity at the far endpoint retains at least a factor $`1-s`$.

On rows $`D`$ take one column basis from $`C`$ and another from $`C^c`$. Extend the first using the second to a basis of size $`|D|`$. The remaining $`\lambda(D)`$ columns of the second basis are independent. For every subset of $`j`$ of those extra columns, at least $`|D|-j`$ columns in the full basis are independent modulo their span. The restricted independent-set polynomial is therefore at least
```math
 (1+w)^{|D|}\left(1+\frac{w}{1+w}\right)^{\lambda(D)} .
```
Choosing the identity columns outside $`D`$ contributes weight $`w^{d-|D|}`$. Summing over $`D`$ gives exactly the Bernoulli sampling parameter $`s`$ after normalization by $`(1+2w)^d`$. Jensen's inequality for the exponential proves (3).

## Multiplication by a separated power

Consider multiplication by $`T`$ in the power basis $`1,T,\ldots,T^{d-1}`$ of a degree-$`d`$ polynomial quotient algebra, with $`T`$ invertible. Write $`A`$ for its matrix. Fix $`h\ge d`$. Suppose $`T^{h-u}-c`$ is invertible whenever $`|u|<d`$ and $`c`$ belongs to a specified set of nonzero scalars. The rank distance from $`A^h`$ to every monomial whose nonzero entries come from that set exceeds $`d/8`$.

Write $`M e_i=c_i e_{\pi(i)}`$ and $`k'=\mathrm{rank}(A^h-M)`$, indexing from zero. Within a class of equal $`(\pi(i)-i,c_i)`$ the difference columns are distinct basis powers times the same invertible element. Each class has size at most $`k'`$. For $`1\le j<d`$ the commutator $`A^j M-M A^j`$ has rank at most $`2k'`$. At the at least $`d-2j`$ indices with $`i+j,\pi(i)+j<d`$ its columns are $`c_i e_{\pi(i)+j}-c_{i+j}e_{\pi(i+j)}`$. Their nonzero members form a graph of degree at most two, allowing loops and parallel edges. Path columns are independent by elimination of end vertices. A cycle of length at least two contains an independent path after deleting one edge, and a nonzero loop has rank one. Thus at most $`4k'`$ of the indicated columns are nonzero. Each zero gives a same-class pair at displacement $`j`$. Summing and bounding the number of same-class pairs above by $`d(k'-1)/2`$ gives
```math
 \sum_{j\ge1}(d-4k'-2j)_+\le d(k'-1)/2 .
```
If $`k'\le d/8`$, the sum is at least $`(d-4k')(d-4k'-2)/4`$. Rearrangement gives $`(d-8k')(d-2k')+8k'\le0`$, a contradiction. This proves the commutator estimate for all allowed nonzero coefficients.

For a nontorsion algebraic unit take the field $`\mathbb Q(\alpha)`$, $`T=\alpha`$ and all $`c\in\mathbb Q^\times`$. No positive power of $`\alpha`$ is rational, since a rational algebraic unit is $`\pm1`$. Each pair among the $`L`$ power blocks therefore satisfies the distance bound in (3). The polynomial $`I`$ is log-concave on nonnegative weights: set the homogenizing variable to one in the complete log-concavity theorem for the multivariate independent-set polynomial of a matroid. Continuity permits zero weights. Choose an unordered pair of blocks uniformly and assign weight $`w=L/2`$ on its columns and zero elsewhere. The expected weight at every site is one. Concavity of $`\ln I`$ bounds $`I(\boldsymbol1)`$ below by the geometric mean of the pair polynomials. In (3), $`1/2\le s\le2/3`$, $`s(1-s)\ge2/9`$, and $`(1+2w)/(1+w)\ge3/2`$. This proves (1). [Anari, Liu, Oveis Gharan and Vinzant, Theorem 4.1](https://arxiv.org/pdf/1811.01600#page=8)

## Common high-order roots at the original prime

Evaluate the words jointly at the $`d`$ common roots over $`\overline{\mathbb F}_p`$. Two binary words equal at $`x`$ agree in all these evaluations, so the joint support is at most $`|S_n(x)|`$. The Vandermonde matrix identifies the first power basis with that of the quotient by the product of the $`d`$ distinct linear factors. Here $`T^{h-u}-c`$ is invertible for $`c=\pm1`$, $`|u|<d`$ and $`h`$ the distance between starts of any two of the $`L`$ consecutive blocks. Indeed $`1\le h-u<n`$ and each root has order greater than $`2n`$. Thus every pair matrix has rank distance greater than $`d/8`$ from every signed monomial.

Put $`\delta=1/[100(L+1)\ln(L+1)]`$. If all pairs have rank distance at least $`\delta d`$ from every monomial with arbitrary nonzero entries, the weighted-pair proof and the characteristic-$`p`$ cap give (2). Otherwise use the first basis of one such pair as coordinates and write its second basis as $`B=M+E`$, with $`M`$ monomial and $`k=\mathrm{rank}\,E<\delta d`$. More than $`d/8-k`$ entries of $`M`$ are outside $`\{0,1,-1\}`$, since changing just these entries to one gives a signed monomial. In the quotient by the image of $`E`$ retain $`d-k`$ independent coordinate directions. Each has the choices $`0,1,c,1+c`$ from the pair, where $`c`$ is its coefficient in $`M`$. These give at least three distinct values in odd characteristic and four for at least $`b>d/8-2k\ge d/10`$ of the retained directions. Every other block still spans and supplies a basis in the quotient.

Apply the weighted independent-subset bound to these projected choices. Its polynomial counts at least the independent subsets of $`L`$ labelled full bases of rank $`d-k`$ together with $`b`$ extra independent columns: the special pair supplies two parallel copies on each retained direction and one more on the $`b`$ indicated directions. After choosing any $`j`$ of the extra columns, the full bases project to spanning lists in dimension $`d-k-j`$. In dimension $`v`$, $`L`$ such lists supply at least $`(1+L)^v`$ independent subsets. Keep a basis from each list; an independent selection of $`i`$ sites has at least $`L(v-i)`$ possible extensions, giving at least $`L^i\binom vi`$ sets of size $`i`$. Summing over choices from the $`b`$ extra columns bounds the support below by
```math
 \min\!\left(p,(L+1)^{d-k}(1+1/(L+1))^b\right).
```
The logarithmic gain over $`d\ln(L+1)`$ before capping is at least $`d/[20(L+1)]-k\ln(L+1)\ge d/[25(L+1)]`$. This proves (2). When $`L=2`$, take $`\delta=1/100`$ instead. In the close case the gain before capping is at least $`(d/8-2k)\ln(4/3)-k\ln3>d\ln(3/2)/2700`$, while the distant case follows directly from (3).
