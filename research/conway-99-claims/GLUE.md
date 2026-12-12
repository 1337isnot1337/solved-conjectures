# Recovering a square from a determinant on the 51 sites

**Conditional uniqueness, 12 December 2026.** As in the [exterior calculation](README.md), let $`F`$ be induced on the 51 sites seeing none of the four corners $`S`$. Call a square **eligible here** if at least one cap is unpaired and its two ordinary witnesses are nonadjacent. This extra condition has many possible choices as shown below. It has no relation to the two lattice minima.

**Theorem.** Suppose
```math
\mathrm{rank}_{\mathbb Q}(3I-F)=41,\qquad
\delta(3I-F)=45\cdot49=2205 ,
```
where $`\delta`$ denotes the product of the nonzero Smith factors. If this exterior has a completion with an eligible square, all completions are isomorphic by maps fixing every labeled exterior site and carrying the square onto the square. This includes extending exterior automorphisms. An exterior-only sufficient test for eligibility of a completion is $`\ell>0`$ or $`E\lt4-2h`$, using the [three quantities computed from the exterior](FOREST.md#reading-the-forest-edge-count-from-the-51-vertices).

**More generally**, assume rank 41 and compare any two completions with
```math
\delta(3I-F)=45\cdot 7^{44-r}
```
for their Seidel ranks $`r`$ at seven. If one has an eligible square, the same conclusion holds. We have no proof that any square must meet this determinant equality.

## Why so many squares are eligible

Use the [notation and counts](CENSUS.md). An unpaired cap with adjacent witnesses contributes one $`\beta`$, and a double witness is isolated in the witness graph. So either condition in the exterior-only test suffices. The number of unpaired caps with nonadjacent witnesses over all squares is
```math
4S_0+2S_1-2H
\ \ge\ (5S_0+3S_1)/2,
```
since $`4H\le 3S_0+S_1`$. Each square contributes at most four. Thus at least $`(5S_0+3S_1)/8`$ squares are eligible. Using $`2S_0+S_1=4158-3P`$ and Zhang's [bound of 851 prisms](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/rank-34-short-support/README.md) gives at least $`\lceil 5\cdot1605/16\rceil=502`$.

## The index forced by the four corners

Use the lattice $`\mathcal K=\mathbb Z^{99}/\ker_{\mathbb Z}(3I-A)`$ with its induced form. We follow [c9915 on triangle exteriors](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md#two-exteriors-and-their-shared-determinant) and [c9917 on nonedges](https://github.com/1337isnot1337/solved-conjectures/blob/ae4718aa5d428a64011a8cf339e86a211a2738f5/research/conway-99-residual-roots/NONEDGE.md). The rank is 45, with one negative direction and absolute determinant $`7^{44-r}`$. Here is a direct check of the determinant. Put $`K=3I-A`$. The integral column lattice contains $`\mathbf1`$ since $`K\mathbf1=-11\mathbf1`$ and $`K(A+4I)=-2J`$. For an integral $`x`$ in the rational column space the two eigenspaces give
```math
Kx=7x-\frac2{11}Jx.
```
Hence the coordinate sum is divisible by eleven, and $`7x`$ belongs to the integral column lattice. All nonzero Smith factors are one or seven. Modulo seven, $`K+J/9`$ is half the Seidel matrix $`J-I-2A`$, vanishing on the constants. It agrees with $`K`$ on the sum-zero space, while $`K`$ is invertible on the constants. Thus $`K`$ has rank $`r+1`$ modulo seven. The product of nonzero Smith factors gives the asserted absolute determinant after dividing out the primitive kernel.

Write $`e_i`$ for the site classes and $`C`$ for the sublattice on the corners. Its Gram matrix is $`P_S=3I-S`$ of eigenvalues $`1,3,3,5`$ and determinant 45. It pairs onto $`\mathbb Z^4`$ because of the four ordinary fibers. In particular it is primitive. Put
```math
B=\mathcal K\cap C^\perp,\qquad
B_0=\langle e_i:i\in F\rangle\subseteq B .
```
Pairing with $`C`$ gives $`[\mathcal K:C\oplus B]=45`$ and hence $`|\det B|=45\cdot7^{44-r}`$. Under the rank hypothesis, $`B_0`$ spans the nondegenerate 41-space of $`B`$. Consequently
```math
\delta(3I-F)=45\cdot 7^{44-r}\,[B:B_0]^2.
```
Indeed the exterior Gram matrix describes the form on $`B_0`$ after dividing out its primitive kernel. For $`\delta=2205`$, the [rank bound](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/maximal-marked-lattice/README.md) $`r\le42`$ forces $`r=42`$ and $`B=B_0`$. This last equality holds directly in the general version.

## Two ways to identify the lattices

Identify the two copies of $`C`$ and $`B`$ by the given exterior labels and a provisional identification of their squares. The rational spaces are now identified. Let $`D(C)=C^*/C`$ with its pairing modulo one and similarly for $`B`$. The extra cosets in $`\mathcal K`$ are given by a map
```math
\varphi:D(C)\longrightarrow D(B)
```
that negates the pairing. Indeed projecting the extra cosets onto the first factor gives an isomorphism by the index argument. Projection onto the second is injective by primitivity of $`C`$. The two projected pairings sum to zero modulo one by integrality. The image is exactly the 3- and 5-primary part of $`D(B)`$ by its order. Comparing the maps of two completions therefore gives a pairing-preserving automorphism of $`D(C)`$.

Label $`S`$ in cyclic order. On the 3-primary part a basis is given in corner coordinates by
```math
(1,0,-1,0)/3,\qquad (0,1,0,-1)/3 .
```
The pairing is diagonal with both entries $`2/3`$. Its automorphisms are signed permutations since a norm-one vector over the field of three elements for the two-square form has just one nonzero coordinate. Every such permutation comes from a symmetry of the square. Choose the corner identification to remove this discrepancy. On the cyclic order-five part generated by $`\epsilon/5`$, where $`\epsilon=(1,-1,1,-1)`$, only the two signs are possible.

The time direction is also identified. In each copy the vector $`w=-\sum e_i/11`$ pairs to one with all sites, so it is uniquely specified by the visible sites as they span. Its squared norm is $`-9`$. Orthogonal projection $`u_i=e_i+w/9`$ gives the [Euclidean vectors](COMPARISON.md). Thus $`Y_{ij}=(u_i,u'_j)-1/9=(e_i,e'_j)`$.

In the positive sign case the lattices coincide, so all $`Y_{ij}`$ are integral. The [comparison theorem](COMPARISON.md) applies because an eligible square has $`h\le1`$.

## The other sign and the two witnesses

Examine the negative sign. Let $`O`$ denote the forty ordinary sites and $`t`$ the sign of the attached corner on $`O`$, extended by zero elsewhere. Use primes for the second copy. Then
```math
Y_{ij}\equiv-\frac25 t_i t'_j\pmod{1}.
```
To see this, let $`m_i`$ be the column of pairings with the four corners. The corner contribution to a cross product is $`m_i^\mathsf T P_S^{-1}m'_j`$. Its 5-primary part is that of $`(\epsilon^\mathsf T m_i)(\epsilon^\mathsf T m'_j)/20`$, using the ordinary orthogonal projector onto the alternating line. Modulo five the factors in the numerator are $`-t_i,-t'_j`$, since caps meet consecutive corners. The two contributions now add at five and still cancel at three. The 5-primary part of $`2/20`$ modulo one is $`-2/5`$.

In particular every cap column is integral, so all caps match. Indeed a cap has at most two neighbors outside the already matched visible set. The [negative-edge bound](COMPARISON.md#degrees-and-a-bound-of-four) on an individual unmatched integral column would require at least four. A cap is identified by its incident corners.

Fix $`j\in O'`$, put $`y=Y_{\cdot j}`$, and let $`a`$ count its cap neighbors. Of its fourteen neighbors $`5-2a`$ are ordinary. Hence the sum of squared entries of $`y`$ on $`O`$ equals $`14-2a`$ by subtracting all matched corner, cap and exterior entries from 23. Extend $`\epsilon`$ by zero off the corners. Then $`A\epsilon=-2\epsilon+t`$, so $`Ay=-4y-2\mathbf1`$ and $`\epsilon^\mathsf T y=-t'_j`$ give $`t^\mathsf T y=2t'_j`$. Consequently the forty **integers** $`z_i=t_i t'_j y_i+2/5`$ on $`O`$ satisfy
```math
\sum z_i=18,\qquad
\sum z_i^2=22-2a,\qquad
\sum\binom{z_i}{2}=2-a .
```
Here the binomial polynomial is nonnegative also at negative integers.

Call the copy with an eligible square the second one. Choose an unpaired cap $`b`$ whose two witnesses are nonadjacent there. Let $`j`$ be one of those witnesses, so $`a\ge1`$. At the corresponding cap in the first copy let the two ordinary witnesses be $`x,x'`$, both in $`O`$. The sum of $`y`$ on the matched neighbors of $`b`$ in the corners, caps and exterior is minus one, since the unique common neighbor of $`b,j`$ in the second copy is among those sites. As $`y_b=-1`$, the equation at $`b`$ gives
```math
y_x+y_{x'}=3.
```
Their two corner signs are opposite, so $`|z_x-z_{x'}|=3`$. Two integers differing by three have binomial costs totaling at least two, contradicting the available $`2-a\le1`$. This excludes the last sign.

The argument places no restriction on automorphisms of the full graph. It does not show how to construct an exterior, force the index to one or decide existence.

## Augmenting the matrix

All the statements hold with $`3I-F`$ replaced throughout the tests by the following 52-row matrix, still determined by the exterior alone.
```math
M_F=\begin{pmatrix}
-13&\mathbf1^\mathsf T\\ \mathbf1&3I-F
\end{pmatrix}.
```
Indeed $`w`$ already lies in $`\mathcal K`$ because the integral column lattice contains $`\mathbf1`$. Subtracting the sum of the four corner classes gives a member of $`B`$ of squared norm $`-13`$ pairing to one with every exterior site. Use this member as an additional generator of $`B_0`$. All index arguments go through, and both embeddings of the enlarged $`B_0`$ are identified at once. This can help if the original 51 rows fail to span or to generate $`B`$.

Here is the precise relation to the visible Euclidean determinant. The lattice generated by $`w`$ and the 55 visible site classes has Gram description $`P_S\oplus M_F`$ after changing one generator. Its real span splits into the time direction and the span of the visible Euclidean vectors. Thus rank 41 of $`M_F`$ is equivalent to rank 44 of the visible Euclidean Gram matrix. This is also equivalent to the absence of a nonzero $`-4`$ eigenvector supported on the 44 missing sites, by the projector description. At full rank, projection orthogonal to the primitive vector $`w`$ divides the absolute determinant by nine. Take the index-three sublattice of this projection generated by all visible differences and three times any one visible vector. The index is three since this sublattice is integral and the single vector has nonintegral squared norm. Its determinant is therefore
```math
45\,\delta(M_F)=45^2\,7^{44-r}\,[B:B_0]^2 .
```
In particular imposing determinant 49 directly on these visible difference generators would be vacuous. The least value allowed by this formula is 99,225.

The positive determination of $`B`$ is what matters in the proof. At a larger index the same comparison works if the exterior data uniquely specify the embedded overlattice $`B`$ of the given $`B_0`$ among all completions. For a concrete sufficient test one can examine subgroups of $`B_0^*/B_0`$ on which the pairing modulo one vanishes. The preimage of such a subgroup is an integral overlattice, and conversely every integral overlattice arises this way. Only subgroups whose squared order is $`\delta(M_F)/(45\cdot7^{44-r})`$ for an allowable rank and whose resulting discriminant has the required 3- and 5-parts above need be considered. One surviving subgroup suffices for the comparison. No assertion is made that each such subgroup admits a graph.

## A test using just the two Smith factors before the last

For either matrix of rank 41 above, write the positive Smith factors as $`d_1\mid\cdots\mid d_{41}`$. The following suffices in place of product 2,205.
```math
d_{40}=3^a7^b\quad(a,b\ge1),\qquad
\gcd(d_{39},21)=1.
```
There is no upper bound on $`a,b`$ or $`d_{41}`$ in this test. We keep the eligible-square assumption.

Indeed $`B_0`$ has rank 39 modulo both three and seven. At seven, $`C`$ is unimodular and $`\mathcal K`$ has rank $`r+1`$ modulo seven. Hence $`B`$ has rank $`r-3`$ there, forcing $`r=42`$. In particular $`[B:B_0]`$ is fixed. Away from three and seven, the corresponding primary part of $`D(B_0)`$ is cyclic and has only one subgroup of the required order.

At both remaining primes $`p`$, the $`p`$-part of $`D(B)`$ is elementary of order $`p^2`$ with anisotropic pairing. At three this follows from the explicit corner pairing with reversed sign. At seven it follows from the [rank-42 anisotropy](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/maximal-marked-lattice/README.md#passing-to-the-same-determinant). To check the identification, $`C`$ splits off unimodularly at seven. So does $`w`$ in $`\mathcal K`$, with its orthogonal projection generated by all $`u_i`$. Locally at seven this is exactly the [graph lattice](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/attempts/wave71-modular-theta-extension/derivation.md#2-exact-even-neighbor-and-its-scaled-dual), generated by the differences and $`3u_1`$ since three is a unit.

Work over the rationals with denominators prime to $`p`$. Choose inside $`B_0`$ a rank-39 summand with unit Gram determinant by lifting a basis modulo the radical. It splits off orthogonally from every candidate $`B`$. On the rank-two complement in $`B`$ the Gram is $`p`$ times a unimodular binary form anisotropic modulo $`p`$. Indeed this follows from the two Smith factors $`p,p`$ and the anisotropy of the discriminant pairing. Every primitive vector there has squared length of valuation exactly one. Consequently, within the common rational two-space, any vector outside that complement lattice has squared length of negative valuation, by clearing its minimal power of $`p`$ in the denominator. This determines the complement lattice uniquely. Thus all local lattices, and hence $`B`$ itself, agree.
