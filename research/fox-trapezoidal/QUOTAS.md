# Orientation counts with fixed color totals

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3039>

Fox asks for strict increase to one central plateau, followed by strict decrease, for the absolute Alexander coefficients of every alternating knot. This note strengthens the [first-layer results](https://github.com/1337isnot1337/solved-conjectures/blob/afb64dd4b24d3bc2b45b84103f6cce285051bcb1/research/fox-trapezoidal/FIRST.md) on Boninger’s four-variable refinement. We prove power concavity for each row and column of that layer. The exponent is the reciprocal of a cycle rank. We also strengthen comparisons between the two pairs of variables for the three-mark case. These results leave open the sum across coefficient lines in Fox’s question.

The proof gives a mixed-volume formula for vector lists partitioned into balanced colors. It records both the number of basis vectors of each color and the signs of their coordinates. It extends the consecutive hypersimplex method of Gao and Yuan, <https://arxiv.org/pdf/2609.33651>, to several colors with the individual counts held fixed. We use their mixed-volume convention and their computations for universal hypersimplices. Their one-color result is recovered when we take just one block.

## A basis table

Let $`A`$ be the matrix of a list of $`m`$ columns spanning a real space $`E`$ of dimension $`n`$, with a chosen volume form. Partition the indices into $`s`$ nonempty color classes of sizes $`m_c`$. Suppose the columns within each color sum to zero. Choose $`\xi`$ outside every proper subspace spanned by a sublist. For a basis $`I`$ let $`r_c`$ count the chosen columns of color $`c`$ and let $`i_c`$ count those whose coordinates in $`A_I^{-1}\xi`$ are positive. Write
```math
 C(\mathbf r,\mathbf i)=\sum_I|\det A_I|,
 \qquad \ell_c=m_c-r_c-1,\qquad d=\sum_c\ell_c=m-s-n.
```
The sum is restricted to the indicated counts. Necessarily $`0\le i_c\le r_c\le m_c-1`$ and $`\sum_c r_c=n`$. Use zero outside these ranges. The assertions below refer to admissible counts, allowing a zero table for a choice of $`\mathbf r`$ not attained by any basis.

Take the quotient $`V=\mathbb R^m/\mathrm{im}(A^{\mathsf T})`$ and let $`q_e`$ be the image of the standard vector at index $`e`$. Color totals descend to $`V`$ by balance. Their common kernel $`W`$ has dimension $`d`$. Use the quotient volume from standard coordinate volume and the dual volume on the space parametrized by $`A^{\mathsf T}u`$ for $`u\in E^*`$. Use standard measure on the color totals to induce measure on $`W`$. Equivalently, with the coordinates on any basis $`I`$ set to zero, delete one further coordinate per color to fix the totals. The volume on these remaining coordinates is ordinary volume times $`|\det A_I|`$. This follows by adjoining the off-basis coordinate vectors to the columns of $`A^{\mathsf T}`$.

For $`0\le k\le m_c`$ put
```math
 K_{c,k}=\mathrm{conv}\left\{\sum_{e\in J}q_e:
                      J\subseteq c,\ |J|=k\right\}.
```
Translate each such body into $`W`$ when taking mixed volumes. Denote by $`\mathcal V`$ the coefficient of $`t_1\cdots t_d`$ in the volume of $`\sum_{j=1}^d t_j K_j`$, so this is $`d!`$ times the mixed volume normalized to equal ordinary volume on the diagonal. In dimension zero give the single point its induced volume.

**Theorem 1.** Take one consecutive list for each color, omitting an empty list. Then
```math
 \mathcal V\left((K_{c,i_c+1},\ldots,K_{c,i_c+\ell_c})_{c=1}^s\right)
      =\left(\prod_c\ell_c!\right) C(\mathbf r,\mathbf i).             \tag{1}
```
In particular the table is independent of $`\xi`$ and invariant under simultaneous replacement of all $`i_c`$ by $`r_c-i_c`$.

**Proof.** Choose heights $`h\in\mathbb R^m`$ with $`Ah=\xi`$. Lift each subset sum in the definition of a body by the corresponding sum of heights. Use the mixed subdivision from the upper faces of the sum, as in Section 4.1 of Gao and Yuan. In detail, for positive scales the domains on which the upper envelope is affine subdivide the projected sum. A full-dimensional cell is a sum of projected upper faces exposed with the same horizontal functional and height coefficient one. The common subdivision of the upper normal fans is independent of the positive scales, so we may sum the volume polynomials of these cells and take the desired coefficient.

A horizontal functional on $`W`$ is represented by $`z\in\ker A`$ modulo vectors constant on each color. At a cell use scores $`h_e+z_e`$. Adding a constant in each color has no effect. In color $`c`$ the face of $`K_{c,k}`$ chooses the $`k`$ highest scores, allowing all choices at a tie. If a face is a point, this cell cannot contribute to $`\mathcal V`$ because its volume is independent of that scale.

In a contributing cell with $`\ell_c>0`$, the consecutive cuts after positions $`i_c+1`$ through $`i_c+\ell_c`$ in decreasing order must therefore all split a tie. In particular the positions $`i_c+1`$ through $`i_c+\ell_c+1`$ have the same score. For $`\ell_c=0`$ just take the score in position $`i_c+1`$. Subtract the designated score from every entry in its color. The resulting score vector maps under $`A`$ to $`\xi`$ and has at least $`\sum_c(\ell_c+1)=m-n`$ zeros. Genericity forces exactly that many zeros. The nonzero coordinates form a basis $`I`$ and are $`A_I^{-1}\xi`$, with precisely the counts prescribed. This also rules out a tie at the chosen singleton when $`\ell_c=0`$.

Conversely each such basis determines exactly one functional, by placing its coordinates on the basis and zeros elsewhere and subtracting $`h`$. The difference lies in $`\ker A`$. In the off-basis coordinates described above the chosen faces, up to translations, are the standard hypersimplices of orders $`1,\ldots,\ell_c`$ on $`\ell_c+1`$ entries for each color. They lie in complementary coordinate spaces. Their sum is full-dimensional, so this is a contributing cell. The consecutive standard hypersimplices in dimension $`\ell_c`$ have mixed volume one in the convention of Gao and Yuan, equation (2.7). The squarefree coefficient of their volume polynomial is therefore $`\ell_c!`$. Multiplying these factors and the Jacobian $`|\det A_I|`$ proves (1). The same coordinate calculation works in dimension zero, with only one functional. Finally replace $`\xi`$ by $`-\xi`$ to get the reversal symmetry.

## Strong inequalities

Hold all counts fixed except $`i=i_c`$ and put $`a_i=C(\mathbf r,\mathbf i)`$ and $`\ell=\ell_c`$. Extend by zero outside $`0\le i\le r_c`$.

**Theorem 2.** For $`\ell=0`$ the row is constant. For $`\ell\ge1`$ we have
```math
 (\ell+1)a_i^2\ge a_i(a_{i-1}+a_{i+1})+(\ell-1)a_{i-1}a_{i+1}
               \qquad(0\le i\le r_c).                                \tag{2}
```
If the row is nonzero, it is positive throughout the indicated range and $`a_i^{1/\ell}`$ is concave there. At an interior index equality in ordinary log-concavity requires all three coefficients to be equal.

**Proof.** Constancy for $`\ell=0`$ follows from (1). For positive $`\ell`$ and $`0\lt k\lt m_c`$ one has
```math
 2K_{c,k}\supseteq K_{c,k-1}+K_{c,k+1}
```
before translating. This follows by taking support values, which are sums of the $`k`$ largest scores. Thus for $`\ell=1`$ the result follows from monotonicity and additivity of mixed volumes, including the endpoints since $`K_{c,0}`$ and $`K_{c,m_c}`$ are points.

For $`\ell\ge2`$ apply Alexandrov–Fenchel to the first and last bodies in the color list in (1). We give the multiplicities in the two resulting repeated-endpoint lists. Write $`D_j`$ for the universal hypersimplex of order $`j`$ on $`\ell+1`$ entries. With the first body repeated and the last omitted there are two possibilities for the number of strictly higher scores. If it is $`i`$, the tied faces are $`D_1,D_1,D_2,\ldots,D_{\ell-1}`$. If it is $`i-1`$, they are $`D_2,D_2,D_3,\ldots,D_\ell`$. Indeed a contributing cell needs at least $`\ell+1`$ tied entries in this color, since the directions of the faces of a tie of size $`b`$ span at most $`b-1`$ dimensions. The other colors already require their original tie sizes. Genericity therefore gives the exact same tie sizes as before. The mixed volumes in the two cases are $`1/\ell`$ and $`(\ell-1)/\ell`$, by equations (2.8) and (2.9) of Gao and Yuan. For the other repetition use the reflected formulas. After division by the common factorials, Alexandrov–Fenchel now reads
```math
 a_i^2\ge
 \frac{a_i+(\ell-1)a_{i-1}}{\ell}
 \frac{a_i+(\ell-1)a_{i+1}}{\ell},
```
which gives (2).

If a row contains a positive entry, all $`K_{c,k}`$ with $`0\lt k\lt m_c`$ have the same direction space, being linear images of full-dimensional hypersimplices in parallel affine hyperplanes. After suitable translations every one contains a small positive multiple of every other one. By (1) and monotonicity all entries of that row are positive.

The power inequality and equality condition now follow by the numerical implication of Gao and Yuan, Lemma 5.2 and Theorem 1.1 with their parameter $`d=\ell+1`$. For the equality condition directly, if $`a_i^2=a_{i-1}a_{i+1}>0`$, (2) forces $`2a_i\ge a_{i-1}+a_{i+1}`$ and hence equality in the arithmetic–geometric mean inequality.

**An exchange between colors.** Take two distinct colors $`c,b`$ with $`\ell_c=l\ge1`$ and $`\ell_b=m'\ge1`$. Let $`e_c,e_b`$ be the corresponding unit vectors. Define
```math
 C_-=C(\mathbf r-e_c+e_b,\mathbf i),\qquad
 C_+=C(\mathbf r+e_c-e_b,\mathbf i).
```
The following comparison holds, with the same zero convention.
```math
 C(\mathbf r,\mathbf i)^2
 \ge
 \left(C_-+\frac{C(\mathbf r-e_c+e_b,\mathbf i-e_c)}{l}\right)
 \left(C_++\frac{C(\mathbf r+e_c-e_b,\mathbf i-e_b)}{m'}\right).
                                                                    \tag{3}
```
Here the transfer keeps the positive counts fixed in its leading term. One may reverse the column signs of a whole color first to exchange the two sign conventions for that color.

For (3) apply Alexandrov–Fenchel to the last bodies of these two lists. When the final body of $`c`$ is repeated and that of $`b`$ dropped, the list lengths become $`l+1,m'-1`$. The same tie argument applies. A tie of $`l+2`$ entries in $`c`$ with $`i_c`$ higher scores gives the universal mixed volume $`l/(l+1)`$, and one with $`i_c-1`$ higher scores gives $`1/(l+1)`$, by reflection of the two repeated-entry formulas. This includes $`l=1`$. If $`r_c=0`$, the required tie is larger than the color itself and both terms are zero. The shorter list in $`b`$ is consecutive with its original start, even when it becomes empty and the singleton convention applies. Including the factorial ratio $`(l+1)/m'`$ from (1), the first repeated-body mixed volume divided by the original factorials is
```math
 \big(lC_-+C(\mathbf r-e_c+e_b,\mathbf i-e_c)\big)/m'.
```
Interchanging the colors gives the other one. Their product gives (3).

## Consequences for alternating diagrams

Take the grounded row Laplacians $`L_A(X,Y)`$ and $`L_B(Z,W)`$ and the coupling from the [first-layer note](https://github.com/1337isnot1337/solved-conjectures/blob/afb64dd4b24d3bc2b45b84103f6cce285051bcb1/research/fox-trapezoidal/FIRST.md). Write $`p,q`$ for their sizes and $`m_A,m_B`$ for the number of nonloop arrows before adding reversals. The cycle ranks are $`\beta_A=m_A-p`$ and $`\beta_B=m_B-q`$. The first coupling layer $`M`$ has bidegree $`(p-1,q-1)`$.

**Every first layer.** If $`M`$ is nonzero, each row of its coefficient array in the $`X,Y`$ pair satisfies (2) with $`\ell=\beta_A`$. In particular the $`1/\beta_A`$ powers are concave. Each column has the same properties with $`\beta_B`$. Any nonzero nonnegative combination of parallel rows or columns has the corresponding properties as well.

Indeed fixing a monomial in the other pair gives a polynomial
```math
 [u]\det(L_A+u N)
```
where $`N`$ is a grounded nonnegative circulation Laplacian, by the planar two-root argument. The same holds for a sum with nonnegative multipliers. Identify the component grounds and take incidence vectors pointing from heads to tails. A target positive away from the root and negative there gives the orientations of inward trees. Take color one to consist of the $`m_A`$ original arrows and count $`p-1`$ of them with either sign. Take color two to consist of the extra circulation and count one column, required to have positive coordinate. Integral weights are handled by parallel copies, rational weights by scaling, and real weights by limits using the fixed finite family of rows. Formula (2) applies since $`m_A-(p-1)-1=\beta_A`$. Connectivity after identifying the grounds and positive rank ensure $`\beta_A\ge1`$. Exchanging sides proves the other assertion.

**Three marks.** Suppose the two connected digraphs have three distinct marks each and the three-mark coupling of the first-layer note. Write $`T_A,T_B`$ for the tree polynomials and $`D_A,D_B`$ for the tree polynomials after identifying each set of three marks. Denote the coefficient with first exponent $`i`$ of any homogeneous bivariate polynomial $`H`$ by $`H[i]`$. With $`i,j`$ counting the first exponent in each pair in $`M`$, one has
```math
 M[i,j]^2\ge
 T_A[i]\,T_B[j]\,
 \left(D_A[i]+\frac{D_A[i-1]}{\beta_A}\right)
 \left(D_B[j]+\frac{D_B[j-1]}{\beta_B}\right).
                                                                    \tag{4}
```
Indeed the glued graph from that note gives a two-color basis table. Use the orientations from the gluing, including the indicated reversal on the second side. The middle totals are $`p-1,q-1`$, and the two neighboring products are $`D_A T_B,T_A D_B`$. Apply (3). The same conclusion holds with either exponent in either pair used as the first one, by choosing the original orientation of each color accordingly. Dropping both fractional terms gives the ordinary exchanges of Boninger’s Conjecture 1.7 at <https://arxiv.org/pdf/2608.28484> in the convention with the first pair inverted. The extra terms involve the two adjacent coefficients separately.

These comparisons do not directly apply to a sum of terms along a diagonal of the middle table, and the full Alexander polynomial also has the other layers.
