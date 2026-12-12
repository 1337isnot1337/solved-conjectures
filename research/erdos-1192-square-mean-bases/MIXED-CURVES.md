# A covering threshold for polynomial curves in general position

[Problem 1192](README.md) · [Research issue 802](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [Proof checks and sources](CURVE-REVIEW.md)

**Partial theorem, 12 December 2026.** The [earlier result on signed translates](SIGNED.md) treats copies of a single set, including a moment curve. Here the parametrizations can have different degrees, shapes and linear transformations. We impose an explicit independence condition on their leading coefficients. It allows arbitrarily many translates of each chosen parametrization. It does not in general allow its reflection as another parametrization.

Fix integers $`D\ge r\ge3`$. Work over a finite field $`k=\mathbb F_q`$ of sufficiently large characteristic in terms of $`r,D`$. Constants below may depend on $`r,D`$ only. Write

```math
 P_i(t)=\sum_{j=1}^{d_i} a_{ij}t^j,\qquad
 a_{ij}\in k^r,\quad r\le d_i\le D.
```

Use two hypotheses.

1. The vector $`P_i'(t)`$ never vanishes at a finite parameter over the algebraic closure.
2. For every list of nonnegative integers $`e_i`$ with $`\sum e_i=r`$, take the first $`e_i`$ columns from each list
   $`a_{i,d_i},a_{i,d_i-1},\ldots,a_{i,d_i-r+1}`$.
   The selected $`r`$ columns are linearly independent.

In particular each individual list is a basis, and different lists have different leading directions. For $`d_i=r`$ the first hypothesis follows from the second. Thus we may apply a different invertible linear map to each moment curve, subject to the second hypothesis.

Let $`B`$ be a union of $`m`$ curves $`b+P_i(k)`$, allowing several shifts $`b`$ for any $`i`$. Count only the copies used. Put

```math
 R_B(y)=\#\{(x_1,\ldots,x_r)\in B^r:\textstyle\sum x_j=y\},
 \qquad E_r(B)=\sum_{y\in k^r} R_B(y)^2 .
```

**Theorem.** As $`q`$ grows, the minimum number of curves needed for $`rB=k^r`$ is $`\Theta_{r,D}((\log q)^{1/r})`$. Among covering unions the minimum energy is $`\Theta_{r,D}(q^r(\log q)^2)`$. More precisely, for some positive $`c,C`$, every such union with $`1\le m\le c(\log q)^{1/r}`$ misses at least

```math
 q^r\exp(-Cm^r)
 \tag{1}
```

targets in its $`r`$-fold sum. The upper bounds can use just degree $`r`$ and one shift per parametrization. They can also use shifts of any single admissible parametrization. Section 6 gives a product formula for the missed proportion. In particular a bounded number of these generally positioned curves cannot even give a density-one covering. The [finite reduction](VECTOR-TRANSFERS.md) leaves the case of general bases open.

We use one finite map for each possible choice of the types of summands and their total shift. The main point is that the branch hypersurfaces for these maps are disjoint **as lists of irreducible components**. They may meet in lower dimension. The proof detects each individual critical parameter as a pole in the space of normals.

## 1. Maps for unordered groups of summands

Fix multiplicities $`e=(e_i)`$ as above and a total shift $`b`$. Use only positive multiplicities in the following formulas. Over the algebraic closure start with the ordered map

```math
 F(t)=b+\sum_{i}\sum_{j=1}^{e_i}P_i(t_{ij}).
```

This map is finite. Use the chosen columns of hypothesis 2 as output basis. Put $`l_i=d_i-e_i+1`$ and give each variable in group $`i`$ weight $`1/l_i`$, clearing a common denominator if desired. The output for column $`a_{ih}`$, $`l_i\le h\le d_i`$, has highest weighted part $`\sum_j t_{ij}^h`$. Every other term has weight strictly below one. The consecutive power sums from $`l_i`$ through $`d_i`$ vanish simultaneously only at zero. Indeed, if there are $`s`$ distinct nonzero values, the first $`s`$ equations give an invertible Vandermonde system on their multiplicities times their $`l_i`$-th powers. The multiplicities are less than the characteristic.

Consequently these weighted homogeneous forms have only the origin as common zero. Write $`R`$ for the polynomial ring in the ordered parameters. The forms constitute a homogeneous system of parameters, hence a regular sequence since $`R`$ is Cohen–Macaulay. If the variable weights after clearing denominators are $`w_a`$ and the degrees of the forms are $`u_a`$, the Hilbert series of their quotient is
```math
 H_R(z)\prod_a(1-z^{u_a})=\frac{\prod_a(1-z^{u_a})}{\prod_a(1-z^{w_a})}.
```
Lift a homogeneous vector-space basis of that quotient. It generates $`R`$ over the ring of leading forms by induction on weight. It is a free basis there by the Hilbert series, since the forms are algebraically independent. The same basis works for the actual outputs. In the generation argument replace a leading form by the corresponding output, reducing the extra terms by induction. In a putative relation keep just the terms of highest weight using output weights $`u_a`$. This would give a nonzero relation in the leading-form basis. Thus $`F`$ is finite free with degree obtained by setting $`z\to1`$ in the quotient series,
```math
 \prod_a \frac{u_a}{w_a}=\prod_i\frac{d_i!}{(d_i-e_i)!}.
```

Divide by the permutations within each group, using the coefficients of the monic root polynomial in that group as coordinates. Write $`H_e=\prod_i S_{e_i}`$ for the permutation group and $`f_{e,b}`$ for the resulting unordered map from affine $`r`$-space to affine $`r`$-space. It is finite by the submodule property over the Noetherian output ring. By Newton's identities the coordinate polynomials have degree at most $`D`$. Since the ordering map has degree $`|H_e|`$, the generic degree of $`f_{e,b}`$ is
```math
 h_e=\prod_i \binom{d_i}{e_i}.
```
Even when $`h_e=1`$ we must keep track of the individual roots. A rational unordered solution need not split into rational summands.

A **test** is the pair $`(e,b)`$ with the maps just described. Use each such pair only once. The characteristic is taken larger than $`D^r`$. All the ordered maps are then generically separable, and all the permutation groups on their sheets have order prime to the characteristic.

## 2. Critical points at a generic normal

Write $`J`$ for the determinant of the $`r`$ columns $`P_i'(t_{ij})`$ of the ordered map. It is nonzero as a polynomial, since every derivative curve spans the vector space and we can choose the columns independently, one at a time. For a projective row vector $`\lambda`$ consider

```math
 g_i(T)=\lambda P_i'(T).
 \tag{2}
```

For any $`\lambda`$ this is a nonzero polynomial by hypothesis 2. At a generic $`\lambda`$ it has $`d_i-1`$ distinct finite roots on which the Galois group over the geometric function field of the normals acts transitively. Indeed, the polynomial in $`T`$ and the free row entries is linear in the latter and primitive over the polynomial ring in $`T`$ by hypothesis 1. Thus it is irreducible. Passing to projective coordinates removes a free scaling parameter and does not change its roots. Separability follows from the bound on the degree.

To keep track of *every* component of $`J=0`$, consider the incidence of a tuple and a normal annihilating all its columns. It has finite fibers over the normal space by (2), hence dimension at most $`r-1`$. Every component of $`J=0`$ has dimension $`r-1`$. On each one the generic rank is therefore $`r-1`$, for otherwise the family of normals would have positive dimension. Its unique generic normal is generic in the projective normal space by the same dimension count. Thus all the selected roots in (2) are simple, whether or not a root is selected twice. At rank $`r-1`$ the adjugate is a nonzero multiple of $`w\lambda`$, with $`w`$ a right kernel vector. Differentiating $`J`$ in a coordinate with $`w_{ij}\ne0`$ gives a nonzero multiple of
$`w_{ij}\lambda P_i''(t_{ij})`$. In particular $`J`$ is squarefree.

The chain rule expresses $`J`$ as the pulled-back unordered Jacobian times the within-group Vandermonde factors, up to sign. These factors give exactly the diagonals. No component of the unordered critical locus pulls back generically to a diagonal, since that would give a repeated factor in $`J`$. Away from the diagonals the quotient is étale, so the unordered Jacobian vanishes with multiplicity one on every component of its zero set. At the generic point of a diagonal precisely two parameters in one group coincide, and the unordered map is étale there.

For either the ordered or the unordered map, write $`h`$ for its generic degree, respectively $`|H_e|h_e`$ or $`h_e`$. At a generic point of any critical divisor, its restriction to its image is separable. In fact the corresponding residue field degree is at most $`h`$ by the valuation degree inequality. The image has dimension $`r-1`$ by finiteness. Thus at a generic branch value the normal of this image is precisely the normal computed from the columns above. The ramification index is two. To see it directly, choose local coordinates transverse and parallel to the divisors at generic smooth points. The tangential differential has rank $`r-1`$ by separability. A parameter transverse to the image pulls back to a unit times a power of a transverse parameter, with exponent at most $`h`$. Differentiation therefore gives Jacobian order one less than that exponent. Its order is one here.

## 3. Separating the branch divisors by their poles

Consider all tests, counting each pair $`(e,b)`$ just once. Work in a simultaneous splitting field of (2) over the geometric function field of $`\lambda`$. No independence of these splitting fields is assumed.

For any root $`\alpha`$ of $`g_i`$ there is a valuation in this field at which $`P_i(\alpha)`$ has a pole and **all** the other root values are integral. Start at the hyperplane $`\lambda a_{i,d_i}=0`$. There the leading coefficient of $`g_i`$ has a simple zero and the next coefficient is a unit by hypothesis 2. The reciprocal polynomial has a simple root at zero after reduction. Equivalently, after passing to the completion, exactly one root of $`g_i`$ has a pole and the others are integral. This also follows from the Newton polygon. The leading coefficients of all $`g_j`$ for $`j\ne i`$ are units, since their leading directions differ. Their roots are integral. At the pole the leading vector term of $`P_i`$ cannot cancel. Extend the valuation and use transitivity on the roots of $`g_i`$ to place the pole at the prescribed $`\alpha`$.

Consequently a vector of the form

```math
 b+\sum_{i,\alpha:\,g_i(\alpha)=0} n_{i,\alpha}P_i(\alpha),
 \qquad n_{i,\alpha}\in\{0,\ldots,r\},
 \tag{3}
```

determines all its multiplicities and the shift. Subtract two identities and test one pole at a time. A nonzero multiplicity difference has absolute value at most $`r`$ and remains nonzero in the field.

Suppose two ramification points above the generic point of the same branch divisor are taken, allowing two different tests. Their common value gives them the same normal, namely the normal of that divisor. It is generic in the normal space by Section 2. Over an algebraic closure of its function field the two values have form (3). Equality determines the same $`e`$, the same $`b`$ and the same unordered solution. In particular each geometric branch divisor belongs to only one test. Within that test exactly one of the following occurs at its generic point.

* The unordered solution has no repeated roots in any group. It is the only ramification point of the unordered map there, with index two.
* It has one double root in one group and all remaining roots within the groups are simple. The unordered map is étale on the entire fiber there. Only that one unordered solution has a repeated root, and the local ordering of the colliding pair has index two.

Here uniqueness is over the geometric generic point. The residue extensions in Section 2 are separable, so there is no hidden purely inseparable multiplicity. Distinct divisors in the source cannot pass through the same generic ramification point. For every group with $`e_i\ge2`$ the second case occurs along the image of its diagonal by finiteness.

## 4. The joint monodromy

Fix a test and abbreviate $`H=H_e`$ and $`h=h_e`$. There are $`h`$ geometric unordered solutions at a generic target. Above each, the possible orderings form an $`H`$-torsor, a set on which the reordering group acts freely and transitively. Monodromy permutes the blocks and commutes with reordering. Once a reference ordering in each block is chosen, it is therefore contained in the wreath product
```math
 W_e=H^h\rtimes S_h.
```
The factors $`H`$ act by translations on the orderings, on the side opposite to the reordering action. We claim that the joint geometric group is the full product of these groups over all distinct tests.

First consider the unordered covers. Each has transitive geometric action since its source is irreducible. Its inertia at any affine branch divisor acts by a transposition, by the first case in Section 3 and tame ramification. In the joint group this inertia acts trivially on all other tests.

Here is the generation argument to account for possible ramification at infinity. Over an algebraically closed field $`K`$, a finite Galois extension of $`K(y_1,\ldots,y_r)`$ of order prime to the characteristic, unramified at all affine divisors, is trivial. View the last variable as the coordinate on the affine line over $`K_0=K(y_1,\ldots,y_{r-1})`$. Every finite place of that line comes from an affine divisor after clearing denominators. Its normalization is étale at such places, since the residue extensions are separable in this prime-to-characteristic Galois situation. Over an algebraic closure of $`K_0`$ each connected cover of the line so obtained is trivial. Its completion could ramify tamely only at infinity, which for degree $`j>1`$ would give $`2g-2\le-2j+(j-1)\lt-2`$ by Riemann–Hurwitz. Thus the extension is constant in the last variable. For instance embed the function field into $`\overline{K_0}(y_r)`$ and use separability and Galois correspondence for constant extensions. Any ramification along an affine divisor of the other variables would persist after adjoining $`y_r`$. Induction proves the assertion.

Apply this to the quotient of a geometric Galois closure by the normal subgroup generated by affine inertia. Thus the transpositions generate each unordered group, which must be symmetric by transitivity. Conjugating by lifts of that symmetric group gives every transposition in that test alone, on projecting to all unordered groups. This proves surjectivity onto the product of the $`S_h`$, including the trivial actions when $`h=1`$.

Now fix a group of summands $`i`$ with $`e_i\ge2`$. In the second case of Section 3, inertia exchanges two roots in that group of a single unordered block. It fixes all other blocks pointwise and acts trivially on all other tests. On the ordered solutions of the selected test the full geometric action is transitive, again by irreducibility of the source. Thus a block stabilizer acts transitively inside that block. As it acts there by translations in $`H`$, it realizes all of $`H`$. Conjugation now gives every transposition in the factor $`S_{e_i}`$ of that one block. Block transitivity supplies them in all blocks. Doing this for each $`i`$ and each test gives the whole product of the kernels $`H^h`$. Together with the unordered actions this proves the claim. All reorderings are defined over $`k`$, so arithmetic monodromy is contained in the same product and there is no further constant-field restriction.

## 5. Uniform counting as the list grows

Here are details of the error bound. They matter because an estimate with unspecified dependence on $`m`$ would not prove the claimed order. Take any $`s`$ distinct tests above. Use $`h_j`$ for their unordered degrees and $`W_j`$ for their wreath products, and put $`N=\prod |W_j|`$. Remove the union of the branch loci from the target, leaving $`U`$. The removed set is contained in a hypersurface of degree $`O_{r,D}(s)`$. Indeed each locus is the projection of the graph over a Jacobian zero set. Use Bézout on that graph and the bound on degree under a linear projection. The ordered maps are finite étale over $`U`$.

For any union $`\mathcal C`$ of conjugacy classes in $`\prod W_j`$ we claim

```math
 q^{-r}\#\{y\in U(k):\mathop{\mathrm{Frob}}_y\in\mathcal C\}
 =\frac{|\mathcal C|}{N}+O_{r,D}(A^s q^{-1/2})
 \tag{4}
```

for a constant $`A=A(r,D)>1`$. Here Frobenius acts by raising coordinates to the $`q`$-th power. We give the point count explicitly, in the spirit of the [signed-translate argument](SIGNED.md).

Above $`U`$ take the cover listing the unordered solutions of each test in order, and for each solution choosing an ordering of the roots in every group. This amounts to $`h_j`$ blocks of $`r`$ scalar variables for test $`j`$, each satisfying the **ordered** equations $`F_j(x_{j,a})=y`$. Require the unordered images of these blocks to be pairwise distinct within each test. There are $`N`$ lists over each geometric point. The listing cover is geometrically irreducible by Section 4, since the product group acts transitively on the lists. Its closure is an irreducible component of the equation set. Its degree is at most $`D^{r\sum h_j}`$ by Bézout, and its projection to the target is finite.

For a prescribed element $`\sigma`$ of the product, twist the listing so the rational points are precisely the lists whose $`q`$-power Frobenius gives the indicated permutation of **scalar slots**, including all internal reorderings. Concretely, along each permutation cycle of length $`l`$ write one scalar in a basis of $`\mathbb F_{q^l}`$ over $`k`$ and use successive Frobenius conjugates of the basis for the other scalars. This linear change becomes invertible over the algebraic closure by separability. In these coordinates Frobenius preserves the equation set and the open condition on the lists, so the desired component descends to $`k`$. Finiteness, degree and geometric irreducibility are unchanged.

We need only the hypersurface point estimate. Assume $`q>N^2`$, since otherwise (4) is trivial on increasing $`A`$. Choose a $`k`$-linear form on the list variables separating the $`N`$ points of the geometric generic fiber. Each pair forbids at most a $`1/q`$ fraction of the choices. Project onto $`y`$ and this form. The image is a closed absolutely irreducible hypersurface of degree $`\delta\le D^{r\sum h_j}`$. Closedness follows from finiteness. For the degree bound one can intersect the image with general linear spaces, then lift the intersection and apply the affine degree bound upstairs. Its defining equation can be taken monic of degree $`N`$ in the last variable, since this function is integral over the integrally closed ring $`k[y]`$ and takes $`N`$ distinct generic values. Off the branch loci and the discriminant of this equation the projection identifies the geometric fibers bijectively, hence also the rational points. The discriminant has degree $`O(\delta^2)`$ by the resultant formula. Excluding these exceptional targets costs $`O_{r,D}(N(s+\delta^2)q^{r-1})`$ hypersurface points.

By [Cafure and Matera, as stated in Slavov, Theorem 3](https://arxiv.org/pdf/1703.05062v3#page=2), the hypersurface count differs from $`q^r`$ by at most

```math
 (\delta-1)(\delta-2)q^{r-1/2}+5\delta^{13/3}q^{r-1}.
```

Both $`N`$ and $`\delta`$ are at most constants to the power $`s`$. Thus for each $`\sigma`$ the number of lists over $`U`$ with this Frobenius permutation is $`q^r+O_{r,D}(A^s q^{r-1/2})`$. Sum over $`\sigma\in\mathcal C`$ and divide by $`N`$. Each eligible target contributes precisely $`N`$ labelings to this sum. This proves (4).

## 6. The covering and energy estimates

Let $`\mathcal T`$ be the set of distinct pairs $`(e,b)`$ that arise from selecting $`r`$ copies with repetition from the given $`m`$ curves, adding their shifts and grouping by parametrization. Thus $`s=|\mathcal T|\le m^r`$. In one test a rational ordered solution exists exactly when an unordered block is fixed by Frobenius and its internal permutation is the identity. For a uniform element of $`W_e`$, a prescribed set of $`j`$ blocks satisfies this condition with probability $`(h_e-j)!/(h_e!|H_e|^j)`$. Inclusion-exclusion and (4) give the formula

```math
 \frac{|k^r\setminus rB|}{q^r}
 =\prod_{(e,b)\in\mathcal T}
   \left(\sum_{j=0}^{h_e} \frac{(-1)^j}{j!|H_e|^j}\right)
   +O_{r,D}(A^s q^{-1/2}).
 \tag{5}
```

We absorbed the $`O_{r,D}(s/q)`$ proportion of discarded targets by enlarging $`A`$. If $`|H_e|=1`$, all the selected parametrizations are distinct and $`h_e\ge2`$, so the factor is between $`1/3`$ and $`1/2`$. For $`|H_e|\ge2`$ the alternating sum lies between $`1-1/|H_e|`$ and $`1-1/(2|H_e|)`$. Thus each factor is between $`1/3`$ and $`1-1/(2r!)`$. Taking $`m\le c(\log q)^{1/r}`$ with $`c`$ sufficiently small proves (1).

Conversely, take $`m_0=\lfloor c(\log q)^{1/r}\rfloor`$ copies with different parametrizations. They have at least $`\binom{m_0}{r}`$ distinct tests. Alternatively choose that many distinct sums of $`r`$ different shifts of a single parametrization. Independent uniform choices of the $`m_0`$ shifts work with probability $`1-o(1)`$ by a union bound. In either case (5) bounds the missed proportion by $`q^{-\beta}`$ for some $`\beta>0`$ and all sufficiently large $`q`$.

Choose a fixed integer $`l>r/\beta`$. Use $`l`$ batches as above, all with shifts of one parametrization, or with $`lm_0`$ distinct parametrizations in joint general position. The latter choices exist already at degree $`r`$. For random columns each required determinant is a nonzero polynomial of degree $`r`$ in independent entries. A union bound over $`O_r((lm_0)^r)`$ tests gives failure probability $`o(1)`$, and each individual frame is invertible so hypothesis 1 holds. Translate each batch by an independent uniform vector. This translates its own sumset uniformly because $`r`$ is invertible. The expected number of targets missed by all batches is at most $`q^{r-l\beta}\lt1`$. Some choice therefore covers, without even using sums mixing different batches.

For the lower energy bound discard duplicate copies. Each remaining curve has at least $`q/D`$ distinct points by a nonconstant coordinate. Its geometric closure is an irreducible curve of degree at most $`D`$ with a unique point at infinity given by the leading direction. Two different parametrizations therefore have distinct closures. Two different translates of a single curve also have distinct closures. Invariance under a nonzero translation would give more than $`D`$ collinear points by iteration in large characteristic, forcing the irreducible curve to be a line, contrary to hypothesis 2. By Bézout each pair of distinct closures meets in at most $`D^2`$ points. The first $`\lfloor c(\log q)^{1/r}\rfloor`$ distinct copies in any covering union thus give $`|B|\gg q(\log q)^{1/r}`$. Cauchy–Schwarz gives

```math
 E_r(B)\ge |B|^{2r}/q^r\gg q^r(\log q)^2 .
```

Conversely the ordered map using one parametrization alone is finite of degree at most $`D^r`$, and each geometric fiber has at most $`D^r`$ points by Bézout on the defining equations. Thus its image set has energy at most $`D^r q^r`$. For an overlapping union, partition the points among their copies. Apply the triangle inequality in $`L^{2r}`$ to the Fourier transforms of the parts, using monotonicity of energy under taking subsets. This gives $`E_r(B)\le m^{2r}D^r q^r`$, as required.

The argument measures the cost of general-position polynomial constructions. It gives no lower bound of this order for arbitrary finite bases. A joint cover involving polynomial curves outside the hypotheses, or more general sets, could behave differently.
