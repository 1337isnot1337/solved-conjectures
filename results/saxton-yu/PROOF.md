# A logarithmic period for the Saxton–Yu permanent conjecture

[Overview](README.md) · [Source and proof audit](AUDIT.md) · [Finite checks](check.py)

## Statement

Let $K$ be a field of characteristic zero. Take $h\ge 1$ linear forms

```math
 u_i=\sum_{j=1}^n c_{ij}x_j,\qquad
 N(S)=\{j:c_{ij}\ne0\text{ for some }i\in S\}.
```

Let $`a_1,\ldots,a_h`$ be positive integers, $`a(S)=\sum_{i\in S}a_i`$ and $`D=\sum_i a_i`$.

**Theorem (Saxton–Yu, weighted form).** If

```math
 |N(S)|\ge a(S)+|S|-1
 \qquad(\varnothing\ne S\subseteq [h]),
 \tag{1}
```

then

```math
 \prod_{i=1}^h u_i^{a_i}\ne 0
 \quad\text{in }K[x_1,\ldots,x_n]/(x_1^2,\ldots,x_n^2).
 \tag{2}
```

In particular, if every $k$ rows meet at least $2k-1$ columns, some square submatrix using all rows has nonzero permanent. This is the case when all the exponents are one. The coefficient of a squarefree monomial in that case is precisely the permanent on its columns.

This proves [Yu's Conjecture L7.3 and Saxton's L7.2](https://www.preprints.org/manuscript/202603.0035). We will use a torus integral to detect a nonzero coefficient in the presence of arbitrary cancellations. The essential step is to move the logarithmic volume form into a complex of forms carrying the product of **all** the column forms. A wedge of logarithmic differentials then cancels at most $h-1$ columns.

## Reduction to a strict support condition

It suffices to prove the theorem over the complex numbers. The finitely many entries generate a finitely generated extension of the rationals, which embeds in the complex numbers by choosing algebraically independent images for a transcendence basis and extending through the finite algebraic extension. The assertions only test vanishing of entries and polynomial expressions in them.

Induct on $h$, and for fixed $h$ on $n$. For $h=1$ choose $a_1$ supported variables. Their coefficient is $a_1!$ times the product of the chosen entries. Discard zero columns.

If a nonempty proper $S$ has equality in (1), apply induction to the rows in $S$ and separately to the remaining rows after removing $N(S)$. Indeed, for any nonempty set $T$ of remaining rows, subtract the equality for $S$ from the bound for $`S\cup T`$. Multiply a surviving squarefree monomial from each problem. Its coefficient factors, since the rows of $S$ must use all $a(S)$ chosen variables in $N(S)$. This proves (2) in that case.

If the full set has slack and there is no proper equality, remove any column. All the inequalities persist, and a nonzero projected product suffices. Thus it remains to treat $h\ge2$ with

```math
 n=D+h-1,\qquad |N(S)|\ge a(S)+|S|
 \quad(\varnothing\ne S\subsetneq [h]).
 \tag{3}
```

Use homogeneous row coordinates $`y_1,\ldots,y_h`$. Write $`l_j(y)=\sum_i c_{ij}y_i`$ and $`y^a=\prod_i y_i^{a_i}`$. For a set $B$ of $D$ columns, the coefficient of $`\prod_{j\in B}x_j`$ in (2) is

```math
 \left(\prod_i a_i!\right)[y^a]\prod_{j\in B} l_j(y).
 \tag{4}
```

Indeed each assignment of columns to the prescribed row counts occurs with the indicated factorial multiplicity. We will prove that at least one coefficient on the right is nonzero.

## The arrangement and two standard inputs

Set $d=h-1$. In complex projective $d$-space remove the coordinate hyperplanes and all the hyperplanes $l_j=0$, taking each distinct hyperplane once. Call the complement $U$. In the chart $y_h=1$ it is an affine hyperplane arrangement complement in the variables $`t_i=y_i/y_h`$ for $`1\le i\le d`$. A column equation that becomes a nonzero constant contributes no affine hyperplane.

We use these standard facts.

1. Blowing up all nonempty intersection subspaces of codimension at least two, in order of increasing dimension and using strict transforms, gives a smooth projective compactification $X$ with simple normal crossings boundary $E$. Its components correspond to the nonempty proper intersections, including the hyperplanes themselves. This is the maximal wonderful model. See [Li, Theorems 1.2 and 1.3](https://doi.org/10.1307/mmj/1250169076), taking the building set of all intersections.
2. The sheaves $`\Omega_X^p(\log E)`$ have zero higher cohomology. Their global sections are spanned by wedges of $`d\log g=dg/g`$ for the affine hyperplane equations $g$ on the chosen chart. See [Belkale, Brosnan and Mukhopadhyay, §2.2](https://www.math.umd.edu/~pbrosnan/Papers/BBMArxiv.pdf#page=6), citing Esnault, Schechtman and Viehweg. We use complex analytic sheaves, equivalently for this coherent cohomology on projective $X$ the algebraic ones.

All logarithmic differentials here are single-valued. We do not require a nonresonance assumption or an isomorphism of a twisted complex with the cohomology of the entire complement.

## Moving the volume form

Consider the rational function and the top form

```math
 \Phi=\frac{\prod_{j=1}^n l_j(y)}{y^a\,y_1\cdots y_d},
 \qquad
 \omega=\frac{dt_1}{t_1}\wedge\cdots\wedge\frac{dt_d}{t_d}.
 \tag{5}
```

The degrees in the quotient agree by (3). The function retains all column multiplicities. Pull both objects back to $X$. For a boundary component $E_F$ indexed by an intersection $F$, let $r$ be the codimension of $F$ and let $S$ be the coordinates vanishing identically on $F$. Put $`s=|S|`$, so $s\le r$. Along $E_F$ the order of $\omega$ as an ordinary meromorphic top form is

```math
 r-1-s.
 \tag{6}
```

Indeed on any coordinate chart the volume form has simple poles along precisely the coordinate hyperplanes there and no zeros, by the monomial change of chart with determinant $`\pm1`$ in logarithmic coordinates. At the generic point of $F$ the earlier blowups have no effect. Blowing up a codimension $r$ center contributes $r-1$ from the Jacobian, and each containing hyperplane contributes one to the order of its local equation. Later blowups leave the generic point of this divisor unchanged. The same formula for $r=1$ is the original hyperplane calculation.

Write $`m_F=\mathop{\mathrm{ord}}_{E_F}\Phi`$. If $s=r$, then $F$ is exactly the coordinate subspace cut out by $S$. The column hyperplanes containing it, with multiplicity, number $`n-|N([h]\setminus S)|`$. By (3) this is at most $`a(S)+s-1`$. The denominator in (5) vanishes there to order $`a(S)+|S\cap[d]|`$, at least as large. Consequently

```math
 m_F>0\quad\Longrightarrow\quad s\lt r
 \quad\Longrightarrow\quad
 \mathop{\mathrm{ord}}_{E_F}\omega\ge0.
 \tag{7}
```

This is where expansion enters the integral argument. Intersections involving additional linear equations can give arbitrarily large positive $m_F$. Only a single order of vanishing in a logarithmic frame is needed there, as we now show.

For integers $b_F$, inside the meromorphic de Rham complex on $X$ let

```math
 \mathcal K(b)^p=
 \Omega_X^p(\log E)\otimes
 \mathcal O_X\left(-\sum_F b_F E_F\right).
```

Use the ordinary exterior derivative. In a normal crossings chart these are logarithmic forms multiplied by the local monomial with exponents $b_F$, so the derivative preserves the complex. In particular $`\mathcal K(m)^\bullet=\Phi\,\Omega_X^\bullet(\log E)`$ as graded sheaves with the indicated derivative on the products.

**Local lemma.** Replacing any $`b_F\ge2`$ by $b_F-1$ gives a quasi-isomorphism by inclusion.

To see this, use local equations $`z_1,\ldots,z_k`$ of the components through a point, with $z_1$ for the changed component. In the quotient of the larger complex by the smaller one, coefficients in the logarithmic frame have exactly the single allowed power $`z_1^{b_F-1}`$, with the other variables unchanged. Contraction by $`V=z_1\partial/\partial z_1`$ preserves both complexes. On the quotient Cartan's formula gives

```math
 d\iota_V+\iota_V d=\mathcal L_V=(b_F-1)I.
```

The frame consists of the $`dz_i/z_i`$ for boundary coordinates and ordinary differentials for the remaining coordinates, all fixed by this Lie derivative. Dividing the contraction by $b_F-1$ contracts the quotient. Away from the component the quotient is zero. This proves the lemma on all stalks, including crossings.

Put $`b_F=\min(m_F,1)`$ for all $F$. The lemma gives an isomorphism on hypercohomology from $`\mathcal K(m)^\bullet`$ to $`\mathcal K(b)^\bullet`$. By (6) the order of $\omega$ in a logarithmic top frame is $r-s$. It is nonnegative everywhere and at least one wherever $m_F$ is positive, by (7). Thus $\omega$ is a global top section of $`\mathcal K(b)^\bullet`$.

Lift its degree $d$ hypercohomology class through the isomorphism. Multiplication by $\Phi$ identifies each term of $`\mathcal K(m)^\bullet`$ as a sheaf with the corresponding untwisted logarithmic sheaf. By the second standard fact these terms are acyclic for global sections. The spectral sequence with first page $`H^q(X,\mathcal K(m)^p)`$ therefore has only the row $q=0$. In degree $d$ our lift is represented by a global section $`\Phi\eta`$ with $`\eta\in H^0(X,\Omega_X^d(\log E))`$.

On $U$ both complexes are the ordinary holomorphic de Rham complex and the inclusion is the identity. The holomorphic Poincaré lemma therefore gives

```math
 [\omega]=[\Phi\eta]\quad\text{in }H^d(U,\mathbb C).
 \tag{8}
```

## Extracting a permanent

Choose the product of positively oriented circles $`|t_i|=\epsilon^i`$ for sufficiently small positive $`\epsilon`$. It lies in $U$, since in each affine column form the nonzero term of lowest exponent in $`\epsilon`$ dominates the sum of the others. The integral of $\omega$ is $`(2\pi\mathrm{i})^d`$. By (8) and the spanning assertion for $\eta$, at least one wedge of $d$ affine logarithmic differentials has nonzero integral after multiplication by $\Phi$.

Choose the coordinate equations in that wedge with indices $`I\subseteq[d]`$ and choose one distinct column index for each other equation, giving a set $J$ with $`|J|=d-|I|`$. Repetitions of proportional equations would give zero. The wedge has constant Jacobian numerator, since all equations are affine linear. On multiplying by $\Phi$ its integral divided by $`(2\pi\mathrm{i})^d`$ equals that constant determinant times

```math
 [y^{a+\mathbf1_I}]\prod_{j\notin J} l_j(y).
 \tag{9}
```

Indeed the denominator in the chart is $`\prod_{i=1}^d t_i^{a_i+1+\mathbf1_I(i)}`$ against $`dt_1\wedge\cdots\wedge dt_d`$. The remaining homogeneous product has degree $`D+|I|`$, so the power of $y_h$ is forced to be $a_h$.

Finally apply one derivative $`\partial/\partial y_i`$ for each $i$ in $I$ to the product in (9). Its coefficient at $y^a$ is (9) times $`\prod_{i\in I}(a_i+1)`$, nonzero. By the product rule each surviving summand differentiates distinct linear factors, leaving a scalar times a product on exactly $D$ distinct columns. At least one such product has nonzero coefficient at $y^a$. Formula (4) proves the theorem.

## Consequences

**Two blocks and doubled matrices.** A matrix has full term rank if it has a matching of nonzero entries saturating its smaller side. Two blocks of sizes $`h\times h`$ and $`h\times(h-1)`$ of full term rank meet any $k$ rows in at least $k$ and $k-1$ columns respectively. Thus their concatenation has a nonzero maximal permanent. The same holds for two copies of a square matrix of full term rank. This gives [Yu L7.1 and Tarsi L6](https://www.preprints.org/manuscript/202603.0035), including the nonsingular doubled case in characteristic zero.

**Shader's term-rank bound.** Take a square submatrix of order the term rank $t$ with a nonzero diagonal after permutation. Double it and use the previous paragraph. Expand a surviving permanent of order $t$ by the two column blocks. Some row partition has both complementary permanents nonzero, and the larger one has order at least $`\lceil t/2\rceil`$. Its columns come from a single copy. This proves [L4.2](https://www.preprints.org/manuscript/202603.0035). The factor one half is sharp by taking a block diagonal sum of copies of the matrix with rows $`(1,1)`$ and $`(1,-1)`$. A nonzero permanent must match the row and column counts inside each block and cannot take both rows of any block.

**Essential hyperplane covers.** For $n\ge1$, an inclusion-minimal cover of the Boolean cube by affine hyperplanes using every coordinate has at least $`\lceil n/2\rceil+1`$ hyperplanes. Write $m$ for the size of the cover. Suppose $`n\ge2m-1`$. For the supports of the normals choose an inclusion-maximal maximizer $S$ of $`2|S|-|N(S)|`$, allowing the empty set. If this maximum is at most one, take $S$ empty instead. Otherwise $S$ is proper because the full set has value at most one. Every nonempty family $T$ of remaining rows now satisfies

```math
 |N(T)\setminus N(S)|\ge 2|T|-1,
```

by maximality of the value when it exceeds one, and directly in the empty case. Fix the coordinates in $N(S)$ to avoid the hyperplanes of $S$, possible by minimality of the cover. On the remaining variables the product of the remaining affine equations has a nonzero squarefree coefficient of top degree by (2). Reducing by $`x_j^2=x_j`$ cannot change this coefficient. A nonzero multilinear polynomial cannot vanish at every Boolean vertex, by successive interpolation in each variable. This contradicts coverage.

For $n=2k$ take the $k$ equalities within disjoint pairs and the equation that the sum of coordinates is $k$. For $n=2k+1$ take the same pair equalities on the first $2k$ coordinates and the two equations that the total is $k$ or $k+1$, respectively. When every pair differs the sum equations cover, and each is necessary by the choice of the last bit when present. Each pair equality is necessary by setting that pair to zero, making every other pair differ and setting any last bit to zero. These are the sharp [Linial–Radhakrishnan constructions](https://arxiv.org/pdf/2209.00140#page=1).
