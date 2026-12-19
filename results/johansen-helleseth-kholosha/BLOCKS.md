# Periodic blocks from the orders of sections

This is the classification used in the [factorization proof](FACTORS.md). It extends the [generating-shift argument](PROOF.md) to shifts that may have several cycles on the positions.

Let $`m\ge2`$, let $`K`$ be an algebraic closure of $`\mathbb F_q`$ in characteristic two and let $`F`$ act on coefficients by the $`q`$-th power. Fix a monic parity polynomial $`P(t)`$ of degree $`m`$ over $`\mathbb F_q`$ and $`B\in\mathbb F_q^\times`$. Parity means that every nonzero term has degree congruent to $`m`$ modulo two.

Use exactly the [curve and conventions of Sections 2–3 of the Gold-sum proof](PROOF.md). Thus

```math
R=K[t,z]/(z^2+P(t)z+B),\qquad T=A-D,
```

where $`A,D`$ are the smooth ends of the integral projective curve $`C`$ and $`z`$ has divisor $`-mT`$. In a graded presentation the rank-one torsion-free sheaf $`\mathcal L`$ has Euler characteristic one, ordinary stalks at the ends and fractional ideal $`I`$ on the affine chart. This ideal is stable under $`\partial t=t,\ \partial z=mz`$. These definitions and the construction of $`C`$ also work in degree two.

**Block lemma.** The unlifted labelled block data of [Section 3 of the factorization proof](FACTORS.md) with fixed $`P,B`$ and shift $`s`$ are in bijection with the graded isomorphism classes satisfying

```math
F\mathcal L\simeq\mathcal L(sT).
```

On the two-dimensional space $`I/(t-\alpha)I`$, multiplication by $`z`$ has matrix the transpose of the block period matrix evaluated at $`\alpha`$ in a suitable basis. The same holds over $`K[t]/(t^2)`$ after reducing the matrix modulo $`t^2`$. In particular the number of these objects, also with prescribed similarity class modulo $`t^2`$, is the same for shifts differing by an even integer modulo $`m`$.

## 1. The permutation of orders

For any such presentation, initially without a Frobenius condition, put

```math
V(i,j)=H^0(C,\mathcal L(i A-jD))
=\{f\in I:v_A(f)\ge-i,\ v_D(f)\ge j\}.
```

For every integer $`i`$, let $`p(i)`$ be the largest possible order at $`D`$ among functions of order exactly $`-i`$ at $`A`$. Here and below, orders are orders of rational functions. The difference

```math
\dim V(i,j)-\dim V(i-1,j)
```

is zero or one and equals one just when such a function reaches order at least $`j`$. It equals one for sufficiently negative $`j`$ by Serre vanishing. For large positive $`j`$ it vanishes since the nested subspaces of a fixed finite-dimensional space have intersection zero. This proves existence of $`p(i)`$ and identifies the difference as $`1_{j\le p(i)}`$.

Taking the difference of this expression at $`j`$ and $`j+1`$ gives $`1_{j=p(i)}`$. Reversing the order of the two differences shows that for each $`j`$ this indicator is one at exactly one $`i`$. Indeed $`\dim V(i,j)-\dim V(i,j+1)`$ increases from zero to one with $`i`$ by the same argument at the other end. Thus $`p`$ is a permutation of the integers.

Multiplication by $`z`$ gives $`p(i+m)=p(i)+m`$. Multiplication by $`t`$ gives $`p(i+1)\ge p(i)-1`$. Moreover $`p(i)\equiv i\pmod 2`$. To see this, take a function realizing the two exact orders. Applying $`\partial-i`$ cancels its leading term at $`A`$. If it does not also cancel the leading term at $`D`$, the exact order $`p(i)`$ at $`D`$ already occurs in $`V(i-1,p(i))`$, contrary to the mixed difference just computed.

Break the integers into maximal consecutive intervals on which $`p`$ decreases by one at each step. They are finite since $`p(i+m)=p(i)+m`$. Their images are disjoint integer intervals in increasing order. In fact at each break the next value is strictly greater than the last, and the next interval cannot cross the preceding one. The images cover the integers, so each image is its source interval translated by a common integer $`c`$ and read in reverse.

This translation is zero. At any start $`b`$ of an interval, the images of all indices less than $`b`$ are precisely the integers less than $`b+c`$. Therefore $`V(b-1,b+c-M)`$ has dimension $`M`$ for large $`M`$ by summing the differences in $`i`$. On the other hand its dimension is $`1+(b-1)-(b+c-M)=M-c`$ by the Euler characteristic and Serre vanishing. Thus $`p`$ reverses each interval in place. Its parity property forces every length to be odd.

Write the starts as $`s_j`$ in increasing order, with $`s_{j+b}=s_j+m`$ for $`b`$ blocks per period, and put $`\ell_j=s_{j+1}-s_j`$. In particular $`p(s_j)=s_{j+1}-1`$. The numbering of the blocks is arbitrary. Their starts modulo $`m`$ are labelled positions.

## 2. The recurrence

The space $`V(s_j,s_{j+1}-1)`$ is one-dimensional. Let $`g_j`$ be its unique member with leading term $`t^{s_j}`$ at $`A`$. Its order at $`D`$ is $`s_{j+1}-1`$. As in the generating case we have $`g_{j+b}=z g_j`$ and $`\partial g_j=s_j g_j`$.

The functions $`t^a g_j`$ for $`0\le a\lt\ell_j`$ have respective orders $`-i,p(i)`$ at the two ends, where $`i=s_j+a`$. They form a basis over $`K`$ of $`I`$. Indeed each $`V(i',j')`$ has dimension equal to the number of indices $`i\le i'`$ with $`p(i)\ge j'`$, and the corresponding functions lie in it and have distinct leading orders. Every element belongs to some such space.

Expand $`t^{\ell_j}g_j`$ in this basis. Its leading term at $`A`$ gives $`g_{j+1}`$ with coefficient one. Its order $`s_j-1`$ at $`D`$ permits terms from its own block and just $`g_{j-1}`$ from the earlier blocks. The latter is necessary to achieve this exact order. Applying the derivation shows that only odd powers of $`t`$ from its own block can occur. Thus

```math
g_{j+1}=a_j(t)g_j+b_{j-1}g_{j-1}
```

for a monic odd-power polynomial of degree $`\ell_j`$ and a nonzero scalar. All coefficients repeat after $`b`$ blocks. The pair $`g_j,g_{j-1}`$ spans $`I`$ over $`K[t]`$ by the recurrence in both directions. It is a basis since $`I`$ has rank two over $`K[t]`$. The period matrix takes the column of these two functions to $`z`$ times that column, so its characteristic polynomial must be the minimal polynomial of $`z`$. This proves the asserted trace, determinant and matrix of multiplication by $`z`$, including after any indicated reduction.

Multiplication by a rational isomorphism of two presentations has order zero at each end and changes all normalized functions by the same factor. Thus the data depend only on the class. Coefficient conjugation conjugates the data. Twisting by $`sT`$ moves the old position $`i+s`$ to $`i`$. For an explicit normalized presentation of this twist divide the functions by a homogeneous rational function with leading term $`t^s`$ at $`A`$ and order $`s`$ at $`D`$. Such a function is $`t^s`$ times the square of a function of order zero at $`A`$ and order $`s`$ at $`D`$, with leading coefficient adjusted to one at $`A`$. Weak approximation gives the two orders. The order permutation in the new presentation is $`i\mapsto p(i+s)-s`$.

## 3. The inverse construction

Take labelled data of the specified trace and determinant. Form the period matrix $`H`$ starting at a block numbered zero, and take the eigenvector ratio

```math
\frac{g_{-1}}{g_0}
=\frac{H_{21}}{z+H_{22}}
=\frac{z+H_{11}}{H_{12}}.
```

At $`A`$ the ratio has leading term $`t^{-\ell_{-1}}`$. At $`D`$ it has leading term $`t^{\ell_0}/b_{-1}`$. Indeed $`H_{11}`$ is monic of degree $`m`$, $`H_{21}`$ is monic of degree $`m-\ell_{-1}`$, $`H_{12}`$ has leading term $`b_{-1}t^{m-\ell_0}`$, and $`H_{22}`$ has degree below $`m`$ or is zero. These statements follow from the product by following the highest-degree path. Each entry has the parity of its leading degree when nonzero. This includes a one-block period, with $`H_{22}=0`$. The ratio is homogeneous of odd parity for $`\partial`$.

Take $`g_0`$ homogeneous with leading term $`t^{s_0}`$ at $`A`$ and order $`s_1-1`$ at $`D`$. This is possible by the same square and approximation argument since $`s_0+s_1-1`$ is even. Extend using the recurrence. The eigenvector equation gives the period relation. Iterating forward at $`A`$ and backward at $`D`$ gives the prescribed orders and leading terms for all blocks by periodicity. In particular the $`g_j`$ are homogeneous of the required parities.

The span of $`t^a g_j`$ for $`0\le a\lt\ell_j`$ is closed under $`t`$ by the recurrence, and under $`z`$ and its inverse by periodicity. This is the fractional ideal $`I=K[t]g_0+K[t]g_{-1}`$ with ordinary stalks imposed at the ends. The basis orders just proved give exactly the specified block permutation and hence Euler characteristic one by the dimension calculation of Section 1. Changing the initial function or numbering gives the same class since the eigenline is unique and the orders fix the scaling up to a unit at both ends. This inverts the construction.

Combining the behavior under conjugation and twisting proves the Frobenius condition in the lemma. Finally, when $`s'-s`$ is even modulo $`m`$, use the square of the line bundle in [Section 5 of the Gold-sum proof](PROOF.md) to pass from $`s`$ to $`s'`$. It preserves the graded condition. Its restriction to a finite fibre, including the scheme defined by $`t^2=0`$, is an invertible module over an Artinian ring and hence free of rank one. The multiplication operator by $`z`$ on that fibre is therefore preserved up to similarity. This proves the block lemma.
