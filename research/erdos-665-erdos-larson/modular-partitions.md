# A partition obstruction without a collineation group

The [order sieve](symmetry-obstruction.md) has a counterpart that tests incidences directly. Write $V=q^2+q+1$. Suppose $\ell$ is an odd prime divisor of $V$ and $p$ is an odd prime that divides $q$ exactly once. Suppose also that $p$ is a quadratic nonresidue modulo $\ell$.

There is no plane of order $q$ with the following pair of partitions. Partition its points into $\ell$ classes of size $m=V/\ell$, and its lines into $\ell$ classes of the same size. For each line, form the vector of its intersection sizes with the point classes. The prohibited condition is that the vectors for all lines in each line class agree coordinatewise **modulo** $p$. Exact tactical decompositions and quadratic-form tests for them are classical. Below, congruence of the profiles suffices because it makes their covariance vanish modulo $p^2$. [R. E. Block, §6](https://mathdept.ucr.edu/sites/default/files/2019-11/Block%20Math%20Zeit%20orbits%201967.pdf)

## The covariance calculation

Write $b_L$ for the column vector of intersection sizes on a line $L$. Let $a_j$ be the mean of these vectors over line class $j$, and let $A$ be the matrix with columns $a_j$. Work in the rational numbers with denominators prime to $p$. Here $m$ is invertible because $p$ divides $q$ and $V$ is one modulo $p$. The assumed congruence gives $b_L-a_j\equiv0\pmod p$ for every line in this class.

The column sums of $A$ are $q+1$. Its row sums are also $q+1$, by counting all incidences of the $m$ points of a point class. Summing ordered pairs of incidences on a line gives

```math
\frac1m\sum_L b_L b_L^{\mathsf T}= qI + mJ,
```

where $J$ is the all-ones matrix. For two different classes there are $m^2$ ordered point pairs and one line on each. For a single class there are $m(m-1)$ distinct ordered pairs and $m(q+1)$ incidences with coincident endpoints. Subtract the within-class covariances to obtain

```math
AA^{\mathsf T}
=qI+mJ-
\frac1m\sum_j\sum_{L\text{ in class }j}
(b_L-a_j)(b_L-a_j)^{\mathsf T}
\equiv qI+mJ\pmod{p^2}.
```

Let $W$ be the sum-zero submodule with basis $e_j-e_\ell$ for $1\le j<\ell$. Both $A$ and its transpose preserve $W$. On $W$ their product is $qI$ modulo $p^2$. Put $d=\ell-1$. Because $p$ divides $q$ exactly once, the determinant of the product on $W$ has $p$-adic valuation $d$. The two factors have equal determinant on $W$ since they are adjoints for its nondegenerate rational dot product. Each determinant therefore has valuation $d/2$. On reduction modulo $p$, the image of the transpose on $W$ has dimension at least $d/2$. Indeed, each zero diagonal entry modulo $p$ in Smith normal form contributes at least one factor of $p$ to its determinant.

This image is totally isotropic for the dot product by the same product congruence modulo $p$. The form on $W$ is nondegenerate modulo $p$ since its Gram matrix in the given basis is $I+J$ of determinant $\ell$, prime to $p$. A nondegenerate symmetric form of even dimension $d$ with a totally isotropic subspace of dimension at least $d/2$ has determinant $(-1)^{d/2}$ times a square. To see this, fill out a basis of that isotropic half with dual partners. The Gram matrix then has zero top-left block, identity off-diagonal blocks, and some bottom-right block and determinant $(-1)^{d/2}$, up to a square from changing basis. Consequently $(-1)^{(\ell-1)/2}\ell$ must be a square modulo $p$. Quadratic reciprocity says its Legendre symbol is exactly that of $p$ modulo $\ell$, contrary to hypothesis.

## How often the obstruction applies

For any fixed $r$, all but a set of orders of upper Banach density zero have more than $r$ distinct primes $\ell$ as in this criterion. In the [finite periodic sieve](symmetry-obstruction.md), take the first primes $\ell$ congruent to seven modulo twelve. The polynomial $q^2+q+1$ has two roots modulo each such prime. For each $\ell$, take odd witness primes $p$ congruent to $-1$ modulo $\ell$. These are quadratic nonresidues since $\ell$ is three modulo four. Both reciprocal prime sums used in the sieve diverge. Thus in these orders any plane would lack all of the corresponding modular partitions. The condition is meaningful even for a plane with trivial collineation group.

## The gap for the Erdős–Larson conjecture

The large bounded-intersection set extracted from a design has size $q$. It yields a natural partition into that set and its complement, of unequal sizes. It does not supply the equal point and line classes in the theorem. To turn this order obstruction into a negative resolution one would need, for example, to force at least one of the prohibited partitions from the bounded-intersection hypothesis across an arbitrarily long interval of orders. The covariance argument by itself cannot supply that step.

## The binary case

The same obstruction holds when $p=2$ divides $q$ exactly once and $2$ is a quadratic nonresidue modulo $\ell$. The covariance and determinant arguments still give an image $U$ of dimension at least $d/2$ in the even-weight binary space $W$ of length $\ell$. In characteristic two, use the quadratic form $`F(y)=\mathop{\mathrm{wt}}(y)/2\pmod 2`$ on $W$. Its polar form is the ordinary dot product there, which is nondegenerate since $\ell$ is odd.

Every $y$ in $U$ is the reduction of $A^{\mathsf T}x$ for a lift $x$ of a sum-zero binary vector with coordinate sum exactly zero. Such lifts exist by choosing the last coordinate to enforce the sum. Squares of odd numbers are one modulo four and squares of even numbers are zero, also for fractions with odd denominator. Hence the norm of $x$ is even and
```math
\mathop{\mathrm{wt}}(y)\equiv \|A^{\mathsf T}x\|^2
\equiv q\|x\|^2 \equiv 0 \pmod 4 .
```

Thus $U$ is totally singular for $F$ and has dimension exactly $d/2$, by nondegeneracy of the polar form. The sum of $(-1)^{F(y)}$ over $W$ must be $2^{d/2}$. On $U$ every sign is positive, and in any other coset the sum cancels because its representative pairs nontrivially with some member of $U=U^\perp$. Directly grouping even-weight vectors by weight gives the same sum as $`\mathop{\mathrm{Re}}(1+\mathrm{i})^\ell`$. This is negative for $\ell$ congruent to three or five modulo eight, precisely the odd primes for which $2$ is a quadratic nonresidue. This contradiction proves the binary test.

The [pencil calculation](pencil-profiles.md) tests a specific attempt to produce the required partitions and gives its exact deficit for three colors.

The [fractional completion](fractional-completion.md) shows why a different incidence test, preserving every line-pair count but allowing fractional exterior points, cannot by itself exclude any orders.
