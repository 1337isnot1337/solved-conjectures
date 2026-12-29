# A Mahler measure requiring at least four hyperbolic three-space factors

The degree-twenty mixed-sign polynomial below has Mahler measure $`\mu=1.253635565709\ldots`$. There is no arithmetic product in the norm-one construction with at most three positive translation lengths whose sum is $`\log\mu`$. In particular no reciprocal irreducible integer polynomial having no real roots and at most three conjugate pairs outside the circle has measure $`\mu`$. This length argument concerns an individual value. A separate argument using complex conjugation in the normal closure excludes its realization at every rank. [All-rank obstruction](a-small-mahler-measure-forcing-real-roots.md). [The norm-one construction and the length normalization](sums-of-translation-lengths-in-products-of-hyperbolic-three-spaces.md).

## Real conjugates of a sum of lengths

Let $`g`$ be a norm-one loxodromic element of one of these arithmetic product lattices. Its eigenvalue $`\beta`$ belongs to a totally imaginary quadratic field $`E/F`$, and the nonidentity automorphism of $`E/F`$ sends $`\beta`$ to its inverse. Write $`\ell_1,\ldots,\ell_r>0`$ for the positive translation lengths in the complex factors. Label the eigenvalues by the full set of embeddings $`\Omega`$ of $`E`$, writing $`b_\sigma=\sigma(\beta)`$. In particular equal eigenvalues at different embeddings retain different labels. If $`A`$ consists of the labels with $`|b_\sigma|>1`$, then
```math
       U=\prod_{\sigma\in A} b_\sigma
        =\exp(\ell_1+\cdots+\ell_r).
```
Indeed the four labels over a positive-length complex place give $`x,\bar x,x^{-1},\bar x^{-1}`$, with $`|x|>1`$ and $`2\log|x|=\ell_j`$. The remaining labels are on the circle.

Every real conjugate of $`U`$ has the form
```math
              \exp(\delta_1\ell_1+\cdots+\delta_r\ell_r),
                  \qquad \delta_j\in\{-1,1\}.
              \tag{TC1}
```
To prove this, pass to a normal closure and let its Galois group permute the labels. Of all subsets of size $`|A|`$, only $`A`$ maximizes the absolute value of the product, since its smallest modulus is strictly greater than every omitted modulus. If no label is omitted the subset is already unique. Thus the stabilizers of $`U`$ and $`A`$ agree. For an automorphism $`\tau`$ such that $`\tau U`$ is real, complex conjugation $`c`$ therefore preserves $`\tau A`$.

The set $`\tau A`$ contains whole fibers of the map $`\sigma\mapsto b_\sigma`$ and contains no pair of reciprocal values. Both assertions hold for $`A`$ and are preserved by Galois conjugation. If a value of absolute value one occurred, $`c`$ would introduce its inverse. The values $`\pm1`$ are impossible for a nontorsion eigenvalue. Thus $`\tau A`$ is supported on the $`4r`$ labels of the positive-length places. In every block of four it contains at most two labels, because inversion pairs labels at each of the two embeddings of the base field. Its size is $`2r`$, so it contains exactly two in every block. Complex conjugation forces those two to give either $`x\bar x`$ or its inverse. This proves (TC1), including when $`\beta`$ generates a proper subfield of $`E`$.

There is a second constraint at each strict gap between exterior moduli. The product of the labels with modulus above such a gap has only **positive** real conjugates. The maximization argument again identifies its stabilizer with that of the selected set. A real conjugate corresponds to a $`c`$-invariant subset. Since $`E`$ is totally imaginary, complex conjugation acts without fixed labels, and each pair contributes a positive squared modulus. In particular, if just one factor has the largest length, all real conjugates of the exponential of that length are positive.

## The four real conjugates of the example

Take $`P(X)=X^{10}T(X+X^{-1})`$ with
```math
 T(Y)=Y^{10}+Y^9-9Y^8-8Y^7+27Y^6+20Y^5-31Y^4-17Y^3+12Y^2+4Y-1 .
```
This is an entry in Mossinghoff's table. Exact arithmetic verifies irreducibility of $`P`$, eight roots of $`T`$ in $`(-2,2)`$, and one on either side of this interval. Write $`a<-1`$ and $`b>1`$ for the real exterior roots of $`P`$. Sturm isolation gives $`1.179<|a|<1.180`$ and $`1.062<b<1.063`$. Then $`\mu=-ab`$. [Mossinghoff's polynomial table](https://github.com/mossinghoff/Mahler-Measure-Database/blob/main/AllSmallMeasures_200.txt#L227). [Exact root and Galois checks](verify_mixed_sign_mahler_sections.gp).

The roots of $`P`$ form ten unordered inverse pairs, indexed by the roots of $`T`$. The action on the ten pairs is transitive by irreducibility. Modulo $`17`$, the trace polynomial factors squarefreely into irreducibles of degrees one and nine. Its Galois group therefore contains a nine-cycle fixing the remaining index. Transitivity then makes the action doubly transitive. Complex conjugation fixes the two real inverse pairs pointwise and inverts the other eight. By conjugating this permutation, the group contains the inversion of the eight-pair complement of every two-element set. Multiplying two such inversions whose fixed sets share one index gives the inversion of exactly two prescribed pairs. In particular either of the two real pairs can be inverted while the other stays fixed, by inverting a compact pair at the same time.

The set consisting of $`a,b`$ is the unique pair of roots maximizing the product of their absolute values. As in the proof of (TC1), a real conjugate of $`-ab`$ therefore corresponds to a conjugation-invariant pair of roots from distinct inverse pairs. A nonreal unit-circle root would bring along its inverse, contrary to distinctness. Thus the two selected roots come from the two real inverse pairs. The independent pair inversions just proved give every one of the four values
```math
         |a|b,\qquad |a|/b,\qquad b/|a|,\qquad 1/(|a|b).
```
They are distinct by the rational isolations above.

## Each of the two subtotals needs two positive lengths

Let $`A_0=\log|a|`$ and $`B_0=\log b`$, so $`A_0>B_0>0`$. Since $`U=|a|b`$ and $`|a|/b`$ is a real conjugate, (TC1) partitions the positive lengths into two groups $`I,J`$ satisfying
```math
       \sum_{i\in I}\ell_i=A_0,\qquad
       \sum_{j\in J}\ell_j=B_0 .
```
These identities follow by adding and subtracting the original total and the signed sum. Both groups are nonempty.

If $`I`$ were a singleton, its length $`A_0`$ would be uniquely largest, since even the entire sum over $`J`$ is smaller. All real conjugates of $`e^{A_0}=|a|`$ would then be positive by the strict-gap observation. But $`|a|=-a`$ has negative real conjugate $`-b`$ by irreducibility of $`P`$. Thus $`I`$ contains at least two factors.

If $`J`$ were a singleton, its length $`B_0`$ would give $`b=x\bar x`$ for two exterior labels at that factor. Write $`D=\max_j\ell_j`$. Every conjugate of either label has absolute value at most $`e^{D/2}`$, including at the compact embeddings. Hence every conjugate of $`b`$ has absolute value at most $`e^D`$. But $`a`$ is a conjugate of $`b`$ with absolute value $`e^{A_0}`$. Every length in $`I`$ is strictly less than $`A_0`$ since $`I`$ has at least two terms, and every length in $`J`$ is at most $`B_0<A_0`$. This gives $`D<A_0`$, a contradiction. Thus $`J`$ also contains at least two factors.

Every norm-one realization therefore needs at least four positive lengths, even if the eigenvalue has repeated labels. The reciprocal polynomial assertion follows by taking its eigenvalue field and its trace subfield in the product construction.
