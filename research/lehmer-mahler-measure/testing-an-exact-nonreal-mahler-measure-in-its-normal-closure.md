# Testing an exact nonreal Mahler measure in its normal closure

Let $`\mu>1`$ be a real algebraic unit, let $`d=[\mathbb Q(\mu):\mathbb Q]`$, and let $`D`$ be the normal closure of $`\mathbb Q(\mu)`$ in $`\mathbb C`$. The following three conditions are equivalent.

1. $`\mu`$ is the Mahler measure of a monic reciprocal irreducible integer polynomial with no real roots.
2. There is an algebraic unit $`w\in D`$ such that $`w^{-1}`$ is conjugate to $`w`$, $`M(w)=\mu`$, and $`\sigma(w)>0`$ at every real embedding $`\sigma`$ of $`\mathbb Q(w)`$. The sign condition is vacuous when $`\mathbb Q(w)`$ is totally imaginary.
3. $`\log\mu`$ is the sum of the translation lengths of one element in a compact arithmetic product of hyperbolic three-spaces coming from one of the norm-one quaternion order groups described in (TL1). [The arithmetic products and their metrics](sums-of-translation-lengths-in-products-of-hyperbolic-three-spaces.md).

Moreover, these conditions admit a finite test in $`D`$ which computes the **least number of factors** in a realization, including the possibility that the target never occurs. Dixon and Dubickas already prove normal-closure descent for unrestricted Mahler measures. For a unit target that is the measure of an irreducible, their Theorem 1 produces a unit in $`D`$ realizing that measure. Their Theorems 4 and 5 use products of roots and subsets of conjugates of the target. The following construction labels both the expanding and contracting embeddings to retain reciprocity, the signs at real embeddings and the factor count simultaneously. [Dixon and Dubickas, *The values of Mahler measures*, Theorems 1, 4 and 5](https://people.math.carleton.ca/~jdixon/Mahler.pdf).

## Descent with the expanding and contracting subsets

Assume condition 3. Use the notation of (TL2). The field $`E=F(g)`$ of the order element is quadratic over the quaternion center $`F`$ and totally imaginary. Its eigenvalue $`\beta\in E`$ is a unit satisfying $`\tau(\beta)=\beta^{-1}`$ for the nonidentity automorphism $`\tau`$ of $`E/F`$. Use the full set $`\Omega`$ of absolute embeddings of $`E`$, retaining separate labels when $`\beta`$ generates a proper subfield. Write $`S=\{\omega:|\omega(\beta)|>1\}`$ and $`I=\{\omega:|\omega(\beta)|<1\}`$. Right composition by $`\tau`$ exchanges $`S`$ and $`I`$. At each positive-length complex place of $`F`$, two embeddings in $`S`$ contribute conjugate eigenvalues. At every other place there are no exterior embeddings. If $`q`$ is the number of positive-length factors then
```math
             |S|=2q,\qquad \prod_{\omega\in S}\omega(\beta)=\mu .
```
All products here retain their complex signs. [Exterior products with full embedding multiplicity](a-mahler-measure-excluded-from-two-hyperbolic-three-space-factors.md#real-conjugates-of-a-sum-of-lengths).

Let $`N`$ be the normal closure of $`E`$ and $`G=\mathrm{Gal}(N/\mathbb Q)`$. Of the subsets of $`\Omega`$ of size $`|S|`$, precisely $`S`$ maximizes the absolute value of the product of its labeled eigenvalues. Every selected modulus is strictly greater than every omitted modulus. Hence the stabilizer of $`\mu`$ in $`G`$ equals the setwise stabilizer of $`S`$. It also preserves $`I=S\circ\tau`$. For each conjugate $`z=g\mu`$ define $`S_z=gS`$ and $`I_z=gI`$. These are independent of the representative $`g`$. Label each $`\omega\in\Omega`$ by the disjoint pair of sets
```math
     A(\omega)=\{z:\omega\in S_z\},\qquad
     B(\omega)=\{z:\omega\in I_z\}.
```
Embeddings with the same label form a block $`C`$. The blocks are permuted transitively by $`G`$, so each has the same size $`b`$. Composition with $`\tau`$ swaps the labels $`(A,B)`$ and $`(B,A)`$. In particular $`|A|=|B|=a`$ is independent of the embedding, and $`1\le a\le d/2`$.

Form $`w_C=\prod_{\omega\in C}\omega(\beta)`$. These are conjugate units. If two labels differ, choose $`z=g\mu`$ on which their membership in $`S_z,I_z`$ or the complement differs. After applying $`g^{-1}`$, the absolute values of the two products lie in different classes among strictly greater than one, strictly less than one, and equal to one. Thus different blocks give **distinct** values. The kernel of the action of $`G`$ on the conjugates of $`\mu`$ fixes every label and hence every $`w_C`$. Its fixed field in $`N`$ is $`D`$, proving $`w_C\in D`$. The block with the swapped label gives $`w_C^{-1}`$.

Each $`w_C`$ is therefore reciprocal, and all of its conjugates have been listed with multiplicity one. The outside blocks are exactly those contained in $`S`$. Their products reproduce the whole exterior product, giving $`M(w_C)=\mu`$. If a block product is real, complex conjugation fixes the block by the established distinctness. It has no fixed embedding of $`E`$ because $`E`$ is totally imaginary. Pairing the labels under conjugation gives that block product as a product of positive squared moduli and shows that $`b`$ is even. This proves condition 2, including the sign condition for every real conjugate.

Write $`e(w)`$ for the number of conjugates of $`w`$ outside the unit circle. With $`w=w_C`$ the construction gives
```math
  [\mathbb Q(w):\mathbb Q]\le \binom da\binom{d-a}a,\qquad
  e(w)=\frac{2q}{b}=\frac{a[\mathbb Q(w):\mathbb Q]}{d}.
```
Indeed the degree is the number of distinct labels. For the last equality, count the pairs $`(C,z)`$ with $`z\in A(C)`$ first by blocks and then by target conjugates.

## Reconstructing a polynomial and computing the least rank

Given a candidate $`w`$ in condition 2 with $`\mathbb Q(w)`$ totally imaginary, use the minimal polynomial of $`w`$ itself. If there is a real embedding, $`-w`$ is negative at every real embedding. A root $`\gamma^2=-w`$ generates a quadratic extension of $`\mathbb Q(w)`$ with no real embedding. Its polynomial is $`P_w(-X^2)`$, where $`P_w`$ is the minimal polynomial of $`w`$. In fact it has the required degree, and $`\deg P_w`$ is even by reciprocity and $`M(w)>1`$. The conjugate pairs of roots over each conjugate of $`w`$ give $`M(\gamma)=M(w)`$. The polynomial is reciprocal and all its roots are nonreal. This proves condition 1. The quaternion construction of (TL2) takes either polynomial to a realization of condition 3 with every factor of positive length. [Realizing a nonreal reciprocal polynomial by a norm-one element](sums-of-translation-lengths-in-products-of-hyperbolic-three-spaces.md#from-quaternion-elements-to-lengths-and-back).

For a candidate in $`D`$, set
```math
   r(w)=
    \begin{cases}
       e(w)/2,&\mathbb Q(w)\text{ has no real embeddings},
       \\ e(w),&\mathbb Q(w)\text{ has a real embedding}.
    \end{cases}
```
The realization just constructed uses exactly $`r(w)`$ factors. In the second row taking the square root gives $`2e(w)`$ outside conjugates, paired at the complex places. Conversely a realization with $`q`$ positive-length factors gives a candidate with $`e(w)=2q/b`$. If the candidate has a real embedding then $`b\ge2`$ as proved above. In either row $`r(w)\le q`$. Consequently the minimum of $`r(w)`$ over condition 2 is both the least total number of factors and the least number of positive-length factors among all realizations.

The bound $`M(w)=\mu`$ implies $`|\sigma(w)|\le\mu`$ at every embedding of $`D`$. The image of $`\mathcal O_D`$ in its Minkowski embedding is a lattice, so the archimedean bounds enclose finitely many candidates. One may enumerate them in an integral basis using a rational outer box, then check unit norm, reciprocal minimal polynomial, signs at the real embeddings, and the exact measure. All comparisons reduce to real algebraic numbers, since the product of the absolute values outside the circle is determined by its positive square. This gives a decision for a specified $`\mu`$ even when candidate polynomial degrees in condition 1 are initially unrestricted. It supplies no uniform height bound above one as $`\mu`$ varies.

## The least number of real roots for an exact measure

More generally, suppose $`\mu`$ is the measure of some reciprocal irreducible unit. Consider **all** reciprocal units $`w\in D`$ of measure $`\mu`$, now permitting negative real conjugates. Let $`p(w)`$ and $`n(w)`$ count respectively the positive and negative real conjugates of $`w`$. The minimum number of real roots over all monic reciprocal irreducibles of measure $`\mu`$ is exactly
```math
       \min_{w} 2\min\{p(w),n(w)\}.
```
The same finite Minkowski-lattice enumeration computes this minimum.

Indeed the embedding-block construction applies to any reciprocal irreducible representative. The exterior product can differ from $`\mu`$ by a rational sign, which does not change its stabilizer. It gives a reciprocal unit $`w\in D`$ with measure $`\mu`$. Complex conjugation fixes exactly the real root labels in the original field. If the common block size is odd, every real block has a fixed label, so the original real-root count is at least $`p(w)+n(w)`$. If the block size is even, a block with negative real product must contain an odd number of negative real factors, and an odd number of positive real factors as well. All other factors come in conjugate pairs. Thus in this case there are at least $`2n(w)`$ original real roots. Both estimates imply the displayed lower bound.

Conversely, if the field of $`w`$ has no real places, $`w`$ itself gives zero. Otherwise choose the sign of $`w`$ for which exactly $`\min\{p(w),n(w)\}`$ real conjugates of the radicand are positive. At least one real conjugate of the radicand is negative, so taking its square root doubles the degree. The resulting irreducible is reciprocal, has the same Mahler measure, and has exactly twice the indicated number of real roots. Since inversion pairs distinct positive roots and also distinct negative roots, the minimum is always a multiple of four. In any minimizing representative the numbers of positive and negative real roots agree, by the same square-root comparison. [A measure for which the minimum is four](a-small-mahler-measure-forcing-real-roots.md).

## Totally real targets near one

If $`\mu`$ is totally real then $`D`$ is totally real. Any candidate $`w`$ is totally positive, so every conjugate of $`\sqrt w`$ is real. The Schinzel height inequality gives $`h(\sqrt w)\ge\frac12\log\varphi`$, where $`\varphi=(1+\sqrt5)/2`$. Thus
```math
         \mu=M(w)\ge\varphi^{[\mathbb Q(w):\mathbb Q]} .
```
The reciprocal unit $`w`$ has even degree at least two. The least totally real target in the geometric spectrum above one is therefore $`\varphi^2`$. More explicitly the complete list strictly between one and $`\varphi^4`$ is
```math
          \frac{k+\sqrt{k^2-4}}2,\qquad k=3,4,5,6 .
```
Indeed the degree bound forces $`w`$ to have degree two, hence it and its reciprocal are positive roots of $`X^2-kX+1`$. The resulting outside root increases with the integral trace $`k\ge3`$, and trace seven gives $`\varphi^4`$. Each listed value itself satisfies condition 2 and occurs in a single factor. [Schinzel's inequality for totally real algebraic integers](https://doi.org/10.4064/aa-24-4-385-399).
